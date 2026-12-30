import SzegoDomain.DirichletLimit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {f : Space d → ℝ} {r : ℝ}

lemma integral_parallel_inner (D : SmoothDomain d) (f : V → ℝ)
    (hi : IntegrableOn f D.inner) :
    Tendsto (fun t => ∫ x in (D.parallelDomain t).inner, f x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in D.inner, f x)) := by
  let S := fun t => (D.parallelDomain t).inner
  have hm (t) : MeasurableSet (S t) := (D.parallelDomain t).isOpen_inner.measurableSet
  have he : Tendsto (fun t => ∫ x in D.inner, (S t).indicator f x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in D.inner, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
      (Eventually.of_forall fun t => (hi.integrable.indicator (hm t)).aestronglyMeasurable)
      ?_ hi.integrable.norm ?_
    · filter_upwards with t
      filter_upwards with x
      by_cases h : x ∈ S t
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h];simp
    · filter_upwards [ae_restrict_mem D.isOpen_inner.measurableSet] with x hx
      have h := (D.tendsto_parallelDomain_ρ x).eventually (gt_mem_nhds (show D.ρ x < 0 from hx))
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds h] with t ht
      exact (indicator_of_mem (show x ∈ S t from ht) f).symm
  apply he.congr'
  filter_upwards [parallel_inside D] with t ht
  have hs : S t ⊆ D.inner := subset_closure.trans ht.1
  rw [integral_indicator (hm t),Measure.restrict_restrict (hm t),inter_eq_left.mpr hs]

lemma zero_in_collar (D : SmoothDomain d) (hd : 0 < d)
    (hf : ∀ x ∈ D.inner, solvesLaplace f x) (hz : ZeroTrace D f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D.inner, -δ < D.ρ x → f x = 0 := by
  obtain ⟨δ,hδ,hp⟩ := positive_barrier D
  let u := fun x => min (f x^2 * ballDiv (barrierForm D δ) x) 1
  have hcont : Continuous (ballDiv (barrierForm D δ)) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_div (form_smooth D δ).contDiffAt
  have hc : ContinuousOn u D.inner := by
    have h : ContinuousOn f D.inner := fun _ hx => (hf _ hx).1.continuousAt.continuousWithinAt
    unfold u
    fun_prop
  have hn : 0 ≤ᵐ[volume.restrict D.inner] u :=
    (ae_restrict_mem D.isOpen_inner.measurableSet).mono fun x hx =>
      le_min (mul_nonneg (sq_nonneg _) (hp _ hx).1) zero_le_one
  have hi : IntegrableOn u D.inner := by
    have hj : IntegrableOn (fun _ => (1:ℝ)) D.inner := inner_integrable_cont D continuousOn_const
    refine hj.integrable.mono' (hc.aestronglyMeasurable D.isOpen_inner.measurableSet) ?_
    filter_upwards [hn] with x hx
    rw [Real.norm_of_nonneg hx];exact min_le_right _ _
  have he : (∫ y in D.inner, u y) ≤ 0 := by
    apply le_of_tendsto_of_tendsto (integral_parallel_inner D u hi) (energy_limit D hd hδ hf hz)
    filter_upwards [parallel_inside D] with t ht
    let P := D.parallelDomain t
    have hg (x) (hx : x ∈ closure P.inner) := energyFlux_reg D δ (hf _ (ht.1 hx)).1
    rw [← domain_divergence P hg]
    have hm : ContinuousOn (ballDiv (energyFlux D δ f)) (closure P.inner) :=
      fun _ hx => (continuous_div (hg _ hx)).continuousWithinAt
    exact setIntegral_mono_on (hi.mono_set (subset_closure.trans ht.1)) (inner_integrable_cont P hm)
      P.isOpen_inner.measurableSet (fun y hy => (min_le_left _ _).trans
        (energyFlux_lower D hδ (ht.1 (subset_closure hy)) (hf _ (ht.1 (subset_closure hy)))))
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp
    (le_antisymm he (integral_nonneg_of_ae hn))
  have heq := Measure.eqOn_open_of_ae_eq hzero D.isOpen_inner hc continuousOn_const
  refine ⟨δ,hδ,fun x hx ht => ?_⟩
  by_contra h
  have hpos : 0 < u x := lt_min (mul_pos (sq_pos_of_ne_zero h) ((hp x hx).2 ht)) zero_lt_one
  exact hpos.ne' (heq hx)

theorem dirichlet_zero (D : SmoothDomain d) (hd : 0 < d)
    (hf : ∀ x ∈ D.inner, solvesLaplace f x) (hz : ZeroTrace D f) : EqOn f 0 D.inner := by
  obtain ⟨δ,hδ,hc⟩ := zero_in_collar D hd hf hz
  intro x hx
  have hn : 0 < -D.ρ x := neg_pos.mpr hx
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < δ ∧ t < -D.ρ x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn)] with t ht h1 h2
    exact ⟨ht,h1,h2⟩
  obtain ⟨t,⟨P,hP⟩,ht,hδ',hx'⟩ := ((shifted_domain D).and hsmall).exists
  have hpos : 0 < t := ht
  have hlt : t < δ := hδ'
  have hin : x ∈ P.inner := by
    change P.ρ x < 0
    rw [hP]
    linarith [show t < -D.ρ x from hx']
  have hs : closure P.inner ⊆ D.inner := by
    rw [P.closure_inner,hP]
    exact fun y hy => show D.ρ y < 0 from lt_of_lt_of_le (lt_add_of_pos_right _ hpos) hy
  let i : Fin d := ⟨0,hd⟩
  have he : innerSL ℝ (axes d i) (axes d i) = 1 := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,(axes d).orthonormal.1 i,one_pow]
  refine dirichlet_constant (b := ⇑(axes d)) (f := f) (c := 0)
    P.isOpen_inner P.isCompact_closure_inner _ i he
    (fun y hy => (hf y (hs hy)).1.continuousAt.continuousWithinAt)
    (fun y hy => (hf y (hs (subset_closure hy))).1)
    (fun y hy => (hf y (hs (subset_closure hy))).2) ?_ (subset_closure hin)
  intro y hy
  apply hc y (hs (frontier_subset_closure hy))
  rw [P.frontier_inner] at hy
  change P.ρ y = 0 at hy
  rw [hP] at hy
  linarith

end Szego.Geometry.NT
