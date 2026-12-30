import SzegoDomain.PositiveMass

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {f w : Space d → ℝ}

lemma compact_cut {S U : Set V} (hs : IsCompact S) (ho : IsOpen U) (hu : S ⊆ U) :
    ∃ χ : V → ℝ, ContDiff ℝ 1 χ ∧ (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ S, χ x = 1) ∧ ∀ x ∉ U, χ x = 0 := by
  apply hs.induction_on (p := fun T => ∃ χ : V → ℝ, ContDiff ℝ 1 χ ∧
    (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ T, χ x = 1) ∧ ∀ x ∉ U, χ x = 0)
  · exact ⟨fun _ => 0,contDiff_const,fun _ => left_mem_Icc.mpr zero_le_one,
      fun _ hx => False.elim hx,fun _ _ => rfl⟩
  · rintro s t h ⟨χ,hχ,hc,he,hz⟩
    exact ⟨χ,hχ,hc,fun x hx => he x (h hx),hz⟩
  · rintro s t ⟨f,hf,h1,h2,h3⟩ ⟨g,hg,h4,h5,h6⟩
    refine ⟨fun x => 1-(1-f x)*(1-g x),contDiff_const.sub
      ((contDiff_const.sub hf).mul (contDiff_const.sub hg)),?_,?_,?_⟩
    · intro x
      obtain ⟨h,h'⟩ := h1 x
      obtain ⟨k,k'⟩ := h4 x
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro x (hx | hx)
      · simp [h2 x hx]
      · simp [h5 x hx]
    · intro x hx
      simp [h3 x hx,h6 x hx]
  · intro y hy
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hu hy))
    let χ : ContDiffBump y := ⟨r/2,r,by positivity,by linarith⟩
    exact ⟨closedBall y χ.rIn,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y χ.rIn_pos),
      χ,χ.contDiff,fun _ => ⟨χ.nonneg,χ.le_one⟩,fun _ hx => χ.one_of_mem_closedBall hx,
      fun _ hx => χ.zero_of_le_dist (le_of_not_gt (fun hh => hx (h hh)))⟩

lemma wall_mass (P : SmoothDomain d) {η : V → V} (hs : ContDiff ℝ 1 η)
    (he : ∀ y ∈ P.boundary, η y = P.normal y) (hf : ContDiff ℝ 1 f) :
    (∫ x in P.inner, ballDiv (fun y => f y • innerSL ℝ (η y)) x) =
      ∫ y, f y ∂P.surfaceMeasure := by
  have hc : ContDiff ℝ 1 (fun y => f y • innerSL ℝ (η y)) :=
    hf.smul ((innerSL ℝ (E := V)).contDiff.comp hs)
  rw [domain_divergence P (fun _ _ => hc.contDiffAt)]
  apply integral_congr_ae
  filter_upwards [P.ae_mem_boundary] with y hy
  simp only [he y hy,smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq,
    P.norm_normal_of_mem_boundary hy,one_pow,smul_eq_mul,mul_one]

theorem level_integrals {Q : ℕ → SmoothDomain d} {a : V} (hq : Exhaustion D a Q)
    {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) (hl : ∀ i, Level D (Q i) (τ i))
    (hf : ContDiff ℝ 1 f) :
    Tendsto (fun i => ∫ x, f x ∂(Q i).surfaceMeasure) atTop (𝓝 (∫ x, f x ∂D.surfaceMeasure)) := by
  obtain ⟨s⟩ := has_collar D
  let η := smoothNormal D s.a
  have hs : ContDiff ℝ 1 η := s.factor.smooth.of_le (by simp)
  let J := fun x => f x • innerSL ℝ (η x)
  have hj : ContDiff ℝ 1 J := hf.smul ((innerSL ℝ (E := V)).contDiff.comp hs)
  have hi : IntegrableOn (ballDiv J) (⋃ i, (Q i).inner) := by
    rw [hq.cover]
    exact inner_integrable_cont D fun _ _ => (continuous_div hj.contDiffAt).continuousWithinAt
  have h := tendsto_setIntegral_of_monotone (fun i => (Q i).isOpen_inner.measurableSet) hq.mono hi
  rw [hq.cover] at h
  rw [← wall_mass D hs (fun _ hy => s.factor.onWall hy) hf]
  apply h.congr'
  filter_upwards [ht.eventually (gt_mem_nhds s.pos)] with i hi
  apply wall_mass _ hs _ hf
  intro y hy
  rw [hq.normal i]
  exact s.normal (by rw [(hl i).wall hy,abs_neg,abs_of_pos (hl i).pos];exact le_of_lt hi)

end KS
end Szego.Geometry
