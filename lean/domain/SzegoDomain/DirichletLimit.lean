import SzegoDomain.FluxBoundaryBound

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

def ZeroTrace (D : SmoothDomain d) (f : V → ℝ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ Para.HasConeBound D r f ∧
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto f (coneFilter D p r) (𝓝 0)

theorem energy_limit (D : SmoothDomain d) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x ∈ D.inner, solvesLaplace f x) (hz : ZeroTrace D f) :
    Tendsto (fun t => ∫ y, energyFlux D δ f y ((D.parallelDomain t).normal y)
        ∂(D.parallelDomain t).surfaceMeasure) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨r,hr,⟨u,hu,hg⟩,hlim⟩ := hz
  obtain ⟨A,hA,h⟩ := energyFlux_bound D hd hr hδ hf
  let g := fun t y => energyFlux D δ f y ((D.parallelDomain t).normal y)
  let G := fun t y => D.parallelJacobian t y • g t (D.parallelMap t y)
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, AEStronglyMeasurable (G t) D.surfaceMeasure ∧
      (∫ y, g t y ∂(D.parallelDomain t).surfaceMeasure) = ∫ y, G t y ∂D.surfaceMeasure := by
    filter_upwards [parallel_inside D] with t ht
    have hs : |t| * D.collarLip < 1 := lt_of_le_of_lt ht.2.2 (by norm_num)
    let P := D.parallelDomain t
    let U := D.inner ∩ {y | gradient P.ρ y ≠ 0}
    have ho : IsOpen U := D.isOpen_inner.inter (isOpen_ne_fun P.continuous_gradient continuous_const)
    have hw : P.boundary ⊆ U := fun y hy => ⟨ht.1 (wall_closure _ hy),P.gradient_ne_zero _ hy⟩
    have hgt : ContinuousOn (g t) U :=
      (show ContinuousOn (energyFlux D δ f) U from fun y hy =>
        (energyFlux_reg D δ (hf y hy.1).1).continuousAt.continuousWithinAt).clm_apply
        (P.continuousOn_normal.mono inter_subset_right)
    refine ⟨SmoothDomain.aestronglyMeasurable_of_continuousOn ?_,
      D.integral_parallelDomain_surfaceMeasure hs ho hw hgt⟩
    exact ((D.continuousOn_parallelJacobian hs).mono (fun _ hy => D.gradient_ne_zero _ hy)).smul
      (hgt.comp (D.contDiff_parallelMap t).continuous.continuousOn (fun y hy =>
        hw (by unfold P;rw [D.parallelDomain_boundary hs];exact ⟨y,hy,rfl⟩)))
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ p ∂D.surfaceMeasure,
      ‖G t p‖ ≤ A * |u p| * |f (D.parallelMap t p)| := by
    filter_upwards [h] with t ht
    filter_upwards [D.ae_mem_boundary,hg] with p hp he
    rw [Real.norm_eq_abs]
    exact ht p hp _ (fun x hx => (show |f x| ≤ u p from he x hx).trans (le_abs_self _))
  have hi : Integrable (fun p => A * u p^2) D.surfaceMeasure := hu.integrable_sq.const_mul _
  have he := parallel_cone D hr
  have hi' : Tendsto (fun t => ∫ p, G t p ∂D.surfaceMeasure) (𝓝[>] 0)
      (𝓝 (∫ _p, (0 : ℝ) ∂D.surfaceMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ (ha.mono fun _ h => h.1) _ hi
    · filter_upwards [D.ae_mem_boundary,hg,hlim] with p hp hgp hfp
      have ht : Tendsto (fun t => D.parallelMap t p) (𝓝[>] (0:ℝ)) (coneFilter D p r) :=
        tendsto_nhdsWithin_iff.mpr ⟨parallel_at D p,he.mono fun _ hu => hu p hp⟩
      have hl := (hfp.comp ht).abs.const_mul (A * |u p|)
      rw [abs_zero,mul_zero] at hl
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hl
      filter_upwards [h] with t ht
      exact ht p hp _ (fun x hx => (show |f x| ≤ u p from hgp x hx).trans (le_abs_self _))
    · filter_upwards [hb,he] with t ht hj
      filter_upwards [ht,D.ae_mem_boundary,hg] with p hp hy hgp
      refine hp.trans ?_
      have hv := hgp _ (hj _ hy)
      rw [Real.norm_eq_abs] at hv
      exact (mul_le_mul_of_nonneg_left (hv.trans (le_abs_self _)) (by positivity :
        0 ≤ A * |u p|)).trans_eq (by rw [mul_assoc,← sq,sq_abs])
  rw [integral_zero] at hi'
  exact hi'.congr' (ha.mono fun _ ht => ht.2.symm)

end Szego.Geometry.NT
