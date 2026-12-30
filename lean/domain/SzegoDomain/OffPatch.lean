import SzegoDomain.ProjectionBound

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

theorem projection_off_patch (D : SmoothDomain d) (hd : 2 < d) (p : V)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : OperatorWall D,
      (∀ᵐ y ∂D.surfaceMeasure, y ∈ ball p r → v y = 0) →
      ∀ᵐ x ∂D.surfaceMeasure, x ∈ ball p (r/4) → ‖szegoProjection D v x‖ ≤ K*‖v‖ := by
  let χ : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  have hs : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨K,hK,h⟩ := projection_bound D hd hs (fun _ => ⟨χ.nonneg,χ.le_one⟩)
  let L := 1/(r/2)^(d-1)
  have hL : 0 ≤ L := by unfold L;positivity
  refine ⟨K*(L*‖oneLp D‖+1),by positivity,?_⟩
  intro v hv
  have hh : Costs D χ v (L * sizeOne D v) := by
    intro x _ hx
    have hx' : dist x p < r/2 := lt_of_not_ge fun h => hx (χ.zero_of_le_dist h)
    have he : ∀ᵐ y ∂D.surfaceMeasure, ‖radialCost D v x 0 y‖ ≤ L * ‖v y‖ := by
      filter_upwards [hv] with y hy
      rw [radialCost,mul_zero,sub_zero,Real.norm_of_nonneg (by positivity)]
      by_cases hb : y ∈ ball p r
      · simp [hy hb]
      have hp : r ≤ dist y p := le_of_not_gt fun e => hb e
      have hu : r/2 ≤ ‖x-y‖ := by
        rw [← dist_eq_norm,dist_comm]
        linarith [dist_triangle y x p]
      unfold L
      gcongr
    have hi : Integrable (radialCost D v x 0) D.surfaceMeasure := by
      have hm : Measurable (fun y => 1 / ‖x-y‖^(d-1)) := by fun_prop
      have hn : AEStronglyMeasurable (radialCost D v x 0) D.surfaceMeasure := by
        have h' := hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v).norm
        unfold radialCost
        simpa only [Pi.mul_def,mul_zero,sub_zero] using h'
      exact ((wallLp_int D v).norm.const_mul L).mono' hn he
    refine ⟨0,hi,?_⟩
    unfold sizeOne
    rw [← integral_const_mul]
    exact integral_mono_ae hi ((wallLp_int D v).norm.const_mul L)
      (he.mono fun y hy => (le_abs_self _).trans hy)
  filter_upwards [h v _ (mul_nonneg hL (sizeOne_nonneg D v)) hh] with x hx
  intro he
  refine (hx (χ.one_of_mem_closedBall (ball_subset_closedBall he))).trans ?_
  rw [mul_assoc,add_mul,one_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left (sizeOne_bound D v) hL) _) hK.le


theorem approximate_away (D : SmoothDomain d) (hd : 2 < d) (k : OperatorWall D)
    (hk : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y)) (p : V) {r : ℝ} (hr : 0 < r)
    (v : OperatorWall D) (hv : ∀ᵐ y ∂D.surfaceMeasure, y ∈ ball p r → v y = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ φ : SmoothData d, ∀ᵐ x ∂D.surfaceMeasure, x ∈ ball p (r/2/4) →
      ‖szegoProjection D (weighted D k φ) x - szegoProjection D v x‖ ≤ ε := by
  let χ : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
  obtain ⟨K,hK,h⟩ := projection_off_patch D hd p (half_pos hr)
  obtain ⟨ψ,hψ⟩ := (Metric.denseRange_iff.mp (weighted_dense D k hk)) v (ε/K) (by positivity)
  rw [dist_comm,dist_eq_norm] at hψ
  have hs : ContDiff ℝ ∞ χ := χ.contDiff
  let φ : SmoothData d := ⟨fun y => (1-χ y) • ψ.val y,
    ((contDiff_const (c := (1:ℝ))).sub hs).smul ψ.property⟩
  let u := weighted D k φ - v
  have hu : ∀ᵐ y ∂D.surfaceMeasure, u y = (1-χ y) • (weighted D k ψ - v : OperatorWall D) y := by
    filter_upwards [weighted_ae D k φ,weighted_ae D k ψ,hv,Lp.coeFn_sub (weighted D k φ) v,
      Lp.coeFn_sub (weighted D k ψ) v] with y h1 h2 hv' h3 h4
    unfold u
    rw [h3,h4,Pi.sub_apply,Pi.sub_apply,h1,h2]
    change k y * ((1-χ y) • ψ.val y) - v y = _
    rw [mul_smul_comm,smul_sub]
    by_cases hy : y ∈ ball p r
    · rw [hv' hy,smul_zero]
    · rw [χ.zero_of_le_dist (le_of_not_gt fun he => hy he),sub_zero,one_smul,one_smul]
  have h0 : ∀ᵐ y ∂D.surfaceMeasure, y ∈ ball p (r/2) → u y = 0 := by
    filter_upwards [hu] with y hy
    intro h1
    rw [hy,χ.one_of_mem_closedBall (ball_subset_closedBall h1),sub_self,zero_smul]
  have hn : ‖u‖ ≤ ‖weighted D k ψ - v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu] with y hy
    rw [hy,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr χ.le_one)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ χ.nonneg)
  refine ⟨φ,?_⟩
  filter_upwards [h u h0,Lp.coeFn_sub (szegoProjection D (weighted D k φ))
    (szegoProjection D v)] with x hx eq
  intro hp
  have h1 := hx hp
  unfold u at h1
  rw [map_sub,eq,Pi.sub_apply] at h1
  exact h1.trans (by rw [mul_comm];exact (le_div_iff₀ hK).mp (hn.trans hψ.le))

end KS
end Szego.Geometry
