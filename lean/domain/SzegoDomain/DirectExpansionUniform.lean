import SzegoDomain.DirectExpansionTube

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def chartAt (a : W) (t : ℝ) (y : W) := (t,t⁻¹ • (y-a))

lemma chart_d (a : W) (t : ℝ) (y : W) :
    HasFDerivAt (chartAt a t) (t⁻¹ • ContinuousLinearMap.inr ℝ ℝ W) y := by
  have hh := (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk
    (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const a).const_smul t⁻¹)
  refine hh.congr_fderiv ?_
  ext v : 1
  simp

lemma chart_bound (t : ℝ) (ht : 0 < t) (v : W) :
    ‖(t⁻¹ • ContinuousLinearMap.inr ℝ ℝ W) v‖ ≤ t⁻¹ * ‖v‖ := by
  rw [smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
    ContinuousLinearMap.inr_apply,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

lemma rescaled (hn : 1 < n) (ha : a ∈ D.inner) {t : ℝ} (ht : 0 < t)
    (y : W) :
    Ring.inverse (denominator ha y) *
      (leadingAt a y * remainderField ha y) * leadingAt a y =
      t^(2*n) • profile ha (chartAt a t y) := by
  have hR : shiftedR ha (chartAt a t y) = remainderField ha y := by
    rw [shiftedR,chartAt,smul_inv_smul₀ ht.ne',add_sub_cancel]
  have hL : leadingAt a y = t^n • leading (chartAt a t y).2 := by
    rw [← leading_scale hn ht,chartAt,smul_inv_smul₀ ht.ne',leadingAt]
  have hD : denominator ha y = scaledDen ha (chartAt a t y) := by
    rw [denominator,scaledDen,hR,hL,smul_mul_assoc]
    rfl
  rw [hD,hL,profile,hR,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
    smul_smul,← pow_add,← two_mul]

theorem direct_uniform (hn : 1 < n) (ha : a ∈ D.inner) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[≠] a,
      ‖correction ha x‖ ≤ C * ‖x-a‖^(2*n) ∧
      ‖hess (correction ha) x‖ ≤ C * ‖x-a‖^(2*n-2) := by
  obtain ⟨r,B,hr,hB,hb⟩ := profile_tube hn ha
  have hh := eventually_nhdsWithin_iff.mp (correction_formula hn ha)
  refine ⟨B,hB,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hh.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds a hr)] with x hx h1 h2
  have hne : x ≠ a := hx
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [mem_closedBall,dist_eq_norm] at h2
  let t := ‖x-a‖
  have he : correction ha =ᶠ[𝓝 x] fun y => t^(2*n) • profile ha (chartAt a t y) := by
    filter_upwards [h1,eventually_ne_nhds hne] with y hy hny
    exact (hy hny).trans (rescaled hn ha ht y)
  have hv : ‖(chartAt a t x).2‖ = 1 := direction_unit (sub_ne_zero.mpr hne)
  obtain ⟨hs,h0,h3⟩ := hb t ht h2 _ hv
  constructor
  · rw [he.eq_of_nhds,norm_smul,Real.norm_of_nonneg (by positivity),mul_comm B]
    exact mul_le_mul_of_nonneg_left h0 (by positivity)
  · rw [hess_eq he]
    change ContDiffAt ℝ 2 (profile ha) (chartAt a t x) at hs
    refine (affine_bound (chart_d a t) hs (by positivity) (by positivity)
      (chart_bound t ht) h3).trans_eq ?_
    change t^(2*n) * B * (t⁻¹)^2 = B*t^(2*n-2)
    rw [inv_pow,← div_eq_mul_inv,div_eq_iff (pow_ne_zero 2 ht.ne'),mul_assoc B,
      ← pow_add,Nat.sub_add_cancel (by omega),mul_comm]


end Szego.Geometry.Para.Direct
