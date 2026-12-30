import SzegoDomain.DirectExpansionDominance

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

theorem dominates (hn : 1 < n) (ha : a ∈ D.inner) :
    ∀ᶠ x in 𝓝[≠] a, x ∈ D.inner ∧ IsUnit (rightKernel D ha x) ∧
      ‖lap (axes (n+1)) (correction ha) x‖ < ‖lap (axes (n+1)) (leadingAt a) x‖ := by
  obtain ⟨C,hC,h⟩ := direct_uniform hn ha
  let K := regCost n * ((n:ℝ)+1) * C
  have hp : 0 < scaleLap n * ‖(1:Cl n)‖ :=
    mul_pos (scale_pos hn) (norm_pos_iff.mpr one_ne_zero)
  have ht : ContinuousAt (fun x => K * ‖x-a‖^n) a := by fun_prop
  have hh : ∀ᶠ x in 𝓝 a, K * ‖x-a‖^n < scaleLap n * ‖(1:Cl n)‖ :=
    ht.eventually (gt_mem_nhds (by
      simpa only [sub_self,norm_zero,zero_pow (by omega : n ≠ 0),mul_zero] using hp))
  filter_upwards [h,inverse_formula hn ha,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hh,mem_nhdsWithin_of_mem_nhds (D.isOpen_inner.mem_nhds ha)]
      with x hv hu hx hk hi
  have hne : x ≠ a := hx
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd : ContDiffAt ℝ 2 (correction ha) x :=
    (rightKernel_inverse_regular ha hi hne hu.1).sub
      ((leading_reg (sub_ne_zero.mpr hne)).comp x (contDiffAt_id.sub contDiffAt_const))
  refine ⟨hi,hu.1,?_⟩
  have hj : 0 ≤ regCost n := by unfold regCost;positivity
  apply lt_of_mul_lt_mul_left _ hj
  refine lt_of_lt_of_le ?_ (leading_lower hn hne)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((lap_bound hd).trans
    (mul_le_mul_of_nonneg_left hv.2 (by positivity))) hj) ?_
  rw [scale_rewrite hn hr]
  have hf := mul_lt_mul_of_pos_right hk
    (show 0 < ‖x-a‖^((n:ℝ)-2) by positivity)
  unfold K at hf
  linarith

theorem direct_laplacian_ne (hn : 1 < n) (ha : a ∈ D.inner) :
    ∀ᶠ x in 𝓝[≠] a, x ∈ D.inner ∧ IsUnit (rightKernel D ha x) ∧
      lap (axes (n+1)) (Ring.inverse ∘ rightKernel D ha) x ≠ 0 := by
  filter_upwards [dominates hn ha,self_mem_nhdsWithin] with x hv hx
  refine ⟨hv.1,hv.2.1,fun hz => ?_⟩
  have hne : x ≠ a := hx
  have hl : ContDiffAt ℝ 2 (leadingAt a) x :=
    (leading_reg (sub_ne_zero.mpr hne)).comp x (contDiffAt_id.sub contDiffAt_const)
  have hc : ContDiffAt ℝ 2 (correction ha) x :=
    (rightKernel_inverse_regular ha hv.1 hne hv.2.1).sub hl
  have he : lap (axes (n+1)) (correction ha) x + lap (axes (n+1)) (leadingAt a) x = 0 := by
    rw [← lap_add_algebra hc hl,show (fun y => correction ha y + leadingAt a y) =
      Ring.inverse ∘ rightKernel D ha by funext y;rw [correction,sub_add_cancel];rfl]
    exact hz
  have hh := hv.2.2
  rw [eq_neg_of_add_eq_zero_left he,norm_neg] at hh
  exact lt_irrefl _ hh


end Szego.Geometry.Para.Direct
