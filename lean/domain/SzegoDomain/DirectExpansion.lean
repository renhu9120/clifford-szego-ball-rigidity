import SzegoDomain.DirectExpansionVector

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

open Asymptotics

theorem leading_lap (hn : 1 < n) (hx : x ≠ a) :
    lap (axes (n+1)) (leadingAt a) x =
      (2*sphereArea (n+1)*n*((n:ℝ)-1)*‖x-a‖^((n:ℝ)-3)) • regPara n (x-a) := by
  let r := ((n:ℝ)-1)/2
  let T := sphereArea (n+1) • regPara n
  have he : leadingAt a = T ∘ rayField a r := by
    funext y
    have hh : radiusPower a r y = ‖y-a‖^(n-1) := by
      rw [radiusPower,← Real.rpow_natCast_mul (norm_nonneg _),
        ← Real.rpow_natCast ‖y-a‖ (n-1)]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      unfold r
      push_cast;ring
    unfold T
    rw [Function.comp_apply,rayField,hh,smul_apply,map_smul,smul_smul,leadingAt,leading]
  have hr : radiusPower a (r-1) x = ‖x-a‖^((n:ℝ)-3) := by
    rw [radiusPower,← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    unfold r
    push_cast;ring
  rw [he,lap_map T (ray_reg hx r),ray_lap hx,hr]
  unfold T
  rw [smul_apply,map_smul,smul_smul]
  congr 1
  unfold r
  ring

theorem inverse_asymptotics (hn : 1 < n) (ha : a ∈ D.inner) :
    (correction ha =O[𝓝[≠] a] fun x => ‖x-a‖^(2*n)) ∧
    (hess (correction ha) =O[𝓝[≠] a] fun x => ‖x-a‖^(2*n-2)) := by
  obtain ⟨C,_,he⟩ := direct_uniform hn ha
  constructor
  · refine IsBigO.of_bound C ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hx.1
  · refine IsBigO.of_bound C ?_
    filter_upwards [he] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact hx.2


end Szego.Geometry.Para.Direct
