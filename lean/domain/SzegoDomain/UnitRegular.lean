import SzegoDomain.HalfCovariance

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open NT Covariance
namespace UnitExample
variable {x : Space (n+1)}

lemma unit_wall (hd : 2 ≤ n+1) (he : D.inner = ball 0 1) {y : W}
    (hy : y ∈ D.boundary) : ‖y‖ = 1 ∧ D.normal y = y := by
  rw [← D.frontier_inner] at hy
  have hs := smooth_surface D hd
  have hh := hy
  rw [he,frontier_ball _ one_ne_zero,mem_sphere,dist_zero_right] at hh
  have hm (z) (hz : z ∈ closure D.inner) : ‖z-(0:W)‖ ≤ ‖y-0‖ := by
    rw [he,closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right] at hz
    rwa [sub_zero,sub_zero,hh]
  have hn := far_normal hs hy (show 0 < ‖y-(0:W)‖ by rw [sub_zero,hh];exact one_pos) hm
  simp only [sub_zero,hh,one_smul] at hn
  exact ⟨hh,hn.symm⟩

lemma unit_trace (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1) :
    ∀ᵐ y ∂D.surfaceMeasure, (szegoTrace D ha).val y =
      (sphereArea (n+1))⁻¹ • (1:Ops (n+1)) := by
  simpa only [Filter.EventuallyEq,one_pow,inv_one,one_mul,one_div] using (projected_centre D hd ha one_pos he).trace

lemma unit_mass (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1) :
    D.surfaceMeasure.real univ = sphereArea (n+1) := by
  have hh := centre_diagonal D hd ha one_pos he
  rw [(projected_centre D hd ha one_pos he).interior (Nat.succ_pos _) ha,one_pow,
    inv_one,one_mul,one_div,smul_smul,← div_eq_mul_inv] at hh
  have ht := smul_left_injective ℝ (one_ne_zero : (1:Ops (n+1)) ≠ 0) (hh.trans (one_smul ℝ _).symm)
  exact (div_eq_one_iff_eq (sphereArea_pos (Nat.succ_pos _)).ne').mp ht

lemma regular_zero (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1) :
    regularRightTrace D 0 ha = 0 := by
  have hh : rightBoundaryKernel D 0 ha = fundamentalLp D 0 ha - regularRightTrace D 0 ha :=
    boundary_split D hd 0 (datumLp D ha)
  have ht : rightBoundaryKernel D 0 ha = fundamentalLp D 0 ha := by
    apply Lp.ext
    filter_upwards [boundaryTurn_ae D 0 (szegoTrace D ha).val,fundamental_ae D 0 ha,
      D.ae_mem_boundary,unit_trace hd ha he] with y h₁ h₂ hy hk
    obtain ⟨hu,hn⟩ := unit_wall hd he hy
    rw [rightBoundaryKernel,h₁,h₂,hk,map_smul,transpose_one,smul_mul_assoc,one_mul,
      normal_parity,normalMatrix,hn,fundamental,cauchy,sub_zero,hu,one_pow,inv_one,one_smul]
  rw [ht] at hh
  exact sub_eq_self.mp hh.symm

theorem kernel_formula (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ D.inner) :
    rightKernel D ha x = (sphereArea (n+1))⁻¹ • invFactor x := by
  have hz : rightField D 0 (regularRightTrace D 0 ha) x = 0 := by
    refine right_recovers D 0 (f := fun _ => 0) (fun _ _ => contDiffAt_const)
      (fun _ _ => by simp [rightD,pd]) ?_ hx
    rw [regular_zero hd ha he]
    exact Lp.coeFn_zero _ _ _
  apply represent_injective n
  rw [← encode_apply,rightKernel_encode ha hx,garabedian,hz,sub_zero,map_smul,
    fundamental,← show encode n (invFactor x) = _ from invFactor_lift .left x,encode_apply]


end UnitExample

end Para
end Szego.Geometry
