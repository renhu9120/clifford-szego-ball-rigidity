import SzegoDomain.UnitRegular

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

def datum (n : ℕ) : Data n :=
  ⟨barMap n ∘ regPara n,(barMap n).contDiff.comp (regPara n).contDiff⟩

lemma boundary_constant (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1) :
    (boundaryTurn D 0 (squareWeight hd ha (includeSmooth D (datum n))) : W → Ops (n+1)) =ᶠ[
      MeasureTheory.ae D.surfaceMeasure] fun _ => (sphereArea (n+1))⁻¹ • 1 := by
  filter_upwards [boundaryTurn_ae D 0 (squareWeight hd ha (includeSmooth D (datum n))),
    squareWeight_ae hd ha (includeSmooth D (datum n)),D.ae_mem_boundary,
    unit_trace hd ha he] with y ht hw hy hk
  obtain ⟨hu,hn⟩ := unit_wall hd he hy
  have hv : encode n ((includeSmooth D (datum n)).val y) = Model.trans (n+1) (paravector 0 y) := by
    change encode n (barMap n (regPara n y)) = _
    rw [barMap_eq,encode_bar,regPara_eq,encode_apply,represent_para]
  rw [ht,hw,hk,hv,smul_mul_assoc,one_mul,map_smul,transpose_twice,normal_parity,
    normalMatrix,hn,paravector,smul_mul_assoc,mul_assoc,← mul_assoc (coords _ _),
    cliff_sq (axes_frame _),hu,one_pow,one_smul,one_mul,gamma_sq]

lemma right_const (hd : 2 ≤ n+1) {u : OperatorWall D} {c : ℝ}
    (hu : (u : W → Ops (n+1)) =ᶠ[MeasureTheory.ae D.surfaceMeasure] fun _ => c • 1)
    (hx : x ∈ D.inner) :
    rightField D 0 (rightProjection D 0 u) x = c • (1:Ops (n+1)) := by
  have hr : u ∈ rightRegular D 0 :=
    ⟨fun _ => c • 1,fun _ => (evenAlg _).smul_mem (evenAlg _).one_mem c,
      fun _ _ => contDiffAt_const,fun _ _ => by simp [rightD,pd],hu⟩
  have hs := ((even_trace_iff D (by omega) _).mp (subset_closure (right_to_even D 0 hr))).1
  rw [rightProjection,szego_fixed D hs,turn_twice]
  exact right_recovers D 0 (fun _ _ => contDiffAt_const)
    (fun _ _ => by simp [rightD,pd]) hu hx

theorem numerator (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ D.inner) :
    rightInput D ha (datum n) x = (sphereArea (n+1))⁻¹ • (1:Cl n) := by
  rw [← smooth_right_eq hd,rightSquare,Function.comp_apply,right_const hd (boundary_constant hd ha he) hx,
    map_smul,← show encode n 1 = 1 from map_one (represent n),decode_encode]

lemma direct_value (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ D.inner) (hne : x ≠ 0) :
    Ring.inverse (rightKernel D ha x) = (sphereArea (n+1) * ‖x‖^(n-1)) • regPara n x := by
  have hp := norm_pos_iff.mpr hne
  have hs := sphereArea_pos (Nat.succ_pos n)
  apply (inverse_pair _).2
  rw [kernel_formula hd ha he hx,invFactor,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    norm_para,smul_smul,smul_smul,smul_smul]
  have hh : (sphereArea (n+1))⁻¹ * ((‖x‖^(n+1))⁻¹ *
      (sphereArea (n+1) * ‖x‖^(n-1) * ‖x‖^2)) = 1 := by
    have ha' : ‖x‖^(n+1) = ‖x‖^(n-1)*‖x‖^2 := by rw [← pow_add,show n-1+2=n+1 by omega]
    rw [ha']
    field_simp
  rw [mul_assoc,mul_assoc,hh,one_smul]


end UnitExample

end Para
end Szego.Geometry
