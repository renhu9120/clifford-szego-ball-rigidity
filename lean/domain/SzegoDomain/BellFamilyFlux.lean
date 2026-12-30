import SzegoDomain.BellFamilyDerivative

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Complex

lemma curvature_coord (Ω : SmoothDomain 2) (x : E) : curvature Ω x =
    (point.symm (fderiv ℝ Ω.normal x (tangent Ω x)) * conj (point.symm (Ω.normal x))).im := by
  rw [curvature,← point.symm.inner_map_map,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  let v := fderiv ℝ Ω.normal x (tangent Ω x)
  have h : point.symm (tangent Ω x) = I * point.symm (Ω.normal x) :=
    point.symm_apply_apply _
  change (point.symm v * conj (point.symm (tangent Ω x))).re = _
  rw [h,map_mul,conj_I,mul_left_comm,neg_mul,neg_re,I_mul_re,neg_neg]

lemma flux_coord (Ω : SmoothDomain 2) (p x : E) :
    (point.symm (Ω.normal x) / (point.symm x - point.symm p)).re = -flux Ω.normal p x 2 := by
  rw [flux,← map_sub,Complex.div_re,Complex.normSq_eq_norm_sq,LinearIsometryEquiv.norm_map,
    ← neg_sub x p,inner_neg_right,norm_neg,neg_div,neg_neg,real_inner_comm,
    ← point.symm.inner_map_map,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  change _ = (point.symm (Ω.normal x) * conj (point.symm (x-p))).re / ‖x-p‖^2
  rw [Complex.mul_re,conj_re,conj_im,mul_neg,sub_neg_eq_add,add_div]

theorem poleBell_flux (hp : p ∈ Ω.inner) {c : ℂ} (hc : ‖c‖ = 1) (hx : x ∈ Ω.boundary) :
    fderivWithin ℝ (fun y => ‖poleBell hp c y‖^2) (closure Ω.inner) x (Ω.normal x) =
      (-curvature Ω x - 2*flux Ω.normal p x 2) * ‖poleBell hp c x‖^2 := by
  have hh : point.symm (Ω.normal x) * (poleBell hp c x / (point.symm x - point.symm p)) =
      -c * conj (poleBell hp c x / (point.symm x - point.symm p)) := by
    rw [wall_ratio hp c hx,bell_boundary hp hc hx]
  have hd := angle_deriv hp hc hx
  have ht := quotient_identity (normal_norm hx)
    (sub_ne_zero.mpr (point.symm.injective.ne (not_pole hp hx))) hh hd
  rw [norm_within (poleBell_smooth hp c) (wall_closure Ω hx),ht,
    ← curvature_coord,flux_coord,mul_neg,← sub_eq_add_neg]


end Szego.Geometry.Para.Plane
