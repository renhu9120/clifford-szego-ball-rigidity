import SzegoDomain.CovariantProjection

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

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

open Submodule

def reflectLine (x : V) : V ≃ₗᵢ[ℝ] V := (ℝ ∙ x).reflection
def conjugation (n : ℕ) := reflectLine (axes (n+1) 0)
def inversionR (x : W) := ((reflectLine x).trans (LinearIsometryEquiv.neg ℝ)).trans (conjugation n)

lemma reflect_apply (x y : V) :
    reflectLine x y = (2*⟪x,y⟫/‖x‖^2) • x - y := by
  rw [reflectLine,reflection_singleton_apply,← Nat.cast_smul_eq_nsmul ℝ,mul_div_assoc,
    ← smul_smul]
  norm_num

lemma conj_apply (x : W) :
    regPara n (conjugation n x) = barMap n (regPara n x) := by
  apply represent_injective n
  simp only [conjugation,reflect_apply,(axes (n+1)).orthonormal.1 0,one_pow,div_one,
    map_sub,map_smul,barMap_eq,regPara_eq,represent_conjugate,represent_para,
    paravector,coords_axis,transpose_mul,transpose_coord,transpose_gamma,gamma_sq]
  have h := cliff_anti (axes_frame (n+1)) (axes (n+1) 0) x
  rw [coords_axis] at h
  exact (sub_eq_of_eq_add' h.symm)

lemma para_norm (x : W) : regPara n x * barMap n (regPara n x) = ‖x‖^2 • (1:Cl n) := by
  rw [regPara_eq,barMap_eq]
  apply represent_injective n
  rw [map_mul,represent_conjugate,represent_para,map_smul,map_one,paravector,transpose_mul,
    transpose_gamma,transpose_coord,mul_assoc,← mul_assoc (coords _ _),
    cliff_sq (axes_frame _),smul_mul_assoc,one_mul,mul_smul_comm,gamma_sq]

lemma norm_para (x : W) : barMap n (regPara n x) * regPara n x = ‖x‖^2 • (1:Cl n) := by
  have h := para_norm (conjugation n x)
  rwa [conj_apply,RightLow.invol,LinearIsometryEquiv.norm_map] at h

lemma triple_para (x y : W) :
    barMap n (regPara n x) * regPara n y * barMap n (regPara n x) =
      (2*⟪x,y⟫) • barMap n (regPara n x) - ‖x‖^2 • barMap n (regPara n y) := by
  have h : barMap n (regPara n x) * regPara n y + barMap n (regPara n y) * regPara n x =
      (2*⟪x,y⟫) • (1:Cl n) := by
    have h := norm_para (x+y)
    rw [map_add,map_add,add_mul,mul_add,mul_add,norm_para,norm_para,norm_add_sq_real,
      add_smul,add_smul] at h
    linear_combination (norm := abel) h
  have he := congrArg (· * barMap n (regPara n x)) h
  rw [add_mul,mul_assoc _ (regPara n x),para_norm,mul_smul_comm,mul_one,smul_mul_assoc,
    one_mul] at he
  exact eq_sub_of_add_eq he

def inversion (x : W) := (‖x‖^2)⁻¹ • conjugation n x

lemma inversionR_apply (x y : W) : inversionR x y =
    conjugation n y - (2*⟪x,y⟫/‖x‖^2) • conjugation n x := by
  change conjugation n (-(reflectLine x y)) = _
  rw [reflect_apply,neg_sub,map_sub,map_smul]

lemma inversion_deriv (hx : x ≠ 0) :
    HasFDerivAt inversion ((‖x‖^2)⁻¹ • (inversionR x).toContinuousLinearEquiv.toContinuousLinearMap) x := by
  have hp := norm_pos_iff.mpr hx
  let L := (conjugation n).toContinuousLinearEquiv.toContinuousLinearMap
  have hi := (hasDerivAt_inv (pow_ne_zero 2 hp.ne')).comp_hasFDerivAt
    (f := fun y : W => ‖y‖^2) x ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq)
  have he := hi.fun_smul (L.hasFDerivAt (x := x))
  refine he.congr_fderiv ?_
  ext y : 1
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,innerSL_apply_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply,id_eq]
  change (‖x‖^2)⁻¹ • conjugation n y +
    (-((‖x‖^2)^2)⁻¹ * (2 • ⟪x,y⟫)) • conjugation n x =
    (‖x‖^2)⁻¹ • inversionR x y
  rw [inversionR_apply,smul_sub,smul_smul,two_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  field_simp
  ring

end Covariance
end Para
end Szego.Geometry
