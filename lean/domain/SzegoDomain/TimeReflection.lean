import SzegoDomain.Composition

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

def grade (n : ℕ) : Cl n →L[ℝ] Cl n :=
  (CliffordAlgebra.involute (Q := negForm n)).toLinearMap.toContinuousLinearMap

lemma grade_mul (u v : Cl n) : grade n (u*v) = grade n u * grade n v :=
  map_mul (CliffordAlgebra.involute (Q := negForm n)) u v

lemma grade_one : grade n 1 = 1 := map_one (CliffordAlgebra.involute (Q := negForm n))

lemma grade_rep (u : Cl n) :
    represent n (grade n u) = axisReflection 0 (represent n u) := by
  change represent n (CliffordAlgebra.involute u) = _
  induction u using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,map_smul]
    change _ = r • (gamma (d := n+1) 0 * 1 * gamma 0)
    rw [mul_one,gamma_sq]
  | ι v =>
    rw [CliffordAlgebra.involute_ι,map_neg,represent_vector]
    change _ = gamma 0 * (gamma 0 * coords (n+1) (spatial n v)) * gamma 0
    rw [← mul_assoc,gamma_sq,one_mul,spatial_anti]
  | mul x y hx hy =>
    rw [map_mul,map_mul,hx,hy,map_mul,reflection_mul]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]

lemma grade_twice (u : Cl n) : grade n (grade n u) = u := by
  apply represent_injective n
  rw [grade_rep,grade_rep]
  change gamma 0 * (gamma 0 * represent n u * gamma 0) * gamma 0 = _
  rw [← mul_assoc,← mul_assoc,gamma_sq,one_mul,mul_assoc,gamma_sq,mul_one]

lemma grade_bar (u : Cl n) : grade n (barMap n u) = barMap n (grade n u) := by
  apply represent_injective n
  rw [grade_rep,barMap_eq,represent_conjugate,represent_conjugate,grade_rep]
  change gamma 0 * Model.trans (n+1) (represent n u) * gamma 0 =
    Model.trans (n+1) (gamma 0 * represent n u * gamma 0)
  rw [transpose_mul,transpose_mul,transpose_gamma,mul_assoc]

lemma grade_pair (u v : Cl n) : coefficientPair (grade n u) (grade n v) = coefficientPair u v := by
  apply mul_left_cancel₀ (show (2:ℝ)^(n+1) ≠ 0 by positivity)
  rw [← trace_pair,← trace_pair,grade_rep,grade_rep]
  let g : Ops (n+1) := gamma 0
  change Model.tr _ (Model.trans _ (g * represent n u * g) * (g * represent n v * g)) = _
  rw [transpose_mul,transpose_mul,show Model.trans (n+1) g = g from transpose_gamma _,
    ← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc _ g g,show g*g=1 from gamma_sq _,mul_one,trace_cycle,
    ← mul_assoc,← mul_assoc,show g*g=1 from gamma_sq _,one_mul]

lemma grade_para (x : W) : grade n (regPara n x) = barMap n (regPara n x) := by
  apply represent_injective n
  rw [grade_rep,barMap_eq,represent_conjugate,regPara_eq,represent_para,paravector,
    transpose_mul,transpose_gamma,transpose_coord]
  change gamma 0 * (gamma 0 * coords (n+1) x) * gamma 0 = _
  rw [← mul_assoc,gamma_sq,one_mul]

def flipTime (n : ℕ) := (conjugation n).trans (LinearIsometryEquiv.neg ℝ)

lemma flip_apply (x : W) : flipTime n x = -conjugation n x := rfl

lemma flip_twice (x : W) : flipTime n (flipTime n x) = x := by
  rw [flip_apply,flip_apply,map_neg,neg_neg,conjugation_involution]

lemma flip_para (x : W) : regPara n (flipTime n x) = -grade n (regPara n x) := by
  rw [flip_apply,map_neg,conj_apply,grade_para]


end Covariance
end Para
end Szego.Geometry
