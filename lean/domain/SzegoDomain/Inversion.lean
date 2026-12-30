import SzegoDomain.ParavectorInversion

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

def invFactor (x : W) := (‖x‖^(n+1))⁻¹ • barMap n (regPara n x)

lemma invFactor_reg (hx : x ≠ 0) : ContDiffAt ℝ ∞ invFactor x := by
  have hh : ContDiffAt ℝ ∞ (fun x : W => ‖x‖^(n+1)) x :=
    (contDiffAt_id.norm ℝ hx).pow _
  exact (hh.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).smul
    ((barMap n).contDiff.contDiffAt.comp x (regPara n).contDiff.contDiffAt)

lemma invFactor_lift (side : Side) (x : W) :
    toLeft side n (invFactor x) = cauchy (coords (n+1)) (n+1) 0 x * gamma 0 := by
  have h : encode n (invFactor x) = cauchy (coords (n+1)) (n+1) 0 x * gamma 0 := by
    rw [invFactor,map_smul,barMap_eq,encode_bar,regPara_eq,encode_apply,represent_para,
      paravector,transpose_mul,transpose_coord,transpose_gamma,cauchy,sub_zero,smul_mul_assoc]
  cases side with
  | left => exact h
  | right =>
    rw [toLeft,ContinuousLinearMap.comp_apply,h,rotate_apply,transpose_mul,transpose_gamma,
      cauchy,sub_zero,map_smul,transpose_coord,← mul_assoc (gamma 0) (gamma 0),gamma_sq,one_mul]

lemma invFactor_eq (side : Side) (hx : x ≠ 0) : equation side invFactor x := by
  rw [equation_iff side ((invFactor_reg hx).differentiableAt (by simp)),
    show toLeft side n ∘ invFactor = fun y => cauchy (coords (n+1)) (n+1) 0 y * gamma 0
      from funext (invFactor_lift side)]
  let K := cauchy (coords (n+1)) (n+1) 0
  let L := (ContinuousLinearMap.mul ℝ (Ops (n+1))).flip (gamma 0)
  have h (v : W) : pd v (fun y => K y * gamma 0) x = pd v K x * gamma 0 :=
    DFunLike.congr_fun (L.hasFDerivAt.comp x
      (cauchy_deriv (Nat.succ_pos n) hx (coords (n+1))).1.hasFDerivAt).fderiv v
  change leftD _ _ (fun y => K y * gamma 0) x = 0
  simp only [leftD,h,← mul_assoc,← Finset.sum_mul]
  exact (congrArg (· * gamma 0) (cauchy_left (axes_frame _) (Nat.succ_pos _) hx)).trans (zero_mul _)

lemma inversion_scale (hx : x ≠ 0) :
    (‖x‖^(n+1))⁻¹ * (‖x‖^(n+1))⁻¹ * ‖x‖^2 = ((‖x‖^2)⁻¹)^n := by
  have hp := norm_pos_iff.mpr hx
  rw [pow_succ,inv_pow,pow_right_comm ‖x‖ 2 n]
  field_simp

lemma inv_norm (hx : x ≠ 0) :
    invFactor x * barMap n (invFactor x) = ((‖x‖^2)⁻¹)^n • (1:Cl n) := by
  rw [invFactor,map_smul,RightLow.invol,smul_mul_assoc,mul_smul_comm,norm_para,
    smul_smul,smul_smul,inversion_scale hx]

lemma inv_spin (hx : x ≠ 0) (y : W) :
    -invFactor x * regPara n y * invFactor x = ((‖x‖^2)⁻¹)^n • regPara n (inversionR x y) := by
  have hp := norm_pos_iff.mpr hx
  rw [neg_mul,neg_mul,invFactor,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    triple_para,inversionR_apply,map_sub,map_smul,conj_apply,conj_apply]
  rw [← inversion_scale hx]
  have he : 2*⟪x,y⟫ = ‖x‖^2 * (2*⟪x,y⟫/‖x‖^2) := by field_simp
  rw [he,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne'),mul_smul,← smul_sub,← smul_neg,← smul_neg,← smul_neg,neg_sub,mul_smul,mul_smul]

def inversionChart (D P : SmoothDomain (n+1)) (h : 0 ∉ closure D.inner)
    (hb : BijOn inversion D.inner P.inner) (hw : MapsTo inversion D.boundary P.boundary) : Chart D P where
  T := inversion
  scale y := (‖y‖^2)⁻¹
  orth := inversionR
  pos y hy := inv_pos.mpr (pow_pos (norm_pos_iff.mpr (show y ≠ 0 from fun e => h (e ▸ hy))) _)
  reg y hy := by
    have he : y ≠ 0 := fun e => h (e ▸ hy)
    exact ((contDiffAt_id.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))).smul
      ((conjugation n).toContinuousLinearEquiv.contDiff.contDiffAt)
  diff _ hy := inversion_deriv (fun e => h (e ▸ hy))
  bij := hb
  wall := hw

def inversionWeights (D P : SmoothDomain (n+1)) (h : 0 ∉ closure D.inner)
    (hb : BijOn inversion D.inner P.inner) (hw : MapsTo inversion D.boundary P.boundary) :
    Weights (inversionChart D P h hb hw) where
  A := -invFactor
  B := invFactor
  regA _ hy := ((invFactor_reg (fun e => h (e ▸ hy))).of_le (by simp)).neg
  regB _ hy := (invFactor_reg (fun e => h (e ▸ hy))).of_le (by simp)
  monoA y hy := by
    have hn : y ≠ 0 := fun e => h (e ▸ subset_closure hy)
    have he := invFactor_eq .right hn
    have hd := (invFactor_reg hn).differentiableAt (by simp)
    change rightD _ _ _ y = _
    unfold rightD pd
    rw [hd.hasFDerivAt.neg.fderiv]
    simp only [neg_apply,neg_mul,Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr he
  monoB _ hy := invFactor_eq .left (fun e => h (e ▸ subset_closure hy))
  normA y hy := by
    have hn : y ≠ 0 := fun e => h (e ▸ hy)
    rw [Pi.neg_apply,map_neg,neg_mul_neg]
    exact weight_switch (pow_pos (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hn) _)) _).ne' (inv_norm hn)
  normB _ hy := inv_norm (fun e => h (e ▸ hy))
  spin y hy := inv_spin (fun e => h (e ▸ hy))

end Covariance
end Para
end Szego.Geometry
