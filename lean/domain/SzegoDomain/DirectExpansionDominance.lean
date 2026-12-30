import SzegoDomain.DirectExpansion

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

lemma lap_bound {f : W → Cl n} (hf : ContDiffAt ℝ 2 f x) :
    ‖lap (axes (n+1)) f x‖ ≤ ((n:ℝ)+1) * ‖hess f x‖ := by
  have hd := (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt one_ne_zero
  have hh (v : W) : pd v (pd v f) x = hess f x v v :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ (Cl n) v).hasFDerivAt.comp
      x hd.hasFDerivAt).fderiv) v
  have he (i : Fin (n+1)) :
      ‖pd (axes (n+1) i) (pd (axes (n+1) i) f) x‖ ≤ ‖hess f x‖ := by
    rw [hh]
    have hu := (axes (n+1)).orthonormal.1 i
    have hb := (hess f x).le_opNorm (axes (n+1) i)
    have hc := (hess f x (axes (n+1) i)).le_opNorm (axes (n+1) i)
    rw [hu,mul_one] at hb hc
    exact hc.trans hb
  unfold lap
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => he i)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rfl

def regCost (n : ℕ) := ‖(barMap n).comp (regPara n)‖

lemma reg_lower {z : W} (hz : z ≠ 0) :
    ‖z‖ * ‖(1:Cl n)‖ ≤ regCost n * ‖regPara n z‖ := by
  have hu := norm_para z
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  rw [← mul_assoc,← sq,← Real.norm_of_nonneg (sq_nonneg ‖z‖),← norm_smul,← hu,
    ← mul_assoc ‖z‖,mul_comm ‖z‖ (regCost n)]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (((barMap n).comp (regPara n)).le_opNorm z) (norm_nonneg _))

def scaleLap (n : ℕ) := 2*sphereArea (n+1)*n*((n:ℝ)-1)

lemma scale_pos (hn : 1 < n) : 0 < scaleLap n := by
  have hs := sphereArea_pos (Nat.succ_pos n)
  have hp : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  unfold scaleLap;positivity

lemma leading_lower (hn : 1 < n) (hx : x ≠ a) :
    (scaleLap n * ‖(1:Cl n)‖) * ‖x-a‖^((n:ℝ)-2) ≤
    regCost n * ‖lap (axes (n+1)) (leadingAt a) x‖ := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hs := scale_pos hn
  rw [leading_lap hn hx,norm_smul,show (n:ℝ)-2 = (n:ℝ)-3+1 by ring,Real.rpow_add_one hp.ne']
  change _ ≤ regCost n * (‖scaleLap n * ‖x-a‖^((n:ℝ)-3)‖ * _)
  rw [Real.norm_of_nonneg (by positivity)]
  have ht := mul_le_mul_of_nonneg_left (reg_lower (sub_ne_zero.mpr hx))
    (show 0 ≤ scaleLap n*‖x-a‖^((n:ℝ)-3) by positivity)
  linarith

lemma scale_rewrite (hn : 1 < n) {t : ℝ} (ht : 0 < t) :
    t^(2*n-2) = t^n * t^((n:ℝ)-2) := by
  rw [← Real.rpow_natCast t n,← Real.rpow_add ht,← Real.rpow_natCast t (2*n-2)]
  congr 1
  rw [Nat.cast_sub (by omega : 2 ≤ 2*n)]
  push_cast
  ring


end Szego.Geometry.Para.Direct
