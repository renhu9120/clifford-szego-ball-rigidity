import SzegoDomain.CayleyBoundary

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

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

def factor (x : W) := invFactor (move x)
def pullL (f : W → Cl n) := kelvinL f ∘ move
def pullR (f : W → Cl n) := kelvinR f ∘ move

lemma factor_reg (hx : x ∈ closedUpper n) : ContDiffAt ℝ 1 factor x :=
  ((invFactor_reg (move_ne hx)).of_le (by simp)).comp x (move_reg x)

lemma factor_eq (hx : x ∈ closedUpper n) : equation .right (-factor) x := by
  have he : DR invFactor (move x) = 0 := invFactor_eq .right (move_ne hx)
  have hd := ((invFactor_reg (move_ne hx)).differentiableAt (by simp)).hasFDerivAt.comp x (move_deriv x)
  change DR (-factor) x = 0
  have hu : fderiv ℝ (-factor) x = -fderiv ℝ invFactor (move x) := by
    have hh := hd.neg.fderiv
    rw [ContinuousLinearMap.comp_id] at hh
    exact hh
  simp only [DR,rightD,pd,hu,neg_apply,neg_mul,Finset.sum_neg_distrib,neg_eq_zero]
  exact he

lemma pullL_chain (hx : x ∈ closedUpper n) (hf : ContDiffAt ℝ 1 f (cayley x)) :
    DL (pullL f) x = weight x • (barMap n (-factor x) * DL f (cayley x)) := by
  change ContDiffAt ℝ 1 f (inversion (move x)) at hf
  have hd : DifferentiableAt ℝ (kelvinL f) (move x) :=
    ((invFactor_reg (move_ne hx)).differentiableAt (by simp)).mul
      ((hf.differentiableAt one_ne_zero).comp _ (inversion_deriv (move_ne hx)).differentiableAt)
  have he : fderiv ℝ (pullL f) x = fderiv ℝ (kelvinL f) (move x) := by
    rw [pullL,(hd.hasFDerivAt.comp x (move_deriv x)).fderiv,ContinuousLinearMap.comp_id]
  have hh : DL (pullL f) x = DL (kelvinL f) (move x) := by simp only [DL,leftD,pd,he]
  exact hh.trans (kelvin_chain (move_time_pos hx) (hf.differentiableAt one_ne_zero)).1

lemma cayley_small {ε : ℝ} (hε : 0 < ε) (hx : x ∈ closedUpper n)
    (hr : ε⁻¹ + 1 < ‖x‖) : ‖cayley x‖ < ε := by
  rw [cayley,inversion_length (move_ne hx),inv_lt_comm₀
    (norm_pos_iff.mpr (move_ne hx)) hε]
  have he := norm_sub_le (move x) (north n)
  rw [move,add_sub_cancel_left,north_unit] at he
  change ε⁻¹ < ‖north n+x‖
  linarith

theorem cayley_flux (hf : ContDiff ℝ 1 f)
    {ε : ℝ} (hε : 0 < ε) (hz : ∀ x, ‖x‖ < ε → f x = 0) :
    (∫ z : Fin n → ℝ, areaWeight z • (normalCl (target n) (chart z) * f (chart z))) =
      ∫ y, normalCl (target n) y * f y ∂(target n).surfaceMeasure := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  let J := greenForm (regPara n) (-factor) (pullL f)
  have hg (x) (hx : x ∈ closedUpper n) : ContDiffAt ℝ 1 (pullL f) x :=
    (factor_reg hx).mul (hf.contDiffAt.comp x (cayley_reg hx))
  have hj (x) (hx : x ∈ closedUpper n) : ContDiffAt ℝ 1 J x :=
    green_smooth _ (factor_reg hx).neg (hg x hx)
  have hc (x) (hx : x ∈ closedUpper n) (hr : ε⁻¹+1 < ‖x‖) : J x = 0 := by
    ext v : 1
    change -factor x * regPara n v * (factor x * f (cayley x)) = 0
    rw [hz _ (cayley_small hε hx hr),mul_zero,mul_zero]
  have he := half_flux hj hc
  rw [← integral_neg] at he
  have hb := boundary_flux (target n) (g := fun _ => 1) (fun _ _ => contDiffAt_const)
    (f := f) (fun _ _ => hf.contDiffAt) (fun _ _ => by simp [equation,rightD,pd])
  simp only [one_mul] at hb
  rw [hb]
  refine Eq.trans (integral_congr_ae ?_) (he.symm.trans ?_)
  · refine Eventually.of_forall fun z => ?_
    change _ = -((-invFactor (move (plane z))) * regPara n (axes (n+1) 0) *
      (invFactor (move (plane z)) * f (chart z)))
    rw [para_axis,gen_zero,mul_one,← mul_assoc,← neg_mul,chart_spin,smul_mul_assoc]
  · have hm := integral_image_eq_integral_abs_det_fderiv_smul volume upper_open.measurableSet
      (f := cayley) (f' := fderiv ℝ cayley)
      (fun x hx => ((cayley_deriv (upper_sub hx)).differentiableAt).hasFDerivAt.hasFDerivWithinAt)
      cayley_bij.injOn (DL f)
    rw [cayley_bij.image_eq] at hm
    rw [hm]
    apply setIntegral_congr_fun upper_open.measurableSet
    intro y hy
    have h := upper_sub hy
    have hr : rightD (axes (n+1)) (regPara n ∘ axes (n+1)) (-factor) y = 0 := by
      rw [show regPara n ∘ axes (n+1) = gen n from funext para_axis];exact factor_eq h
    have hw : -factor y * barMap n (-factor y) = weight y ^ n • (1:Cl n) := by
      rw [map_neg,neg_mul_neg];exact inv_norm (move_ne h)
    dsimp only [J]
    rw [green_right (g := -factor) _ (factor_reg h).neg (hg y h) hr,
      show regPara n ∘ axes (n+1) = gen n from funext para_axis,← DL,
      pullL_chain h hf.contDiffAt,Pi.neg_apply,mul_smul_comm,← mul_assoc,hw,
      smul_mul_assoc,one_mul,smul_smul,cayley_jac h,pow_succ']


end Half
end Covariance
end Para
end Szego.Geometry
