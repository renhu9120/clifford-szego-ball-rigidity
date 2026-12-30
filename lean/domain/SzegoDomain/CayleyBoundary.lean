import SzegoDomain.InversionBall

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

def plane (z : Fin n → ℝ) := spatial n z
def chart (z : Fin n → ℝ) := cayley (plane z)
def weight (x : W) := (‖move x‖^2)⁻¹
def areaWeight (z : Fin n → ℝ) := (weight (plane z))^n

lemma plane_time (z : Z) : plane z 0 = 0 := by simp [plane,spatial]
lemma plane_mem (z : Z) : plane z ∈ closedUpper n := (plane_time z).symm.le

lemma weight_pos (hx : x ∈ closedUpper n) : 0 < weight x :=
  inv_pos.mpr (pow_pos (norm_pos_iff.mpr (move_ne hx)) _)

lemma chart_wall (z : Z) : chart z ∈ (target n).boundary := by
  change (target n).ρ (cayley (plane z)) = 0
  rw [cayley_height (plane_mem z),plane_time,mul_zero]

lemma chart_ne (z : Z) : chart z ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [chart,cayley,inversion_length (move_ne (plane_mem z))]
  exact inv_ne_zero (norm_ne_zero_iff.mpr (move_ne (plane_mem z)))

lemma chart_normal (z : Z) :
    (target n).normal (chart z) = inversionR (move (plane z)) (-north n) := by
  have hh := round_normal (a := centre n) (r := 1/2) (by norm_num) (chart_wall z)
  rw [target,hh,map_neg,inversionR_apply,real_inner_comm,north_inner,move_time,plane_time,conj_north]
  unfold centre chart cayley inversion
  rw [smul_sub,smul_smul,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul,neg_sub]
  congr 2
  ring

lemma chart_spin (z : Z) :
    -((-invFactor (move (plane z))) * invFactor (move (plane z))) =
      areaWeight z • normalCl (target n) (chart z) := by
  have he := inv_spin (move_ne (plane_mem z)) (-north n)
  rw [map_neg,show regPara n (north n) = 1 by rw [north,para_axis,gen_zero],
    mul_neg,mul_one,neg_mul] at he
  rw [normalCl,chart_normal]
  exact he

lemma move_deriv (x : W) : HasFDerivAt move (ContinuousLinearMap.id ℝ W) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).const_add (north n)

lemma move_reg (x : W) : ContDiffAt ℝ 1 move x := contDiffAt_const.add contDiffAt_id

lemma move_time_pos (hx : x ∈ closedUpper n) : 0 < move x 0 := by
  rw [move_time]
  exact add_pos_of_pos_of_nonneg one_pos hx

lemma cayley_deriv (hx : x ∈ closedUpper n) :
    HasFDerivAt cayley ((weight x) •
      (inversionR (move x)).toContinuousLinearEquiv.toContinuousLinearMap) x := by
  have he := (inversion_deriv (move_ne hx)).comp x (move_deriv x)
  rw [ContinuousLinearMap.comp_id] at he
  exact he

lemma cayley_jac (hx : x ∈ closedUpper n) :
    |(fderiv ℝ cayley x).det| = weight x ^ (n+1) := by
  rw [(cayley_deriv hx).fderiv]
  change |LinearMap.det (weight x • (inversionR (move x)).toLinearEquiv.toLinearMap)| = _
  rw [LinearMap.det_smul,abs_mul,orth_det,mul_one,abs_of_pos (pow_pos (weight_pos hx) _),
    finrank_euclideanSpace_fin]

lemma cayley_reg (hx : x ∈ closedUpper n) : ContDiffAt ℝ 1 cayley x := by
  have he := move_ne hx
  exact ((((move_reg x).norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr he))).smul
    ((conjugation n).toContinuousLinearEquiv.contDiff.contDiffAt.comp x (move_reg x)))


end Half
end Covariance
end Para
end Szego.Geometry
