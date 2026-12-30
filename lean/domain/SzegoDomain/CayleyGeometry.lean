import SzegoDomain.RoundDomain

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

open Submodule

def north (n : ℕ) := axes (n+1) 0

lemma north_unit : ‖north n‖ = 1 := (axes (n+1)).orthonormal.1 0
lemma north_time : north n 0 = 1 := by simp [north,axes]
lemma north_inner (x : W) : ⟪north n,x⟫ = x 0 := by
  simp [north,axes,EuclideanSpace.inner_single_left]

def centre (n : ℕ) := (1/2:ℝ) • north n
def target (n : ℕ) := roundDomain (centre n) (1/2) (by norm_num)
def move (x : W) := north n + x
def cayley (x : W) := inversion (move x)
def fromBall (y : W) := inversion y - north n

lemma cayley_back (x : W) : fromBall (cayley x) = x := by
  rw [fromBall,cayley,inversion_involution,move,add_sub_cancel_left]

lemma move_back (y : W) : move (fromBall y) = inversion y := by
  rw [move,fromBall,add_sub_cancel]

lemma back_cayley (y : W) : cayley (fromBall y) = y := by
  rw [cayley,move_back,inversion_involution]

lemma target_def (x : W) : (target n).ρ x = ‖x‖^2 - x 0 := by
  change ‖x - (1/2:ℝ) • north n‖^2 - (1/2:ℝ)^2 = _
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,north_inner,norm_smul,
    north_unit,Real.norm_of_nonneg (by norm_num)]
  ring

lemma move_time (x : W) : move x 0 = 1 + x 0 := by simp [move,north_time]

lemma move_lower (hx : x ∈ closedUpper n) : 1 ≤ ‖move x‖ := by
  have h := PiLp.norm_apply_le (move x) 0
  rw [Real.norm_eq_abs,move_time] at h
  exact (le_add_of_nonneg_right (show 0 ≤ x 0 from hx)).trans ((le_abs_self _).trans h)

lemma move_ne (hx : x ∈ closedUpper n) : move x ≠ 0 :=
  norm_pos_iff.mp (one_pos.trans_le (move_lower hx))

lemma conj_north : conjugation n (north n) = north n := by
  change (ℝ ∙ north n).reflection (north n) = _
  exact Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)

lemma inv_time (x : W) : inversion x 0 = (‖x‖^2)⁻¹ * x 0 := by
  have he : conjugation n x 0 = x 0 := by
    rw [← north_inner,← north_inner x]
    exact (congrArg (fun v => ⟪v,conjugation n x⟫) conj_north.symm).trans
      ((conjugation n).inner_map_map _ _)
  simp [inversion,he]

lemma cayley_height (hx : x ∈ closedUpper n) :
    (target n).ρ (cayley x) = -(‖move x‖^2)⁻¹ * x 0 := by
  rw [target_def,cayley,inversion_length (move_ne hx),inv_time,move_time,inv_pow]
  ring

lemma cayley_into (hx : x ∈ upper n) : cayley x ∈ (target n).inner := by
  change (target n).ρ (cayley x) < 0
  rw [cayley_height (upper_sub hx)]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr
    (inv_pos.mpr (pow_pos (norm_pos_iff.mpr (move_ne (upper_sub hx))) _))) hx

lemma target_ne (hy : y ∈ (target n).inner) : y ≠ 0 := by
  rintro rfl
  change (target n).ρ 0 < 0 at hy
  simp [target_def] at hy

lemma back_into (hy : y ∈ (target n).inner) : fromBall y ∈ upper n := by
  have hp := norm_pos_iff.mpr (target_ne hy)
  change (target n).ρ y < 0 at hy
  rw [target_def,sub_neg] at hy
  change 0 < (inversion y - north n) 0
  simp only [PiLp.sub_apply,inv_time,north_time,sub_pos,lt_inv_mul_iff₀ (by positivity : 0 < ‖y‖^2),
    mul_one,hy]

lemma cayley_bij : BijOn cayley (upper n) (target n).inner :=
  ⟨fun _ hx => cayley_into hx,(show Function.LeftInverse (fromBall (n := n)) cayley
    from cayley_back).injective.injOn,fun y hy => ⟨_,back_into hy,back_cayley y⟩⟩


end Half
end Covariance
end Para
end Szego.Geometry
