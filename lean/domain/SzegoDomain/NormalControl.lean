import SzegoDomain.RawNormal

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Perturb

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {e : ℝ} {y : Space d}

variable {N : Space d → Space d}

namespace Raw

lemma close (h : Raw D e N) (hx : x ∈ D.boundary) : ‖D.normal x-x‖ ≤ 3*e := by
  have he : D.normal x-x = (1-‖N x‖) • D.normal x + (N x-x) := by
    rw [sub_smul (1:ℝ) _ (D.normal x),one_smul,← h.normal x hx];abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,D.norm_normal_of_mem_boundary hx,mul_one,Real.norm_eq_abs,abs_sub_comm]
  linarith [h.length hx,h.error _ hx]

lemma lip_normal (h : Raw D e N) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    ‖(D.normal x-x)-(D.normal y-y)‖ ≤ 22*e*‖x-y‖ := by
  let u := (D.normal x-x)-(D.normal y-y)
  have he : ‖N x‖ • u = ((N x-x)-(N y-y)) +
      (‖N y‖-‖N x‖) • D.normal y + (1-‖N x‖) • (x-y) := by
    unfold u
    rw [sub_smul ‖N y‖ ‖N x‖ (D.normal y),sub_smul (1:ℝ) _ (x-y),one_smul,
      ← h.normal y hy,smul_sub,smul_sub,smul_sub,smul_sub,← h.normal x hx]
    abel
  have ht := norm_add_le ((N x-x)-(N y-y)) ((‖N y‖-‖N x‖) • D.normal y)
  have hh : ‖‖N x‖ • u‖ ≤ e*‖x-y‖ + 8*e*‖x-y‖ + 2*e*‖x-y‖ := by
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add (ht.trans (add_le_add (h.lip x hx y hy) ?_)) ?_)
    · rw [norm_smul,D.norm_normal_of_mem_boundary hy,mul_one,Real.norm_eq_abs,abs_sub_comm]
      exact h.len_diff hx hy
    · rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (h.length hx) (norm_nonneg _)
  rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at hh
  change ‖u‖ ≤ _
  linarith [mul_le_mul_of_nonneg_right (h.len_ge hx) (norm_nonneg u)]

lemma norm_chord (h : Raw D e N) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    |2*⟪D.normal x,x-y⟫ - ‖x-y‖^2| ≤ 6*e*‖x-y‖^2 := by
  have he := h.chord _ hx _ hy
  rw [h.normal x hx,real_inner_smul_left] at he
  have ha : ‖N x‖ * |2*⟪D.normal x,x-y⟫ - ‖x-y‖^2| ≤ 3*e*‖x-y‖^2 := by
    rw [← abs_of_nonneg (norm_nonneg (N x)),← abs_mul]
    rw [abs_le]
    constructor <;> linarith [abs_le.mp he,mul_le_mul_of_nonneg_right
      (abs_le.mp (h.length hx)).1 (sq_nonneg ‖x-y‖),mul_le_mul_of_nonneg_right
      (abs_le.mp (h.length hx)).2 (sq_nonneg ‖x-y‖)]
  linarith [mul_le_mul_of_nonneg_right (h.len_ge hx) (abs_nonneg (2*⟪D.normal x,x-y⟫ - ‖x-y‖^2))]

theorem round (h : Raw D e N) (hs : 22*e ≤ 1/2) : Round D (22*e) := by
  have he := h.nn
  exact ⟨by positivity,hs,fun _ hx => (h.close hx).trans (by linarith),
    fun _ hx _ hy => h.lip_normal hx hy,fun _ hx _ hy =>
    (h.norm_chord hx hy).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩

end Raw

end Szego.Geometry.Perturb
