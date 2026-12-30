import SzegoDomain.SmallPerturbation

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

/-- The unnormalised normal of a perturbed level set. -/
structure Raw (D : SmoothDomain d) (e : ℝ) (N : V → V) : Prop where
  nn : 0 ≤ e
  small : e ≤ 1/4
  radial : ∀ x ∈ D.boundary, |‖x‖-1| ≤ e
  normal : ∀ x ∈ D.boundary, N x = ‖N x‖ • D.normal x
  error : ∀ x ∈ D.boundary, ‖N x-x‖ ≤ e
  lip : ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, ‖(N x-x)-(N y-y)‖ ≤ e*‖x-y‖
  chord : ∀ x ∈ D.boundary, ∀ y ∈ D.boundary,
    |2*⟪N x,x-y⟫ - ‖x-y‖^2| ≤ e*‖x-y‖^2

namespace Raw

lemma length (h : Raw D e N) (hx : x ∈ D.boundary) : |‖N x‖-1| ≤ 2*e := by
  have hh := (abs_norm_sub_norm_le (N x) x).trans (h.error _ hx)
  rw [abs_le] at hh ⊢
  constructor <;> linarith [abs_le.mp (h.radial _ hx)]

lemma len_le (h : Raw D e N) (hx : x ∈ D.boundary) : ‖N x‖ ≤ 2 :=
  by linarith [(abs_le.mp (h.length hx)).2,h.small]

lemma len_ge (h : Raw D e N) (hx : x ∈ D.boundary) : 1/2 ≤ ‖N x‖ :=
  by linarith [(abs_le.mp (h.length hx)).1,h.small]

lemma len_diff (h : Raw D e N) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    |‖N x‖-‖N y‖| ≤ 8 * e * ‖x-y‖ := by
  have hp := h.nn
  have h1 := h.chord x hx y hy
  have h2 := h.chord y hy x hx
  rw [← neg_sub x y,inner_neg_right,norm_neg] at h2
  have h3 : |⟪N x+N y,x-y⟫| ≤ e*‖x-y‖^2 := by
    rw [inner_add_left,abs_le]
    constructor <;> linarith [abs_le.mp h1,abs_le.mp h2]
  have h4 : ‖x-y‖ ≤ 4 := by
    linarith [abs_le.mp (h.radial x hx),abs_le.mp (h.radial y hy),norm_sub_le x y,h.small]
  have h5 : ‖N x+N y‖ ≤ 4 := by linarith [norm_add_le (N x) (N y),h.len_le hx,h.len_le hy]
  have h6 : ⟪N x+N y,N x-N y⟫ = (‖N x‖-‖N y‖)*(‖N x‖+‖N y‖) := by
    rw [inner_add_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (N y) (N x)]
    ring
  have h7 : N x - N y = (x-y) + ((N x-x)-(N y-y)) := by abel
  have h8 : 1 ≤ ‖N x‖+‖N y‖ := by linarith [h.len_ge hx,h.len_ge hy]
  calc
    _ ≤ |‖N x‖-‖N y‖| * |‖N x‖+‖N y‖| :=
      le_mul_of_one_le_right (abs_nonneg _) (h8.trans (le_abs_self _))
    _ = |⟪N x+N y,N x-N y⟫| := by rw [h6,abs_mul]
    _ ≤ e*‖x-y‖^2 + 4*(e*‖x-y‖) := by
      rw [h7,inner_add_right]
      exact (abs_add_le _ _).trans (add_le_add h3 ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul h5 (h.lip x hx y hy) (norm_nonneg _) (by norm_num))))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hp (norm_nonneg (x-y)))]

end Raw

end Szego.Geometry.Perturb
