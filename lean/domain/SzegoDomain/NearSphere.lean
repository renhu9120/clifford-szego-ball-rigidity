import SzegoDomain.ColumnIdentity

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

structure Round (D : SmoothDomain d) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  small : e ≤ 1/2
  close : ∀ x ∈ D.boundary, ‖D.normal x - x‖ ≤ e
  lip : ∀ x ∈ D.boundary, ∀ y ∈ D.boundary,
    ‖(D.normal x - x) - (D.normal y - y)‖ ≤ e*‖x-y‖
  chord : ∀ x ∈ D.boundary, ∀ y ∈ D.boundary,
    |2*⟪D.normal x,x-y⟫ - ‖x-y‖^2| ≤ e*‖x-y‖^2

lemma Round.radius (h : Round D e) (hx : x ∈ D.boundary) :
    |‖x‖-1| ≤ e := by
  have he := abs_norm_sub_norm_le x (D.normal x)
  rw [D.norm_normal_of_mem_boundary hx,norm_sub_rev] at he
  exact he.trans (h.close x hx)

lemma numerator_cancel (D : SmoothDomain d) (x y : V) :
    numerator D x y =
      coords d (x-y) * coords d ((D.normal y-y)-(D.normal x-x)) +
      (2*⟪D.normal x,x-y⟫ - ‖x-y‖^2) • (1:Ops d) := by
  rw [show D.normal y-y-(D.normal x-x) = (D.normal y-D.normal x)+(x-y) by abel,
    map_add,map_sub (coords d) (D.normal y),mul_add,cliff_sq (axes_frame d),sub_smul (2*⟪D.normal x,x-y⟫) (‖x-y‖^2) (1:Ops d),
    ← cliff_anti (axes_frame d)]
  unfold numerator normalMatrix
  rw [mul_sub]
  abel

def sizeK (d : ℕ) := ‖coords d‖^2 + ‖(1:Ops d)‖

lemma Round.numerator_le (h : Round D e) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    ‖numerator D x y‖ ≤ sizeK d * e * ‖x-y‖^2 := by
  have hv := h.lip y hy x hx
  rw [norm_sub_rev y x] at hv
  rw [numerator_cancel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  refine (add_le_add ((norm_mul_le _ _).trans (mul_le_mul ((coords d).le_opNorm _)
    (((coords d).le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    (norm_nonneg _) (by positivity))) (mul_le_mul_of_nonneg_right (h.chord x hx y hy)
    (norm_nonneg _))).trans_eq ?_
  unfold sizeK;ring

lemma Round.normal_lower (h : Round D e) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    ‖x-y‖^2 ≤ 4 * (-⟪D.normal y,x-y⟫) := by
  have hh := (abs_le.mp (h.chord y hy x hx)).1
  rw [← neg_sub x y,inner_neg_right,norm_neg] at hh
  nlinarith [mul_le_mul_of_nonneg_right h.small (sq_nonneg ‖x-y‖)]

lemma Round.flux_bound (h : Round D e) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    ‖kernelSum D 0 x y‖ ≤ 4*sizeK d*e*(-flux D.normal x y d) := by
  rw [kernel_numerator,norm_smul,Real.norm_of_nonneg (by positivity)]
  have he := h.nonneg
  have hk : 0 ≤ sizeK d := by unfold sizeK; positivity
  refine (mul_le_mul_of_nonneg_left ((h.numerator_le hx hy).trans
    (mul_le_mul_of_nonneg_left (h.normal_lower hx hy) (by positivity))) (by positivity)).trans_eq ?_
  unfold flux
  ring


end Szego.Geometry.Perturb
