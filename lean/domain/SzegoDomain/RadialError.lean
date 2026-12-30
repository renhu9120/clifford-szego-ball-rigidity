import SzegoDomain.RadialTaylor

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

variable {η : Space d → ℝ}
open Para.Covariance

namespace Radial

lemma taylor (h : Radial D η e) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    |η x-η y-⟪gradient η x,x-y⟫| ≤ 36*e * ‖x-y‖^2 := by
  by_cases hh : y ∈ closedBall x (1/4)
  · exact (h.local_taylor hx hh).trans (mul_le_mul_of_nonneg_right (by linarith [h.nn])
      (sq_nonneg _))
  rw [mem_closedBall,dist_comm,dist_eq_norm,not_le] at hh
  have h1 := (abs_real_inner_le_norm (gradient η x) (x-y)).trans
    (mul_le_mul_of_nonneg_right (h.wall_data hx).2.2 (norm_nonneg _))
  have he := mul_le_mul_of_nonneg_right hh.le (mul_nonneg h.nn (norm_nonneg (x-y)))
  exact (abs_sub _ _).trans (by linarith [h.height_lip hx hy])

lemma grad_lip (h : Radial D η e) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    ‖gradient η x-gradient η y‖ ≤ 8*e*‖x-y‖ := by
  by_cases hh : x ∈ closedBall y (1/4)
  · exact (h.grad_small hy hh).trans (mul_le_mul_of_nonneg_right (by linarith [h.nn])
      (norm_nonneg _))
  rw [mem_closedBall,dist_eq_norm,not_le] at hh
  have hw := mul_le_mul_of_nonneg_left hh.le h.nn
  exact (norm_sub_le _ _).trans (by linarith [(h.wall_data hx).2.2,(h.wall_data hy).2.2])

lemma error_lip (h : Radial D η e) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    ‖(radialNormal η x-x)-(radialNormal η y-y)‖ ≤ 24*e*‖x-y‖ := by
  have he : (radialNormal η x-x)-(radialNormal η y-y) =
      (1+η y) • (gradient η y - gradient η x) + (η y-η x) • gradient η x := by
    unfold radialNormal
    module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖1+η y‖ ≤ 2 := by rw [← (h.wall hy).1,Real.norm_of_nonneg (norm_nonneg _)];linarith [(h.wall hy).2.2]
  rw [norm_smul,norm_smul,Real.norm_eq_abs (η y-η x),abs_sub_comm,norm_sub_rev (gradient η y)]
  have h2 : ‖gradient η x‖ ≤ 1 := by linarith [(h.wall_data hx).2.2,h.small]
  refine (add_le_add (mul_le_mul h1 (h.grad_lip hx hy) (norm_nonneg _) (by norm_num))
    (mul_le_mul (h.height_lip hx hy) h2 (norm_nonneg _)
      (by have := h.nn;positivity))).trans_eq ?_
  ring

lemma chord (h : Radial D η e) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    |2*⟪radialNormal η x,x-y⟫ - ‖x-y‖^2| ≤ 208*e*‖x-y‖^2 := by
  have he : 2*⟪radialNormal η x,x-y⟫ - ‖x-y‖^2 =
      2*(1+η x)*(η x-η y-⟪gradient η x,x-y⟫) - (η x-η y)^2 := by
    rw [radialNormal,inner_sub_left,real_inner_smul_left,inner_sub_right x,
      real_inner_self_eq_norm_sq,norm_sub_sq_real,(h.wall hx).1,(h.wall hy).1]
    ring
  have h1 : |2*(1+η x)| ≤ 4 := by
    rw [← (h.wall hx).1,abs_of_nonneg (by positivity)];linarith [(h.wall hx).2.2]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (h.height_lip hx hy) 2
  rw [sq_abs] at h2
  have h3 : e^2 ≤ e := by nlinarith [h.small,h.nn]
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (sq_nonneg (η x-η y))]
  have ha := mul_le_mul h1 (h.taylor hx hy) (abs_nonneg _) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖x-y‖)]


end Radial
end Szego.Geometry.Perturb
