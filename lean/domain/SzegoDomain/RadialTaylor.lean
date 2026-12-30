import SzegoDomain.RadialNormal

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

lemma local_bounds (h : Radial D η e) (hx : x ∈ D.boundary)
    (hy : y ∈ closedBall x (1/4)) :
    DifferentiableAt ℝ η y ∧ DifferentiableAt ℝ (gradient η) y ∧
      ‖gradient η y‖ ≤ e ∧ ‖fderiv ℝ (gradient η) y‖ ≤ e := by
  have ht := (abs_le.mp (abs_norm_sub_norm_le y x))
  rw [mem_closedBall,dist_eq_norm] at hy
  obtain ⟨_,h₁,h₂⟩ := h.wall hx
  obtain ⟨hf,hg,_,hb,hd⟩ := h.control y (by linarith) (by linarith)
  exact ⟨hf,hg,hb,hd⟩

lemma grad_small (h : Radial D η e) (hx : x ∈ D.boundary)
    (hy : y ∈ closedBall x (1/4)) :
    ‖gradient η y - gradient η x‖ ≤ e*‖y-x‖ :=
  (convex_closedBall x (1/4)).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (h.local_bounds hx hz).2.1)
    (fun _ hz => (h.local_bounds hx hz).2.2.2) (mem_closedBall_self (by norm_num)) hy

lemma gradient_norm (η : V → ℝ) (x : V) : ‖fderiv ℝ η x‖ = ‖gradient η x‖ :=
  ((InnerProductSpace.toDual ℝ V).symm.norm_map _).symm

lemma local_taylor (h : Radial D η e) (hx : x ∈ D.boundary)
    (hy : y ∈ closedBall x (1/4)) :
    |η x-η y-⟪gradient η x,x-y⟫| ≤ e * ‖x-y‖^2 := by
  let S := closedBall x ‖y-x‖
  have hs : S ⊆ closedBall x (1/4) :=
    closedBall_subset_closedBall (by rwa [← dist_eq_norm,← mem_closedBall])
  let L := fderiv ℝ η x
  let H := fun z => η z - L z
  have hf (z) (hz : z ∈ S) : HasFDerivAt H (fderiv ℝ η z - L) z :=
    (h.local_bounds hx (hs hz)).1.hasFDerivAt.fun_sub L.hasFDerivAt
  have hb (z) (hz : z ∈ S) : ‖fderiv ℝ η z - L‖ ≤ e*‖y-x‖ := by
    have hu : ‖fderiv ℝ η z - L‖ = ‖gradient η z - gradient η x‖ := by
      rw [← (InnerProductSpace.toDual ℝ V).symm.norm_map (fderiv ℝ η z - L),map_sub]
      rfl
    rw [hu]
    exact (h.grad_small hx (hs hz)).trans (mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.mp hz) h.nn)
  have hi := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hf z hz).hasFDerivWithinAt) hb
    (show y ∈ S from mem_closedBall_iff_norm.mpr le_rfl) (mem_closedBall_self (norm_nonneg _))
  have he : η x-η y-⟪gradient η x,x-y⟫ = H x-H y := by
    rw [inner_gradient_left,map_sub];unfold H L;ring
  rw [he,← Real.norm_eq_abs,sq,← mul_assoc]
  rw [norm_sub_rev y x] at hi
  exact hi

lemma height_lip (h : Radial D η e) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    |η x-η y| ≤ 8*e*‖x-y‖ := by
  by_cases hh : y ∈ closedBall x (1/4)
  · have hb (z) (hz : z ∈ closedBall x (1/4)) : ‖fderiv ℝ η z‖ ≤ e := by
      rw [gradient_norm];exact (h.local_bounds hx hz).2.2.1
    have hu := (convex_closedBall x (1/4)).norm_image_sub_le_of_norm_fderiv_le
      (fun _ hz => (h.local_bounds hx hz).1) hb hh (mem_closedBall_self (by norm_num))
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith [h.nn]) (norm_nonneg _))
  rw [mem_closedBall,dist_comm,dist_eq_norm,not_le] at hh
  have hw := mul_le_mul_of_nonneg_left hh.le h.nn
  exact (abs_sub _ _).trans (by linarith [(h.wall_data hx).2.1,(h.wall_data hy).2.1])


end Radial
end Szego.Geometry.Perturb
