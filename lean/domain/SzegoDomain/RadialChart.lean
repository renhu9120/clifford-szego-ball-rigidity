import SzegoDomain.UnequalAxes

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

/-- Use the degree-zero extension of the height function to measure its
C² size. The radius need only be specified on the unit sphere. -/
structure Radial (D : SmoothDomain d) (η : V → ℝ) (e : ℝ) : Prop where
  nn : 0 ≤ e
  small : e ≤ 1/4
  homogeneous : ∀ x : V, ∀ t : ℝ, 0 < t → η (t • x) = η x
  graph : ∀ x ∈ D.boundary, ∃ w : V, ‖w‖ = 1 ∧ x = (1+η w) • w
  control : ∀ x : V, 1/2 ≤ ‖x‖ → ‖x‖ ≤ 2 →
    DifferentiableAt ℝ η x ∧ DifferentiableAt ℝ (gradient η) x ∧
      |η x| ≤ e ∧ ‖gradient η x‖ ≤ e ∧ ‖fderiv ℝ (gradient η) x‖ ≤ e

namespace Radial

lemma wall (h : Radial D η e) (hx : x ∈ D.boundary) :
    ‖x‖ = 1+η x ∧ 3/4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5/4 := by
  obtain ⟨w,hw,rfl⟩ := h.graph x hx
  have h₁ := abs_le.mp (h.control w (by rw [hw];norm_num) (by rw [hw];norm_num)).2.2.1
  have ht : 0 < 1+η w := by linarith [h.small]
  rw [h.homogeneous _ _ ht,norm_smul,Real.norm_of_nonneg ht.le,hw,mul_one]
  exact ⟨rfl,by linarith [h.small],by linarith [h.small]⟩

lemma wall_data (h : Radial D η e) (hx : x ∈ D.boundary) :
    DifferentiableAt ℝ η x ∧ |η x| ≤ e ∧ ‖gradient η x‖ ≤ e := by
  have hh := (h.wall hx).2
  obtain ⟨hf,_,h₁,h₂,_⟩ := h.control x (by linarith) (by linarith)
  exact ⟨hf,h₁,h₂⟩

lemma inside (h : Radial D η e) (ha : (0:V) ∈ D.inner) (hx : ‖x‖ < 1+η x) : x ∈ D.inner := by
  have hu : segment ℝ (0:V) x ⊆ D.inner := by
    refine (convex_segment (0:V) x).isPreconnected.subset_of_closure_inter_subset
      D.isOpen_inner ⟨0,left_mem_segment _ _ _,ha⟩ ?_
    rintro y ⟨hy,hs⟩
    by_contra hn
    have hw : y ∈ D.boundary := by
      rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hy,hn⟩
    rw [segment_eq_image] at hs
    obtain ⟨t,ht,rfl⟩ := hs
    simp only [smul_zero,zero_add] at hw
    have hh := (h.wall hw).1
    have ht' : 0 < t := lt_of_le_of_ne ht.1 fun he => by
      have hu := (h.wall hw).2.1
      rw [← he,zero_smul,norm_zero] at hu;norm_num at hu
    rw [h.homogeneous _ _ ht',norm_smul,Real.norm_of_nonneg ht.1] at hh
    exact hx.not_ge (hh.symm.trans_le (mul_le_of_le_one_left (norm_nonneg _) ht.2))
  exact hu (right_mem_segment _ _ _)

end Radial

def radialNormal (η : V → ℝ) (x : V) := x - (1+η x) • gradient η x
def radialLevel (η : V → ℝ) (x : V) := ‖x‖^2 - (1+η x)^2

lemma radial_deriv (h : DifferentiableAt ℝ η x) (v : V) :
    pd v (radialLevel η) x = 2*⟪radialNormal η x,v⟫ := by
  have he := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).fun_sub
    ((h.hasFDerivAt.const_add 1).pow 2)
  simp only [id_eq] at he
  unfold radialLevel pd
  rw [he.fderiv,radialNormal,inner_sub_left,real_inner_smul_left,
    inner_gradient_left]
  simp only [sub_apply,add_apply,innerSL_apply_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,two_smul,two_mul,smul_apply,smul_eq_mul]
  norm_num
  <;> ring


end Szego.Geometry.Perturb
