import SzegoDomain.JointWeighted

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Joint
open KS Szego.Model NT Variation
variable {n d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

variable {u v : OperatorWall D}

def shift (D : SmoothDomain (n+1)) : OperatorWall D →L[ℝ] OperatorWall D :=
  (rightAction D (gamma 0)).comp (normalAction D)

def jointMap (D : SmoothDomain (n+1)) : OperatorWall D →L[ℝ] OperatorWall D × OperatorWall D :=
  (szegoProjection D).prod ((szegoProjection D).comp (shift D))

lemma swap_action (D : SmoothDomain d) (j : Fin d) (u : OperatorWall D) :
    normalAction D (rightAction D (gamma j) u) =
      rightAction D (gamma j) (normalAction D u) := by
  apply Lp.ext
  filter_upwards [normal_ae D (rightAction D (gamma j) u),
    action_ae D (gamma j) u,action_ae D (gamma j) (normalAction D u),normal_ae D u]
    with y hy hz ht hw
  rw [hy,hz,ht,hw,mul_assoc]

lemma action_twice (D : SmoothDomain d) (j : Fin d) (u : OperatorWall D) :
    rightAction D (gamma j) (rightAction D (gamma j) u) = u := by
  apply Lp.ext
  filter_upwards [action_ae D (gamma j) (rightAction D (gamma j) u),
    action_ae D (gamma j) u] with y hy hz
  rw [hy,hz,mul_assoc,gamma_sq,mul_one]

lemma shift_twice (u : OperatorWall D) : shift D (shift D u) = u := by
  simp only [shift,ContinuousLinearMap.comp_apply,swap_action,normal_twice,action_twice]

lemma shift_zero (hu : u ∈ H D) : szegoProjection D (shift D u) = 0 := by
  have hh := ((mem_H D u).mp hu).1
  rw [shift,ContinuousLinearMap.comp_apply,← swap_action]
  exact project_normal_zero D (right_invariant D _ hh)

lemma shift_even (hu : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1)) :
    ∀ᵐ y ∂D.surfaceMeasure, shift D u y ∈ evenAlg (n+1) := by
  filter_upwards [hu,action_ae D (gamma 0) (normalAction D u),normal_ae D u]
    with y hy hz ht
  rw [shift,ContinuousLinearMap.comp_apply,hz,ht,normalMatrix]
  have he := (evenAlg (n+1)).mul_mem (even_product (D.normal y) (axes (n+1) 0))
    (reflection_even 0 hy)
  rw [coords_axis] at he
  change coords (n+1) (D.normal y) * gamma 0 * (gamma 0 * u y * gamma 0) ∈ _ at he
  rwa [mul_assoc,mul_assoc,← mul_assoc (gamma 0) (gamma 0),gamma_sq,one_mul,← mul_assoc] at he

theorem joint_onto (hu : u ∈ H D) (hv : v ∈ H D) :
    ∃ g : OperatorWall D, (∀ᵐ y ∂D.surfaceMeasure, g y ∈ evenAlg (n+1)) ∧ jointMap D g = (u,v) := by
  obtain ⟨hu₁,hu₂⟩ := (mem_H D u).mp hu
  obtain ⟨hv₁,hv₂⟩ := (mem_H D v).mp hv
  refine ⟨u + shift D v,?_,Prod.ext ?_ ?_⟩
  · filter_upwards [Lp.coeFn_add u (shift D v),hu₂,shift_even hv₂] with y hy hz ht
    rw [hy,Pi.add_apply]
    exact (evenAlg _).add_mem hz ht
  · change szegoProjection D (u + shift D v) = u
    rw [map_add,szego_fixed D hu₁,shift_zero hv,add_zero]
  · change szegoProjection D (shift D (u + shift D v)) = v
    rw [map_add,shift_twice,map_add,shift_zero hu,szego_fixed D hv₁,zero_add]

theorem joint_dense (ha : a ∈ D.inner)
    (hunit : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (leftBoundary D ha y))
    (hu : u ∈ H D) (hv : v ∈ H D) :
    ∃ φ : ℕ → Data n, Tendsto (fun j => jointMap D (input D ha (φ j))) atTop (𝓝 (u,v)) := by
  obtain ⟨g,he,hg⟩ := joint_onto hu hv
  obtain ⟨φ,hφ⟩ := approximate_even ha hunit he
  rw [← hg]
  exact ⟨φ,((jointMap D).continuous.tendsto g).comp hφ⟩


end Szego.Geometry.Para.Joint
