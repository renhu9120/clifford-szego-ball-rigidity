import SzegoDomain.LeftInterpolation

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

theorem residual_minimum {Ω : SmoothDomain d} (hd : 0 < d)
    (z : OperatorWall Ω) (he : ∀ᵐ y ∂Ω.surfaceMeasure, z y ∈ evenAlg d) :
    let w := -szegoProjection Ω z
    w ∈ H Ω ∧ ∀ u ∈ H Ω, cost Ω (w+z) ≤ cost Ω (u+z) ∧
      (cost Ω (w+z) = cost Ω (u+z) → u = w) := by
  intro w
  have hw := (H Ω).neg_mem (H_proj hd he)
  refine ⟨hw,fun u hu => ?_⟩
  have hm : u-w ∈ traceSpace Ω (coords d) := ((mem_H Ω _).mp ((H Ω).sub_mem hu hw)).1
  have ho : ⟪toHilbert Ω (w+z),toHilbert Ω (u+z-(w+z))⟫ = 0 := by
    rw [show u+z-(w+z) = u-w by abel,real_inner_comm,
      show w+z = z-szegoProjection Ω z by unfold w;abel,surface_inner]
    exact szego_orthogonal Ω z hm
  exact ⟨(cost_strict ho).1,fun h => add_right_cancel ((cost_strict ho).2 h)⟩

def background (ha : a ∈ D.inner) (c : Cl n) :=
  rightAction D (toLeft .right n c) (turn D 0 (fundamentalLp D 0 ha))

def rightCost (ha : a ∈ D.inner) (c : Cl n) (u : OperatorWall D) :=
  cost D (u + background ha c)

def rightTarget (n : ℕ) (a x : Space (n+1)) (c : Cl n) :=
  -(rotate 0 (fundamental (n+1) 0 a x) * toLeft .right n c)

def rightMinimum (ha : a ∈ D.inner) (c : Cl n) :=
  sInf (rightCost ha c '' (H D : Set (OperatorWall D)))

def rightConstrained (ha : a ∈ D.inner) (hx : x ∈ D.inner) (c : Cl n) :=
  sInf (rightCost ha c '' {u ∈ H D | testAt D hx u = rightTarget n a x c})

lemma background_even (ha : a ∈ D.inner) (c : Cl n) :
    ∀ᵐ y ∂D.surfaceMeasure, background ha c y ∈ evenAlg (n+1) := by
  filter_upwards [action_ae D (toLeft .right n c) (turn D 0 (fundamentalLp D 0 ha)),
    turn_ae D 0 (fundamentalLp D 0 ha),fundamentalLp_even ha] with y hy hz hh
  rw [background,hy,hz,Function.comp_apply]
  exact (evenAlg _).mul_mem (rotate_even 0 hh) (to_even _ _)

lemma target_even (a x : W) (c : Cl n) : rightTarget n a x c ∈ evenAlg (n+1) :=
  (evenAlg _).neg_mem ((evenAlg _).mul_mem (rotate_even _ (fundamental_even a x)) (to_even _ _))

lemma residual_value (ha : a ∈ D.inner) (hx : x ∈ D.inner) (c : Cl n) :
    testAt D hx (-szegoProjection D (background ha c)) - rightTarget n a x c =
      toLeft .right n (c*rightKernel D ha x) := by
  let u := turn D 0 (fundamentalLp D 0 ha)
  have he : testAt D hx (szegoProjection D u) =
      rotate 0 (rightField D 0 (regularRightTrace D 0 ha) x) := by
    rw [test_project,rightField,rotate_twice,regularRightTrace,rightProjection,turn_twice]
    rfl
  rw [map_neg,background,project_right_action,test_action,he,rightTarget,toLeft_mul]
  rw [show toLeft .right n (rightKernel D ha x) = rotate 0 (garabedian D 0 ha x) by
    rw [toLeft,ContinuousLinearMap.comp_apply,rightKernel_encode ha hx]]
  rw [garabedian,map_sub,sub_mul]
  abel

lemma right_no_kernel (c : Cl n) :
    IsUnit c ↔ ∀ b : Cl n, b ≠ 0 → b*c ≠ 0 := by
  constructor
  · intro h b hn he
    exact hn (h.mul_left_inj.mp (he.trans (zero_mul _).symm))
  intro h
  have hi : Function.Injective (LinearMap.mulRight ℝ c) := by
    intro u v he
    by_contra hn
    exact h _ (sub_ne_zero.mpr hn) (by rw [sub_mul];exact sub_eq_zero.mpr he)
  obtain ⟨b,hb⟩ := LinearMap.surjective_of_injective hi 1
  exact (inverse_pair (reverse_inverse (show b*c=1 from hb))).1

end Para
end Szego.Geometry
