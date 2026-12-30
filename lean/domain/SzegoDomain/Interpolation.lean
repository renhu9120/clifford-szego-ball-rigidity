import SzegoDomain.RightMinimum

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

theorem right_variation (ha : a ∈ D.inner) (hx : x ∈ D.inner) (c : Cl n) :
    let w := -szegoProjection D (background ha c)
    w ∈ H D ∧ rightMinimum ha c = rightCost ha c w ∧
    (∃ v ∈ H D, testAt D hx v = rightTarget n a x c ∧ rightConstrained ha hx c = rightCost ha c v) ∧
    (rightMinimum ha c < rightConstrained ha hx c ↔ c*rightKernel D ha x ≠ 0) := by
  intro w
  obtain ⟨hw,hh⟩ := residual_minimum (Nat.succ_pos _) _ (background_even ha c)
  have h1 : rightMinimum ha c = rightCost ha c w :=
    (least_image (S := (H D : Set (OperatorWall D))) (v := w) hw (f := rightCost ha c)
      (fun u hu => (hh u hu).1)).csInf_eq
  have h₀ : {u ∈ H D | testAt D hx u = rightTarget n a x c}.Nonempty := by
    obtain ⟨u,hu,he⟩ := wall_const D (decode n (rightTarget n a x c))
    exact ⟨u,hu,(he x hx).trans (encode_of_mem (target_even a x c))⟩
  obtain ⟨hc,hcv⟩ := slice_closed D (Nat.succ_pos _) hx (rightTarget n a x c)
  obtain ⟨v,hv,hmin⟩ := minimum hc hcv h₀ (background ha c)
  have h2 : rightConstrained ha hx c = rightCost ha c v :=
    (least_image hv (f := rightCost ha c) hmin).csInf_eq
  refine ⟨hw,h1,⟨v,hv.1,hv.2,h2⟩,?_⟩
  have ht := strict_interpolation (p := fun u => testAt D hx u = rightTarget n a x c)
    (S := (H D : Set (OperatorWall D))) (cost := rightCost ha c)
    (u := w) hw hv.1 hv.2 (fun u hu => (hh u hu).1) (fun u hu => (hh u hu).2)
    (fun u hu hz => hmin u ⟨hu,hz⟩)
  rw [h1,h2,ht,← sub_eq_zero]
  unfold w
  rw [residual_value ha hx]
  exact not_congr (map_eq_zero_iff _ (toLeft_injective .right))

theorem right_interpolation (ha : a ∈ D.inner) (hx : x ∈ D.inner) :
    IsUnit (rightKernel D ha x) ↔
      ∀ c : Cl n, c ≠ 0 → rightMinimum ha c < rightConstrained ha hx c := by
  simp_rw [fun c => (right_variation ha hx c).2.2.2]
  exact right_no_kernel _

theorem interpolation (hn : 0 < n) (ha : a ∈ D.inner) (hx : x ∈ D.inner) (hne : a ≠ x) :
    IsUnit (kernel D ha x) ∧ IsUnit (rightKernel D ha x) ↔
      ∀ c : Cl n, c ≠ 0 → leftMinimum ha c < leftConstrained ha hx c ∧
        rightMinimum ha c < rightConstrained ha hx c := by
  rw [left_interpolation hn ha hx hne,right_interpolation ha hx]
  constructor
  · exact fun h c hc => ⟨h.1 c hc,h.2 c hc⟩
  · exact fun h => ⟨fun c hc => (h c hc).1,fun c hc => (h c hc).2⟩

end Para
end Szego.Geometry
