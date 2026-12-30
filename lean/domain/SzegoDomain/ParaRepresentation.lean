import SzegoDomain.ParaLimits

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

/-- Condition (ii) for the negative definite real Clifford algebra. -/
def First (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) : Prop :=
  ∃ A : W → Cl n, inverseTrace D (leftBoundary D ha) A ∧
    ∀ φ : Data n, ∀ x ∈ D.inner, solvesLaplace (fun y => A y * leftInput D ha φ y) x

/-- Condition (iii), with the product in the second summand in the
order used in the original right projection formula. -/
def Both (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) : Prop :=
  ∃ A B : W → Cl n, inverseTrace D (leftBoundary D ha) A ∧ inverseTrace D (rightBoundary D ha) B ∧
    ∀ φ : Data n, ∀ x ∈ D.inner, solvesLaplace
      (fun y => A y * leftInput D ha φ y + conjugate (rightInput D ha φ y * B y)) x

theorem first_transfer (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :
    First D ha ↔ evenFirst D ha := by
  have ht := trace_even D (Nat.succ_pos _) ha
  constructor
  · rintro ⟨A,hA,h⟩
    refine ⟨encode n ∘ A,fun _ _ => represent_even _,lift_trace D ht hA,?_⟩
    intro φ hφ x hx
    refine (solves_transfer ?_).mp (h (fromData φ) x hx)
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    rw [Function.comp_apply,encode_mul,lift_left D ha hφ hy,Function.comp_apply]
  · rintro ⟨A,he,hA,h⟩
    refine ⟨decode n ∘ A,lower_trace D ht hA,?_⟩
    intro φ x hx
    refine (solves_transfer ?_).mpr (h _ (asData_even D φ) x hx)
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    rw [Function.comp_apply,encode_mul,Function.comp_apply,encode_of_mem (he y hy),encode_left D ha φ hy]

theorem sum_transfer (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :
    Both D ha ↔ evenSum D 0 ha := by
  have ht := trace_even D (Nat.succ_pos _) ha
  have ht' := right_even D ha
  constructor
  · rintro ⟨A,B,hA,hB,h⟩
    refine ⟨encode n ∘ A,encode n ∘ B,fun _ _ => ⟨represent_even _,represent_even _⟩,
      lift_trace D ht hA,lift_trace D ht' hB,?_⟩
    intro φ hφ x hx
    refine (solves_transfer ?_).mp (h (fromData φ) x hx)
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    simp only [Function.comp_apply,map_add,encode_mul,encode_bar,lift_left D ha hφ hy,
      lift_right D ha hφ hy]
  · rintro ⟨A,B,he,hA,hB,h⟩
    refine ⟨decode n ∘ A,decode n ∘ B,lower_trace D ht hA,lower_trace D ht' hB,?_⟩
    intro φ x hx
    refine (solves_transfer ?_).mpr (h _ (asData_even D φ) x hx)
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    simp only [Function.comp_apply,map_add,encode_mul,encode_bar,encode_left D ha φ hy,
      encode_right D ha φ hy,encode_of_mem (he y hy).1,encode_of_mem (he y hy).2]

/-- Main theorem (i), (ii), (iii) in the regular-trace closure model.
No auxiliary analytic assumptions on the reproducing kernel are used. -/
theorem representations (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    (First D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R) ∧
    (Both D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R) :=
  ⟨(first_transfer D ha).trans (even_first_iff_ball D hn hc ha),
    (sum_transfer D ha).trans (even_sum_iff_ball D hn hc ha)⟩

end Para
end Szego.Geometry
