import SzegoDomain.UnweightedRigidity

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

/-- The current implications in the real Clifford trace model. The
regular closed-domain condition explicitly includes a C² representative.
No converse to the final implication is asserted here. -/
theorem current_main (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    let centred := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
    (First D ha ↔ centred) ∧ (Both D ha ↔ centred) ∧ (ClosedInverse D ha ↔ centred) ∧
    (Unweighted D ha ↔ centred) ∧ (centred → InteriorInverse D ha) :=
  ⟨(representations D hn hc ha).1,(representations D hn hc ha).2,closed_iff D hn hc ha,
    unweighted_iff D hn hc ha,(main_directions D hn hc ha).2.2.2.1⟩

/-- If (v) holds, local inverse harmonicity is already available.
The remaining converse is equivalent to producing a regular representative
with no boundary failure of invertibility in that situation. -/
theorem interior_bridge (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner)
    (h : InteriorInverse D ha) :
    (∃ R : ℝ, 0 < R ∧ D.inner = ball a R) ↔
    ∃ F : W → Cl n, (∀ x ∈ closure D.inner, ContDiffAt ℝ 2 F x) ∧
      EqOn F (kernel D ha) D.inner ∧ (F =ᶠ[ae D.surfaceMeasure] leftBoundary D ha) ∧
      ∀ x ∈ frontier D.inner, IsUnit (F x) := by
  rw [← closed_iff D hn hc ha]
  constructor
  · rintro ⟨F,hs,he,ht,hi,_⟩
    exact ⟨F,hs,he,ht,fun _ hx => hi _ (frontier_subset_closure hx)⟩
  · rintro ⟨F,hs,he,ht,hi⟩
    refine ⟨F,hs,he,ht,?_,a,ha,?_⟩
    · intro x hx
      by_cases h0 : x ∈ D.inner
      · rw [he h0]
        exact h.2.1 x h0
      exact hi x (by rw [D.isOpen_inner.frontier_eq];exact ⟨hx,h0⟩)
    · filter_upwards [D.isOpen_inner.mem_nhds ha] with x hx
      have eq : Ring.inverse ∘ F =ᶠ[𝓝 x] Ring.inverse ∘ kernel D ha :=
        eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => congrArg Ring.inverse (he hy)
      exact (lap_congr eq).trans (h.2.2.1 x hx).2

end Para
end Szego.Geometry
