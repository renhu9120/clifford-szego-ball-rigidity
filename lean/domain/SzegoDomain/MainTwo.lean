import SzegoDomain.LocalDomainInvariant
import SzegoDomain.LocalTraceMain
import SzegoDomain.PositiveDeterminantLog
import SzegoDomain.BallFormula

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

open NT Variation
variable {φ F : Space (n+1) → Cl n}

namespace MainTwo
open LocalDomain

/-- Theorem 3.1 with local smooth traces and the L² and side variants.
The scalar d in the paper is n+1. -/
def Classification (hd : 2 ≤ n+1) (ha : a ∈ D.inner) :=
  let centre := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
  (Local.First hd ha ↔ centre) ∧
  (Local.Both hd ha ↔ centre) ∧
  (LocalInverse D ha ↔ centre) ∧
  (Local.InteriorInverse hd ha ↔ centre) ∧
  (Local.Unweighted hd ha ↔ centre) ∧
  (Local.Separate hd ha ↔ centre) ∧
  (SquareFirst hd ha ↔ centre) ∧
  (SquareBoth hd ha ↔ centre) ∧
  (SquareInterior hd ha ↔ centre) ∧
  (SquareOrthogonal hd ha ↔ centre) ∧
  (SquareSeparate hd ha ↔ centre) ∧
  ∀ s, (SideLocal s D ha ↔ centre) ∧
    (Local.SideInterior s hd ha ↔ centre) ∧ (SideSquare s hd ha ↔ centre)

theorem classification (hn : 1 < n) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner) :
    Classification (by omega) ha := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := Local.main hn hc ha
  obtain ⟨_,⟨s₁,s₂,s₃,s₄,s₅,_⟩,hs⟩ := main_two hn hc ha
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,s₁,s₂,s₃,s₄,s₅,fun s =>
    ⟨(he s).1,(he s).2,(hs s).2.2⟩⟩

/-- Start with a bounded connected open set having only local smooth
defining functions. The formula holds for every realization and pole. -/
theorem bounded_open {U : Set W} (hn : 1 < n) (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hc : IsConnected U) (hl : LocalBoundary U) :
    (∃ D : SmoothDomain (n+1), D.inner = U) ∧
    ∀ D : SmoothDomain (n+1), D.inner = U →
      (D.boundary = frontier U) ∧
      (∀ P : SmoothDomain (n+1), P.inner = U →
        EqOn D.normal P.normal D.boundary ∧ D.surfaceMeasure = P.surfaceMeasure) ∧
      ∀ a, ∀ ha : a ∈ D.inner, Classification (by omega) ha := by
  refine ⟨realization ho hb hc.nonempty hl,fun D he => ?_⟩
  have hi : IsPreconnected D.inner := he.symm ▸ hc.isPreconnected
  exact ⟨by rw [← he,D.frontier_inner],fun _ h => (invariant (he.trans h.symm)).2,
    fun _ ha => classification hn hi ha⟩

theorem plane {Ω : SmoothDomain 2} (hc : IsPreconnected Ω.inner)
    {p : Space 2} (hp : p ∈ Ω.inner) :
    (Local.First (by decide) hp ↔ IsPreconnected Ω.boundary) ∧
    (Local.Both (by decide) hp ↔ IsPreconnected Ω.boundary) ∧
    (Local.Unweighted (by decide) hp ↔ ∃ R : ℝ, 0 < R ∧ Ω.inner = ball p R) := by
  obtain ⟨hl,hr⟩ := Counting.fixed_iff hc hp
  exact ⟨Local.first.symm.trans (hl.trans Counting.one_wall),
    Local.both.symm.trans (hr.trans Counting.one_wall),Local.orthogonal_all (by decide) hc hp⟩

/-- Interior inverse equations. The collar conclusion holds without connectedness. -/
theorem interior_equations (hn : 1 < n) (hc : IsPreconnected D.inner) :
    ((n+1=3 ∨ n+1=4) → ∀ a, ∀ ha : a ∈ D.inner, ∀ s,
      LocalEquation s D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, ∀ ha : a ∈ D.inner, infDist a D.boundary < δ →
      IsUnit (kernel D ha a) ∧ ¬solvesLaplace (Ring.inverse ∘ kernel D ha) a ∧
      ∀ side : Side, ¬∀ᶠ x in 𝓝 a, equation side (Ring.inverse ∘ kernel D ha) x :=
  ⟨fun hd _ ha s => low_sides D hd hc ha s,collar_exclusion D hn⟩


end MainTwo

end Para
end Szego.Geometry
