import SzegoDomain.SquareAssertions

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

variable {hd : 2 ≤ n+1} {ha : a ∈ D.inner}

lemma SquareFirst.smooth (h : SquareFirst hd ha) : First D ha := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨A,hA,fun φ x hx => ?_⟩
  have hs := he (includeSmooth D φ) x hx
  rw [smooth_left_eq] at hs
  exact hs

lemma SquareBoth.smooth (h : SquareBoth hd ha) : Both D ha := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  refine ⟨A,B,hA,hB,fun φ x hx => ?_⟩
  have hs := he (includeSmooth D φ) x hx
  rw [smooth_left_eq,smooth_right_eq] at hs
  exact hs

lemma SquareInterior.smooth (h : SquareInterior hd ha) : InteriorInverse D ha := by
  refine ⟨h.1,h.2.1,h.2.2.1,fun φ => ?_⟩
  rw [← (smooth_boundary_eq hd ha φ).1]
  exact h.2.2.2 _

lemma SquareOrthogonal.smooth (h : SquareOrthogonal hd ha) : Unweighted D ha := by
  refine ⟨h.1,fun φ => ?_⟩
  obtain ⟨h1,h2⟩ := smooth_boundary_eq hd ha φ
  rw [← h1,← h2]
  exact h.2 _

def Separate (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) : Prop :=
  ∃ A B : W → Cl n, inverseTrace D (leftBoundary D ha) A ∧ inverseTrace D (rightBoundary D ha) B ∧
    ∀ φ : Data n, ∀ x ∈ D.inner,
      solvesLaplace (fun y => A y * leftInput D ha φ y) x ∧
      solvesLaplace (fun y => conjugate (rightInput D ha φ y * B y)) x

lemma SquareSeparate.smooth (h : SquareSeparate hd ha) : Separate D ha := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  refine ⟨A,B,hA,hB,fun φ x hx => ?_⟩
  have hs := he (includeSmooth D φ) x hx
  rw [smooth_left_eq,smooth_right_eq] at hs
  exact hs

lemma Separate.first (h : Separate D ha) : First D ha := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  exact ⟨A,hA,fun φ x hx => (he φ x hx).1⟩

theorem square_conditions (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    let hd : 2 ≤ n+1 := by omega
    let centred := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
    (SquareFirst hd ha ↔ centred) ∧ (SquareBoth hd ha ↔ centred) ∧
    (SquareInterior hd ha ↔ centred) ∧ (SquareOrthogonal hd ha ↔ centred) ∧
    (SquareSeparate hd ha ↔ centred) ∧ (Separate D ha ↔ centred) := by
  intro hd centred
  obtain ⟨h2,h3,_,h5,h6⟩ := six_conditions D hn hc ha
  have hs : centred → SquareSeparate hd ha := by
    rintro ⟨R,hr,he⟩
    exact centre_square_separate hd ha hr he
  have ho : centred → SquareOrthogonal hd ha := by
    rintro ⟨R,hr,he⟩
    exact centre_square_orthogonal D hd ha hr he
  refine ⟨⟨fun h => h2.mp h.smooth,fun h => (hs h).first⟩,
    ⟨fun h => h3.mp h.smooth,fun h => (hs h).both⟩,
    ⟨fun h => h5.mp h.smooth,?_⟩,⟨fun h => h6.mp h.smooth,ho⟩,
    ⟨fun h => h2.mp h.first.smooth,hs⟩,⟨fun h => h2.mp h.first,fun h => (hs h).smooth⟩⟩
  intro h
  have hi := h5.mpr h
  exact ⟨hi.1,hi.2.1,hi.2.2.1,fun φ => ((ho h).2 φ).1⟩

end Para
end Szego.Geometry
