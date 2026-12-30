import SzegoDomain.LocalTraceData

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry
open Szego.Model KS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p : Space d}

namespace Para
open NT
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {Ω : SmoothDomain (n+1)} {a : Space (n+1)} {f g : Space (n+1) → Cl n}

namespace Local

variable {hd : 2 ≤ n+1} {ha : a ∈ Ω.inner}

def First (hd : 2 ≤ n+1) (ha : a ∈ Ω.inner) : Prop :=
  ∃ A : W → Cl n, inverseTrace Ω (leftBoundary Ω ha) A ∧
    ∀ φ : LocalData Ω, ∀ x ∈ Ω.inner, solvesLaplace (fun y => A y * leftSquare hd ha φ.val y) x

def Both (hd : 2 ≤ n+1) (ha : a ∈ Ω.inner) : Prop :=
  ∃ A B : W → Cl n, inverseTrace Ω (leftBoundary Ω ha) A ∧ inverseTrace Ω (rightBoundary Ω ha) B ∧
    ∀ φ : LocalData Ω, ∀ x ∈ Ω.inner, solvesLaplace (fun y =>
      A y * leftSquare hd ha φ.val y + conjugate (rightSquare hd ha φ.val y * B y)) x

def Separate (hd : 2 ≤ n+1) (ha : a ∈ Ω.inner) : Prop :=
  ∃ A B : W → Cl n, inverseTrace Ω (leftBoundary Ω ha) A ∧ inverseTrace Ω (rightBoundary Ω ha) B ∧
    ∀ φ : LocalData Ω, ∀ x ∈ Ω.inner,
      solvesLaplace (fun y => A y * leftSquare hd ha φ.val y) x ∧
      solvesLaplace (fun y => conjugate (rightSquare hd ha φ.val y * B y)) x

def InteriorInverse (hd : 2 ≤ n+1) (ha : a ∈ Ω.inner) : Prop :=
  boundaryUnits Ω ha ∧ (∀ x ∈ Ω.inner, IsUnit (kernel Ω ha x)) ∧
    (∀ x ∈ Ω.inner, solvesLaplace (Ring.inverse ∘ kernel Ω ha) x) ∧
    ∀ φ : LocalData Ω, MemLp (firstSquareTerm hd ha φ.val) 2 Ω.surfaceMeasure

def SideInterior (side : Side) (hd : 2 ≤ n+1) (ha : a ∈ Ω.inner) : Prop :=
  boundaryUnits Ω ha ∧ (∀ x ∈ Ω.inner, IsUnit (kernel Ω ha x)) ∧
    (∀ x ∈ Ω.inner, equation side (Ring.inverse ∘ kernel Ω ha) x) ∧
    ∀ φ : LocalData Ω, MemLp (firstSquareTerm hd ha φ.val) 2 Ω.surfaceMeasure

def Unweighted (hd : 2 ≤ n+1) (ha : a ∈ Ω.inner) : Prop :=
  boundaryUnits Ω ha ∧ ∀ φ : LocalData Ω,
    MemLp (firstSquareTerm hd ha φ.val) 2 Ω.surfaceMeasure ∧
    MemLp (secondSquareTerm hd ha φ.val) 2 Ω.surfaceMeasure ∧
    (∫ y, coefficientPair (firstSquareTerm hd ha φ.val y) (secondSquareTerm hd ha φ.val y)
      ∂Ω.surfaceMeasure) = 0

theorem first : Para.First Ω ha ↔ First hd ha :=
  exists_congr fun A => and_congr_right fun _ => local_tests hd ha
    (fun L _ _ _ => ∀ x ∈ Ω.inner, solvesLaplace (fun y => A y * L y) x)

theorem both : Para.Both Ω ha ↔ Both hd ha :=
  exists_congr fun A => exists_congr fun B => and_congr_right fun _ => and_congr_right fun _ =>
    local_tests hd ha (fun L R _ _ => ∀ x ∈ Ω.inner, solvesLaplace
      (fun y => A y * L y + conjugate (R y * B y)) x)

theorem separate : Para.Separate Ω ha ↔ Separate hd ha :=
  exists_congr fun A => exists_congr fun B => and_congr_right fun _ => and_congr_right fun _ =>
    local_tests hd ha (fun L R _ _ => ∀ x ∈ Ω.inner,
      solvesLaplace (fun y => A y * L y) x ∧ solvesLaplace (fun y => conjugate (R y * B y)) x)

theorem inverse : Para.InteriorInverse Ω ha ↔ InteriorInverse hd ha :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    local_tests hd ha (fun _ _ U _ => MemLp U 2 Ω.surfaceMeasure)

theorem side_inverse (s : Side) : Para.SideInterior s Ω ha ↔ SideInterior s hd ha :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    local_tests hd ha (fun _ _ U _ => MemLp U 2 Ω.surfaceMeasure)

theorem orthogonal : Para.Unweighted Ω ha ↔ Unweighted hd ha :=
  and_congr_right fun _ => local_tests hd ha (fun _ _ U W' =>
    MemLp U 2 Ω.surfaceMeasure ∧ MemLp W' 2 Ω.surfaceMeasure ∧
    (∫ y, coefficientPair (U y) (W' y) ∂Ω.surfaceMeasure) = 0)

theorem main (hn : 1 < n) (hc : IsPreconnected Ω.inner) (ha : a ∈ Ω.inner) :
    let hd : 2 ≤ n+1 := by omega
    let centred := ∃ R : ℝ, 0 < R ∧ Ω.inner = ball a R
    (First hd ha ↔ centred) ∧ (Both hd ha ↔ centred) ∧
    (LocalInverse Ω ha ↔ centred) ∧ (InteriorInverse hd ha ↔ centred) ∧
    (Unweighted hd ha ↔ centred) ∧ (Separate hd ha ↔ centred) ∧
    ∀ s, (SideLocal s Ω ha ↔ centred) ∧ (SideInterior s hd ha ↔ centred) := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,⟨_,_,_,_,_,h₆⟩,h₇⟩ := main_two hn hc ha
  exact ⟨first.symm.trans h₁,both.symm.trans h₂,h₃,inverse.symm.trans h₄,
    orthogonal.symm.trans h₅,separate.symm.trans h₆,fun s =>
      ⟨(h₇ s).1,(side_inverse s).symm.trans (h₇ s).2.1⟩⟩

theorem orthogonal_all (hn : 0 < n) (hc : IsPreconnected Ω.inner) (ha : a ∈ Ω.inner) :
    Unweighted (by omega) ha ↔ ∃ R : ℝ, 0 < R ∧ Ω.inner = ball a R :=
  orthogonal.symm.trans (unweighted_all hn hc ha)


end Local

end Para
end Szego.Geometry
