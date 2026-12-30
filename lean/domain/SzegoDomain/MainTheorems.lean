import SzegoDomain.CliffordSwitchOrthogonal
import SzegoDomain.BoundaryUnits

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

/-- A single access point for the smooth-data theorem, all-square-integrable
variants and the two choices of side. -/
theorem main_two (hn : 1 < n) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner) :
    let hd : 2 ≤ n+1 := by omega
    let ballAtPole := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
    ((First D ha ↔ ballAtPole) ∧ (Both D ha ↔ ballAtPole) ∧
      (LocalInverse D ha ↔ ballAtPole) ∧ (InteriorInverse D ha ↔ ballAtPole) ∧
      (Unweighted D ha ↔ ballAtPole)) ∧
    ((SquareFirst hd ha ↔ ballAtPole) ∧ (SquareBoth hd ha ↔ ballAtPole) ∧
      (SquareInterior hd ha ↔ ballAtPole) ∧ (SquareOrthogonal hd ha ↔ ballAtPole) ∧
      (SquareSeparate hd ha ↔ ballAtPole) ∧ (Separate D ha ↔ ballAtPole)) ∧
    ∀ side, (SideLocal side D ha ↔ ballAtPole) ∧
      (SideInterior side D ha ↔ ballAtPole) ∧ (SideSquare side hd ha ↔ ballAtPole) :=
  ⟨six_conditions D hn hc ha,square_conditions D hn hc ha,side_conditions D hn hc ha⟩

theorem unweighted_all (hn : 0 < n) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner) :
    Unweighted D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  by_cases h : n = 1
  · subst n
    exact Plane.unweighted_disc hc ha
  exact unweighted_iff D (by omega) hc ha

theorem admissible_pole (hn : 1 < n) (hc : IsPreconnected D.inner) :
    (∃ a, ∃ ha : a ∈ D.inner, Both D ha) ↔ ∃ a R, 0 < R ∧ D.inner = ball a R := by
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(representations D hn hc hp).2.mp he⟩
  · rintro ⟨p,R,hr,he⟩
    have hp : p ∈ D.inner := by rw [he];exact mem_ball_self hr
    exact ⟨p,hp,(representations D hn hc hp).2.mpr ⟨R,hr,he⟩⟩

theorem unique_pole (hn : 1 < n) (hc : IsPreconnected D.inner)
    {b : W} {ha : a ∈ D.inner} {hb : b ∈ D.inner} (h₁ : First D ha) (h₂ : Both D hb) : a = b := by
  obtain ⟨R,hr,he⟩ := (representations D hn hc hb).2.mp h₂
  apply (ball_local_inverse hn hr he ha).mp
  obtain ⟨T,ht,hf⟩ := (representations D hn hc ha).1.mp h₁
  obtain ⟨_,hu,hh,_⟩ := centre_interior D (by omega) ha ht hf
  exact ⟨a,ha,eventually_of_mem (D.isOpen_inner.mem_nhds ha) fun x hx => ⟨hu x hx,hh x hx⟩⟩

theorem local_pole (hd : n+1 = 3 ∨ n+1 = 4) (hc : IsPreconnected D.inner) (s : Side) :
    (∃ a, ∃ ha : a ∈ D.inner, LocalEquation s D ha) ↔ ∃ a R, 0 < R ∧ D.inner = ball a R := by
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,(low_sides D hd hc hp s).mp he⟩
  · rintro ⟨p,R,hr,he⟩
    have hp : p ∈ D.inner := by rw [he];exact mem_ball_self hr
    exact ⟨p,hp,(low_sides D hd hc hp s).mpr ⟨R,hr,he⟩⟩

theorem fixed_solution (hn : 1 < n) (hc : IsPreconnected D.inner)
    (ha : a ∈ D.inner) {A B : W → Cl n} (h : Admissible D ha A B)
    {r : ℝ} (hr : 1 < r) :
    let hd : 2 ≤ n+1 := by omega
    (∃ R : ℝ, 0 < R ∧ D.inner = ball a R ∧
      (∀ x ∈ D.inner, A x = D.surfaceMeasure.real univ • (1 : Cl n)) ∧
      (∀ x ∈ D.inner, B x = (D.surfaceMeasure.real univ/R) • paraElement (x-a))) ∧
    (∀ u : SquareData D, DirichletSolution D r u.val (fixedField hd ha A B u) ∧
      ∀ G, DirichletSolution D r u.val G → EqOn G (fixedField hd ha A B u) D.inner) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : SquareData D,
      maximalNorm D r (fun x => A x * leftSquare hd ha φ x) +
      maximalNorm D r (fun x => conjugate (rightSquare hd ha φ x * B x)) ≤ C * dataNorm D φ :=
  ⟨fixed_formula hn hc ha h,fun u => fixed_dirichlet hn hc ha h u hr,
    dirichlet_estimate hn hc ha h hr⟩


end Para
end Szego.Geometry
