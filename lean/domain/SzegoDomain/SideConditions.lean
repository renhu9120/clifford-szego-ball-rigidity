import SzegoDomain.InverseSides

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

def SideLocal (side : Side) (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  (∀ x ∈ closure D.inner, IsUnit (closed D ha x)) ∧
    ∃ p ∈ D.inner, ∀ᶠ x in 𝓝 p, equation side (Ring.inverse ∘ kernel D ha) x

def SideInterior (side : Side) (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  boundaryUnits D ha ∧ (∀ x ∈ D.inner, IsUnit (kernel D ha x)) ∧
    (∀ x ∈ D.inner, equation side (Ring.inverse ∘ kernel D ha) x) ∧
    ∀ φ : Data n, MemLp (firstTerm D ha φ) 2 D.surfaceMeasure

def SideSquare (side : Side) (hd : 2 ≤ n+1) (ha : a ∈ D.inner) :=
  boundaryUnits D ha ∧ (∀ x ∈ D.inner, IsUnit (kernel D ha x)) ∧
    (∀ x ∈ D.inner, equation side (Ring.inverse ∘ kernel D ha) x) ∧
    ∀ φ : SquareData D, MemLp (firstSquareTerm hd ha φ) 2 D.surfaceMeasure

lemma inverse_c2 (ha : a ∈ D.inner) {x : W} (hx : x ∈ D.inner)
    (hu : IsUnit (kernel D ha x)) :
    ContDiffAt ℝ 2 (Ring.inverse ∘ kernel D ha) x := by
  have hs : ContDiffAt ℝ 2 (kernel D ha) x :=
    (decode n).contDiff.contDiffAt.comp x (szego_analytic D ha x hx).contDiffAt
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hI := contDiffAt_ringInverse ℝ (n := 2) hu.unit
  rw [hu.unit_spec] at hI
  exact hI.comp x hs

lemma centre_equations (side : Side) (hd : 2 ≤ n+1) (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    ∀ x ∈ D.inner, equation side (Ring.inverse ∘ kernel D ha) x := by
  obtain ⟨c,_,_,hi⟩ := kernel_centre D hd ha hr he
  intro x hx
  have eq : Ring.inverse ∘ kernel D ha =ᶠ[𝓝 x] (fun _ => Ring.inverse (c • (1 : Cl n))) :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => congrArg Ring.inverse (hi y hy)
  cases side <;> simp only [equation,leftD,rightD,pd,eq.fderiv_eq,fderiv_const_apply,zero_apply,
    mul_zero,zero_mul,Finset.sum_const_zero]

lemma SideLocal.harmonic {side : Side} {ha : a ∈ D.inner} (h : SideLocal side D ha) :
    LocalInverse D ha := by
  obtain ⟨hu,p,hp,he⟩ := h
  refine ⟨hu,p,hp,?_⟩
  filter_upwards [D.isOpen_inner.mem_nhds hp,he.eventually_nhds] with x hx hh
  have hi := hu x (subset_closure hx)
  rw [closed_eq D ha hx] at hi
  exact (equation_harmonic side (inverse_c2 ha hx hi) hh).2

lemma SideInterior.harmonic {side : Side} {ha : a ∈ D.inner} (h : SideInterior side D ha) :
    InteriorInverse D ha := by
  refine ⟨h.1,h.2.1,fun x hx => ?_,h.2.2.2⟩
  exact equation_harmonic side (inverse_c2 ha hx (h.2.1 x hx))
    (eventually_of_mem (D.isOpen_inner.mem_nhds hx) h.2.2.1)

theorem side_conditions (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) (side : Side) :
    let hd : 2 ≤ n+1 := by omega
    let centred := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
    (SideLocal side D ha ↔ centred) ∧ (SideInterior side D ha ↔ centred) ∧
      (SideSquare side hd ha ↔ centred) := by
  intro hd centred
  have h4 := local_inverse_iff D hn hc ha
  have h5 : SideInterior side D ha ↔ centred := by
    refine ⟨fun h => interior_inverse_ball D hn h.harmonic,?_⟩
    rintro ⟨R,hr,he⟩
    have hi := centre_interior D hd ha hr he
    exact ⟨hi.1,hi.2.1,centre_equations side hd ha hr he,hi.2.2.2⟩
  refine ⟨⟨fun h => h4.mp h.harmonic,?_⟩,h5,⟨?_,?_⟩⟩
  · rintro ⟨R,hr,he⟩
    exact ⟨(h4.mpr ⟨R,hr,he⟩).1,a,ha,eventually_of_mem (D.isOpen_inner.mem_nhds ha)
      (centre_equations side hd ha hr he)⟩
  · intro h
    refine h5.mp ⟨h.1,h.2.1,h.2.2.1,fun φ => ?_⟩
    rw [← (smooth_boundary_eq hd ha φ).1]
    exact h.2.2.2 _
  · rintro ⟨R,hr,he⟩
    have hi := h5.mpr ⟨R,hr,he⟩
    exact ⟨hi.1,hi.2.1,hi.2.2.1,fun φ => ((centre_square_orthogonal D hd ha hr he).2 φ).1⟩

end Para
end Szego.Geometry
