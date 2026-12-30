import SzegoDomain.UnitHarmonic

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

/-- Necessary conditions on a counterexample. No existence or impossibility
of such a domain is asserted here. -/
theorem open_consequences (hn : 1 < n) (ha : a ∈ D.inner) (s : Side)
    (hi : ∀ x ∈ D.inner, IsUnit (kernel D ha x))
    (he : ∀ x ∈ D.inner, equation s (Ring.inverse ∘ kernel D ha) x)
    (hb : ¬∃ R : ℝ, 0 < R ∧ D.inner = ball a R) :
    (boundaryUnits D ha ∧ ∃ φ : Data n,
      ¬ MemLp (firstTerm D ha φ) 2 D.surfaceMeasure ∧
      ¬ MemLp (secondTerm D ha φ) 2 D.surfaceMeasure) ∧
    ¬ NoFlat D ha ∧
    ∀ q : Model.Spin (n+1), q ≠ 0 → ∀ m : ℕ,
      ¬ GrowthNear D (fun y => Ring.inverse (szegoKernel D ha y) q) m := by
  have h : OpenHarmonic D ha :=
    ⟨hi,fun x hx => equation_harmonic s (inverse_c2 ha hx (hi x hx))
      (eventually_of_mem (D.isOpen_inner.mem_nhds hx) he)⟩
  refine ⟨bad_datum D hn ha h hb,fun h₀ => hb ((flat_growth D hn ha h).2.mp h₀),?_⟩
  intro q hq m hm
  let L := ContinuousLinearMap.apply ℝ (Model.Spin (n+1)) q
  let G := Ring.inverse ∘ szegoKernel D ha
  have hv := h.lift
  refine hb (one_column D (by omega) ha (U := L ∘ G) hq
    (fun y hy => L.contDiff.contDiffAt.comp y (hv.2 y hy).1) ?_ ?_ hm)
  · intro y hy
    unfold G
    rw [lap_map L (hv.2 y hy).1,(hv.2 y hy).2,map_zero]
  · intro y hy
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hv.1 y hy)) q


end Para
end Szego.Geometry
