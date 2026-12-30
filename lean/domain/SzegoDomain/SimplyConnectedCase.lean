import SzegoDomain.SimplyConnectedWall
import SzegoDomain.CliffordReproduction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

open ComponentFlux Para

theorem simply_connected_case (hc : SimplyConnectedSpace D.inner) (hp : p ∈ D.inner) :
    First D hp ∧ Both D hp ∧ ZeroFree hp ∧
      ∀ u : SquareData D, ∀ r : ℝ, 1 < r →
      ∃ F : V → Cl 1, DirichletSolution D r u.val F ∧
        EqOn F (fixedField (by decide) hp (leftInv hp) (rightInv hp) u) D.inner ∧
        ∀ G, DirichletSolution D r u.val G → EqOn G F D.inner := by
  have hi := (show IsSimplyConnected D.inner from hc).isPathConnected.isConnected.isPreconnected
  have hu := Flow.simply_connected_wall (Ω := D) hc
  have hz := (zero_free hi hp).mpr (one_wall.mpr hu)
  exact ⟨hz.first,hz.fixed.1,hz,fun u r hr =>
    ⟨_,hz.dirichlet u hr,fun _ _ => rfl,fun _ hg => hz.unique_solution u hr hg⟩⟩


end Szego.Geometry.Counting
