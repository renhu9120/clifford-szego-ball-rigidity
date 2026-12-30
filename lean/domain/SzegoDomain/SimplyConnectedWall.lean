import SzegoDomain.SimplyConnectedWallCriterion
import Mathlib.Analysis.Complex.BranchLogRoot

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


open Turning
variable {a : Space 2}

variable {b : Space 2}
lemma log_branches (hc : SimplyConnectedSpace Ω.inner) : LogBranches Ω := by
  intro b hb
  let g (y : E) := point.symm y - point.symm b
  have hg : Continuous g := point.symm.continuous.sub continuous_const
  have hn : 0 ∉ g '' Ω.inner := by
    rintro ⟨y,hy,he⟩
    have hh : y = b := point.symm.injective (sub_eq_zero.mp he)
    exact hb (hh ▸ subset_closure hy)
  obtain ⟨L,hL,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (show IsSimplyConnected Ω.inner from hc) Ω.isOpen_inner hg.continuousOn hn
  exact ⟨L,hL,fun _ hy => he hy⟩

theorem simply_connected_wall (hc : SimplyConnectedSpace Ω.inner) :
    IsPreconnected Ω.boundary :=
  inner_logs_wall ((show IsSimplyConnected Ω.inner from hc).isPathConnected.isConnected.isPreconnected) (log_branches hc)

theorem simply_connected_complex_wall (hc : IsSimplyConnected (domain Ω)) :
    IsPreconnected Ω.boundary := by
  have hu : IsSimplyConnected Ω.inner :=
    (point.toHomeomorph.isSimplyConnected_preimage (s := Ω.inner)).mp hc
  exact simply_connected_wall hu.simplyConnectedSpace


end Szego.Geometry.Para.Plane.Flow
