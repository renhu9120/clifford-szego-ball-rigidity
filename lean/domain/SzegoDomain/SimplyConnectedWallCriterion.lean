import SzegoDomain.SimplyConnectedWallFlux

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

def LogBranches (Ω : SmoothDomain 2) :=
  ∀ b ∉ closure Ω.inner, ∃ L : E → ℂ, ContinuousOn L Ω.inner ∧
    ∀ y ∈ Ω.inner, Complex.exp (L y) = point.symm y - point.symm b

lemma Orbit.log_flux (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner)
    (hl : LogBranches Ω) (ha : a ∈ Ω.inner) :
    ComponentFlux.value Ω (range γ) a = -sphereArea 2 := by
  refine h.inside_of_zero_outside hc ha ?_
  intro b hb
  obtain ⟨L,hL,he⟩ := hl b hb
  exact h.exterior_zero hb hL he

lemma Orbit.piece_union (h : Orbit Ω γ) {η : ℝ → E} (k : Orbit Ω η) :
    Piece Ω (range γ ∪ range η) := by
  refine ⟨union_subset h.piece.sub k.piece.sub,h.piece.compact.union k.piece.compact,?_⟩
  have he : Ω.boundary \ (range γ ∪ range η) =
      (Ω.boundary \ range γ) ∩ (Ω.boundary \ range η) := by
    ext y
    simp only [Set.mem_sdiff,mem_union,mem_inter_iff];tauto
  rw [he]
  exact h.piece.other.inter_right k.piece.other.isClosed

lemma Orbit.same_range (h : Orbit Ω γ) {η : ℝ → E} (k : Orbit Ω η)
    (hc : IsPreconnected Ω.inner) (hl : LogBranches Ω) :
    range γ = range η := by
  obtain ⟨a,ha⟩ := Ω.exists_neg
  have hu : a ∈ Ω.inner := ha
  by_contra hne
  have hd : Disjoint (range γ) (range η) := by
    refine disjoint_left.mpr fun y hy hz => hne ?_
    have hh := h.range_component 0
    have hk := k.range_component 0
    rw [hh,hk]
    exact (connectedComponentIn_eq (hh ▸ hy : y ∈ connectedComponentIn Ω.boundary (γ 0))).trans
      (connectedComponentIn_eq (hk ▸ hz : y ∈ connectedComponentIn Ω.boundary (η 0))).symm
  have he : ComponentFlux.value Ω (range γ ∪ range η) a =
      ComponentFlux.value Ω (range γ) a + ComponentFlux.value Ω (range η) a :=
    setIntegral_union hd k.piece.compact.measurableSet
      (whole_integrable Ω a).integrableOn (whole_integrable Ω a).integrableOn
  have hh := (h.piece_union k).possible hc hu
  rw [he,h.log_flux hc hl hu,k.log_flux hc hl hu] at hh
  have hσ := sphereArea_pos (by decide : 0 < 2)
  rcases hh with h|h <;> linarith

theorem Orbit.wall_of_logs (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner)
    (hl : LogBranches Ω) : range γ = Ω.boundary := by
  refine Subset.antisymm h.piece.sub ?_
  intro y hy
  obtain ⟨η,he,k⟩ := orbit_exists hy
  rw [h.same_range k hc hl]
  exact ⟨0,he⟩

theorem inner_logs_wall (hc : IsPreconnected Ω.inner) (hl : LogBranches Ω) :
    IsPreconnected Ω.boundary := by
  obtain ⟨p,hp⟩ := Ω.boundary_nonempty (by decide)
  obtain ⟨γ,_,h⟩ := orbit_exists hp
  rw [← h.wall_of_logs hc hl]
  exact isPreconnected_range h.continuous


end Szego.Geometry.Para.Plane.Flow
