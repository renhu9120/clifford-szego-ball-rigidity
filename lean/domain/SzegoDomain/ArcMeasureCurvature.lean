import SzegoDomain.ArcMeasureExact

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

theorem Orbit.curvature_flux (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner)
    (hT : 0 < T) (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T)) (ha : a ∈ Ω.inner) :
    (∫ x in range γ, curvature Ω x ∂Ω.surfaceMeasure) =
      -2 * ComponentFlux.value Ω (range γ) a - 2*Real.pi := by
  have he := h.change hc hT hp hi (curvature Ω)
  have hv := h.change hc hT hp hi (fun x => flux Ω.normal (γ 0) x 2)
  rw [← he,turning h hT hp hi,hv]
  have hw := h.piece.half hc ha (mem_range_self 0)
  rw [sphere_two] at hw
  unfold ComponentFlux.value at hw ⊢
  linarith

theorem Orbit.curvature_values (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner)
    (hT : 0 < T) (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T)) :
    (∫ s in (0:ℝ)..T, curvature Ω (γ s)) =
      (∫ x in range γ, curvature Ω x ∂Ω.surfaceMeasure) ∧
    ((∫ x in range γ, curvature Ω x ∂Ω.surfaceMeasure) = 2*Real.pi ∨
     (∫ x in range γ, curvature Ω x ∂Ω.surfaceMeasure) = -(2*Real.pi)) := by
  obtain ⟨a,ha⟩ := Ω.exists_neg
  have h₀ : a ∈ Ω.inner := ha
  refine ⟨h.change hc hT hp hi _,?_⟩
  rw [h.curvature_flux hc hT hp hi h₀]
  rcases h.piece.possible hc h₀ with hz|hz
  · right;rw [hz];ring
  · left;rw [hz,sphere_two];ring

theorem Orbit.curvature_period (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner)
    (hT : 0 < T) (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T)) :
    (∫ s in (0:ℝ)..T, curvature Ω (γ s)) = 2*Real.pi ∨
      (∫ s in (0:ℝ)..T, curvature Ω (γ s)) = -(2*Real.pi) := by
  obtain ⟨he,hw⟩ := h.curvature_values hc hT hp hi
  rw [he]
  exact hw

theorem component_curvature (hc : IsPreconnected Ω.inner) (hp : p ∈ Ω.boundary)
    (ha : a ∈ Ω.inner) :
    (∫ x in connectedComponentIn Ω.boundary p, curvature Ω x ∂Ω.surfaceMeasure) =
      -2 * ComponentFlux.value Ω (connectedComponentIn Ω.boundary p) a - 2*Real.pi := by
  obtain ⟨γ,he,h⟩ := orbit_exists hp
  obtain ⟨T,hT,hp',hi⟩ := h.positive_period
  have hv := h.range_component 0
  rw [he] at hv
  rw [← hv]
  exact h.curvature_flux hc hT hp' (by simpa only [zero_add] using (hi 0).injOn) ha


end Szego.Geometry.Para.Plane.Flow
