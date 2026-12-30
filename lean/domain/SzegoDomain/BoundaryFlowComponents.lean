import SzegoDomain.BoundaryFlowPeriod

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

/-- The positively oriented arclength parametrization, with a free
choice of base point and of the half-open interval of representatives. -/
theorem parametrization (hp : p ∈ Ω.boundary) :
    ∃ (γ : ℝ → E) (T : ℝ), 0 < T ∧ γ 0 = p ∧ ContDiff ℝ ∞ γ ∧
      (∀ t, HasDerivAt γ (point (Complex.I * point.symm (Ω.normal (γ t)))) t) ∧
      (∀ t, ‖deriv γ t‖ = 1) ∧ Function.Periodic γ T ∧
      range γ = connectedComponentIn Ω.boundary p ∧
      ∀ a, BijOn γ (Ico a (a+T)) (connectedComponentIn Ω.boundary p) := by
  obtain ⟨γ,hγ,h⟩ := orbit_exists hp
  obtain ⟨T,ht,he,hi⟩ := h.positive_period
  have hr := h.range_component 0
  rw [hγ] at hr
  exact ⟨γ,T,ht,hγ,h.smooth,h.velocity,fun t => by
    rw [(h.velocity t).deriv,tangent_norm (h.wall t)],he,hr,fun a => hr ▸ hi a⟩

lemma relative_clopen (hp : p ∈ Ω.boundary) :
    IsClopen ((Subtype.val : Ω.boundary → E) ⁻¹' connectedComponentIn Ω.boundary p) := by
  obtain ⟨γ,hγ,h⟩ := orbit_exists hp
  rw [← hγ,← h.range_component 0]
  exact h.range_clopen

lemma component_clopen (p : Ω.boundary) : IsClopen (connectedComponent p) := by
  have he := relative_clopen p.property
  rwa [connectedComponentIn_eq_image p.property,
    preimage_image_eq _ Subtype.val_injective] at he

theorem finite_components (Ω : SmoothDomain 2) : Finite (ConnectedComponents Ω.boundary) := by
  let _ : CompactSpace Ω.boundary := isCompact_iff_compactSpace.mp Ω.isCompact_boundary
  obtain ⟨t,ht⟩ := (isCompact_univ (X := Ω.boundary)).elim_finite_subcover
    connectedComponent (fun p => (component_clopen p).2)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_connectedComponent⟩)
  refine Finite.of_surjective (fun x : t => ConnectedComponents.mk x.val) ?_
  intro C
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe C
  obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨⟨p,hp⟩,(ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq h)).trans hx⟩

theorem finite_components_in (Ω : SmoothDomain 2) :
    (connectedComponentIn Ω.boundary '' Ω.boundary).Finite := by
  let _ := finite_components Ω
  have h : (range (connectedComponent (α := Ω.boundary))).Finite := by
    let f : ConnectedComponents Ω.boundary → Ω.boundary :=
      Function.surjInv ConnectedComponents.surjective_coe
    apply (Set.finite_range (fun c => connectedComponent (f c))).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨ConnectedComponents.mk x,ConnectedComponents.coe_eq_coe.mp
      (Function.surjInv_eq ConnectedComponents.surjective_coe _)⟩
  apply (h.image (fun U => (Subtype.val : Ω.boundary → E) '' U)).subset
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,⟨⟨x,hx⟩,rfl⟩,(connectedComponentIn_eq_image hx).symm⟩


end Szego.Geometry.Para.Plane.Flow
