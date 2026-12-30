import SzegoDomain.JointDensity
import SzegoDomain.PlaneProductsExact
import SzegoDomain.ComplexPlaneEstimate

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set
namespace Szego.Geometry.Para.Plane
variable {Ω : SmoothDomain 2} {p : Space 2} {hp : p ∈ Ω.inner}

/-- Separate the need for boundary nonvanishing from the interior
necessity obtained by angular uniqueness. -/
theorem both_iff (hb : ∀ y ∈ Ω.boundary, closed Ω hp y ≠ 0) :
    Both Ω hp ↔ ZeroFree hp := by
  refine ⟨fun h => ?_,fun h => h.fixed.1⟩
  obtain ⟨h₁,h₂⟩ := Products.both_nonvanishing h
  refine ⟨fun y hy => ?_,h₂⟩
  by_cases hi : y ∈ Ω.inner
  · rw [closed,Function.comp_apply,KS.closed_inner Ω hp hi]
    exact h₁ y hi
  exact hb y (by rw [← Ω.frontier_inner,Ω.isOpen_inner.frontier_eq];exact ⟨hy,hi⟩)

theorem first_iff (hb : ∀ y ∈ Ω.boundary, closed Ω hp y ≠ 0)
    (hr : ∀ x ∈ Ω.inner, x ≠ p → rightKernel Ω hp x ≠ 0) :
    First Ω hp ↔ ZeroFree hp := by
  refine ⟨fun h => ⟨fun y hy => ?_,hr⟩,fun h => h.first⟩
  by_cases hi : y ∈ Ω.inner
  · rw [closed,Function.comp_apply,KS.closed_inner Ω hp hi]
    exact Products.first_nonvanishing h y hi
  exact hb y (by rw [← Ω.frontier_inner,Ω.isOpen_inner.frontier_eq];exact ⟨hy,hi⟩)

end Szego.Geometry.Para.Plane
