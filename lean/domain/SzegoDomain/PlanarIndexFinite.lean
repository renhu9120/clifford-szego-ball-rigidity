import Mathlib.Analysis.Analytic.Order
import SzegoDomain.PlanarIndexDensity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

variable {f g : Space 2 → ℝ}

structure Counted (Ω : SmoothDomain 2) (H : E → ℂ) : Prop where
  connected : IsPreconnected Ω.inner
  regular : ContDiffOn ℝ ∞ H (closure Ω.inner)
  hol : ∀ z ∈ domain Ω, DifferentiableAt ℂ (H ∘ point) z
  boundary : ∀ x ∈ Ω.boundary, H x ≠ 0

def zeros (Ω : SmoothDomain 2) (H : E → ℂ) := {x ∈ Ω.inner | H x = 0}
def order (H : E → ℂ) (x : E) := analyticOrderNatAt (H ∘ point) (point.symm x)

lemma mem_domain_iff (x : E) : point.symm x ∈ domain Ω ↔ x ∈ Ω.inner := by
  rw [domain,mem_preimage,LinearIsometryEquiv.apply_symm_apply]

lemma Counted.order_ne_top (h : Counted Ω H) (hx : x ∈ Ω.inner) :
    analyticOrderAt (H ∘ point) (point.symm x) ≠ ⊤ := by
  intro he
  have hh := (analytic_coordinates h.hol).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (connected_domain h.connected) ((mem_domain_iff x).mpr hx) (analyticOrderAt_eq_top.mp he)
  have hi : EqOn H 0 Ω.inner := by
    intro y hy
    have hz := hh ((mem_domain_iff _).mpr hy)
    rw [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] at hz
    exact hz
  obtain ⟨y,hy⟩ := Ω.boundary_nonempty (by decide)
  exact h.boundary y hy
    (hi.of_subset_closure h.regular.continuousOn continuousOn_const subset_closure
      (Subset.refl _) (wall_closure Ω hy))

lemma Counted.order_pos (h : Counted Ω H) (hx : x ∈ zeros Ω H) : 0 < order H x := by
  have hn := h.order_ne_top hx.1
  have he : analyticOrderAt (H ∘ point) (point.symm x) ≠ 0 := by
    refine analyticOrderAt_ne_zero.mpr ⟨analytic_coordinates h.hol _ ((mem_domain_iff _).mpr hx.1),?_⟩
    rw [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
    exact hx.2
  apply Nat.pos_of_ne_zero
  intro hz
  apply he
  rw [← Nat.cast_analyticOrderNatAt hn,← order,hz,Nat.cast_zero]

lemma Counted.isolated (h : Counted Ω H) (hx : x ∈ Ω.inner) :
    ∀ᶠ y in 𝓝[≠] x, H y ≠ 0 := by
  have hh := (analytic_coordinates h.hol _ ((mem_domain_iff _).mpr hx)).eventually_eq_zero_or_eventually_ne_zero
  have hne := hh.resolve_left (fun h' => h.order_ne_top hx (analyticOrderAt_eq_top.mpr h'))
  have ht : Tendsto point.symm (𝓝[≠] x) (𝓝[≠] point.symm x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨point.symm.continuous.continuousWithinAt,?_⟩
    exact eventually_of_mem self_mem_nhdsWithin fun _ hy => point.symm.injective.ne hy
  simpa only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] using ht.eventually hne

theorem Counted.finite (h : Counted Ω H) : (zeros Ω H).Finite := by
  let T := {y : E | H y ≠ 0}
  have he : T ∈ codiscreteWithin (closure Ω.inner) := by
    rw [mem_codiscreteWithin]
    intro y hy
    rw [disjoint_principal_right]
    by_cases hi : y ∈ Ω.inner
    · exact (h.isolated hi).mono fun z hz hc => hc.2 hz
    have hw : y ∈ Ω.boundary := by
      rw [← Ω.frontier_inner,Ω.isOpen_inner.frontier_eq];exact ⟨hy,hi⟩
    have ht := (h.regular.continuousOn y hy).tendsto.eventually
      (eventually_ne_nhds (h.boundary y hw))
    exact (eventually_nhdsWithin_iff.mp ht).filter_mono nhdsWithin_le_nhds |>.mono
      (fun z hz hc => hc.2 (hz hc.1))
  exact (Ω.isCompact_closure_inner.finite_sdiff_of_mem_codiscreteWithin he).subset
    (fun y hy => ⟨subset_closure hy.1,fun ht => ht hy.2⟩)

def zeroCount (h : Counted Ω H) := ∑ x ∈ h.finite.toFinset, order H x


end Szego.Geometry.Para.Plane
