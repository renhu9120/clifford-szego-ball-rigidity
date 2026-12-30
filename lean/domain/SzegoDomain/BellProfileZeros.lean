import SzegoDomain.BellFamilyFlux
import SzegoDomain.LogCharge
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

lemma connected_domain (h : IsPreconnected Ω.inner) : IsPreconnected (domain Ω) := by
  have he : point.symm '' Ω.inner = domain Ω := by
    exact congrFun point.toHomeomorph.image_symm Ω.inner
  rw [← he]
  exact h.image point.symm point.symm.continuous.continuousOn

lemma analytic_coordinates (hh : ∀ z ∈ domain Ω, DifferentiableAt ℂ (H ∘ point) z) :
    AnalyticOnNhd ℂ (H ∘ point) (domain Ω) :=
  (show DifferentiableOn ℂ (H ∘ point) (domain Ω) from
    fun z hz => (hh z hz).differentiableWithinAt).analyticOnNhd (domain_open _)

lemma holomorphic_nonzero_ae (hh : ∀ z ∈ domain Ω, DifferentiableAt ℂ (H ∘ point) z)
    (hΩ : IsPreconnected Ω.inner) (hp : p ∈ Ω.inner) (hn : H p ≠ 0) :
    ∀ᵐ y ∂volume.restrict Ω.inner, 0 < ‖H y‖^2 := by
  rcases (analytic_coordinates hh).eqOn_zero_or_eventually_ne_zero_of_preconnected
      (connected_domain hΩ) with he|he
  · have hz : point.symm p ∈ domain Ω := by
      rwa [domain,mem_preimage,LinearIsometryEquiv.apply_symm_apply]
    have h0 := he hz
    rw [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] at h0
    exact (hn h0).elim
  · have hm := point.measurePreserving.restrict_preimage Ω.isOpen_inner.measurableSet
    rw [← hm.map_eq,(show MeasurableEmbedding point from point.toHomeomorph.measurableEmbedding).ae_map_iff]
    exact (he.filter_mono (ae_restrict_le_codiscreteWithin (μ := volume) (domain_open _).measurableSet)).mono
      fun _ hx => pow_pos (norm_pos_iff.mpr hx) _

theorem poleBell_ae (hp : p ∈ Ω.inner) (hΩ : IsPreconnected Ω.inner) (hc : ‖c‖ = 1) :
    ∀ᵐ y ∂volume.restrict Ω.inner, 0 < ‖poleBell hp c y‖^2 :=
  holomorphic_nonzero_ae (fun _ hz => poleBell_hol hp c hz) hΩ hp (poleBell_ne hp hc)


end Szego.Geometry.Para.Plane
