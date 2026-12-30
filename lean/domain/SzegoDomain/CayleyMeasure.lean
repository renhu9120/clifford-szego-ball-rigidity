import SzegoDomain.PuncturedArea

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

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

lemma target_nonzero (hn : 0 < n) : ∀ᵐ y ∂(target n).surfaceMeasure, y ≠ 0 := by
  have hz : (0 : W) ∈ frontier (target n).inner := by
    rw [(target n).frontier_inner]
    change (target n).ρ 0 = 0
    simp [target_def]
  exact ((smooth_surface _ (by omega : 2 ≤ n+1)).nonatomic 0 hz).mono fun _ h => Ne.symm h

lemma area_change (hn : 0 < n) {g : W → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ z, g (chart z) ∂weightedPlane n) = ∫ y, g y ∂(target n).surfaceMeasure := by
  letI := finite_plane hn
  obtain ⟨u,hc,hz,hb,ht⟩ := avoid_point g hg
  obtain ⟨B,hB⟩ := (target n).isCompact_boundary.exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hi : Integrable (g ∘ chart) (weightedPlane n) :=
    Integrable.of_bound (hg.continuous.comp chart_cont).aestronglyMeasurable B
      (Eventually.of_forall fun z => hB _ (chart_wall z))
  have hh := tendsto_integral_of_dominated_convergence (fun z => ‖g (chart z)‖)
    (F := fun j z => u j (chart z)) (f := fun z => g (chart z))
    (fun j => ((hc j).continuous.comp chart_cont).aestronglyMeasurable) hi.norm
    (fun j => Eventually.of_forall fun z => hb j _) (Eventually.of_forall fun z => ht _ (chart_ne z))
  have he := tendsto_integral_of_dominated_convergence (fun y => ‖g y‖) (F := u) (f := g)
    (fun j => (hc j).continuous.aestronglyMeasurable)
    ((target n).integrable_of_continuousOn hg.continuous.continuousOn).norm
    (fun j => Eventually.of_forall (hb j)) ((target_nonzero hn).mono ht)
  exact tendsto_nhds_unique (hh.congr' (Eventually.of_forall fun j =>
    punctured_change (hc j) (scale_pos j) (hz j))) he

theorem cayley_measure (hn : 0 < n) :
    MeasurePreserving chart (weightedPlane n) (target n).surfaceMeasure := by
  letI := finite_plane hn
  refine ⟨chart_cont.measurable,?_⟩
  have he (g : W → ℝ) (hg : ContDiff ℝ 1 g) :
      (∫ y, g y ∂Measure.map chart (weightedPlane n)) =
      ∫ y, g y ∂(target n).surfaceMeasure := by
    rw [integral_map chart_cont.aemeasurable hg.continuous.aestronglyMeasurable,area_change hn hg]
  ext s hs
  exact le_antisymm (compare_measure _ _ he hs)
    (compare_measure _ _ (fun g hg => (he g hg).symm) hs)

lemma plane_ac : (volume : Measure (Fin n → ℝ)) ≪ weightedPlane n :=
  withDensity_absolutelyContinuous' area_cont.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (area_pos z)).ne')

lemma cayley_ae (hn : 0 < n) {p : W → Prop} (h : ∀ᵐ x ∂(target n).surfaceMeasure, p x) :
    ∀ᵐ z : Fin n → ℝ, p (chart z) :=
  ((cayley_measure hn).quasiMeasurePreserving.ae h).filter_mono plane_ac.ae_le


end Half
end Covariance
end Para
end Szego.Geometry
