import SzegoDomain.ArcMeasureBalance

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


theorem Orbit.proportional (h : Orbit Ω γ) (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) :
    ENNReal.ofReal (Ω.surfaceMeasure.real (range γ)) •
        Measure.map γ (volume.restrict (Ico 0 T)) =
      ENNReal.ofReal T • Ω.surfaceMeasure.restrict (range γ) := by
  let μ := ENNReal.ofReal (Ω.surfaceMeasure.real (range γ)) •
    Measure.map γ (volume.restrict (Ico 0 T))
  let ν := ENNReal.ofReal T • Ω.surfaceMeasure.restrict (range γ)
  have he (f : E → ℝ) (hf : ContDiff ℝ 1 f) :
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
    unfold μ ν
    rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hT.le,
      ENNReal.toReal_ofReal measureReal_nonneg,smul_eq_mul,smul_eq_mul,
      integral_map h.continuous.aemeasurable hf.continuous.aestronglyMeasurable,
      integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hT.le]
    exact h.balance_smooth hT hp hi f hf
  have : IsFiniteMeasure μ := by
    constructor
    rw [show μ = ENNReal.ofReal _ • _ from rfl,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have : IsFiniteMeasure ν := by
    constructor
    rw [show ν = ENNReal.ofReal _ • _ from rfl,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  ext s hs
  exact le_antisymm (Covariance.compare_measure μ ν he hs)
    (Covariance.compare_measure ν μ (fun f hf => (he f hf).symm) hs)

theorem Orbit.integral_map_Ico (h : Orbit Ω γ) (hi : InjOn γ (Ico 0 T))
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : E → A) :
    (∫ x, f x ∂Measure.map γ (volume.restrict (Ico 0 T))) = ∫ t in Ico 0 T, f (γ t) := by
  let : StandardBorelSpace (Ico 0 T) := measurableSet_Ico.standardBorel
  have hm : MeasurableEmbedding (Subtype.val : Ico 0 T → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  have hc : MeasurableEmbedding (γ ∘ (Subtype.val : Ico 0 T → ℝ)) :=
    (h.continuous.measurable.comp hm.measurable).measurableEmbedding
      (fun x y he => Subtype.ext (hi x.property y.property he))
  have he := hm.map_comap volume
  rw [Subtype.range_coe] at he
  rw [← he,Measure.map_map h.continuous.measurable hm.measurable,
    hc.integral_map,hm.integral_map]
  rfl

theorem Orbit.balance (h : Orbit Ω γ) (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (f : E → ℝ) :
    Ω.surfaceMeasure.real (range γ) * (∫ t in (0:ℝ)..T, f (γ t)) =
      T * (∫ x in range γ, f x ∂Ω.surfaceMeasure) := by
  have he := congrArg (fun μ : Measure E => ∫ x, f x ∂μ) (h.proportional hT hp hi)
  simp only [integral_smul_measure,ENNReal.toReal_ofReal hT.le,
    ENNReal.toReal_ofReal measureReal_nonneg,smul_eq_mul,h.integral_map_Ico hi] at he
  rwa [intervalIntegral.integral_of_le hT.le,← integral_Ico_eq_integral_Ioc]


end Szego.Geometry.Para.Plane.Flow
