import SzegoDomain.BoundaryJacobian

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

lemma compare_measure (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ g : V → ℝ, ContDiff ℝ 1 g → (∫ x, g x ∂μ) = ∫ x, g x ∂ν)
    {s : Set V} (hs : MeasurableSet s) : μ s ≤ ν s := by
  rw [hs.measure_eq_iSup_isCompact μ,s.measure_eq_iInf_isOpen ν]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun hc =>
    le_iInf fun U => le_iInf fun hu => le_iInf fun ho => ?_
  obtain ⟨χ,hχ,hb,he,hz⟩ := compact_cut hc ho (hk.trans hu)
  have hi (η : Measure V) [IsFiniteMeasure η] : Integrable χ η := by
    refine Integrable.of_bound hχ.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hb x).1]; exact (hb x).2
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  change μ.real K ≤ ν.real U
  have h1 := setIntegral_le_integral (s := K) (hi μ)
    (Eventually.of_forall fun x => (hb x).1)
  have he' : EqOn χ (fun _ => 1) K := fun _ hp => he _ hp
  rw [setIntegral_congr_fun hc.measurableSet he',setIntegral_const,smul_eq_mul,mul_one,h χ hχ] at h1
  have h2 : χ = U.indicator χ := by
    funext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy,hz _ hy]
  refine h1.trans ?_
  rw [h2,integral_indicator ho.measurableSet]
  have h3 := integral_mono ((hi ν).integrableOn (s := U)) (integrable_const (1:ℝ))
    (show χ ≤ fun _ => 1 from fun x => (hb x).2)
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using h3

namespace Chart

lemma weight_cont (C : Chart D P) : ContinuousOn (fun x => (C.scale x)^n) D.boundary := by
  intro y hy
  have h : ContinuousWithinAt (fun x => ‖fderiv ℝ C.T x (axes (n+1) 0)‖^n)
      D.boundary y :=
    (((C.reg _ (wall_closure D hy)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).norm.pow _ |>.continuousWithinAt
  have he (z) (hz : z ∈ D.boundary) : ‖fderiv ℝ C.T z (axes (n+1) 0)‖ = C.scale z := by
    rw [(C.diff _ (wall_closure D hz)).fderiv,smul_apply,norm_smul,Real.norm_of_nonneg
      (C.pos _ (wall_closure D hz)).le]
    change C.scale z * ‖C.orth z (axes (n+1) 0)‖ = _
    rw [LinearIsometryEquiv.norm_map,(axes (n+1)).orthonormal.1 0,mul_one]
  exact h.congr (fun z hz => by rw [he z hz]) (by rw [he y hy])

lemma weight_int (C : Chart D P) :
    Integrable (fun x => (C.scale x)^n) D.surfaceMeasure :=
  D.integrable_of_continuousOn C.weight_cont

def density (C : Chart D P) (x : W) : ENNReal :=
  ENNReal.ofReal (C.weight_int.aestronglyMeasurable.mk _ x)

lemma density_meas (C : Chart D P) : Measurable C.density :=
  C.weight_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable.ennreal_ofReal

lemma density_ae (C : Chart D P) :
    ∀ᵐ x ∂D.surfaceMeasure, (C.density x).toReal = (C.scale x)^n ∧ C.density x ≠ 0 := by
  filter_upwards [D.ae_mem_boundary,C.weight_int.aestronglyMeasurable.ae_eq_mk] with x hx he
  have hp := pow_pos (C.pos x (wall_closure D hx)) n
  unfold density
  rw [← he,ENNReal.toReal_ofReal hp.le]
  exact ⟨rfl,(ENNReal.ofReal_pos.mpr hp).ne'⟩

def area (C : Chart D P) := D.surfaceMeasure.withDensity C.density

instance (C : Chart D P) : IsFiniteMeasure C.area := by
  apply isFiniteMeasure_withDensity
  have h := ofReal_integral_eq_lintegral_ofReal C.weight_int
    (D.ae_mem_boundary.mono fun x hx => (pow_pos (C.pos _ (wall_closure D hx)) n).le)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∫ x, C.scale x ^ n ∂D.surfaceMeasure)) (le_of_eq ?_)
  rw [h]
  apply lintegral_congr_ae
  filter_upwards [C.weight_int.aestronglyMeasurable.ae_eq_mk] with x hx
  unfold density
  rw [← hx]

lemma T_meas (C : Chart D P) : AEMeasurable C.T C.area := by
  have h : ContinuousOn C.T D.boundary :=
    fun _ hy => (C.reg _ (wall_closure D hy)).continuousAt.continuousWithinAt
  exact ((SmoothDomain.aestronglyMeasurable_of_continuousOn h).mono_ac
    (withDensity_absolutelyContinuous _ _)).aemeasurable

theorem mapped_area (q : Weights C) : Measure.map C.T C.area = P.surfaceMeasure := by
  have he (g : W → ℝ) (hg : ContDiff ℝ 1 g) :
      (∫ x, g x ∂Measure.map C.T C.area) = ∫ x, g x ∂P.surfaceMeasure := by
    rw [integral_map C.T_meas hg.continuous.aestronglyMeasurable,area,
      integral_withDensity_eq_integral_toReal_smul C.density_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine Eq.trans (integral_congr_ae ?_) (boundary_change q hg)
    filter_upwards [C.density_ae] with y hy
    rw [hy.1,smul_eq_mul]
  ext s hs
  exact le_antisymm (compare_measure _ _ he hs)
    (compare_measure _ _ (fun g hg => (he g hg).symm) hs)

end Chart
end Covariance
end Para
end Szego.Geometry
