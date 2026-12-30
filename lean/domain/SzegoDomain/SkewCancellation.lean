import SzegoDomain.HardCut

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {z y p : Space d} {r t : ℝ}

def skewKernel (D : SmoothDomain d) (p y : V) :=
  (‖y-p‖^d)⁻¹ • wedge d (y-p) (D.normal y)

lemma skew_cont (D : SmoothDomain d) (p : V) :
    ContinuousOn (skewKernel D p) (D.boundary \ {p}) := by
  have hu : ContinuousOn D.normal (D.boundary \ {p}) :=
    D.continuousOn_normal.mono fun y hy => D.gradient_ne_zero y hy.1
  have hc : Continuous (fun y => wedge d (y-p)) :=
    (wedge d).continuous.comp (continuous_id.sub continuous_const)
  exact (((continuous_id.sub continuous_const).norm.pow d).continuousOn.inv₀
    (fun y (hy : y ∈ D.boundary \ {p}) => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy.2)))).smul
      (hc.continuousOn.clm_apply hu)

theorem skew_cancel (D : SmoothDomain d) (p : V) (hr : 0 < r) :
    (∫ y in away p r, skewKernel D p y ∂D.surfaceMeasure) = 0 := by
  let g := (away p r).indicator (skewKernel D p)
  have hg : Integrable g D.surfaceMeasure := truncated_integrable D p hr (skew_cont D p)
  let f (j : ℕ) (y : V) := cutoff hr j (‖y-p‖^2) • g y
  have hz (j) (y : V) : f j y =
      cutoffWeight d hr j (‖y-p‖^2) • wedge d (y-p) (D.normal y) := by
    unfold f g cutoffWeight
    rw [abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    by_cases hy : y ∈ away p r
    · rw [indicator_of_mem hy,skewKernel,smul_smul]
    · have hh : ‖y-p‖ ≤ r := le_of_not_gt hy
      rw [indicator_of_notMem hy,cutoff_zero hr j (by rw [abs_of_nonneg (sq_nonneg _)];gcongr),
        smul_zero,zero_mul,zero_smul]
  have he (j) : (∫ y, f j y ∂D.surfaceMeasure) = 0 := by
    simp_rw [hz]
    exact skew_integral D p (cutoff_smooth d hr j)
  have hc (j) : Continuous (fun y => cutoff hr j (‖y-p‖^2)) :=
    (continuous_const.sub (bump hr j).continuous).comp
      ((continuous_id.sub continuous_const).norm.pow _)
  have ht := tendsto_integral_of_dominated_convergence _ (F := f) (f := g)
    (fun j => (hc j).aestronglyMeasurable.smul hg.aestronglyMeasurable) hg.norm (by
      intro j;refine Eventually.of_forall fun y => ?_
      unfold f;rw [norm_smul,Real.norm_of_nonneg (cutoff_range _ _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_range _ _ _).2) (by
      refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
      by_cases hy : y ∈ away p r
      · have hh : r < ‖y-p‖ := hy
        filter_upwards [cutoff_one hr ((sq_lt_sq₀ hr.le (norm_nonneg _)).mpr hh)] with j hj
        unfold f;rw [hj,one_smul]
      · have hh : g y = 0 := indicator_of_notMem hy _
        exact Eventually.of_forall fun j => by simp only [f,hh,smul_zero])
  rw [← integral_indicator (away_meas _ _)]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun j => (he j).symm))


end Szego.Geometry.Jump
