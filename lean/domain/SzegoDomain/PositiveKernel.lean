import SzegoDomain.BadDatum

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

structure PositiveKernel (X : Type) [MeasurableSpace X] where
  val : X → X → ℝ
  meas : Measurable (Function.uncurry val)
  pos : ∀ x y, 0 ≤ val x y
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, val x y ≤ B

namespace PositiveKernel
variable (K : PositiveKernel X) {f g : X → ℝ}

def adj : PositiveKernel X :=
  ⟨fun x y => K.val y x,K.meas.comp measurable_swap,fun _ _ => K.pos _ _,
    K.bound.imp fun _ h => ⟨h.1,fun _ _ => h.2 _ _⟩⟩

def act (μ : Measure X) (f : X → ℝ) (x : X) := ∫ y, K.val x y * f y ∂μ

lemma row_meas (x : X) : Measurable (K.val x) := K.meas.comp measurable_prodMk_left

lemma row_mem (μ : Measure X) [IsFiniteMeasure μ] (x : X) : MemLp (K.val x) 2 μ := by
  obtain ⟨C,_,hc⟩ := K.bound
  exact MemLp.of_bound (K.row_meas x).aestronglyMeasurable C (Eventually.of_forall fun y =>
    by rw [Real.norm_of_nonneg (K.pos _ _)];exact hc x y)

omit [IsFiniteMeasure μ] in
lemma row_int (hf : Integrable f μ) (x : X) : Integrable (fun y => K.val x y * f y) μ := by
  obtain ⟨C,hC,hc⟩ := K.bound
  refine (hf.norm.const_mul C).mono'
    ((K.row_meas x).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul,Real.norm_of_nonneg (K.pos _ _)]
  exact mul_le_mul_of_nonneg_right (hc _ _) (norm_nonneg _)

lemma act_nonneg (μ : Measure X) (hf : ∀ x, 0 ≤ f x) (x : X) : 0 ≤ K.act μ f x :=
  integral_nonneg fun _ => mul_nonneg (K.pos _ _) (hf _)

omit [IsFiniteMeasure μ] in
lemma act_bound (hf : Integrable f μ) : ∃ M : ℝ, ∀ x, ‖K.act μ f x‖ ≤ M := by
  obtain ⟨C,hC,hc⟩ := K.bound
  refine ⟨∫ y, C*‖f y‖ ∂μ,fun x => norm_integral_le_of_norm_le (hf.norm.const_mul C) ?_⟩
  filter_upwards with y
  rw [norm_mul,Real.norm_of_nonneg (K.pos _ _)]
  exact mul_le_mul_of_nonneg_right (hc _ _) (norm_nonneg _)

lemma act_mem (hf : Integrable f μ) : MemLp (K.act μ f) 2 μ := by
  obtain ⟨C,hc⟩ := K.act_bound hf
  refine MemLp.of_bound ?_ C (Eventually.of_forall hc)
  have he : AEStronglyMeasurable (fun p : X × X => K.val p.1 p.2 * f p.2) (μ.prod μ) :=
    K.meas.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact he.integral_prod_right'

lemma exchange_int (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (Function.uncurry fun x y => f x * (K.val x y * g y)) (μ.prod μ) := by
  obtain ⟨C,hC,hc⟩ := K.bound
  refine ((hf.norm.mul_prod hg.norm).const_mul C).mono'
    ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (K.meas.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))) ?_
  filter_upwards with z
  simp only [Function.uncurry,norm_mul,Real.norm_of_nonneg (K.pos _ _)]
  rw [mul_left_comm]
  gcongr
  exact hc _ _

theorem exchange (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x * K.act μ g x ∂μ) = ∫ y, g y * K.adj.act μ f y ∂μ := by
  unfold act
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (K.exchange_int hf hg)]
  apply integral_congr_ae
  filter_upwards with y
  apply integral_congr_ae
  filter_upwards with x
  change f x * (K.val x y * g y) = g y * (K.val x y * f x)
  ring

end PositiveKernel
end Szego.Geometry.NT
