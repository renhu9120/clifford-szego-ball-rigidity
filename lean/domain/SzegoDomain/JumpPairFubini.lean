import SzegoDomain.JumpPairWall

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

def productPair (D : SmoothDomain d) (r : ℝ) (g f : V → Ops d) (z : V × V) :=
  Model.trans d (g z.1) * (masked (KL D) r z.1 z.2 * f z.2)

lemma product_integrable (hr : 0 < r) (hg : Integrable g D.surfaceMeasure)
    (hf : Integrable f D.surfaceMeasure) :
    Integrable (productPair D r g f) (doubleWall D) := by
  have ht := (Model.trans d).integrable_comp hg
  have hu := ht.norm.mul_prod (hf.norm.const_mul (cutCost d r))
  have hk := (masked_meas (left_meas D) r).aestronglyMeasurable
    (μ := D.surfaceMeasure.prod D.surfaceMeasure)
  refine hu.mono'
    (ht.aestronglyMeasurable.comp_fst.mul (hk.mul hf.aestronglyMeasurable.comp_snd)) ?_
  filter_upwards [ae_walls D] with z hz
  have hh := masked_bound (cost_nn d hr) (K := KL D)
    (fun _ _ _ hy ha => left_bound hr hy ha) hz.1 hz.2
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) (norm_nonneg _))

lemma pair_first (hr : 0 < r) (hf : Integrable f D.surfaceMeasure)
    (g : V → Ops d) (p : V) :
    Model.trans d (g p) * cutLeft D r f p =
      (sphereArea d)⁻¹ • ∫ y, productPair D r g f (p,y) ∂D.surfaceMeasure := by
  rw [cutLeft,mul_smul_comm,← int_mul (left_int hr hf p),← integral_indicator (away_meas p r)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only [productPair,masked,KL]
  by_cases h : y ∈ away p r
  · rw [indicator_of_mem h,indicator_of_mem h];rfl
  · rw [indicator_of_notMem h,indicator_of_notMem h,zero_mul,mul_zero]

lemma adj_swap (D : SmoothDomain d) (p y : V) (u v : Ops d) :
    Model.trans d (normalMatrix D y * cauchy (coords d) d p y * u) * v =
      Model.trans d u * (KL D p y * v) := by
  rw [transpose_mul,transpose_mul,trans_cauchy,KL,normalMatrix,transpose_coord,mul_assoc]

lemma pair_second (hr : 0 < r) (hg : Integrable g D.surfaceMeasure)
    (f : V → Ops d) (y : V) :
    Model.trans d (cutAdj D r g y) * f y =
      (sphereArea d)⁻¹ • ∫ p, productPair D r g f (p,y) ∂D.surfaceMeasure := by
  have ht := adj_int hr hg y
  rw [cutAdj,map_smul,smul_mul_assoc,← (Model.trans d).integral_comp_comm ht,
    ← mul_int ((Model.trans d).integrable_comp ht),← integral_indicator (away_meas y r)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  dsimp only [productPair,masked]
  by_cases h : y ∈ away p r
  · rw [indicator_of_mem ((away_symm p y r).mpr h),indicator_of_mem h,adj_swap]
  · rw [indicator_of_notMem (mt (away_symm p y r).mp h),indicator_of_notMem h,zero_mul,mul_zero]

theorem matrix_duality (hr : 0 < r) (hg : Integrable g D.surfaceMeasure)
    (hf : Integrable f D.surfaceMeasure) :
    (∫ p, Model.trans d (g p) * cutLeft D r f p ∂D.surfaceMeasure) =
      ∫ y, Model.trans d (cutAdj D r g y) * f y ∂D.surfaceMeasure := by
  have hi := product_integrable hr hg hf
  simp_rw [pair_first hr hf g,pair_second hr hg f]
  rw [integral_smul,integral_smul,← integral_prod _ hi,← integral_prod_symm _ hi]


end Szego.Geometry.Jump
