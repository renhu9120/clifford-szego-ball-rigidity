import SzegoDomain.JumpPairIdentities

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

variable {K : Space d → Space d → Ops d}

def masked (K : V → V → Ops d) (r : ℝ) (p y : V) := (away p r).indicator (K p) y

lemma masked_meas (hk : Measurable (fun z : V × V => K z.1 z.2)) (r : ℝ) :
    Measurable (fun z : V × V => masked K r z.1 z.2) := by
  have hi : MeasurableSet {z : V × V | r < ‖z.2-z.1‖} :=
    (isOpen_lt continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet
  exact hk.indicator hi

lemma masked_bound {C : ℝ} (hc : 0 ≤ C)
    (hk : ∀ p ∈ D.boundary, ∀ y ∈ D.boundary, y ∈ away p r → ‖K p y‖ ≤ C)
    (hp : p ∈ D.boundary) (hy : y ∈ D.boundary) : ‖masked K r p y‖ ≤ C := by
  by_cases ha : y ∈ away p r
  · rw [masked,indicator_of_mem ha]
    exact hk p hp y hy ha
  · rw [masked,indicator_of_notMem ha,norm_zero]
    exact hc

def maskedOp (D : SmoothDomain d) (K : V → V → Ops d) (r : ℝ) (f : V → Ops d) (p : V) :=
  (sphereArea d)⁻¹ • ∫ y, masked K r p y * f y ∂D.surfaceMeasure

lemma maskedOp_eq (D : SmoothDomain d) (K : V → V → Ops d) (r : ℝ) (f : V → Ops d) (p : V) :
    maskedOp D K r f p =
    (sphereArea d)⁻¹ • ∫ y in away p r, K p y * f y ∂D.surfaceMeasure := by
  unfold maskedOp
  rw [← integral_indicator (away_meas p r)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  by_cases ha : y ∈ away p r
  · rw [masked,indicator_of_mem ha,indicator_of_mem ha]
  · rw [masked,indicator_of_notMem ha,indicator_of_notMem ha,zero_mul]

lemma cost_nn (d : ℕ) (hr : 0 < r) : 0 ≤ cutCost d r := by unfold cutCost;positivity

lemma masked_square {C : ℝ} (hc : 0 ≤ C)
    (hk : Measurable (fun z : V × V => K z.1 z.2))
    (hb : ∀ p ∈ D.boundary, ∀ y ∈ D.boundary, y ∈ away p r → ‖K p y‖ ≤ C)
    (hf : Integrable f D.surfaceMeasure) :
    MemLp (maskedOp D K r f) 2 D.surfaceMeasure := by
  have hm : AEStronglyMeasurable (fun z : V × V => masked K r z.1 z.2 * f z.2)
      (D.surfaceMeasure.prod D.surfaceMeasure) :=
    (masked_meas hk r).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hi := hf.norm.const_mul C
  have ha : AEStronglyMeasurable (maskedOp D K r f) D.surfaceMeasure := by
    have hi : AEStronglyMeasurable (fun p => ∫ y, masked K r p y * f y ∂D.surfaceMeasure) D.surfaceMeasure :=
      hm.integral_prod_right'
    exact (aestronglyMeasurable_const (b := (sphereArea d)⁻¹)).smul hi
  refine MemLp.of_bound ha
    (‖(sphereArea d)⁻¹‖ * ∫ y, C * ‖f y‖ ∂D.surfaceMeasure) ?_
  filter_upwards [D.ae_mem_boundary] with p hp
  rw [maskedOp,norm_smul]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi ?_) (norm_nonneg _)
  filter_upwards [D.ae_mem_boundary] with y hy
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    (masked_bound hc hb hp hy) (norm_nonneg _))

lemma left_masked (D : SmoothDomain d) (r : ℝ) (f : V → Ops d) :
    cutLeft D r f = maskedOp D (KL D) r f :=
  funext fun p => (maskedOp_eq D (KL D) r f p).symm

lemma adj_masked (D : SmoothDomain d) (r : ℝ) (f : V → Ops d) :
    cutAdj D r f = maskedOp D (KA D) r f :=
  funext fun p => (maskedOp_eq D (KA D) r f p).symm

theorem left_square (hr : 0 < r) (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (cutLeft D r f) 2 D.surfaceMeasure := by
  rw [left_masked]
  exact masked_square (cost_nn d hr) (left_meas D) (fun _ _ _ hy ha => left_bound hr hy ha)
    (hf.integrable (by norm_num))

theorem adj_square (hr : 0 < r) (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (cutAdj D r f) 2 D.surfaceMeasure := by
  rw [adj_masked]
  exact masked_square (cost_nn d hr) (adj_meas D) (fun _ hp _ _ ha => adj_bound hr hp ha)
    (hf.integrable (by norm_num))

theorem skew_square (hr : 0 < r) (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (cutSkew D r f) 2 D.surfaceMeasure := by
  have he : cutAdj D r f - cutLeft D r f = cutSkew D r f :=
    funext (cut_difference hr (hf.integrable (by norm_num)))
  rw [← he]
  exact (adj_square hr hf).sub (left_square hr hf)


end Szego.Geometry.Jump
