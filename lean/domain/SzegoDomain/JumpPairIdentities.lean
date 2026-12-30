import SzegoDomain.JumpPairKernel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

theorem cutLeft_congr (D : SmoothDomain d) (r : ℝ) (he : f =ᶠ[ae D.surfaceMeasure] g) :
    cutLeft D r f = cutLeft D r g := by
  funext p
  unfold cutLeft
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with y hy
  rw [hy]

theorem cutLeft_add (hr : 0 < r) (hf : Integrable f D.surfaceMeasure)
    (hg : Integrable g D.surfaceMeasure) (p : V) :
    cutLeft D r (f + g) p = cutLeft D r f p + cutLeft D r g p := by
  simp only [cutLeft,Pi.add_apply,mul_add]
  rw [integral_add (left_int hr hf p) (left_int hr hg p),smul_add]

theorem cutLeft_sub (hr : 0 < r) (hf : Integrable f D.surfaceMeasure)
    (hg : Integrable g D.surfaceMeasure) (p : V) :
    cutLeft D r (f - g) p = cutLeft D r f p - cutLeft D r g p := by
  simp only [cutLeft,Pi.sub_apply,mul_sub]
  rw [integral_sub (left_int hr hf p) (left_int hr hg p),smul_sub]

lemma normal_int (hf : Integrable f D.surfaceMeasure) :
    Integrable (fun y => normalMatrix D y * f y) D.surfaceMeasure := by
  refine (hf.norm.const_mul ‖coords d‖).mono'
    ((normal_meas D).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [D.ae_mem_boundary] with y hy
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (normal_bound hy) (norm_nonneg _))

lemma cut_antisym (p y : V) : cauchy (coords d) d y p = -cauchy (coords d) d p y := by
  rw [cauchy,cauchy,norm_sub_rev,← neg_sub y p,map_neg,smul_neg]

lemma adj_normal (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    cutAdj D r (fun y => normalMatrix D y * f y) p = -(normalMatrix D p * cutLeft D r f p) := by
  rw [cutAdj,cutLeft,mul_smul_comm,← int_mul (left_int hr hf p)]
  have h (y) : normalMatrix D p * cauchy (coords d) d y p * (normalMatrix D y * f y) =
      -(normalMatrix D p * (cauchy (coords d) d p y * normalMatrix D y * f y)) := by
    rw [cut_antisym p y,mul_neg (normalMatrix D p),neg_mul (normalMatrix D p * _)]
    simp only [mul_assoc]
  simp_rw [h]
  rw [integral_neg,smul_neg]

theorem cut_normal (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    cutLeft D r (fun y => normalMatrix D y * f y) p +
    cutSkew D r (fun y => normalMatrix D y * f y) p = -(normalMatrix D p * cutLeft D r f p) := by
  rw [← cut_difference hr (normal_int hf),add_sub_cancel,adj_normal hr hf]

theorem jump_normal (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    jumpLeft D r (fun y => normalMatrix D y * f y) p +
    cutSkew D r (fun y => normalMatrix D y * f y) p =
    normalMatrix D p * (f p - jumpLeft D r f p) := by
  rw [jumpLeft,jumpLeft,add_assoc,cut_normal hr hf,mul_sub,mul_add,mul_smul_comm]
  module


end Szego.Geometry.Jump
