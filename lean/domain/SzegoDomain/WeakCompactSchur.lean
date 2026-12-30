import SzegoDomain.SimplyConnectedCase

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Weak
open Szego.Model
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d} {f g : Space d → Ops d}
variable {u v : OperatorWall D} {A B : ℝ}


variable {K L : Space d → Space d → Ops d}

/-- A symmetric pair of row and column bounds. The kernel itself need not be symmetric. -/
structure Schur (D : SmoothDomain d) (K : V → V → Ops d) (A : ℝ) : Prop where
  pos : 0 < A
  meas : Measurable (Function.uncurry K)
  row : ∀ x ∈ D.boundary, Integrable (fun y => ‖K x y‖) D.surfaceMeasure ∧
    (∫ y, ‖K x y‖ ∂D.surfaceMeasure) ≤ A
  col : ∀ y ∈ D.boundary, Integrable (fun x => ‖K x y‖) D.surfaceMeasure ∧
    (∫ x, ‖K x y‖ ∂D.surfaceMeasure) ≤ A

def applyK (D : SmoothDomain d) (K : V → V → Ops d) (f : V → Ops d) (x : V) :=
  ∫ y, K x y * f y ∂D.surfaceMeasure

lemma Schur.mass (h : Schur D K A) {g : V → ℝ} (hg : Integrable g D.surfaceMeasure) :
    Integrable (fun z : V × V => ‖K z.1 z.2‖ * g z.2) (doubleWall D) := by
  have hm : AEStronglyMeasurable (fun z : V × V => ‖K z.1 z.2‖ * g z.2) (doubleWall D) :=
    h.meas.norm.aestronglyMeasurable.mul (hg.comp_snd D.surfaceMeasure).aestronglyMeasurable
  apply (integrable_prod_iff' hm).mpr
  constructor
  · exact D.ae_mem_boundary.mono fun y hy => (h.col y hy).1.mul_const (g y)
  have hs : AEStronglyMeasurable (fun z : V × V => ‖K z.2 z.1‖ * g z.1) (doubleWall D) :=
    (h.meas.comp measurable_swap).norm.aestronglyMeasurable.mul
      (hg.comp_fst D.surfaceMeasure).aestronglyMeasurable
  refine (hg.norm.const_mul A).mono' hs.norm.integral_prod_right' ?_
  filter_upwards [D.ae_mem_boundary] with y hy
  change ‖∫ x, ‖‖K x y‖ * g y‖ ∂D.surfaceMeasure‖ ≤ A * ‖g y‖
  simp only [norm_mul,norm_norm]
  rw [integral_mul_const,Real.norm_of_nonneg (mul_nonneg
    (integral_nonneg fun x => norm_nonneg (K x y)) (norm_nonneg (g y)))]
  exact mul_le_mul_of_nonneg_right (h.col y hy).2 (norm_nonneg _)

lemma Schur.product (h : Schur D K A) (hf : MemLp f 2 D.surfaceMeasure) :
    Integrable (fun z : V × V => K z.1 z.2 * f z.2) (doubleWall D) := by
  have hi := hf.integrable (by norm_num : (1:ENNReal) ≤ 2)
  exact (h.mass hi.norm).mono'
    (h.meas.aestronglyMeasurable.mul (hi.comp_snd D.surfaceMeasure).aestronglyMeasurable)
    (Eventually.of_forall fun z => norm_mul_le _ _)

lemma Schur.integrable (h : Schur D K A) (u : OperatorWall D) :
    ∀ᵐ x ∂D.surfaceMeasure, Integrable (fun y => K x y * u y) D.surfaceMeasure :=
  (h.product (Lp.memLp u)).prod_right_ae

lemma weighted_row {μ : Measure V} {w : V → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hi : Integrable w μ) (hA : 0 < A) (hm : (∫ y, w y ∂μ) ≤ A)
    (hf : Integrable (fun y => w y * ‖f y‖) μ)
    (hf' : Integrable (fun y => w y * ‖f y‖^2) μ) :
    (∫ y, w y * ‖f y‖ ∂μ)^2 ≤ A * (∫ y, w y * ‖f y‖^2 ∂μ) := by
  let a := ∫ y, w y * ‖f y‖ ∂μ
  have he : 2*A*a*a ≤ a^2*A + A^2*(∫ y, w y * ‖f y‖^2 ∂μ) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg a))
      (le_refl (A^2*(∫ y, w y * ‖f y‖^2 ∂μ))))
    conv_lhs => arg 2;unfold a
    rw [← integral_const_mul (2*A*a),← integral_const_mul (a^2),← integral_const_mul (A^2),
      ← integral_add (hi.const_mul (a^2)) (hf'.const_mul (A^2))]
    refine integral_mono (hf.const_mul _) ((hi.const_mul _).add (hf'.const_mul _)) ?_
    intro y
    dsimp only
    nlinarith [mul_nonneg (hw y) (sq_nonneg (a - A*‖f y‖))]
  change a^2 ≤ _
  apply (mul_le_mul_iff_right₀ hA).mp
  linarith

lemma Schur.row_energy (h : Schur D K A) (hf : MemLp f 2 D.surfaceMeasure) :
    ∀ᵐ x ∂D.surfaceMeasure, ‖applyK D K f x‖^2 ≤
      A * (∫ y, ‖K x y‖ * ‖f y‖^2 ∂D.surfaceMeasure) := by
  have hi := h.mass ((hf.integrable (by norm_num)).norm)
  have hv := h.mass hf.norm.integrable_sq
  filter_upwards [D.ae_mem_boundary,hi.prod_right_ae,hv.prod_right_ae] with x hx hs ht
  have hb := norm_integral_le_of_norm_le (f := fun y => K x y * f y) hs
    (Eventually.of_forall fun _ => norm_mul_le _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    (weighted_row (f := f) (fun y => norm_nonneg (K x y)) (h.row x hx).1 h.pos (h.row x hx).2 hs ht)


end Szego.Geometry.KS.Weak
