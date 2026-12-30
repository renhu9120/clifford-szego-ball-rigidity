import SzegoDomain.JumpPairBase

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

lemma cut_bound (hr : 0 < r) (hd : 0 < d) (p y : V) (hy : y ∈ away p r) :
    ‖cauchy (coords d) d p y‖ ≤ ‖coords d‖ * (r^(d-1))⁻¹ := by
  have h : r < ‖y-p‖ := hy
  have hp := hr.trans h
  rw [cauchy,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((coords d).le_opNorm _) (by positivity)).trans ?_
  rw [mul_left_comm,show ‖y-p‖^d = ‖y-p‖^(d-1)*‖y-p‖ by
    rw [← pow_succ,Nat.sub_add_cancel hd],mul_inv_rev,mul_comm ‖y-p‖⁻¹,
    mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ hr.le h.le _))
    (norm_nonneg _)

lemma cut_bound_all (hr : 0 < r) (p y : V) (hy : y ∈ away p r) :
    ‖cauchy (coords d) d p y‖ ≤ ‖coords d‖ * (r^(d-1))⁻¹ := by
  cases d with
  | zero =>
    have he : y = p := Subsingleton.elim _ _
    change r < ‖y-p‖ at hy
    rw [he,sub_self,norm_zero] at hy
    exact (hr.not_ge hy.le).elim
  | succ d => exact cut_bound hr (by omega) p y hy

lemma normal_bound (hy : y ∈ D.boundary) : ‖normalMatrix D y‖ ≤ ‖coords d‖ := by
  unfold normalMatrix
  simpa only [D.norm_normal_of_mem_boundary hy,mul_one] using (coords d).le_opNorm (D.normal y)

def KL (D : SmoothDomain d) (p y : V) := cauchy (coords d) d p y * normalMatrix D y
def KA (D : SmoothDomain d) (p y : V) := normalMatrix D p * cauchy (coords d) d y p

lemma kernel_meas : Measurable (kernelPair (coords d)) := by
  have h : Measurable (fun p : V × V => p.2 - p.1) := measurable_snd.sub measurable_fst
  exact (h.norm.pow_const d).inv.smul ((coords d).continuous.measurable.comp h)

lemma normal_meas (D : SmoothDomain d) : Measurable (normalMatrix D) :=
  (coords d).continuous.measurable.comp (measurableNormal D)

lemma left_meas (D : SmoothDomain d) :
    Measurable (fun z : V × V => KL D z.1 z.2) :=
  kernel_meas.mul ((normal_meas D).comp measurable_snd)

lemma adj_meas (D : SmoothDomain d) :
    Measurable (fun z : V × V => KA D z.1 z.2) :=
  by
  have h : Measurable (fun p : V × V => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hw : Measurable (fun z : V × V => cauchy (coords d) d z.2 z.1) :=
    (h.norm.pow_const d).inv.smul ((coords d).continuous.measurable.comp h)
  exact ((normal_meas D).comp measurable_fst).mul hw

def cutCost (d : ℕ) (r : ℝ) := ‖coords d‖ * (r^(d-1))⁻¹ * ‖coords d‖

lemma left_bound (hr : 0 < r) (hy : y ∈ D.boundary) (ha : y ∈ away p r) :
    ‖KL D p y‖ ≤ cutCost d r :=
  (norm_mul_le _ _).trans (mul_le_mul (cut_bound_all hr _ _ ha) (normal_bound hy)
    (norm_nonneg _) (by positivity))

lemma adj_bound (hr : 0 < r) (hp : p ∈ D.boundary) (ha : y ∈ away p r) :
    ‖KA D p y‖ ≤ cutCost d r := by
  rw [cutCost,mul_comm _ ‖coords d‖]
  exact (norm_mul_le _ _).trans (mul_le_mul (normal_bound hp)
    (cut_bound_all hr _ _ ((away_symm p y r).mpr ha)) (norm_nonneg _) (norm_nonneg (coords d)))

lemma bound_int {k : V → Ops d} {C : ℝ} (hk : Measurable k)
    (hb : ∀ y ∈ D.boundary, y ∈ away p r → ‖k y‖ ≤ C)
    (hf : Integrable f D.surfaceMeasure) :
    IntegrableOn (fun y => k y * f y) (away p r) D.surfaceMeasure := by
  refine ((hf.norm.const_mul C).integrableOn).mono'
    (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_of_ae D.ae_mem_boundary,ae_restrict_mem (away_meas p r)] with y hy ha
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb y hy ha) (norm_nonneg _))

lemma section_meas {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (k : A → A → B) (hk : Measurable (fun z : A × A => k z.1 z.2)) (p : A) : Measurable (k p) :=
  hk.comp ((measurable_const (a := p)).prodMk (measurable_id (α := A)))

lemma left_int (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    IntegrableOn (fun y => cauchy (coords d) d p y * normalMatrix D y * f y)
      (away p r) D.surfaceMeasure :=
  bound_int (p := p) (r := r) (k := KL D p) (C := cutCost d r)
    (section_meas _ (left_meas D) p)
    (fun _ hy ha => left_bound hr hy ha) hf

lemma adj_int (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    IntegrableOn (fun y => normalMatrix D p * cauchy (coords d) d y p * f y)
      (away p r) D.surfaceMeasure :=
  bound_int (p := p) (r := r) (k := KA D p) (C := ‖normalMatrix D p‖ * (‖coords d‖ * (r^(d-1))⁻¹))
    (section_meas _ (adj_meas D) p)
    (fun y _ ha => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (cut_bound_all hr _ _ ((away_symm p y r).mpr ha)) (norm_nonneg (normalMatrix D p)))) hf

lemma skew_int (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    IntegrableOn (fun y => kernelSum D 0 p y * f y) (away p r) D.surfaceMeasure := by
  simp_rw [← skew_difference,sub_mul]
  exact (adj_int hr hf p).sub (left_int hr hf p)

theorem cut_difference (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    cutAdj D r f p - cutLeft D r f p = cutSkew D r f p := by
  unfold cutAdj cutLeft cutSkew
  simp_rw [← skew_difference,sub_mul]
  rw [integral_sub (adj_int hr hf p) (left_int hr hf p),smul_sub]


end Szego.Geometry.Jump
