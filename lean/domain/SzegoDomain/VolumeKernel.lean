import SzegoDomain.CentralPotential

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma local_singularity (hd : 0 < d) (R : ℝ) :
    IntegrableOn (fun x : V => 1 / ‖x‖^(d-1)) (ball 0 R) := by
  let μ := (volume : Measure V).restrict (ball 0 R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h (t : ℝ) (ht : 0 < t) :
      μ.real (ball 0 t) ≤ volume.real (ball (0:V) 1) * t^(d-1+1) := by
    have he := ENNReal.toReal_mono (measure_ball_lt_top (μ := (volume : Measure V)) (x := 0) (r := t)).ne
      (Measure.restrict_apply_le (μ := volume) (ball 0 R) (ball 0 t))
    rw [Measure.addHaar_ball_of_pos (volume : Measure V) 0 ht,finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_comm] at he
    rw [Nat.sub_add_cancel hd]
    exact he
  simpa only [μ,IntegrableOn,zero_sub,norm_neg] using weak_kernel h

lemma kernel_measurable :
    Measurable (Function.uncurry (cauchy (coords d) d)) := by
  unfold Function.uncurry cauchy
  exact (((continuous_snd.sub continuous_fst).norm.pow _).measurable.inv).smul
    ((coords d).continuous.comp (continuous_snd.sub continuous_fst)).measurable

lemma truncated_kernel (hd : 0 < d) (R : ℝ) :
    Integrable ((ball (0 : V) R).indicator (cauchy (coords d) d 0)) := by
  refine (integrable_indicator_iff (f := cauchy (coords d) d 0)
    (μ := volume) (show MeasurableSet (ball (0:V) R) from measurableSet_ball)).mpr ?_
  have hm : Measurable (cauchy (coords d) d 0) := by
    unfold cauchy
    simp only [sub_zero]
    exact ((continuous_norm.pow d).measurable.inv).smul (coords d).continuous.measurable
  refine ((local_singularity hd R).const_mul ‖coords d‖).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases h : x = 0
  · subst x
    simp only [cauchy,sub_zero,map_zero,smul_zero,norm_zero]
    positivity
  have hp := norm_pos_iff.mpr h
  rw [cauchy,sub_zero,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((coords d).le_opNorm x) (by positivity :
    0 ≤ (‖x‖^d)⁻¹)).trans ?_
  rw [show ‖x‖^d = ‖x‖^(d-1)*‖x‖ by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp
  exact le_rfl

lemma kernel_support_bound (hd : 0 < d) {g : V → Ops d} (hg : Continuous g)
    (hs : HasCompactSupport g) {S : Set V} (hk : IsCompact S) :
    ∃ b : V → ℝ, Integrable b ∧
      ∀ y ∈ S, ∀ x, ‖g x * cauchy (coords d) d x y‖ ≤ b (y-x) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hg
  have hC' := (norm_nonneg _).trans (hC 0)
  have hc := (hk.prod hs).image (continuous_fst.sub continuous_snd)
  obtain ⟨R,hR⟩ := hc.isBounded.subset_ball 0
  let K := (ball (0:V) R).indicator (cauchy (coords d) d 0)
  refine ⟨fun z => C * ‖K z‖,(truncated_kernel hd R).norm.const_mul _,?_⟩
  intro y hy x
  by_cases hx : g x = 0
  · rw [hx,zero_mul,norm_zero]
    positivity
  have hm : y-x ∈ ball (0:V) R :=
    hR ⟨(y,x),⟨hy,subset_closure (show x ∈ Function.support g from hx)⟩,rfl⟩
  have he : K (y-x) = cauchy (coords d) d x y := by
    rw [show K (y-x) = _ from indicator_of_mem hm (cauchy (coords d) d 0),cauchy,sub_zero,cauchy]
  change _ ≤ C * ‖K (y-x)‖
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

lemma ambient_pair_int (D : SmoothDomain d) (hd : 0 < d) {g B : V → Ops d}
    (hg : Continuous g) (hs : HasCompactSupport g) (hb : Integrable B D.surfaceMeasure) :
    Integrable (fun p : V × V => g p.1 * cauchy (coords d) d p.1 p.2 * B p.2)
      (volume.prod D.surfaceMeasure) := by
  obtain ⟨b,hi,hbound⟩ := kernel_support_bound hd hg hs D.isCompact_boundary
  have hm : AEStronglyMeasurable (fun p : V × V => g p.1 * cauchy (coords d) d p.1 p.2 * B p.2)
      (volume.prod D.surfaceMeasure) :=
    (((hg.comp continuous_fst).aestronglyMeasurable.mul kernel_measurable.aestronglyMeasurable).mul
      (hb.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have h (y) (hy : y ∈ D.boundary) (x) :
      ‖g x * cauchy (coords d) d x y * B y‖ ≤ b (y-x)*‖B y‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hbound y hy x) (norm_nonneg _))
  have hint (y : V) := ((integrable_comp_sub_left b y).mpr hi).mul_const ‖B y‖
  apply (integrable_prod_iff' hm).mpr
  constructor
  · filter_upwards [D.ae_mem_boundary,hm.prodMk_right] with y hy hmy
    exact (hint y).mono' hmy (Eventually.of_forall (h y hy))
  · refine (hb.norm.const_mul (∫ z, b z)).mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [D.ae_mem_boundary,hm.prodMk_right] with y hy hmy
    have he := integral_mono ((hint y).mono' hmy (Eventually.of_forall (h y hy))).norm
      (hint y) (h y hy)
    rw [integral_mul_const,integral_sub_left_eq_self] at he
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact he

end Szego.Geometry
