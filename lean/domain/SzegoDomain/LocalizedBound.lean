import SzegoDomain.ProjectionSource

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def sizeOne (D : SmoothDomain d) (h : OperatorWall D) :=
  ∫ y, ‖h y‖ ∂D.surfaceMeasure

lemma sizeOne_nonneg (D : SmoothDomain d) (h : OperatorWall D) : 0 ≤ sizeOne D h :=
  integral_nonneg fun _ => norm_nonneg _

lemma wallLp_int (D : SmoothDomain d) (h : OperatorWall D) :
    Integrable (h : V → Ops d) D.surfaceMeasure := (Lp.memLp _).integrable (by norm_num)

lemma weight_move {x y : V} (hne : x ≠ y) {a b L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 ≤ L) (he : a ≤ b + L*‖x-y‖) :
    a^(d-2)*newton x y d ≤ 2^(d-2) * (b^(d-2)*newton x y d + L^(d-2)) := by
  let k := d-2
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hn : 0 ≤ newton x y d := by unfold newton;positivity
  rcases le_total (L*‖x-y‖) b with h|h
  · have hu := pow_le_pow_left₀ ha (by linarith : a ≤ 2*b) k
    rw [mul_pow] at hu
    exact (mul_le_mul_of_nonneg_right hu hn).trans
      (by rw [mul_assoc];gcongr;exact le_add_of_nonneg_right (by positivity))
  · have hu := pow_le_pow_left₀ ha (by linarith : a ≤ 2*(L*‖x-y‖)) k
    rw [mul_pow,mul_pow] at hu
    refine (mul_le_mul_of_nonneg_right hu hn).trans ?_
    rw [mul_assoc,mul_assoc,show ‖x-y‖^k * newton x y d = 1 by
      unfold newton k;field_simp,mul_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

lemma move_bound {D : SmoothDomain d} {x y : V} (hn : x ≠ y)
    {C L : ℝ} (hC : 0 < C) (hL : 0 ≤ L) {χ : V → ℝ}
    (ha : 0 ≤ χ x) (hb : 0 ≤ χ y) (hl : |χ x-χ y| ≤ L * ‖x-y‖)
    (hk : ‖kernelSum D 0 x y‖ ≤ C * newton x y d) (h : OperatorWall D) :
    χ x^(d-2) * ‖kernelSum D 0 x y * h y‖ ≤
      C*2^(d-2) * (newton x y d * (χ y^(d-2)*‖h y‖) + L^(d-2)*‖h y‖) := by
  have hw := weight_move hn ha hb hL (by linarith [(abs_le.mp hl).2])
  have he := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg (h y)))
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ χ x^(d-2)),
    mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ C*‖h y‖)]

theorem localized_bound (D : SmoothDomain d) (hd : 2 ≤ d) {χ : V → ℝ}
    (hs : ContDiff ℝ ∞ χ) (hu : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : OperatorWall D, ∀ A : ℝ, 0 ≤ A →
      (∀ᵐ x ∂D.surfaceMeasure, χ x^(d-2) *
        ‖integralOp D 0 h x + sphereArea d • h x‖ ≤ A) →
      ∀ᵐ x ∂D.surfaceMeasure, χ x^(d-2)*‖h x‖ ≤ K * (A + sizeOne D h) := by
  obtain ⟨L,_,hL,_,_,hl⟩ := smooth_bounds D hs
  obtain ⟨C,hC,hk⟩ := size_bound D hd
  have hσ := sphereArea_pos (by omega : 0 < d)
  let b := C*2^(d-2)
  have hb : 0 < b := by unfold b;positivity
  obtain ⟨M,hM,hm⟩ := quantitative_domination D hd _ (div_pos hb hσ)
  let K := 2 * ((1 + b*L^(d-2)) / sphereArea d + M)
  refine ⟨K,by unfold K;positivity,?_⟩
  intro h A ha he
  let f := fun y => χ y^(d-2)*‖h y‖
  have hfn (y) : 0 ≤ f y := mul_nonneg (pow_nonneg (hu y).1 _) (norm_nonneg _)
  have hfle (y) : f y ≤ ‖h y‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hu y).1 (hu y).2)
  have hf : Integrable f D.surfaceMeasure :=
    (wallLp_int D h).norm.mono' ((hs.continuous.pow _).aestronglyMeasurable.mul
      (wallLp_int D h).norm.aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hfn y)];exact hfle y)
  have hi : Integrable (fun p : V × V => newton p.1 p.2 d * f p.2) (doubleWall D) := by
    refine (weak_product D hd hf).swap.congr (Eventually.of_forall fun p => ?_)
    change newton p.2 p.1 d * f p.2 = _
    unfold newton
    rw [norm_sub_rev]
  have hnorm := sizeOne_nonneg D h
  let c := (A + b*(L^(d-2)*sizeOne D h)) / sphereArea d
  have hc : 0 ≤ c := by unfold c;positivity
  have hg : ∀ᵐ x ∂D.surfaceMeasure, f x ≤ c + (b / sphereArea d) *
      ∫ y, newton x y d * f y ∂D.surfaceMeasure := by
    filter_upwards [he,D.ae_mem_boundary,hi.prod_right_ae] with x hx hy h1
    let I := ∫ y, newton x y d * f y ∂D.surfaceMeasure
    have h2 : χ x^(d-2) * ‖integralOp D 0 h x‖ ≤ b*(I + L^(d-2)*sizeOne D h) := by
      have h3 : Integrable (fun y => newton x y d * f y) D.surfaceMeasure := h1
      have h4 := (wallLp_int D h).norm.const_mul (L^(d-2))
      have h5 : Integrable (fun y => newton x y d*f y + L^(d-2)*‖h y‖) D.surfaceMeasure :=
        h3.add h4
      refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (pow_nonneg (hu x).1 _)).trans ?_
      unfold I sizeOne
      rw [← integral_const_mul,← integral_const_mul,← integral_add h3 h4,← integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ =>
        mul_nonneg (pow_nonneg (hu x).1 _) (norm_nonneg _)) (h5.const_mul b)
      filter_upwards [D.ae_mem_boundary,(smooth_surface D hd).nonatomic x
        (by rwa [D.frontier_inner])] with y hyy hn
      exact move_bound hn hC hL (hu x).1 (hu y).1 (hl x hy y hyy) (hk x hy y hyy hn) h
    have hw := norm_sub_le (integralOp D 0 h x + sphereArea d • h x) (integralOp D 0 h x)
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hσ.le] at hw
    have hw' := mul_le_mul_of_nonneg_left hw (pow_nonneg (hu x).1 (d-2))
    change χ x^(d-2)*‖h x‖ ≤ c + b / sphereArea d * I
    unfold c
    rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ hσ]
    linarith only [hw',hx,h2]
  have he' := hm hf hfn hc hg
  have hsum : (∫ y, f y ∂D.surfaceMeasure) ≤ sizeOne D h := integral_mono hf (wallLp_int D h).norm hfle
  filter_upwards [he'] with x hx
  refine hx.trans ?_
  unfold c K
  rw [mul_assoc (2:ℝ),add_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hσ.le
    linarith only [hnorm,show 0 ≤ b*L^(d-2)*A by positivity]
  · exact mul_le_mul_of_nonneg_left (hsum.trans (le_add_of_nonneg_left ha)) hM

end KS
end Szego.Geometry
