import SzegoDomain.KSLimit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d} {r t : ℝ} {x y : Space d}

lemma comp_int (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (ht : 0 ≤ t) (hr : t < r)
    {f : V → Ops d} (hi : Integrable f D.surfaceMeasure) :
    Integrable (tested D (fun _ => 1) f t) (doubleWall D) := by
  let C := 1*kernelBound d r + 2*scalarC d r 0 1 * ‖(1:Ops d)‖
  have hint := ((weak_product D hd hi.norm).swap).const_mul C
  refine hint.mono' ((measurableComp D t continuous_const).aestronglyMeasurable.mul
    (hi.comp_snd D.surfaceMeasure).aestronglyMeasurable) ?_
  filter_upwards [ae_walls D,without_diagonal D hd] with p hp hn
  have h (u : ℝ) (hu : 0 < u) (hu' : u < r) :
      ‖compensated D (fun _ => 1) u p.1 p.2‖ ≤ C * newton p.1 p.2 d :=
    comp_bound s hd hp.1 hp.2 hu hu' hn le_rfl zero_le_one
      (by simp) (by simp) (by simp)
  have hb : ‖compensated D (fun _ => 1) t p.1 p.2‖ ≤ C * newton p.1 p.2 d := by
    rcases ht.eq_or_lt with he|he
    · subst t
      apply le_of_tendsto (comp_tendsto D (fun _ => 1) hn).norm
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
        with u hu hu'
      exact h u hu hu'
    exact h _ he hr
  change ‖compensated D _ _ _ _ * f p.2‖ ≤ C * (newton p.2 p.1 d * ‖f p.2‖)
  rw [show newton p.2 p.1 d = newton p.1 p.2 d by unfold newton;rw [norm_sub_rev],← mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

def correction (D : SmoothDomain d) (t : ℝ) (f : V → Ops d) (p : V × V) :=
  flux D.normal (offset D t p.2) p.1 d • f p.2

lemma flux_bound (s : Rolling D.inner D.normal r) (hd : 2 ≤ d)
    (ht : 0 ≤ t) (hr : t < r) (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) (hn : x ≠ y) :
    ‖flux D.normal (offset D t x) y d‖ ≤ (2*r)⁻¹ * newton x y d + 1/t^(d-1) := by
  rcases ht.eq_or_lt with he|he
  · subst t
    have h := s.chord D.isOpen_inner (show y ∈ frontier D.inner by rwa [D.frontier_inner])
      (show x ∈ frontier D.inner by rwa [D.frontier_inner])
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    rw [offset,zero_smul,add_zero,flux,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp _)]
    refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [newton,show ‖x-y‖^d = ‖x-y‖^(d-2)*‖x-y‖^2 by rw [←pow_add,Nat.sub_add_cancel hd]]
    field_simp
    exact le_rfl
  · have hR := s.pos
    have hv := (offset_bounds s hx hy he hr).1
    have hp := he.trans_le hv
    have hs := abs_real_inner_le_norm (D.normal y) (offset D t x - y)
    rw [D.norm_normal_of_mem_boundary hy,one_mul] at hs
    rw [flux,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp _)]
    apply le_add_of_nonneg_of_le (by unfold newton;positivity)
    refine (div_le_div_of_nonneg_right hs (by positivity)).trans ?_
    rw [show ‖offset D t x-y‖^d = ‖offset D t x-y‖^(d-1)*‖offset D t x-y‖ by
      rw [← pow_succ,Nat.sub_add_cancel (show 0 < d by omega)]]
    field_simp
    gcongr

lemma correction_int (s : Rolling D.inner D.normal r) (hd : 2 ≤ d)
    (ht : 0 ≤ t) (hr : t < r) {f : V → Ops d} (hi : Integrable f D.surfaceMeasure) :
    Integrable (correction D t f) (doubleWall D) := by
  have h1 := ((weak_product D hd hi.norm).swap).const_mul (2*r)⁻¹
  have h2 := (hi.norm.comp_snd D.surfaceMeasure).const_mul (1/t^(d-1))
  refine (h1.add h2).mono' ((measurableFlux D t).aestronglyMeasurable.smul
    (hi.comp_snd D.surfaceMeasure).aestronglyMeasurable) ?_
  filter_upwards [ae_walls D,without_diagonal D hd] with p hp hn
  change ‖flux D.normal (offset D t p.2) p.1 d • f p.2‖ ≤
    (2*r)⁻¹ * (newton p.2 p.1 d * ‖f p.2‖) + 1/t^(d-1) * ‖f p.2‖
  rw [norm_smul,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (flux_bound s hd ht hr hp.2 hp.1 hn.symm) (norm_nonneg _)

def productKernel (D : SmoothDomain d) (t : ℝ) (f : V → Ops d) (p : V × V) :=
  kernelSum D t p.1 p.2 * f p.2

lemma product_int (s : Rolling D.inner D.normal r) (hd : 2 ≤ d)
    (ht : 0 ≤ t) (hr : t < r) {f : V → Ops d} (hi : Integrable f D.surfaceMeasure) :
    Integrable (productKernel D t f) (doubleWall D) := by
  refine ((comp_int s hd ht hr hi).add ((correction_int s hd ht hr hi).smul (2:ℝ))).congr
    (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply,Pi.smul_apply,tested,compensated,productKernel,correction,one_smul,
    sub_mul,smul_mul_assoc,one_mul,mul_one,mul_smul,sub_add_cancel]

end KS
end Szego.Geometry
