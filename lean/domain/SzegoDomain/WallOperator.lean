import SzegoDomain.FamilyEstimate

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

scoped instance compactWall (D : SmoothDomain d) : CompactSpace D.boundary :=
  isCompact_iff_compactSpace.mp D.isCompact_boundary
abbrev WallMap (D : SmoothDomain d) := C(D.boundary,Ops d)

open scoped Classical in
def zeroOff (D : SmoothDomain d) (f : WallMap D) (x : V) :=
  if hx : x ∈ D.boundary then f ⟨x,hx⟩ else 0

lemma zeroOff_on (f : WallMap D) {x : V} (hx : x ∈ D.boundary) :
    zeroOff D f x = f ⟨x,hx⟩ := dite_eq_left hx

lemma zeroOff_cont (D : SmoothDomain d) (f : WallMap D) :
    ContinuousOn (zeroOff D f) D.boundary := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : D.boundary.domRestrict (zeroOff D f) = f := funext fun x => zeroOff_on _ x.property
  rw [e]
  exact f.continuous

def restrictWall (D : SmoothDomain d) {f : V → Ops d} (hf : ContinuousOn f D.boundary) :
    WallMap D := ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩

def applyKernel (D : SmoothDomain d) (K : V × V → Ops d) (f : WallMap D) (x : V) :=
  ∫ y, K (x,y) * zeroOff D f y ∂D.surfaceMeasure

lemma WeakFamily.meas {K : Family d} (hk : WeakFamily d K) (t : ℝ) :
    Measurable (K t) := by
  have hr := (radius_zero d).smooth.continuous.measurable
  induction hk with
  | core A h =>
    exact ((hr.add (measurable_const (a := t))).pow_const (-(d:ℝ)/2)).smul
      h.smooth.continuous.measurable
  | add h g ih ig => exact ih.add ig
  | factor A h g ih =>
    have h1 : Measurable (regularPower (-1) t A) :=
      ((hr.add (measurable_const (a := t))).pow_const (-1:ℝ)).smul h.smooth.continuous.measurable
    exact h1.smul ih

lemma WeakFamily.off_diag {K : Family d} (hk : WeakFamily d K) {t : ℝ} (ht : 0 ≤ t)
    {x y : V} (hn : x ≠ y) : ContinuousAt (K t) (x,y) := by
  have hr : 0 < radiusSq (x,y)+t := add_pos_of_pos_of_nonneg
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) _) ht
  have hp (s : ℝ) : ContinuousAt (fun p : V × V => (radiusSq p+t)^s) (x,y) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hr.ne')).comp
      (f := fun p => radiusSq p+t) ((radius_zero d).smooth.continuous.continuousAt.add continuousAt_const)
  induction hk with
  | core A h => exact (hp _).smul h.smooth.continuous.continuousAt
  | add h g ih ig => exact ih.add ig
  | factor A h g ih => exact ((hp _).smul h.smooth.continuous.continuousAt).smul ih

lemma WeakFamily.uniform {K : Family d} (hk : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, x ≠ y →
      ‖K t (x,y)‖ ≤ C * newton x y d := by
  obtain ⟨C,hC,h⟩ := hk.bound D hd
  refine ⟨2*C+1,by positivity,?_⟩
  intro t ht x hx y hy hn
  have hu : 0 ≤ newton x y d := by unfold newton;positivity
  rcases ht.eq_or_lt with e|e
  · subst t
    exact (h 1 zero_lt_one x hx y hy hn).1.trans (mul_le_mul_of_nonneg_right (by linarith) hu)
  have hl : relError t x y ≤ 1 := by
    rw [relError,div_le_iff₀ (by positivity),one_mul]
    linarith [sq_nonneg ‖x-y‖]
  obtain ⟨h1,h2⟩ := h t e x hx y hy hn
  have h3 := norm_sub_le_norm_sub_add_norm_sub (K t (x,y)) (K 0 (x,y)) 0
  rw [sub_zero,sub_zero] at h3
  linarith only [h3,h1,h2,hu,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ C*newton x y d)]

lemma WeakFamily.integrands {K : Family d} (hk : WeakFamily d K) (D : SmoothDomain d)
    (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : WallMap D, ∀ x ∈ D.boundary,
      Integrable (fun y => K t (x,y) * zeroOff D f y) D.surfaceMeasure ∧
      ∀ᵐ y ∂D.surfaceMeasure, ‖K t (x,y) * zeroOff D f y‖ ≤ (C*‖f‖)*newton x y d := by
  obtain ⟨C,hC,h⟩ := hk.uniform D hd
  refine ⟨C,hC,?_⟩
  intro f x hx
  have hs : x ∈ frontier D.inner := by rwa [D.frontier_inner]
  have hw := smooth_surface D hd
  have hm : Measurable (fun y => K t (x,y)) := (hk.meas t).comp
    (show Measurable (fun y : V => (x,y)) from measurable_const.prodMk measurable_id)
  have hb : ∀ᵐ y ∂D.surfaceMeasure,
      ‖K t (x,y) * zeroOff D f y‖ ≤ (C*‖f‖)*newton x y d := by
    filter_upwards [D.ae_mem_boundary,hw.nonatomic _ hs] with y hy hn
    rw [zeroOff_on f hy,mul_right_comm C]
    exact (norm_mul_le _ _).trans (mul_le_mul (h t ht x hx y hy hn) (f.norm_coe_le_norm _)
      (norm_nonneg _) (by unfold newton;positivity))
  exact ⟨((hw.weak_singular _ hs).const_mul (C*‖f‖)).mono'
    (hm.aestronglyMeasurable.mul
      (SmoothDomain.aestronglyMeasurable_of_continuousOn (zeroOff_cont D f))) hb,hb⟩

end KS
end Szego.Geometry
