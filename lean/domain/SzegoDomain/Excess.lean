import SzegoDomain.NewtonTail

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def excess (f : V → ℝ) (b : ℝ) (x : V) := max (f x - b) 0

lemma excess_int (D : SmoothDomain d) {f : V → ℝ} (hf : Integrable f D.surfaceMeasure)
    (b : ℝ) : Integrable (excess f b) D.surfaceMeasure := by
  have he := hf.sub (integrable_const b)
  exact he.sup (integrable_const (0:ℝ))

lemma tail_contraction (D : SmoothDomain d) (hd : 2 ≤ d) {m : ℕ} {ε : ℝ}
    (he : ∀ x ∈ D.boundary, (∫ y, tail m x y ∂D.surfaceMeasure) ≤ ε)
    {u : V → ℝ} (hi : Integrable u D.surfaceMeasure) (hu : ∀ y, 0 ≤ u y) :
    (∫ x, ∫ y, tail m x y * u y ∂D.surfaceMeasure ∂D.surfaceMeasure) ≤
      ε * ∫ x, u x ∂D.surfaceMeasure := by
  have h := tail_prod_int D hd m hi
  rw [← integral_const_mul]
  have hj := integral_prod_symm _ h
  rw [integral_prod _ h] at hj
  refine hj.trans_le (integral_mono_ae h.integral_prod_right (hi.const_mul _) ?_)
  filter_upwards [D.ae_mem_boundary] with y hy
  simp only [integral_mul_const]
  have h' : (∫ x, tail m x y ∂D.surfaceMeasure) ≤ ε := by
    simp_rw [tail_symm m _ y]
    exact he y hy
  exact mul_le_mul_of_nonneg_right h' (hu _)

lemma quantitative_domination (D : SmoothDomain d) (hd : 2 ≤ d)
    (C : ℝ) (hc : 0 < C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {f : V → ℝ}, Integrable f D.surfaceMeasure → (∀ x, 0 ≤ f x) →
      ∀ {A : ℝ}, 0 ≤ A →
      (∀ᵐ x ∂D.surfaceMeasure, f x ≤ A + C *
        ∫ y, newton x y d * f y ∂D.surfaceMeasure) →
      ∀ᵐ x ∂D.surfaceMeasure, f x ≤ 2 * (A + L * ∫ y, f y ∂D.surfaceMeasure) := by
  let ε := (2*C)⁻¹
  obtain ⟨m,hm⟩ := small_tail D hd (show 0 < ε by unfold ε;positivity)
  refine ⟨C*m,by positivity,?_⟩
  intro f hf hn A ha h
  let a := ∫ y, f y ∂D.surfaceMeasure
  have hA : 0 ≤ a := integral_nonneg hn
  let b := 2*(A+C*(m*a))
  have hb : 0 ≤ b := by unfold b;positivity
  let u := excess f b
  have hu : ∀ y, 0 ≤ u y := fun _ => le_max_right _ _
  have hi := excess_int D hf b
  have ht := tail_prod_int D hd m hi
  have hf' : Integrable (fun p : V × V => newton p.1 p.2 d * f p.2) (doubleWall D) := by
    refine (weak_product D hd hf).swap.congr (Eventually.of_forall fun p => ?_)
    change newton p.2 p.1 d * f p.2 = _
    unfold newton
    rw [norm_sub_rev]
  have hε : C*ε = 1/2 := by unfold ε;field_simp
  have he : ∀ᵐ x ∂D.surfaceMeasure, u x ≤ C * ∫ y, tail m x y * u y ∂D.surfaceMeasure := by
    filter_upwards [D.ae_mem_boundary,h,ht.prod_right_ae,hf'.prod_right_ae] with x hx h1 h2 h3
    have h4 := (tail_cont D hd m).1 x
    have h5 : (∫ y, newton x y d * f y ∂D.surfaceMeasure) ≤
        m*a + (b * (∫ y, tail m x y ∂D.surfaceMeasure) +
        ∫ y, tail m x y * u y ∂D.surfaceMeasure) := by
      let μ := D.surfaceMeasure
      have hu' : Integrable (fun y => tail m x y * u y) μ := h2
      have hn' : Integrable (fun y => newton x y d * f y) μ := h3
      unfold a
      rw [← integral_const_mul,← integral_const_mul,
        ← integral_add (h4.const_mul b) hu']
      have he' : Integrable (fun y => b*tail m x y + tail m x y*u y) μ :=
        (h4.const_mul b).add hu'
      rw [← integral_add (hf.const_mul (m:ℝ)) he']
      apply integral_mono hn' ((hf.const_mul _).add he')
      intro y
      have h6 : newton x y d ≤ (m:ℝ) + tail m x y :=
        by unfold tail;linarith [le_max_left (newton x y d - m) 0]
      have h7 : f y ≤ b+u y := by unfold u excess;linarith [le_max_left (f y-b) 0]
      change newton x y d * f y ≤ m*f y + (b*tail m x y + tail m x y*u y)
      nlinarith only [mul_le_mul_of_nonneg_right h6 (hn y),
        mul_le_mul_of_nonneg_left h7 (tail_nn m x y)]
    apply max_le
    · have H := mul_le_mul_of_nonneg_left (hm x hx) hb
      have hb' : b = 2*(A+C*(m*a)) := rfl
      nlinarith only [hb',h1,mul_le_mul_of_nonneg_left h5 hc.le,
        mul_le_mul_of_nonneg_left H hc.le,congrArg (b * ·) hε]
    · exact mul_nonneg hc.le (integral_nonneg fun y => mul_nonneg (tail_nn _ _ _) (hu _))
  have hz := integral_mono_ae hi (ht.integral_prod_left.const_mul C) he
  change (∫ x, u x ∂D.surfaceMeasure) ≤
    ∫ x, C * (∫ y, tail m x y * u y ∂D.surfaceMeasure) ∂D.surfaceMeasure at hz
  rw [integral_const_mul] at hz
  have hsum := hz.trans (mul_le_mul_of_nonneg_left (tail_contraction D hd hm hi hu) hc.le)
  rw [← mul_assoc,hε] at hsum
  have hzero : (∫ x, u x ∂D.surfaceMeasure) = 0 := by linarith [integral_nonneg (μ := D.surfaceMeasure) hu]
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hu) hi).mp hzero
  rw [mul_assoc C]
  filter_upwards [hae] with x hx
  exact sub_nonpos.mp ((le_max_left (f x-b) 0).trans_eq hx)

lemma integral_domination (D : SmoothDomain d) (hd : 2 ≤ d)
    {f : V → ℝ} (hf : Integrable f D.surfaceMeasure) (hn : ∀ x, 0 ≤ f x)
    {A C : ℝ} (ha : 0 ≤ A) (hc : 0 < C)
    (h : ∀ᵐ x ∂D.surfaceMeasure, f x ≤ A + C *
      ∫ y, newton x y d * f y ∂D.surfaceMeasure) :
    ∃ b : ℝ, ∀ᵐ x ∂D.surfaceMeasure, f x ≤ b := by
  obtain ⟨L,_,he⟩ := quantitative_domination D hd C hc
  exact ⟨_,he hf hn ha h⟩

end KS
end Szego.Geometry
