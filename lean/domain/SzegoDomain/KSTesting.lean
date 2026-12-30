import SzegoDomain.KSIntegral

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def integralOp (D : SmoothDomain d) (t : ℝ) (f : V → Ops d) (x : V) :=
  ∫ y, kernelSum D t x y * f y ∂D.surfaceMeasure

variable {D : SmoothDomain d} {r t : ℝ}

theorem test_formula (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (ht : 0 ≤ t) (hr : t < r)
    {f : V → Ops d} (hi : Integrable f D.surfaceMeasure) {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ)
    {c : ℝ} (hc : ∀ y ∈ D.boundary,
      (∫ x, flux D.normal (offset D t y) x d ∂D.surfaceMeasure) = c) :
    (∫ p, tested D ψ f t p ∂doubleWall D) =
      (∫ x, ψ x • integralOp D t f x ∂D.surfaceMeasure) -
      ∫ y, (2 * ψ y * c) • f y ∂D.surfaceMeasure := by
  obtain ⟨_,M,_,_,hM,_⟩ := smooth_bounds D hs
  let a := fun p : V × V => ψ p.1 • productKernel D t f p
  let b := fun p : V × V => (2*ψ p.2) • correction D t f p
  have ha : Integrable a (doubleWall D) := by
    have h : Continuous (fun p : V × V => ψ p.1) := hs.continuous.comp continuous_fst
    exact (product_int s hd ht hr hi).bdd_smul M h.aestronglyMeasurable
      ((ae_walls D).mono fun _ hp => hM _ hp.1)
  have hb : Integrable b (doubleWall D) := by
    have h : Continuous (fun p : V × V => 2*ψ p.2) :=
      continuous_const.mul (hs.continuous.comp continuous_snd)
    refine (correction_int s hd ht hr hi).bdd_smul (2*M) h.aestronglyMeasurable ?_
    filter_upwards [ae_walls D] with p hp
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hM p.2 hp.2) (by norm_num)
  have he : tested D ψ f t = fun p => a p - b p := by
    funext p
    simp only [tested,compensated,a,b,productKernel,correction,sub_mul,smul_mul_assoc,
      one_mul,smul_smul]
  rw [he,integral_sub ha hb,integral_prod a ha,integral_prod_symm b hb]
  congr 1
  · unfold a productKernel integralOp
    simp only [integral_smul]
  · apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    unfold b correction
    simp only [integral_const_mul,integral_smul_const,hc y hy,smul_smul]

lemma off_integral (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (ht : 0 < t) (hr : t < r)
    {a : V} (ha : a ∈ D.inner) {x : V} (hx : x ∈ D.boundary) :
    integralOp D t (szegoTrace D ha).val x =
      normalMatrix D x * cauchy (coords d) d a (offset D t x) := by
  let z := offset D t x
  let k := (szegoTrace D ha).val
  let K := cauchy (coords d) d z
  have hz : z ∉ closure D.inner := offset_outside s ht hr hx
  have hp : 0 < d := by omega
  have hn (y) (hy : y ∈ closure D.inner) : y ≠ z := fun e => hz (e ▸ hy)
  obtain ⟨hi,he⟩ := szego_reproduces D hp ha K (fun y hy => cauchy_C1 (hn y hy) _)
    (fun y hy => cauchy_right (axes_frame d) hp (hn y (subset_closure hy)))
  have hnul : szegoProjection D (normalAction D k) = 0 :=
    project_normal_zero D (szegoTrace D ha).property
  have h0 := exterior_zero D hp _ hnul hz
  have hk := Para.cauchy_bdd D (show z ∉ D.boundary from fun h => hz (wall_closure D h))
  have hj : Integrable (fun y => K y * normalAction D k y) D.surfaceMeasure :=
    hk.integrable_mul (memLp_one_iff_integrable.mpr ((Lp.memLp _).integrable (by norm_num)))
  have eq : (fun y => kernelSum D t x y * k y) =ᶠ[ae D.surfaceMeasure]
      fun y => -(K y * normalAction D k y + normalMatrix D x * (K y * k y)) := by
    filter_upwards [normal_ae D k] with y hy
    have hneg (u v : Ops d) : -u * v = -(u*v) := by ext g i; rfl
    have hneg' (u v : Ops d) : u * -v = -(u*v) := by ext g i;simp
    rw [hy,kernelSum,shift_cauchy,hneg,hneg',add_mul,hneg,hneg,mul_assoc,mul_assoc,neg_add]
  unfold integralOp
  rw [integral_congr_ae eq,integral_neg,integral_add hj (hi.const_mul _),
    int_mul hi,he,show (∫ y, K y * normalAction D k y ∂D.surfaceMeasure) = 0 from h0,
    zero_add]
  change -(normalMatrix D x * cauchy (coords d) d z a) = _
  rw [cauchy_swap _ z a]
  have hneg (u v : Ops d) : u * -v = -(u*v) := by ext g i;simp
  rw [hneg,neg_neg]

end KS
end Szego.Geometry
