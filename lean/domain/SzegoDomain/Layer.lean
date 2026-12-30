import SzegoDomain.CliffordFlux
import ClassicalAnalysis.Calculus.ParametricSmoothWeighted

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

lemma cauchy_left (fr : Szego.Frame (axes d) X) (hd : 0 < d) {z y : V} (hy : y ≠ z) :
    leftD (axes d) (X ∘ axes d) (cauchy X d z) y = 0 := by
  unfold leftD
  simp only [(cauchy_deriv hd hy X).2, Function.comp_apply, mul_add, mul_smul_comm,
    fr.sq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum]
  have hx := congrArg (fun a => a * X (y-z)) (expand_frame (axes d) X (y-z))
  simp only [Finset.sum_mul, smul_mul_assoc, cliff_sq fr] at hx
  rw [hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, ← add_smul]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  rw [pow_add]
  convert zero_smul ℝ (1 : A) using 2
  field_simp
  ring

lemma cauchy_swap (X : V →L[ℝ] A) (z y : V) : cauchy X d z y = -cauchy X d y z := by
  rw [cauchy,cauchy,← neg_sub z y,norm_neg,map_neg,smul_neg]

lemma pair_left (fr : Szego.Frame (axes d) X) (hd : 0 < d) {z y : V} (hy : z ≠ y) :
    (∑ i, X (axes d i) * fderiv ℝ (kernelPair X) (z,y) (axes d i,0)) = 0 := by
  have h := ((kernelPair_smooth X (p := (z,y)) hy).differentiableAt (by simp)).hasFDerivAt
  have hl : HasFDerivAt (fun x : V => (x,y)) (ContinuousLinearMap.inl ℝ V V) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const y z)
  have eq : (kernelPair X ∘ (fun x => (x,y))) = -(cauchy X d y) :=
    funext fun x => cauchy_swap X x y
  have he := h.comp z hl
  rw [eq] at he
  have hh := he.unique (cauchy_deriv hd hy X).1.hasFDerivAt.neg
  have ev (v : V) : fderiv ℝ (kernelPair X) (z,y) (v,0) = -pd v (cauchy X d y) z :=
    DFunLike.congr_fun hh v
  simp_rw [ev, mul_neg, Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr (cauchy_left fr hd hy)

variable [CompleteSpace A]

def layer (D : SmoothDomain d) (X : V →L[ℝ] A) (F : V → A) (z : V) :=
  ∫ y, cauchy X d z y * F y ∂D.surfaceMeasure

theorem layer_inner (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X)
    {F : V → A} (hf : Integrable F D.surfaceMeasure) {z : V} (hz : z ∈ D.inner) :
    ContDiffAt ℝ ∞ (layer D X F) z ∧ leftD (axes d) (X ∘ axes d) (layer D X F) z = 0 := by
  classical
  let w := D.boundary.indicator F
  let W : Set (V × V) := {p | p.1 ≠ p.2}
  have ho : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  have hk : ContDiffOn ℝ ∞ (kernelPair X) W :=
    fun _ h => (kernelPair_smooth X h).contDiffWithinAt
  have hs := D.isCompact_boundary
  have hw : Integrable w D.surfaceMeasure := hf.indicator hs.measurableSet
  have hn : ∀ y ∉ D.boundary, w y = 0 := fun _ hy => indicator_of_notMem hy _
  have hu (x) (hx : x ∈ D.inner) (y) (hy : y ∈ D.boundary) : (x,y) ∈ W := by
    intro e
    have h : x = y := e
    exact (show D.ρ x < 0 from hx).ne (h.symm ▸ (show D.ρ y = 0 from hy))
  let B := ContinuousLinearMap.mul ℝ A
  have eq : layer D X F = fun x => ∫ y, B (kernelPair X (x,y)) (w y) ∂D.surfaceMeasure := by
    funext x
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [show w y = F y from indicator_of_mem hy F]
    rfl
  rw [eq]
  refine ⟨(contDiffOn_integral_clm_apply ho hk hs hw hn B D.isOpen_inner hu).contDiffAt
    (D.isOpen_inner.mem_nhds hz),?_⟩
  obtain ⟨hi,he⟩ := hasFDerivAt_integral_clm_apply ho hk hs hw hn B D.isOpen_inner hu hz
  let T : (V →L[ℝ] A) →L[ℝ] A :=
    ∑ i, (B (X (axes d i))).comp (ContinuousLinearMap.apply ℝ A (axes d i))
  rw [leftD]
  unfold pd
  rw [he.fderiv]
  have ht (L : V →L[ℝ] A) : T L = ∑ i, X (axes d i) * L (axes d i) := by
    simp only [T, sum_apply]
    rfl
  simp only [Function.comp_apply]
  rw [← ht, ← T.integral_comp_comm hi]
  apply integral_eq_zero_of_ae
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [ht]
  change (∑ i, X (axes d i) * (fderiv ℝ (kernelPair X) (z,y) (axes d i,0) * w y)) = 0
  simp_rw [← mul_assoc, ← Finset.sum_mul, pair_left fr hd (show z ≠ y from hu z hz y hy), zero_mul]

end Szego.Geometry
