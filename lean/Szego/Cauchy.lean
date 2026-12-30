import Szego.Geometry
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Exterior Cauchy tests and their scalar radial moments. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {b : OrthonormalBasis (Fin d) ℝ E} {X : E →L[ℝ] A}

lemma expand_frame (b : OrthonormalBasis (Fin d) ℝ E) (X : E →L[ℝ] A) (u : E) :
    ∑ i, ⟪u,b i⟫ • X (b i) = X u := by
  have h := congrArg X (b.sum_repr u)
  simpa only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, real_inner_comm u] using h

lemma cliff_anti (fr : Frame b X) (u v : E) :
    X u * X v + X v * X u = (2 * ⟪u,v⟫) • (1 : A) := by
  have e (i j : Fin d) : X (b i) * X (b j) + X (b j) * X (b i) =
      (2 * ⟪b i,b j⟫) • (1 : A) := by
    rw [(orthonormal_iff_ite.mp b.orthonormal) i j]
    by_cases ij : i = j
    · subst i; simp [fr.sq, two_smul]
    · rw [fr.anti i j ij]; simp [ij]
  have t (i : Fin d) : X (b i) * X v + X v * X (b i) = (2 * ⟪b i,v⟫) • (1 : A) := by
    conv_lhs => rw [← expand_frame b X v]
    conv_rhs => rw [← b.sum_repr v]
    simp only [mul_sum, sum_mul, inner_sum, smul_mul_assoc, mul_smul_comm,
      ← sum_add_distrib, ← smul_add, e, sum_smul, inner_smul_right, OrthonormalBasis.repr_apply_apply,
      smul_smul, mul_left_comm (2 : ℝ), real_inner_comm v]
  conv_lhs => rw [← expand_frame b X u]
  conv_rhs => rw [← b.sum_repr u]
  simp only [mul_sum, sum_mul, sum_inner, smul_mul_assoc, mul_smul_comm,
    ← sum_add_distrib, ← smul_add, t, sum_smul, real_inner_smul_left, OrthonormalBasis.repr_apply_apply,
    smul_smul, mul_left_comm (2 : ℝ), real_inner_comm u]

lemma cliff_sq (fr : Frame b X) (u : E) : X u * X u = ‖u‖^2 • (1 : A) := by
  have h := cliff_anti fr u u
  rw [real_inner_self_eq_norm_sq, mul_smul, ← two_smul ℝ] at h
  exact (smul_right_inj (show (2 : ℝ) ≠ 0 by norm_num)).mp h

/-- Derivative of the radial factor (squared distance as input). -/
lemma inv_root_power {r : ℝ} (hr : 0 < r) (hd : 0 < d) :
    HasDerivAt (fun t : ℝ => (Real.sqrt t ^ d)⁻¹)
      (-(d : ℝ) / (2 * r^(d+2))) (r^2) := by
  have h := ((Real.hasDerivAt_sqrt (show r^2 ≠ 0 by positivity)).fun_pow d).inv
    (show Real.sqrt (r^2) ^ d ≠ 0 by rw [Real.sqrt_sq hr.le]; positivity)
  simp only [Real.sqrt_sq hr.le] at h
  convert h using 1
  have he : r ^ (d-1) = r^d/r := by
    rw [eq_div_iff hr.ne', ← pow_succ, Nat.sub_add_cancel hd]
  rw [he, pow_add]
  field_simp

def cauchy (X : E →L[ℝ] A) (d : ℕ) (z y : E) := (‖y-z‖^d)⁻¹ • X (y-z)

lemma cauchy_C1 {z y : E} (hy : y ≠ z) (X : E →L[ℝ] A) :
    ContDiffAt ℝ 1 (cauchy X d z) y := by
  have hs : ContDiffAt ℝ 1 (fun x => x-z) y := contDiffAt_id.sub contDiffAt_const
  have hn := sub_ne_zero.mpr hy
  exact (((hs.norm ℝ hn).pow d).inv (pow_ne_zero d (norm_ne_zero_iff.mpr hn))).smul
    (X.contDiff.contDiffAt.comp y hs)

lemma cauchy_deriv {z y : E} (hd : 0 < d) (hy : y ≠ z) (X : E →L[ℝ] A) :
    DifferentiableAt ℝ (cauchy X d z) y ∧
    ∀ w : E, pd w (cauchy X d z) y =
      (‖y-z‖^d)⁻¹ • X w +
      (-(d : ℝ)/‖y-z‖^(d+2)) • (⟪y-z,w⟫ • X (y-z)) := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const z
  have hsq := hsub.norm_sq
  have ht := (inv_root_power (norm_pos_iff.mpr (sub_ne_zero.mpr hy)) hd).comp_hasFDerivAt y hsq
  have hr : HasFDerivAt (fun t => (‖t-z‖^d)⁻¹)
      ((-(d : ℝ)/(2 * ‖y-z‖^(d+2))) • (2 • (innerSL ℝ (y-z)))) y := by
    simpa only [Function.comp_def, id_eq, Real.sqrt_sq (norm_nonneg _),
      ContinuousLinearMap.comp_id] using ht
  have h := hr.fun_smul (X.hasFDerivAt.comp y hsub)
  refine ⟨h.differentiableAt, fun w => ?_⟩
  change fderiv ℝ (fun t => (‖t-z‖^d)⁻¹ • (X ∘ fun t => id t - z) t) y w = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, Function.comp_apply, id_eq, smul_eq_mul, two_smul]
  congr 1
  rw [smul_smul]
  congr 1
  ring

theorem cauchy_right {z y : E} (fr : Frame b X) (hd : 0 < d) (hy : y ≠ z) :
    rightD b (X ∘ b) (cauchy X d z) y = 0 := by
  unfold rightD
  simp only [(cauchy_deriv hd hy X).2, Function.comp_apply, add_mul, smul_mul_assoc,
    fr.sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  rw [← Finset.smul_sum]
  have hx := congrArg (fun a => X (y-z) * a) (expand_frame b X (y-z))
  simp only [mul_sum, mul_smul_comm, cliff_sq fr] at hx
  rw [hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, ← add_smul]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  rw [pow_add]
  convert zero_smul ℝ (1 : A) using 2
  field_simp
  ring


variable [MeasurableSpace E] {Ω : Set E} {a z : E} {μ : Measure E} {F : E → A}

/-- Scalar radial moment of a measure, with poles allowed in every hole. -/
def ExteriorMean (Ω : Set E) (μ : Measure E) (a : E) (d : ℕ) : Prop :=
  ∀ z ∉ closure Ω, (∫ y, radial a z y d ∂μ) = μ.real Set.univ / ‖z-a‖^(d-2)

theorem cauchy_mean (fr : Frame b X) (hd : 0 < d)
    (supp : WallSupport Ω μ) (rep : Reproduces Ω μ a b X F)
    (const : ∀ x ∈ closure Ω, F x = F a)
    (norm : μ.real Set.univ • F a = 1) (hz : z ∉ closure Ω) :
    Integrable (cauchy X d z) μ ∧
      (∫ y, cauchy X d z y ∂μ) = μ.real Set.univ • cauchy X d z a := by
  have aux (x : E) (hx : x ∈ closure Ω) : x ≠ z := fun h => hz (h ▸ hx)
  obtain ⟨hi,hm⟩ := rep (cauchy X d z)
    (fun x hx => cauchy_C1 (aux x hx) X)
    (fun x hx => cauchy_right fr hd (aux x (subset_closure hx)))
  have h : cauchy X d z =ᶠ[ae μ] fun y => μ.real Set.univ • (cauchy X d z y * F y) := by
    filter_upwards [supp.1] with y hy
    rw [const y (frontier_subset_closure hy), ← mul_smul_comm, norm, mul_one]
  refine ⟨(hi.smul (μ.real Set.univ)).congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_smul, hm]

variable [OpensMeasurableSpace E] [IsFiniteMeasure μ]

omit [InnerProductSpace ℝ E] in
lemma on_wall {f : E → ℝ} (hk : IsCompact (closure Ω))
    (supp : WallSupport Ω μ) (hf : ContinuousOn f (closure Ω)) : Integrable f μ := by
  have h : ∀ᵐ y ∂μ, y ∈ closure Ω := supp.1.mono fun _ hy => frontier_subset_closure hy
  have h' := hf.integrableOn_compact (μ := μ) hk
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h] at h'

theorem exterior_mean [Nontrivial A] [CompleteSpace A] (fr : Frame b X)
    (hd : 2 ≤ d) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (supp : WallSupport Ω μ) (rep : Reproduces Ω μ a b X F)
    (const : ∀ x ∈ closure Ω, F x = F a)
    (norm : μ.real Set.univ • F a = 1) : ExteriorMean Ω μ a d := by
  intro z hz
  have hy (y : E) (h : y ∈ closure Ω) : z ≠ y := fun he => hz (he.symm ▸ h)
  have ha' := hy a (subset_closure ha)
  obtain ⟨hi,hm⟩ := cauchy_mean fr (by omega : 0 < d) supp rep const norm hz
  let L := ContinuousLinearMap.mul ℝ A (X (z-a)) +
    (ContinuousLinearMap.mul ℝ A).flip (X (z-a))
  let S := (ContinuousLinearMap.id ℝ ℝ).smulRight ((-2 : ℝ) • (1 : A))
  have e (y : E) : L (cauchy X d z y) = S (radial a z y d) := by
    change X (z-a) * cauchy X d z y + cauchy X d z y * X (z-a) =
      radial a z y d • ((-2 : ℝ) • (1 : A))
    rw [cauchy, mul_smul_comm, smul_mul_assoc, ← smul_add, cliff_anti fr, smul_smul,
      smul_smul, norm_sub_rev y z, radial, ← neg_sub z y, inner_neg_right]
    congr 1
    ring
  have he : radial a z a d = 1/‖z-a‖^(d-2) := by
    rw [radial, real_inner_self_eq_norm_sq]
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha')
    apply (div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hn)).mpr
    rw [one_mul, ← pow_add, Nat.add_sub_of_le hd]
  have hr : Integrable (fun y => radial a z y d) μ := by
    apply on_wall hk supp
    unfold radial
    exact (continuousOn_const.inner (continuous_const.sub continuous_id).continuousOn).div
      ((continuous_const.sub continuous_id).norm.pow _).continuousOn
      (fun y h => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy y h))))
  have hEq : S (∫ y, radial a z y d ∂μ) = S (μ.real Set.univ / ‖z-a‖^(d-2)) := by
    rw [← S.integral_comp_comm hr]
    simp_rw [← e]
    rw [L.integral_comp_comm hi, hm, map_smul, e, he, ← map_smul, smul_eq_mul, mul_one_div]
  exact smul_left_injective ℝ (show (-2 : ℝ) • (1 : A) ≠ 0 from
    smul_ne_zero (by norm_num) one_ne_zero) hEq

end Szego.Geometry
