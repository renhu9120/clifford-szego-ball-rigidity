import SzegoDomain.InverseEvaluation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma positive_pow_deriv {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0)^n) (n * (max x 0)^(n-1)) x := by
  have hp (y : ℝ) : HasDerivAt (fun t : ℝ => t^n) (n * y^(n-1)) y := by
    simpa using (hasDerivAt_id' y).fun_pow n
  have hn' : n ≠ 0 := by omega
  have hn'' : n-1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le,zero_pow hn'',mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy),zero_pow hn']
  · subst x
    rw [max_self]
    apply hasDerivWithinAt_univ.mp
    rw [← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · rw [zero_pow hn'',mul_zero]
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro y hy
        rw [max_eq_right (show y ≤ 0 from hy),zero_pow hn']
      · simp [hn']
    · exact (hp 0).hasDerivWithinAt.congr (fun y hy => by rw [max_eq_left (show 0 ≤ y from hy)])
        (by simp)
  · rw [max_eq_left h.le]
    apply (hp x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]

lemma positive_pow_c1 {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℝ 1 (fun t : ℝ => (max t 0)^n) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (positive_pow_deriv hn x).differentiableAt,?_⟩
  rw [show deriv (fun t : ℝ => (max t 0)^n) = fun t : ℝ => (n:ℝ) * (max t 0)^(n-1) from
    funext fun x => (positive_pow_deriv hn x).deriv]
  fun_prop

def barrier (D : SmoothDomain d) (δ : ℝ) (x : V) := (max (D.ρ x + δ) 0)^3

def barrierForm (D : SmoothDomain d) (δ : ℝ) (x : V) : V →L[ℝ] ℝ :=
  (3 * (max (D.ρ x + δ) 0)^2) • fderiv ℝ D.ρ x

lemma barrier_smooth (D : SmoothDomain d) (δ : ℝ) :
    ContDiff ℝ 1 (barrier D δ) :=
  (positive_pow_c1 (by decide : 2 ≤ 3)).comp
    ((D.contDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).add contDiff_const)

lemma form_smooth (D : SmoothDomain d) (δ : ℝ) :
    ContDiff ℝ 1 (barrierForm D δ) := by
  have h : ContDiff ℝ 1 (fun y => (max (D.ρ y + δ) 0)^2) :=
    (positive_pow_c1 (by decide : 2 ≤ 2)).comp
      ((D.contDiff.of_le (by simp)).add contDiff_const)
  exact ((contDiff_const (c := (3 : ℝ))).mul h).smul (D.contDiff.fderiv_right (by simp))

lemma barrier_deriv (D : SmoothDomain d) (δ : ℝ) (x : V) :
    HasFDerivAt (barrier D δ) (barrierForm D δ x) x := by
  have h := (positive_pow_deriv (by decide : 2 ≤ 3) (D.ρ x + δ)).comp_hasFDerivAt x
    ((D.differentiable x).hasFDerivAt.add_const δ)
  norm_num at h
  exact h

def crossTerm (F G : V → V →L[ℝ] ℝ) (x : V) :=
  ∑ i, F x (axes d i) * G x (axes d i)

lemma div_scaled {f : V → ℝ} {G : V → V →L[ℝ] ℝ} {x : V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ G x) :
    ballDiv (fun y => f y • G y) x = f x * ballDiv G x + crossTerm (fderiv ℝ f) G x := by
  unfold ballDiv crossTerm
  rw [(hf.hasFDerivAt.fun_smul hg.hasFDerivAt).fderiv]
  simp only [axes, EuclideanSpace.basisFun_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

lemma continuous_div {F : V → V →L[ℝ] ℝ} {x : V} (hf : ContDiffAt ℝ 1 F x) :
    ContinuousAt (ballDiv F) x := by
  let T : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, (ContinuousLinearMap.apply ℝ ℝ (axes d i)).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (axes d i))
  have e : ballDiv F = T ∘ fderiv ℝ F := by
    funext y
    simp only [T, Function.comp_apply, sum_apply,axes,EuclideanSpace.basisFun_apply]
    rfl
  rw [e]
  exact T.continuous.continuousAt.comp (hf.continuousAt_fderiv (by simp))


lemma barrier_div (D : SmoothDomain d) (δ : ℝ) (x : V) :
    ballDiv (barrierForm D δ) x =
      3 * (max (D.ρ x + δ) 0)^2 * ballDiv (fderiv ℝ D.ρ) x +
        6 * max (D.ρ x + δ) 0 * ‖gradient D.ρ x‖^2 := by
  let f := fun y => 3 * (max (D.ρ y + δ) 0)^2
  have hg : ContDiff ℝ 1 (fderiv ℝ D.ρ) := D.contDiff.fderiv_right (by simp)
  have hh := (positive_pow_deriv (le_refl 2) (D.ρ x + δ)).comp_hasFDerivAt x
    ((D.differentiable x).hasFDerivAt.add_const δ)
  have hf : HasFDerivAt f ((6 * max (D.ρ x + δ) 0) • fderiv ℝ D.ρ x) x := by
    norm_num at hh
    rw [show 6 * max (D.ρ x + δ) 0 = 3 * (2 * max (D.ρ x + δ) 0) by ring,mul_smul]
    exact hh.const_smul (3:ℝ)
  change ballDiv (fun y => f y • fderiv ℝ D.ρ y) x = _
  rw [div_scaled hf.differentiableAt (hg.differentiable (by simp) x)]
  congr 1
  unfold crossTerm
  rw [hf.fderiv,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_apply,smul_eq_mul,D.fderiv_apply,axes,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right]
  simp
  ring

theorem positive_barrier (D : SmoothDomain d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D.inner, 0 ≤ ballDiv (barrierForm D δ) x ∧
      (-δ < D.ρ x → 0 < ballDiv (barrierForm D δ) x) := by
  obtain ⟨r,hr,_,c,hc,hg⟩ := D.exists_collar
  have hs : ContDiff ℝ 1 (fderiv ℝ D.ρ) := D.contDiff.fderiv_right (by simp)
  have hcont : Continuous (ballDiv (fderiv ℝ D.ρ)) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_div hs.contDiffAt
  obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hcont.continuousOn
  let δ := min r (c^2 / (|C|+1))
  have hd : 0 < δ := lt_min hr (by positivity)
  refine ⟨δ,hd,?_⟩
  intro x hx
  have hn : D.ρ x < 0 := hx
  rw [barrier_div]
  by_cases ht : -δ < D.ρ x
  · have hp : 0 < D.ρ x + δ := by linarith
    rw [max_eq_left hp.le]
    have hgc := hg x (by rw [abs_of_neg hn];exact le_trans (by linarith : -D.ρ x ≤ δ) (min_le_left _ _))
    have h1 := hC x (subset_closure hx)
    rw [Real.norm_eq_abs] at h1
    have h2 := (le_div_iff₀ (by positivity : 0 < |C|+1)).mp
      (show δ ≤ c^2/(|C|+1) from min_le_right _ _)
    have h3 : -(D.ρ x + δ) * ballDiv (fderiv ℝ D.ρ) x ≤ c^2 := by
      rw [neg_mul,← mul_neg]
      exact (mul_le_mul_of_nonneg_left (((neg_le_abs _).trans h1).trans
        ((le_abs_self _).trans (by linarith : |C| ≤ |C|+1))) hp.le).trans
        ((mul_le_mul_of_nonneg_right (by linarith : D.ρ x + δ ≤ δ) (by positivity : 0 ≤ |C|+1)).trans h2)
    have h4 : 0 < (D.ρ x + δ) * ballDiv (fderiv ℝ D.ρ) x + 2 * ‖gradient D.ρ x‖^2 := by
      nlinarith [pow_le_pow_left₀ hc.le hgc 2]
    have h5 := mul_pos (mul_pos (by norm_num : (0:ℝ)<3) hp) h4
    constructor <;> intros <;> nlinarith only [h5]
  · rw [max_eq_right (by linarith : D.ρ x + δ ≤ 0)]
    simp [ht]

end Szego.Geometry
