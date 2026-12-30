import SzegoDomain.ConstantWeight

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- A convex C² function vanishing on the negative half-line, positive
on the positive half-line, with at most quadratic growth. -/
def cut (s : ℝ) := (max s 0)^3 - (max (s-1) 0)^3
def cutD (s : ℝ) := 3 * (max s 0)^2 - 3 * (max (s-1) 0)^2
def cutDD (s : ℝ) := 6 * max s 0 - 6 * max (s-1) 0

lemma cut_deriv (s : ℝ) : HasDerivAt cut (cutD s) s := by
  have g := (positive_pow_deriv (by decide : 2 ≤ 3) (s-1)).comp s
    ((hasDerivAt_id' s).sub_const 1)
  have h := (positive_pow_deriv (by decide : 2 ≤ 3) s).sub g
  norm_num at h
  exact h

lemma cut_deriv₂ (s : ℝ) : HasDerivAt cutD (cutDD s) s := by
  have g := (positive_pow_deriv (le_refl 2) (s-1)).comp s ((hasDerivAt_id' s).sub_const 1)
  have h := ((positive_pow_deriv (le_refl 2) s).const_mul 3).sub (g.const_mul 3)
  norm_num at h
  convert h using 1
  · rfl
  · unfold cutDD
    ring

lemma cut_smooth : ContDiff ℝ 2 cut := by
  change ContDiff ℝ (1+1) cut
  rw [contDiff_succ_iff_deriv,show deriv cut = cutD from funext fun s => (cut_deriv s).deriv,
    contDiff_one_iff_deriv,show deriv cutD = cutDD from funext fun s => (cut_deriv₂ s).deriv]
  refine ⟨fun s => (cut_deriv s).differentiableAt,by simp,fun s =>
    (cut_deriv₂ s).differentiableAt,?_⟩
  unfold cutDD
  fun_prop

lemma cut_nn (s : ℝ) : 0 ≤ cut s := by
  unfold cut
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) (by gcongr; linarith) _)

lemma cut_pos {s : ℝ} (hs : 0 < s) : 0 < cut s := by
  unfold cut
  rw [max_eq_left hs.le]
  exact sub_pos.mpr (pow_lt_pow_left₀ (max_lt (by linarith) hs) (le_max_right _ _) (by decide))

lemma cut_bound {s u : ℝ} (hu : s ≤ u) : cut s ≤ 3*u^2 := by
  unfold cut
  by_cases hs : s ≤ 0
  · rw [max_eq_right hs,max_eq_right (by linarith : s-1 ≤ 0)]
    norm_num;positivity
  have hp := le_of_not_ge hs
  rw [max_eq_left hp]
  have he := pow_le_pow_left₀ hp hu 2
  rcases le_total s 1 with h|h
  · rw [max_eq_right (by linarith : s-1 ≤ 0)]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg s)]
  · rw [max_eq_left (by linarith : 0 ≤ s-1)]
    nlinarith

lemma cut_subharmonic {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x)
    (hz : lap (axes d) f x = 0) :
    0 ≤ lap (axes d) (cut ∘ f) x := by
  have he (v : V) : pd v (pd v (cut ∘ f)) x =
      cutDD (f x) * (pd v f x)^2 + cutD (f x) * pd v (pd v f) x := by
    have eq : pd v (cut ∘ f) =ᶠ[𝓝 x] fun y => (cutD ∘ f) y * pd v f y := by
      filter_upwards [hf.eventually (by norm_num)] with y hy
      exact DFunLike.congr_fun ((cut_deriv (f y)).comp_hasFDerivAt y
        (hy.differentiableAt (by norm_num)).hasFDerivAt).fderiv v
    have h := (cut_deriv₂ (f x)).comp_hasFDerivAt x (hf.differentiableAt (by norm_num)).hasFDerivAt
    have h1 : pd v (cutD ∘ f) x = cutDD (f x) * pd v f x := DFunLike.congr_fun h.fderiv v
    have h2 := pd_mul h.differentiableAt (pd_differentiable hf v) v
    have h3 := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) v
    refine h3.trans (h2.trans ?_)
    rw [h1,Function.comp_apply,sq,mul_assoc]
  have hn : 0 ≤ cutDD (f x) := by
    unfold cutDD
    apply sub_nonneg.mpr
    gcongr
    linarith
  unfold lap at hz ⊢
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hz,mul_zero,add_zero]
  exact mul_nonneg hn (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Szego.Geometry
