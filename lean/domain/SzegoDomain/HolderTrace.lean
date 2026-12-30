import SzegoDomain.KSNumerator

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def HolderWall {A : Type*} [NormedAddCommGroup A] (D : SmoothDomain d) (α : ℝ) (f : V → A) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, ‖f x - f y‖ ≤ C*‖x-y‖^α

lemma holder_of_c1 {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (D : SmoothDomain d) {α : ℝ} (ha : 0 < α) (hb : α < 1)
    {f : V → A} (hf : ∀ x ∈ D.boundary, ContDiffAt ℝ 1 f x) : HolderWall D α f := by
  have hl : LocallyLipschitzOn D.boundary f := by
    intro y hy
    obtain ⟨K,S,hS,hK⟩ := (hf y hy).exists_lipschitzOnWith
    exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hS,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact D.isCompact_boundary
  obtain ⟨B,hB⟩ := isBounded_iff.mp D.isCompact_boundary.isBounded
  refine ⟨K*(|B|+1)^(1-α),by positivity,?_⟩
  intro x hx y hy
  by_cases he : x=y
  · subst y; simp [Real.zero_rpow ha.ne']
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have h1 := hB hx hy
  have h2 := hK.dist_le_mul _ hx _ hy
  rw [dist_eq_norm] at h1
  rw [dist_eq_norm,dist_eq_norm] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h3 := Real.rpow_le_rpow hp.le (h1.trans ((le_abs_self _).trans
    (by linarith : |B| ≤ |B|+1))) (sub_nonneg.mpr hb.le)
  exact (show ‖x-y‖ = ‖x-y‖^(1-α)*‖x-y‖^α by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]).trans_le
    (mul_le_mul_of_nonneg_right h3 (by positivity))

lemma wall_integrable (D : SmoothDomain d) (hd : 2 ≤ d) {f : V → Ops d}
    (hc : ContinuousOn f D.boundary) {x : V} (hx : x ∈ D.boundary) :
    Integrable (fun y => kernelSum D 0 x y * f y) D.surfaceMeasure := by
  obtain ⟨C,hC,hb⟩ := size_bound D hd
  obtain ⟨M,hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  have hw := smooth_surface D hd
  have hs : x ∈ frontier D.inner := by rwa [D.frontier_inner]
  have he : Measurable (kernelSum D 0 x) := by
    let g := fun y : V => (x,y)
    change Measurable ((fun p : V × V => kernelSum D 0 p.1 p.2) ∘ g)
    exact (measurableSum D 0).comp (measurable_const.prodMk measurable_id)
  refine ((hw.weak_singular x hs).const_mul (C*M)).mono'
    (he.aestronglyMeasurable.mul (SmoothDomain.aestronglyMeasurable_of_continuousOn hc)) ?_
  filter_upwards [D.ae_mem_boundary,hw.nonatomic x hs] with y hy hn
  rw [mul_right_comm C]
  exact (norm_mul_le _ _).trans (mul_le_mul (hb _ hx _ hy hn) (hM _ hy)
    (norm_nonneg _) ((norm_nonneg _).trans (hb _ hx _ hy hn)))

lemma op_holder (D : SmoothDomain d) (hd : 2 ≤ d) {α : ℝ} (ha : 0 < α) (hb : α < 1)
    {f : V → Ops d} (hc : ContinuousOn f D.boundary) :
    HolderWall D α (integralOp D 0 f) := by
  classical
  obtain ⟨C,hC,hb₁⟩ := size_bound D hd
  obtain ⟨L,hL,hb₂⟩ := kernel_lip D hd
  obtain ⟨M,hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  let A := (C+L)*|M|
  have hA : 0 ≤ A := by unfold A;positivity
  obtain ⟨K,hK,h⟩ := D.exists_holder_integral_of_weaklySingular («V» := Ops d) hd ha hb
  let F := fun x y => if x ∈ D.boundary then kernelSum D 0 x y * f y else (0:Ops d)
  have he (x) (hx : x ∈ D.boundary) : F x = fun y => kernelSum D 0 x y * f y :=
    funext fun _ => ite_eq_left hx
  have hi (x) : Integrable (F x) D.surfaceMeasure := by
    by_cases hx : x ∈ D.boundary
    · rw [he x hx]
      exact wall_integrable D hd hc hx
    · simp [F,hx]
  have h1 (x) (hx : x ∈ D.boundary) (y) (hy : y ∈ D.boundary) (hn : x ≠ y) :
      ‖F x y‖ ≤ A*‖x-y‖^(-((d:ℝ)-2)) := by
    rw [he x hx,Real.rpow_neg (norm_nonneg _),show (d:ℝ)-2 = ↑(d-2:ℕ)
      by rw [Nat.cast_sub hd];norm_num,Real.rpow_natCast,← one_div]
    have hh := hb₁ x hx y hy hn
    refine (norm_mul_le _ _).trans ((mul_le_mul hh ((hM _ hy).trans (le_abs_self _))
      (norm_nonneg _) ((norm_nonneg _).trans hh)).trans ?_)
    unfold A newton
    rw [mul_right_comm C]
    gcongr
    linarith
  have h2 (x) (hx : x ∈ D.boundary) (z) (hz : z ∈ D.boundary) (y) (hy : y ∈ D.boundary)
      (hn : x ≠ y) (hm : z ≠ y) (ht : 2*‖x-z‖ ≤ ‖x-y‖) :
      ‖F x y - F z y‖ ≤ A*‖x-z‖*‖x-y‖^(-((d:ℝ)-1)) := by
    rw [he x hx,he z hz,← sub_mul,Real.rpow_neg (norm_nonneg _),
      show (d:ℝ)-1 = ↑(d-1:ℕ) by rw [Nat.cast_sub (by omega : 1 ≤ d)];norm_num,
      Real.rpow_natCast,← one_div]
    have hh := hb₂ x hx z hz y hy hn hm ht
    refine (norm_mul_le _ _).trans ((mul_le_mul hh ((hM _ hy).trans (le_abs_self _))
      (norm_nonneg _) ((norm_nonneg _).trans hh)).trans ?_)
    unfold A
    rw [mul_right_comm (L*_),mul_right_comm L]
    gcongr
    linarith
  refine ⟨K*A,mul_nonneg hK hA,?_⟩
  intro x hx y hy
  have h' := (h F A hA hi h1 h2 x hx y hy).2
  rw [he x hx,he y hy] at h'
  exact h'

theorem trace_holder (D : SmoothDomain d) (hd : 2 ≤ d) {α : ℝ} (ha : 0 < α) (hb : α < 1)
    {a : V} (hp : a ∈ D.inner) : HolderWall D α (continuousTrace D hp) := by
  have hN := (smooth_boundary D hd (axes_frame d)).normal_smooth
  rw [D.frontier_inner] at hN
  have hs (x) (hx : x ∈ D.boundary) : ContDiffAt ℝ 1 (cauchyDatum D a) x := by
    have hn : x ≠ a := fun he => (show D.ρ a < 0 from hp).ne (he ▸ hx)
    exact ((contDiffAt_const (c := (sphereArea d)⁻¹)).smul ((coords d).contDiff.contDiffAt.comp x
      (hN x hx))).mul (cauchy_C1 hn _)
  obtain ⟨M,hM,hm⟩ := holder_of_c1 D ha hb hs
  obtain ⟨L,hL,hl⟩ := op_holder D hd ha hb (trace_continuous D hd hp)
  refine ⟨M+‖(sphereArea d)⁻¹‖*L,by positivity,?_⟩
  intro x hx y hy
  have h (z : V) : continuousTrace D hp z = cauchyDatum D a z -
      (sphereArea d)⁻¹ • integralOp D 0 (continuousTrace D hp) z := by
    have e := congrArg ((sphereArea d)⁻¹ • ·) (equation_everywhere D hd hp z)
    rw [smul_add,inv_smul_smul₀ (sphereArea_pos (by omega : 0 < d)).ne',
      inv_smul_smul₀ (sphereArea_pos (by omega : 0 < d)).ne'] at e
    exact eq_sub_of_add_eq' e
  have e (u v : Ops d) : (sphereArea d)⁻¹ • u - (sphereArea d)⁻¹ • v = (sphereArea d)⁻¹ • (u-v) := (smul_sub _ _ _).symm
  rw [h x,h y,sub_sub_sub_comm,e,add_mul,mul_assoc _ L]
  exact (norm_sub_le _ _).trans (add_le_add (hm x hx y hy)
    (by rw [norm_smul];exact mul_le_mul_of_nonneg_left (hl x hx y hy) (norm_nonneg _)))

end KS
end Szego.Geometry
