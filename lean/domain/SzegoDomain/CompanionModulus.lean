import SzegoDomain.KernelGrowth

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma smooth_modulus (D : SmoothDomain d) {β : ℝ} (hb : 0 < β) (hb' : β < 1)
    {g : V → Ops d} (hg : ∀ y ∈ D.boundary, ContDiffAt ℝ 1 g y) :
    WallModulus D β g := by
  let U := {x | ContDiffAt ℝ 1 g x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 1 g y from hy).eventually (by simp)
  obtain ⟨r,hr,hs⟩ := D.isCompact_boundary.exists_cthickening_subset_open ho (fun y => hg y)
  have hl : LocallyLipschitzOn (cthickening r D.boundary) g := by
    intro y hy
    have h : ContDiffAt ℝ 1 g y := hs hy
    obtain ⟨K,S,hS,hK⟩ := h.exists_lipschitzOnWith
    exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hS,hK⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact D.isCompact_boundary.cthickening
  refine ⟨min r 1,L,lt_min hr zero_lt_one,by positivity,?_⟩
  intro x _ y hy ht
  have h := hL.dist_le_mul x (mem_cthickening_of_dist_le x y r _
    hy (by rw [dist_eq_norm];exact ht.le.trans (min_le_left _ _))) y
    (self_subset_cthickening _ hy)
  rw [dist_eq_norm,dist_eq_norm] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases (norm_nonneg (x-y)).eq_or_lt with he|he
  · rw [← he,Real.zero_rpow hb.ne']
  simpa using Real.rpow_le_rpow_of_exponent_ge he (ht.le.trans (min_le_right _ _)) hb'.le

lemma wall_mod_sub (D : SmoothDomain d) {β : ℝ} {f g : V → Ops d}
    (hf : WallModulus D β f) (hg : WallModulus D β g) :
    WallModulus D β (fun x => f x - g x) := by
  obtain ⟨r,C,hr,hC,h⟩ := hf
  obtain ⟨s,L,hs,hL,h'⟩ := hg
  refine ⟨min r s,C+L,lt_min hr hs,by positivity,?_⟩
  intro x hx y hy ht
  rw [sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h x hx y hy (lt_min_iff.mp ht).1)
    (h' x hx y hy (lt_min_iff.mp ht).2))

lemma product_diff {A : Type*} [NormedRing A] (a b c d : A) :
    ‖a*b-c*d‖ ≤ ‖a-c‖*‖b‖+‖c‖*‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by rw [sub_mul,mul_sub];abel]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

lemma wall_mod_mul (D : SmoothDomain d) {β : ℝ} {f g : V → Ops d}
    (hf : WallModulus D β f) (hg : WallModulus D β g)
    (hc : ContinuousOn f D.boundary) (hd : ContinuousOn g (closure D.inner)) :
    WallModulus D β (fun x => f x * g x) := by
  obtain ⟨r,C,hr,hC,h⟩ := hf
  obtain ⟨s,L,hs,hL,h'⟩ := hg
  obtain ⟨A,hA⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hd
  refine ⟨min r s,C*|B| + |A| * L,lt_min hr hs,by positivity,?_⟩
  intro x hx y hy ht
  have h1 := h x hx y hy (lt_min_iff.mp ht).1
  have h2 := h' x hx y hy (lt_min_iff.mp ht).2
  refine (product_diff _ _ _ _).trans ?_
  rw [add_mul,mul_right_comm C,mul_assoc |A|]
  exact add_le_add (mul_le_mul h1 ((hB x hx).trans (le_abs_self B)) (norm_nonneg _) (by positivity))
    (mul_le_mul ((hA y hy).trans (le_abs_self A)) h2 (norm_nonneg _) (abs_nonneg _))

def baseField (d : ℕ) (a x : Space d) := (sphereArea d)⁻¹ • cauchy (coords d) d a x

def regularDatum (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (x : V) :=
  normalMatrix D x * closedKernel D ha x - baseField d a x

lemma normal_c1 (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∀ y ∈ D.boundary, ContDiffAt ℝ 1 (normalMatrix D) y := by
  have h := (smooth_boundary D hd (axes_frame d)).normal_smooth
  rw [D.frontier_inner] at h
  exact fun y hy => (coords d).contDiff.contDiffAt.comp y (h y hy)

lemma base_c1 (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    ∀ y ∈ D.boundary, ContDiffAt ℝ 1 (baseField d a) y := by
  intro y hy
  have hn : y ≠ a := fun h => (show D.ρ a < 0 from ha).ne (h ▸ hy)
  exact (contDiffAt_const (c := (sphereArea d)⁻¹)).smul (cauchy_C1 hn _)

lemma regular_modulus (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    {β : ℝ} (hb : 0 < β) (hb' : β < 1) : WallModulus D β (regularDatum D ha) := by
  have h := normal_c1 D hd
  exact wall_mod_sub D (wall_mod_mul D (smooth_modulus D hb hb' h)
    (kernel_modulus D hd ha hb hb') (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (closed_continuous D hd ha)) (smooth_modulus D hb hb' (base_c1 D ha))

end KS
end Szego.Geometry
