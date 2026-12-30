import SzegoDomain.CompanionModulus

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma mod_holder (D : SmoothDomain d) {β : ℝ} (hb : 0 < β) {f : V → Ops d}
    (hf : WallModulus D β f) (hc : ContinuousOn f D.boundary) : HolderWall D β f := by
  obtain ⟨r,C,hr,hC,h⟩ := hf
  obtain ⟨M,hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  refine ⟨C + (2*|M|)/r^β,by positivity,?_⟩
  intro x hx y hy
  rw [add_mul]
  rcases lt_or_ge ‖x-y‖ r with hu|hu
  · exact (h x (wall_closure D hx) y hy hu).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  have he := Real.rpow_le_rpow hr.le hu hb.le
  exact (norm_sub_le _ _).trans ((add_le_add (hM _ hx) (hM _ hy)).trans
    ((by linarith [le_abs_self M] : M+M ≤ 2*|M|).trans
    (by rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)];gcongr)))

lemma regular_class (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ∃ h : traceSpace D (coords d), regularDatum D ha =ᶠ[ae D.surfaceMeasure] h.val := by
  let k := (szegoTrace D ha).val
  let q := datumLp D ha
  have hp : szegoProjection D (k-q) = 0 := by
    rw [map_sub,szego_fixed D (szegoTrace D ha).property]
    exact sub_self _
  refine ⟨⟨normalAction D (k-q),(orthogonal_complement D hd _).mp hp⟩,?_⟩
  filter_upwards [closed_ae D hd ha,(datum_l2 D ha).coeFn_toLp,normal_ae D (k-q),
    Lp.coeFn_sub k q,D.ae_mem_boundary] with y hy he hn hs hb
  have hv : q y = normalMatrix D y * baseField d a y := by
    rw [show q y = cauchyDatum D a y from he,cauchyDatum,normalWeight,smul_mul_assoc,
      normalMatrix,baseField,mul_smul_comm]
  have hsq : normalMatrix D y * normalMatrix D y = 1 := by
    rw [normalMatrix,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hb,one_pow,one_smul]
  change regularDatum D ha y = normalAction D (k-q) y
  rw [regularDatum,hy,hn,hs,Pi.sub_apply,mul_sub,hv,← mul_assoc,hsq,one_mul]

lemma regular_cont (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ContinuousOn (regularDatum D ha) D.boundary := by
  have hn : ContinuousOn (normalMatrix D) D.boundary := fun _ hy =>
    (normal_c1 D hd _ hy).continuousAt.continuousWithinAt
  have hb : ContinuousOn (baseField d a) D.boundary := fun _ hy =>
    (base_c1 D ha _ hy).continuousAt.continuousWithinAt
  exact (hn.mul ((closed_continuous D hd ha).mono (wall_closure D))).sub hb

def surfaceWeight (D : SmoothDomain d) (a : V) (G : V → Ops d) (x : V) :=
  normalMatrix D x * (baseField d a x + G x)

theorem approximating_field (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ∃ G : V → Ops d, (∀ x ∈ D.inner, ContDiffAt ℝ 1 G x) ∧
      (∀ x ∈ D.inner, leftD (axes d) (coords d ∘ axes d) G x = 0) ∧
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x p, Near D x p → ‖x-p‖ < r →
        ‖surfaceWeight D a G x - szegoKernel D ha x‖ ≤ C * ‖x-p‖^(3/4:ℝ) := by
  obtain ⟨h,he⟩ := regular_class D hd ha
  have h0 : 0 < d := by omega
  let G := hardyField D (coords d) h
  refine ⟨G,fun x hx => (extension_regular D h0 (axes_frame d) h.val hx).1.of_le (by simp),
    hardy_monogenic D h0 (axes_frame d) h,?_⟩
  have hc := regular_cont D hd ha
  have hm (β : ℝ) (hb : 0 < β) (hb' : β < 1) := regular_modulus D hd ha hb hb'
  have hl (β : ℝ) (hb : 0 < β) (hb' : β < 1) :=
    mod_holder D hb (hm β hb hb') hc
  obtain ⟨r,K,hr,hK,hg⟩ := wall_estimate D hd he hc
    (by norm_num : (0:ℝ)<3/4) (by norm_num : (3:ℝ)/4<7/8) (by norm_num)
    (hl _ (by norm_num) (by norm_num)) (hl _ (by norm_num) (by norm_num))
  obtain ⟨r',M,hr',hM,hf⟩ := hm (3/4) (by norm_num) (by norm_num)
  obtain ⟨U,ho,hs,hn,_,_⟩ := D.exists_unit_extension
  obtain ⟨s,hs',hu⟩ := D.isCompact_boundary.exists_cthickening_subset_open ho hs
  refine ⟨min s (min r r'),‖coords d‖ * (K+M),lt_min hs' (lt_min hr hr'),by positivity,?_⟩
  intro x p hp ht
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht
  have hN := D.norm_normal (hn x (hu (mem_cthickening_of_dist_le x p s _ hp.2.1
    (by rw [dist_eq_norm];exact h1.le))))
  have h3 := hg x (subset_closure hp.1) p hp.2.1 (lt_min_iff.mp h2).1
  rw [glued,ite_eq_left hp.1] at h3
  have h4 := hf x (subset_closure hp.1) p hp.2.1 (lt_min_iff.mp h2).2
  have hl' : ‖G x - regularDatum D ha x‖ ≤ (K+M)*‖x-p‖^(3/4:ℝ) := by
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (regularDatum D ha p) _).trans
      (add_le_add h3 ((norm_sub_rev _ _).trans_le h4))
  have h5 : normalMatrix D x * normalMatrix D x = 1 := by
    rw [normalMatrix,cliff_sq (axes_frame d),hN,one_pow,one_smul]
  have heq : surfaceWeight D a G x - szegoKernel D ha x =
      normalMatrix D x * (G x - regularDatum D ha x) := by
    rw [surfaceWeight,regularDatum,closed_inner D ha hp.1,mul_add,mul_sub,mul_sub,
      ← mul_assoc,h5,one_mul]
    abel
  have h6 := (coords d).le_opNorm (D.normal x)
  rw [hN,mul_one] at h6
  rw [heq,mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul h6 hl' (norm_nonneg _) (norm_nonneg (coords d)))

end KS
end Szego.Geometry
