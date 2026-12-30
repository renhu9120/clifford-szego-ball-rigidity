import SzegoDomain.HardyReflection

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

theorem nearest_estimate (D : SmoothDomain d) (hd : 2 ≤ d)
    {h : traceSpace D (coords d)} {f : V → Ops d} (he : f =ᶠ[ae D.surfaceMeasure] h.val)
    (hf : ContinuousOn f D.boundary)
    {α β : ℝ} (hb : 0 < β) (hba : β < α) (ha : α < 1) (hl : HolderWall D α f) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ D.inner, ∀ p ∈ D.boundary,
      ‖x-p‖ < r → (∀ y ∈ D.boundary, ‖x-p‖ ≤ ‖x-y‖) →
      ‖hardyField D (coords d) h x - f p‖ ≤ C * ‖x-p‖^β := by
  obtain ⟨L,hL,hfL⟩ := hl
  obtain ⟨r,s⟩ := smooth_rolling D
  have hd' : 0 < d := by omega
  have hdr : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨A,hA,hbnd⟩ := D.exists_integral_rpow_neg_le hd'
    (α := (d:ℝ)-1-α+β) (by linarith) (by linarith)
  have hσ := sphereArea_pos hd'
  have hl' : 0 ≤ reflectionBound d α := by unfold reflectionBound;positivity
  refine ⟨r,reflectionBound d α * L * A / sphereArea d,s.pos,by positivity,?_⟩
  intro x hx p hp ht hm
  let t := ‖x-p‖
  have hx' : x ∉ D.boundary := (show D.ρ x < 0 from hx).ne
  have hpos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => hx' (e.symm ▸ hp)))
  let z := offset D t p
  have hz : z ∉ closure D.inner := offset_outside s hpos ht hp
  have hz' : z ∉ D.boundary := fun h => hz (wall_closure D h)
  have hn : z ∉ D.inner := fun h => hz (subset_closure h)
  obtain ⟨hi,ei⟩ := integrate_remainder D hd' hf p hx'
  obtain ⟨ho,eo⟩ := integrate_remainder D hd' hf p hz'
  rw [ite_eq_left hx,raw_inside D hd' he] at ei
  rw [ite_eq_right hn,raw_outside D hd' he hz,zero_smul,sub_zero] at eo
  let M := reflectionBound d α * L * t^β
  have hM : 0 ≤ M := by unfold M;positivity
  have heq : (∫ y, remainder D f p x y - remainder D f p z y ∂D.surfaceMeasure) =
      sphereArea d • (hardyField D (coords d) h x - f p) := by rw [integral_sub hi ho,ei,eo,sub_zero,smul_sub]
  have hle : ‖sphereArea d • (hardyField D (coords d) h x - f p)‖ ≤ M*A := by
    rw [← heq]
    refine (norm_integral_le_of_norm_le ((hbnd x).1.const_mul M) ?_).trans ?_
    · filter_upwards [D.ae_mem_boundary] with y hy
      exact comparison_point s hpos ht hp hy rfl ((hm y hy).trans_eq (norm_sub_rev _ _))
        (hb.trans hba) (hba.trans ha) hL (hfL y hy p hp)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hbnd x).2 hM
  rw [norm_smul,Real.norm_of_nonneg hσ.le] at hle
  unfold M t at hle
  rw [div_mul_eq_mul_div,le_div_iff₀ hσ]
  linarith

open scoped Classical in
def glued (D : SmoothDomain d) (h : traceSpace D (coords d)) (f : V → Ops d) (x : V) :=
  if x ∈ D.inner then hardyField D (coords d) h x else f x

lemma glued_wall (D : SmoothDomain d) (h : traceSpace D (coords d)) (f : V → Ops d)
    {x : V} (hx : x ∈ D.boundary) : glued D h f x = f x :=
  ite_eq_right (show x ∉ D.inner from fun he => (show D.ρ x < 0 from he).ne hx)

theorem wall_estimate (D : SmoothDomain d) (hd : 2 ≤ d)
    {h : traceSpace D (coords d)} {f : V → Ops d} (he : f =ᶠ[ae D.surfaceMeasure] h.val)
    (hf : ContinuousOn f D.boundary)
    {α β : ℝ} (hb : 0 < β) (hba : β < α) (ha : α < 1)
    (hl : HolderWall D α f) (hl' : HolderWall D β f) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ closure D.inner, ∀ p ∈ D.boundary, ‖x-p‖ < r →
      ‖glued D h f x - f p‖ ≤ C * ‖x-p‖^β := by
  obtain ⟨r,C,hr,hC,hbnd⟩ := nearest_estimate D hd he hf hb hba ha hl
  obtain ⟨L,hL,hfL⟩ := hl'
  refine ⟨r,C+L*2^β,hr,by positivity,?_⟩
  intro x hx p hp ht
  obtain ⟨q,hq,hmin⟩ := D.isCompact_boundary.exists_isMinOn
    (show D.boundary.Nonempty from ⟨p,hp⟩)
    (show ContinuousOn (fun y => ‖x-y‖) D.boundary from
      (continuous_const.sub continuous_id).norm.continuousOn)
  have hs : ‖x-q‖ ≤ ‖x-p‖ := hmin hp
  have hdist : ‖q-p‖ ≤ 2*‖x-p‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub q x p
    rw [norm_sub_rev q x] at h
    linarith
  have h1 : ‖glued D h f x - f q‖ ≤ C * ‖x-p‖^β := by
    by_cases hi : x ∈ D.inner
    · rw [glued,ite_eq_left hi]
      exact (hbnd x hi q hq (hs.trans_lt ht) (fun _ hy => hmin hy)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hs hb.le) hC)
    · have hx' : x ∈ D.boundary := by
        rw [← D.frontier_inner,D.isOpen_inner.frontier_eq]
        exact ⟨hx,hi⟩
      have heq : x = q := sub_eq_zero.mp (norm_le_zero_iff.mp (by
        simpa only [sub_self,norm_zero] using (show ‖x-q‖ ≤ ‖x-x‖ from hmin hx')))
      rw [glued_wall D h f hx',heq,sub_self,norm_zero]
      positivity
  have h2 := (hfL q hq p hp).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hdist hb.le) hL)
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h2
  rw [add_mul,mul_assoc L]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f q) _).trans (add_le_add h1 h2)

end KS
end Szego.Geometry
