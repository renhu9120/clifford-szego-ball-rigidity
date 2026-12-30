import SzegoDomain.BellProfile

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

lemma compact_power {s : Set E} (hk : IsCompact s) {F : E → ℂ}
    (hc : ContinuousOn F s) {m : ℕ} {C : ℝ} (hp : 0 < C)
    (h : ∀ᶠ y in 𝓝[s] x, ‖F y‖ ≤ C * ‖y-x‖^m) :
    ∃ B : ℝ, 0 < B ∧ ∀ y ∈ s, ‖F y‖ ≤ B * ‖y-x‖^m := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuousOn hc
  let B := max C (|K|/r^m)
  have hb : 0 < B := hp.trans_le (le_max_left _ _)
  refine ⟨B,hb,fun y hy => ?_⟩
  by_cases hn : y ∈ ball x r
  · exact (show ‖F y‖ ≤ C * ‖y-x‖^m from he ⟨hn,hy⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [mem_ball,dist_eq_norm,not_lt] at hn
    have hh := (div_le_iff₀ (pow_pos hr m)).mp (show |K|/r^m ≤ B from le_max_right _ _)
    exact (hK y hy).trans ((le_abs_self _).trans
      (hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hn _) hb.le)))

lemma growth_one (hs : ContDiffOn ℝ ∞ H (closure Ω.inner))
    (hx : x ∈ closure Ω.inner) (hz : H x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ closure Ω.inner, ‖H y‖^2 ≤ C * ‖y-x‖^2 := by
  obtain ⟨K,hK,h⟩ := (hs.differentiableOn (by simp) x hx).isBigO_sub.exists_pos
  have he : ∀ᶠ y in 𝓝[closure Ω.inner] x, ‖H y‖ ≤ K * ‖y-x‖^1 := by
    simpa only [hz,sub_zero,pow_one] using h.bound
  obtain ⟨B,hB,hb⟩ := compact_power Ω.isCompact_closure_inner hs.continuousOn hK he
  refine ⟨B^2,by positivity,fun y hy => ?_⟩
  simpa only [pow_one,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb y hy) 2

theorem poleBell_growth (hp : p ∈ Ω.inner) (c : ℂ) (hx : x ∈ closure Ω.inner)
    (hz : poleBell hp c x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ closure Ω.inner, ‖poleBell hp c y‖^2 ≤ C * ‖y-x‖^2 :=
  growth_one (poleBell_smooth hp c) hx hz

lemma quadratic_convex {s : Set E} (hs : Convex ℝ s) (hx : x ∈ s) {F : E → ℂ}
    {B : E → E →L[ℝ] ℂ} (hd : ∀ y ∈ s, HasFDerivWithinAt F (B y) s y)
    (hB : DifferentiableWithinAt ℝ B s x) (hf : F x = 0) (hz : B x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[s] x, ‖F y‖ ≤ C * ‖y-x‖^2 := by
  obtain ⟨K,hK,he⟩ := hB.isBigO_sub.exists_pos
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhdsWithin_iff.mp he.bound
  refine ⟨K,hK,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),self_mem_nhdsWithin] with y hy hy'
  let S := s ∩ closedBall x ‖y-x‖
  have hS : Convex ℝ S := hs.inter (convex_closedBall _ _)
  have hsx : x ∈ S := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hsy : y ∈ S := ⟨hy',by rw [mem_closedBall,dist_eq_norm]⟩
  have hb (z : E) (h : z ∈ S) : ‖B z‖ ≤ K * ‖y-x‖ := by
    have h1 := h.2
    rw [mem_closedBall,dist_eq_norm] at h1
    rw [mem_ball,dist_eq_norm] at hy
    have h2 : z ∈ ball x r := by rw [mem_ball,dist_eq_norm];exact h1.trans_lt hy
    have hv : ‖B z-B x‖ ≤ K * ‖z-x‖ := hh ⟨h2,h.1⟩
    rw [hz,sub_zero] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left h1 hK.le)
  have hD (z) (hz : z ∈ S) : HasFDerivWithinAt F (B z) S z :=
    (hd z hz.1).mono inter_subset_left
  have h := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hD hb hsx hsy
  simpa only [hf,sub_zero,mul_assoc,sq] using h


end Szego.Geometry.Para.Plane
