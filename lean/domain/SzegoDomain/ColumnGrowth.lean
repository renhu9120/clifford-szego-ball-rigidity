import SzegoDomain.HarmonicGradient

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

def GrowthNear {E : Type} [NormedAddCommGroup E] (D : SmoothDomain d) (f : V → E) (m : ℕ) :=
  ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x p, Near D x p → ‖x-p‖ ≤ R →
    ‖x-p‖^m * ‖f x‖ ≤ C

lemma GrowthNear.linear {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {u : V → E}
    (hu : GrowthNear D u m) (L : E →L[ℝ] H) : GrowthNear D (fun y => L (u y)) m := by
  obtain ⟨r,C,hr,hC,h⟩ := hu
  refine ⟨r,‖L‖*C+1,hr,by positivity,fun y p hy ht => ?_⟩
  refine (mul_le_mul_of_nonneg_left (L.le_opNorm _) (by positivity)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (h _ _ hy ht) (norm_nonneg L)).trans (lt_add_one _).le

lemma GrowthNear.to_poly (hd : 0 < d) (hu : GrowthNear D g m) (hc : ContinuousOn g D.inner) :
    PolyBound D g m := by
  obtain ⟨r,C,hr,hC,h⟩ := hu
  obtain ⟨R,hR⟩ := D.isCompact_closure_inner.isBounded.subset_closedBall 0
  obtain ⟨K,hK⟩ := (D.contDiff.contDiffOn (s := closedBall 0 R)).exists_lipschitzOnWith
    (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
  let S := closure D.inner \ thickening r D.boundary
  have hs : IsCompact S := D.isCompact_closure_inner.diff isOpen_thickening
  have hi : S ⊆ D.inner := by
    intro y hy
    by_contra hn
    have hw : y ∈ D.boundary := by
      rw [← D.frontier_inner,D.isOpen_inner.frontier_eq]
      exact ⟨hy.1,hn⟩
    exact hy.2 (mem_thickening_iff.mpr ⟨y,hw,by rw [dist_self];exact hr⟩)
  obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn
    ((D.continuous.abs.pow m).continuousOn.mul (hc.mono hi).norm)
  refine ⟨max (K^m*C) |B|,by positivity,fun y hy => ?_⟩
  obtain ⟨p,hp⟩ := nearest D hd hy
  by_cases ht : ‖y-p‖ ≤ r
  · have hl := hK.dist_le_mul _ (hR (subset_closure hy)) _ (hR (wall_closure D hp.2.1))
    rw [Real.dist_eq,show D.ρ p = 0 from hp.2.1,sub_zero,dist_eq_norm] at hl
    refine le_max_of_le_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hl m) (norm_nonneg _)).trans ?_)
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ _ hp ht) (by positivity)
  · have hx : y ∈ S := by
      refine ⟨subset_closure hy,?_⟩
      intro he
      obtain ⟨z,hz,hdist⟩ := mem_thickening_iff.mp he
      rw [dist_eq_norm] at hdist
      exact ht ((hp.2.2 _ hz).trans hdist.le)
    exact le_max_of_le_right ((le_abs_self _).trans ((hb _ hx).trans (le_abs_self _)))

lemma gradient_growth {u : V → ℝ} (hd : 0 < d) (hu : GrowthNear D u m)
    (hh : ∀ y ∈ D.inner, solvesLaplace u y) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x p, Near D x p → ‖x-p‖ ≤ r →
      ‖x-p‖^(m+1) * |u x| ≤ C ∧
      ∀ v : V, ‖v‖ = 1 → ‖x-p‖^(m+1) * |pd v u x| ≤ C := by
  obtain ⟨r,C,hr,hC,h⟩ := hu
  refine ⟨min 1 (r/2),C+16*d*(2:ℝ)^m*C,by positivity,by positivity,?_⟩
  intro y p hy ht
  let δ := ‖y-p‖
  have hp : 0 < δ := hy.pos
  obtain ⟨hl,hb⟩ := le_min_iff.mp ht
  have hs : closedBall y (4*(δ/8)) ⊆ D.inner :=
    (closedBall_subset_ball (by change 4*(δ/8) < δ;linarith)).trans hy.ball_in
  have hm (z) (hz : z ∈ closedBall y (4*(δ/8))) : |u z| ≤ C/(δ/2)^m := by
    obtain ⟨q,hq⟩ := nearest D hd (hs hz)
    rw [mem_closedBall,dist_eq_norm] at hz
    have h1 := norm_sub_le_norm_sub_add_norm_sub y z q
    rw [norm_sub_rev y z] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub z y p
    have h3 : δ/2 ≤ ‖z-q‖ := by linarith [show δ ≤ ‖y-q‖ from hy.2.2 q hq.2.1]
    have h4 : ‖z-q‖ ≤ r := (hq.2.2 _ hy.2.1).trans (by unfold δ at hz;linarith)
    rw [le_div_iff₀' (by positivity),← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 m)
      (norm_nonneg _)).trans (h z q hq h4)
  constructor
  · rw [← Real.norm_eq_abs]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hl)
      (norm_nonneg _)).trans (h y p hy (by linarith))
  · intro v hv
    have he := harmonic_gradient hd D.isOpen_inner hh (by positivity : 0 < δ/8) hs hm hv
    rw [div_pow,div_div_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)] at he
    apply le_add_of_nonneg_of_le hC.le
    change δ^(m+1) * _ ≤ _
    rw [pow_succ]
    linarith

end KS
end Szego.Geometry
