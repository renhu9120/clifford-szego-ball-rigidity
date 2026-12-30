import SzegoDomain.MixedBoundary

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {U : Set (Space d)} {f : Space d → ℝ} {c : Space d} {R : ℝ}

lemma one_step_small (hu : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    {k : ℕ} (v : Fin (k+1) → V) {L B : ℝ} (hL : 0 ≤ L)
    {x : V} {r s : ℝ} (hs : 0 < s) (hr : s ≤ r) (hm : ball x r ⊆ U)
    (hl : ∀ y ∈ ball x r,
      |partialValue U f v y - partialValue U f v x| ≤ L * ‖y-x‖)
    (hb : ∀ y, dist y x ≤ r/2 → |partialValue U f (Fin.tail v) y| ≤ B*s^2) :
    |partialValue U f v x| ≤ (L + 2*B*(2*(‖v 0‖+1)))*s := by
  let A := 2*(‖v 0‖+1)
  let t := s/A
  have ht : 0 < t := by unfold t A; positivity
  have hp := hs.trans_le hr
  let γ := fun a : ℝ => x+a • v 0
  have hd (a) (ha : a ∈ Icc (0:ℝ) t) : dist (γ a) x ≤ s/2 := by
    rw [dist_eq_norm,show γ a = x+a • v 0 from rfl,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.1]
    refine (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)).trans ?_
    unfold t A
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hm' (a) (ha : a ∈ Icc (0:ℝ) t) : γ a ∈ ball x r :=
    mem_ball.mpr ((hd a ha).trans_lt (by linarith))
  let g := partialValue U f (Fin.tail v)
  let h := partialValue U f v
  have hg : ContDiffOn ℝ ∞ g U := partial_smooth hu hf _
  have he (a) (ha : a ∈ Ioo (0:ℝ) t) : HasDerivAt (g ∘ γ) (h (γ a)) a := by
    have hm'' : ∀ᶠ z in 𝓝 a, γ z ∈ U :=
      eventually_of_mem (Icc_mem_nhds ha.1 ha.2) fun b hb => hm (hm' _ hb)
    have hγ : HasDerivAt γ (v 0) a := by
      simpa only [one_smul] using (((hasDerivAt_id' a).smul_const (v 0)).const_add x)
    unfold h
    rw [partial_succ hu hf _ hm''.self_of_nhds]
    exact (hg.differentiableOn (by simp) _ hm''.self_of_nhds).hasFDerivWithinAt.comp_hasDerivAt
      a hγ hm''
  have hγ : Continuous γ := by unfold γ;fun_prop
  obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope (g ∘ γ) (h ∘ γ) ht
    (hg.continuousOn.comp hγ.continuousOn (fun _ ha => hm (hm' _ ha))) he
  have hdist := hd _ (Ioo_subset_Icc_self hz)
  have hA : 0 < A := by unfold A;positivity
  have h1 : |h (γ z)| ≤ 2*B*A*s := by
    change h (γ z) = (g (γ t) - g (γ 0))/(t-0) at heq
    rw [heq,sub_zero,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    have ht' (u) (hu : u ∈ Icc (0:ℝ) t) : |g (γ u)| ≤ B*s^2 :=
      hb _ ((hd _ hu).trans (by linarith))
    refine (abs_sub _ _).trans ((add_le_add (ht' t (right_mem_Icc.mpr ht.le))
      (ht' 0 (left_mem_Icc.mpr ht.le))).trans_eq ?_)
    unfold t
    field_simp
    <;> ring
  have h2 : |h (γ z)-h x| ≤ L*s := (hl _ (hm' z (Ioo_subset_Icc_self hz))).trans
    (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm];linarith) hL)
  have h3 : |h x| ≤ |h (γ z)-h x| + |h (γ z)| := by
    rw [abs_sub_comm]
    simpa using abs_add_le (h x-h (γ z)) (h (γ z))
  change |h x| ≤ (L+2*B*A)*s
  linarith

theorem small_jet (hc : IsCompact U) (hu : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    {k : ℕ} (v : Fin k → V) (j : ℕ) (hj : 0 < j) {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : V) (r : ℝ), 0 < r → r ≤ 1 → ball x r ⊆ U →
      (∀ z ∈ ball x r, |f z| ≤ A*r^(2^k*j)) → |partialValue U f v x| ≤ C*r^j := by
  induction k generalizing j A with
  | zero =>
    refine ⟨A,ha,fun x r hr _ _ hs => ?_⟩
    rw [partialValue,iteratedFDerivWithin_zero_apply]
    simpa using hs x (mem_ball_self hr)
  | succ k ih =>
    let e := 2^k*(2*j)
    obtain ⟨B,hB,hb⟩ := ih (Fin.tail v) (2*j) (by omega) (by positivity : 0 < A*2^e)
    obtain ⟨L,hL,hl⟩ := partial_lipschitz hc hu hf v
    refine ⟨L+2*B*(2*(‖v 0‖+1)),by positivity,?_⟩
    intro x r hr hr' hm h
    refine one_step_small hu hf v hL (by positivity) (pow_le_of_le_one hr.le hr' hj.ne')
      hm (fun y hy => hl x y r hr hm hy) ?_
    intro y hy
    have hs : ball y (r/2) ⊆ ball x r := ball_subset_ball' (by linarith)
    have he : 2^(k+1)*j = e := by unfold e;rw [pow_succ,mul_assoc]
    have hi (z) (hz : z ∈ ball y (r/2)) : |f z| ≤ A*2^e*(r/2)^e := by
      refine (h z (hs hz)).trans_eq ?_
      rw [he,div_pow]
      field_simp
    refine (hb y _ (by positivity) (by linarith) (hs.trans hm) hi).trans ?_
    rw [mul_comm 2 j, pow_mul]
    gcongr
    linarith

end KS
end Szego.Geometry
