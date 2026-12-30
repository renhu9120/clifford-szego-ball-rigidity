import SzegoDomain.LinePropagation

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

def segmentJet (f : V → ℝ) (U : Set V) (x v : V) (k : ℕ) (t : ℝ) :=
  iteratedFDerivWithin ℝ k f U (x + t • v) (fun _ => v)

set_option maxHeartbeats 1200000 in
lemma segment_chain (hu : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    {x v : V} (hs : MapsTo (fun t : ℝ => x + t • v) (Icc 0 1) U) :
    DerivativeChain (segmentJet f U x v) := by
  intro k t ht
  have hg : HasDerivWithinAt (fun s : ℝ => x + s • v) v (Icc 0 1) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x).hasDerivWithinAt
      (s := Icc 0 1)
  have hs' := hf.of_le (show ((k+1:ℕ):ℕ∞ω) ≤ ∞ by simp)
  have hi := (hs'.differentiableOn_iteratedFDerivWithin (m := k) (by exact_mod_cast Nat.lt_succ_self k) hu
    _ (hs ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hg hs
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V) ℝ (fun _ => v)
  unfold segmentJet
  rw [iteratedFDerivWithin_succ_apply_left]
  have hp := L.hasFDerivAt.comp_hasDerivWithinAt t hi
  exact hp

theorem segment_estimate (hc : IsCompact U) (hu : UniqueDiffOn ℝ U)
    (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x v : V) (E : ℝ), 0 ≤ E →
      MapsTo (fun t : ℝ => x + t • v) (Icc 0 1) U →
      (∀ t ∈ Icc (0:ℝ) (1/16), |f (x + t • v)| ≤ E) →
      |f (x+v)| ≤ C * (E + ‖v‖^(m+1)) := by
  obtain ⟨A,hA,ha⟩ := chain_propagate m
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedFDerivWithin (m := m+1) (by simp) hu)
  refine ⟨A*(|B|+1),by positivity,?_⟩
  intro x v E hE hs he
  have h₀ (t) : segmentJet f U x v 0 t = f (x+t • v) :=
    iteratedFDerivWithin_zero_apply _
  have h₁ (t) (ht : t ∈ Icc (0:ℝ) 1) : |segmentJet f U x v (m+1) t| ≤
      |B| * ‖v‖^(m+1) := by
    unfold segmentJet
    rw [← Real.norm_eq_abs]
    refine ((iteratedFDerivWithin ℝ (m+1) f U (x+t • v)).le_opNorm _).trans ?_
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((hb _ (hs ht)).trans (le_abs_self _)) (by positivity)
  have h2 := ha _ E _ (segment_chain hu hf hs) hE (by positivity)
    (fun t ht => by rw [h₀];exact he t ht) h₁
  rw [h₀,one_smul] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  nlinarith [pow_nonneg (norm_nonneg v) (m+1),mul_nonneg (abs_nonneg B) hE]

theorem interior_sample (D : SmoothDomain d) (hf : ContDiffOn ℝ ∞ f (closure D.inner))
    (m : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ R A : ℝ, 0 < R ∧ 0 < A ∧ ∀ x p y, Near D x p → ‖x-p‖ ≤ R →
      y ∈ D.boundary → ‖x-y‖ ≤ 2*‖x-p‖ → ‖x-p‖^m ≤ C*|f y| →
      ∃ z, dist z x ≤ ‖x-p‖/8 ∧ ‖x-p‖^m ≤ A*|f z| := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hr := s.pos
  obtain ⟨B,hB,hb⟩ := segment_estimate D.isCompact_closure_inner (unique_closure D) hf m
  let A := 4*C*B
  let R := min (r/8) (1/(A*2^(m+1)))
  have hA : 0 < A := by unfold A; positivity
  have hR : 0 < R := by unfold R;positivity
  refine ⟨R,A,hR,hA,?_⟩
  intro x p y hx ht hy hxy he
  let δ := ‖x-p‖
  have hp : 0 < δ := hx.pos
  have ht' : δ < r/4 := lt_of_le_of_lt (ht.trans (min_le_left _ _)) (by linarith)
  by_contra! hn
  have hsmall (t) (th : t ∈ Icc (0:ℝ) (1/16)) : |f (x + t • (y-x))| ≤ δ^m / A := by
    apply (le_div_iff₀' hA).mpr
    apply le_of_lt (hn _ _)
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg th.1,norm_sub_rev y x]
    nlinarith [mul_le_mul th.2 hxy (norm_nonneg _) (by norm_num)]
  have hh := hb x (y-x) (δ^m / A) (by positivity) (hx.segment s ht' hy hxy) hsmall
  rw [add_sub_cancel,norm_sub_rev y x] at hh
  have he' : ‖x-y‖^(m+1) ≤ δ^m/A := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hxy (m+1)).trans ?_
    rw [mul_pow,pow_succ δ,le_div_iff₀ hA]
    have hd := (le_div_iff₀ (by positivity : 0 < A*2^(m+1))).mp (ht.trans (min_le_right _ _))
    change 2^(m+1)*(δ^m*δ)*A ≤ δ^m
    convert mul_le_mul_of_nonneg_left hd (pow_nonneg hp.le m) using 1 <;> unfold δ <;> ring
  have hl := he.trans (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl he') hB.le)) hC.le)
  change δ^m ≤ C*(B*(δ^m/A+δ^m/A)) at hl
  have heq : C*(B*(δ^m/A+δ^m/A)) = δ^m/2 := by unfold A;field_simp;ring
  rw [heq] at hl
  linarith [pow_pos hp m]

end KS
end Szego.Geometry
