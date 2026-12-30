import SzegoDomain.SideConditions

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

def partialValue (U : Set V) (f : V → ℝ) {k : ℕ} (v : Fin k → V) (x : V) :=
  iteratedFDerivWithin ℝ k f U x v

set_option maxHeartbeats 1200000 in
lemma partial_succ (hu : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    {k : ℕ} (v : Fin (k+1) → V) {x : V} (hx : x ∈ U) :
    partialValue U f v x =
      fderivWithin ℝ (partialValue U f (Fin.tail v)) U x (v 0) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => V) ℝ (Fin.tail v)
  have hs' := hf.of_le (show ((k+1:ℕ):ℕ∞ω) ≤ ∞ by simp)
  have hi := (hs'.differentiableOn_iteratedFDerivWithin (m := k)
    (by exact_mod_cast Nat.lt_succ_self k) hu _ hx).hasFDerivWithinAt
  have he := (L.hasFDerivAt.comp_hasFDerivWithinAt x hi).fderivWithin (hu _ hx)
  rw [partialValue,iteratedFDerivWithin_succ_apply_left]
  exact DFunLike.congr_fun he.symm (v 0)

lemma partial_smooth (hu : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    {k : ℕ} (v : Fin k → V) : ContDiffOn ℝ ∞ (partialValue U f v) U := by
  induction k with
  | zero => exact hf.congr (fun _ _ => iteratedFDerivWithin_zero_apply v)
  | succ k ih =>
    have hp := (ih (Fin.tail v)).fderivWithin hu (by simp : ∞ + 1 ≤ (∞:ℕ∞ω))
    exact (hp.clm_apply (contDiffOn_const (c := v 0))).congr
      (fun _ hx => partial_succ hu hf v hx)

lemma partial_lipschitz (hc : IsCompact U) (hu : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    {k : ℕ} (v : Fin k → V) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x y : V) (r : ℝ), 0 < r → ball x r ⊆ U → y ∈ ball x r →
      |partialValue U f v y - partialValue U f v x| ≤ L * ‖y-x‖ := by
  have hp := partial_smooth hu hf v
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuousOn
    (hp.continuousOn_fderivWithin hu (by simp))
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro x y r hr hs hy
  rw [← Real.norm_eq_abs]
  exact (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => ((hp.differentiableOn (by simp) z (hs hz)).hasFDerivWithinAt.mono hs))
    (fun z hz => (hb z (hs hz)).trans (le_abs_self _)) (mem_ball_self hr) hy

end KS
end Szego.Geometry
