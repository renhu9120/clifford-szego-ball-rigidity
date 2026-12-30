import SzegoDomain.CliffordMetric

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open NT Variation
variable {φ F : Space (n+1) → Cl n}

namespace Euclidean
variable {r : ℝ}

variable {A B : Space (n+1) → Cl n} {ha : a ∈ D.inner}

lemma change_norm (hd : 2 ≤ n+1) (hr : 1 < r)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D.inner, ‖A x‖ ≤ C ∧ ‖B x‖ ≤ C)
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SquareData D,
      maximalNorm D r (fun x => A x * leftSquare hd ha u x) +
      maximalNorm D r (fun x => conjugate (rightSquare hd ha u x * B x)) ≤ C * dataNorm D u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SquareData D,
      maximalNorm D r (fun x => vector n (A x * leftSquare hd ha u x)) +
      maximalNorm D r (fun x => vector n (conjugate (rightSquare hd ha u x * B x))) ≤
      C * normData D u := by
  obtain ⟨C,hC,h⟩ := he
  obtain ⟨M,hM,hm⟩ := hb
  refine ⟨‖vector n‖*C*‖retrieve n‖,by positivity,fun u => ?_⟩
  obtain ⟨hl,hk⟩ := nt_numerators hd ha hr u
  have h1 : HasConeBound D r (fun x => A x * leftSquare hd ha u x) := by
    obtain ⟨g,hg,hb⟩ := maximal_iff.mp hl.2.2.1.2.1
    refine ⟨_,hg.const_mul M,hb.mono fun p hp x hx =>
      (norm_mul_le _ _).trans (mul_le_mul (hm _ hx.1).1 (hp _ hx) (norm_nonneg _) hM.le)⟩
  have h2 : HasConeBound D r (fun x => rightSquare hd ha u x * B x) := by
    obtain ⟨g,hg,hb⟩ := maximal_iff.mp hk.2.2.1.2.1
    refine ⟨_,hg.const_mul M,hb.mono fun p hp x hx => ?_⟩
    dsimp only
    rw [mul_comm M]
    exact (norm_mul_le _ _).trans (mul_le_mul (hp _ hx) (hm _ hx.1).2
      (norm_nonneg _) ((norm_nonneg _).trans (hp _ hx)))
  have h3 : HasConeBound D r (fun x => conjugate (rightSquare hd ha u x * B x)) := by
    rw [← barMap_eq]
    exact h2.map (barMap n)
  refine (add_le_add (maximal_le (maximal_iff.mpr h1))
    (maximal_le (maximal_iff.mpr h3))).trans ?_
  rw [← mul_add,mul_assoc _ _ (normData D u),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((h u).trans (mul_le_mul_of_nonneg_left (data_le u) hC))
    (norm_nonneg _)

theorem high_estimate (hn : 1 < n) (hc : IsPreconnected D.inner)
    (h : Admissible D ha A B) (hr : 1 < r) :
    let hd : 2 ≤ n+1 := by omega
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SquareData D,
      maximalNorm D r (fun x => vector n (A x * leftSquare hd ha u x)) +
      maximalNorm D r (fun x => vector n (conjugate (rightSquare hd ha u x * B x))) ≤
        C * normData D u := by
  intro hd
  refine change_norm hd hr ?_ (dirichlet_estimate hn hc ha h hr)
  obtain ⟨R,hR,he⟩ := (representations D hn hc ha).2.mp ⟨A,B,h⟩
  obtain ⟨ha',hb'⟩ := h.unique hn hc (centre_admissible hd ha hR he)
  have h₁ : Continuous (decode n ∘ ballA D) :=
    (decode n).continuous.comp continuous_const
  have h₂ : Continuous (decode n ∘ ballB D 0 a R) := (decode n).continuous.comp (by
    unfold ballB paravector
    fun_prop)
  obtain ⟨a₁,hA⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨b₁,hB⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn h₂.continuousOn
  refine ⟨|a₁|+|b₁|+1,by positivity,fun x hx => ?_⟩
  rw [ha' hx,hb' hx]
  exact ⟨(hA _ (subset_closure hx)).trans (by linarith [le_abs_self a₁,abs_nonneg b₁]),
    (hB _ (subset_closure hx)).trans (by linarith [le_abs_self b₁,abs_nonneg a₁])⟩

theorem planar_estimate {Ω : SmoothDomain 2} {p : Space 2} (hc : IsPreconnected Ω.inner)
    (hw : IsPreconnected Ω.boundary) (hp : p ∈ Ω.inner) (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SquareData Ω,
      maximalNorm Ω r (fun x => vector 1 (Plane.leftInv hp x * leftSquare (by decide) hp u x)) +
      maximalNorm Ω r (fun x => vector 1 (conjugate
        (rightSquare (by decide) hp u x * Plane.rightInv hp x))) ≤ C * normData Ω u := by
  have hz := (Counting.zero_free hc hp).mpr (Counting.one_wall.mpr hw)
  obtain ⟨C,hC,h⟩ := hz.bounded
  exact change_norm (by decide) hr ⟨C,hC,fun _ hx => h _ (subset_closure hx)⟩ (hz.estimate hr)


end Euclidean

end Para
end Szego.Geometry
