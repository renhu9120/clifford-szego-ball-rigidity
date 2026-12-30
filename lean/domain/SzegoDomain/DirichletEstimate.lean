import SzegoDomain.MaximalNorm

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

lemma right_input_raw (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) (x : W) :
    rightSquare hd ha φ x =
      fromLeft .right n (hardyField D (coords (n+1))
        (projected D (rightAction D (gamma 0) (normalAction D (squareWeight hd ha φ)))) x) := by
  unfold rightSquare rightField rightProjection boundaryTurn
  rw [turn_twice,turn_twice]
  rfl

theorem dirichlet_estimate (hn : 1 < n) (hc : IsPreconnected D.inner)
    (ha : a ∈ D.inner) {A B : W → Cl n} (h : Admissible D ha A B) {r : ℝ} (hr : 1 < r) :
    let hd : 2 ≤ n+1 := by omega
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : SquareData D,
      maximalNorm D r (fun x => A x * leftSquare hd ha φ x) +
      maximalNorm D r (fun x => conjugate (rightSquare hd ha φ x * B x)) ≤ C * dataNorm D φ := by
  intro hd
  obtain ⟨R,hR,he⟩ := (representations D hn hc ha).2.mp ⟨A,B,h⟩
  obtain ⟨ha',hb'⟩ := h.unique hn hc (centre_admissible hd ha hR he)
  have h₁ : Continuous (decode n ∘ ballA D) := by
    unfold ballA
    exact (decode n).continuous.comp continuous_const
  have h₂ : Continuous (decode n ∘ ballB D 0 a R) := (decode n).continuous.comp (by
    unfold ballB paravector
    fun_prop)
  obtain ⟨a₁,hA⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn h₁.continuousOn
  obtain ⟨b₁,hB⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn h₂.continuousOn
  obtain ⟨C,hC,hb⟩ := maximal_of_hardy hr (Nat.succ_pos _) D
  obtain ⟨M,hM,hm⟩ := weight_norm hd ha
  let T := (szegoProjection D).comp ((rightAction D (gamma 0)).comp (normalAction D))
  let L := |a₁| * ‖decode n‖
  let K := ‖barMap n‖ * (|b₁| * ‖fromLeft .right n‖)
  have hL : 0 ≤ L := by unfold L;positivity
  have hK : 0 ≤ K := by unfold K;positivity
  refine ⟨C*L*(‖szegoProjection D‖*M)+C*K*(‖T‖*M),by positivity,?_⟩
  intro φ
  let v := squareWeight hd ha φ
  let w := rightAction D (gamma 0) (normalAction D v)
  rw [add_mul]
  apply add_le_add
  · refine (hb (projected D v) _ L hL ?_).trans ?_
    · intro x hx
      have hv : ‖A x‖ ≤ |a₁| := by
        rw [ha' hx]
        exact (hA x (subset_closure hx)).trans (le_abs_self _)
      refine (norm_mul_le _ _).trans ?_
      unfold L
      rw [mul_assoc]
      exact mul_le_mul hv ((decode n).le_opNorm _) (norm_nonneg _) (abs_nonneg _)
    · rw [mul_assoc (C*L),mul_assoc ‖szegoProjection D‖]
      exact mul_le_mul_of_nonneg_left (((szegoProjection D).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left (hm φ) (norm_nonneg (szegoProjection D)))) (by positivity)
  · refine (hb (projected D w) _ K hK ?_).trans ?_
    · intro x hx
      have hv : ‖B x‖ ≤ |b₁| := by
        rw [hb' hx]
        exact (hB x (subset_closure hx)).trans (le_abs_self _)
      rw [← barMap_eq,right_input_raw]
      refine ((barMap n).le_opNorm _).trans ?_
      unfold K
      rw [mul_assoc ‖barMap n‖]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg (barMap n))
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm _ ‖B x‖,mul_assoc]
      exact mul_le_mul hv ((fromLeft .right n).le_opNorm _) (norm_nonneg _) (abs_nonneg _)
    · rw [mul_assoc (C*K),mul_assoc ‖T‖]
      exact mul_le_mul_of_nonneg_left ((T.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left (hm φ) (norm_nonneg T))) (by positivity)

end Para
end Szego.Geometry
