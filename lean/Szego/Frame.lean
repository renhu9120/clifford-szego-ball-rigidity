import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Euclidean coordinate derivatives and the right Clifford test of §3.
The coefficient algebra may be noncommutative. The hypotheses on the frame
are precisely the positive Clifford relations. -/
noncomputable section
open Finset
namespace Szego

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

def pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : E) (f : E → V) (x : E) : V := fderiv ℝ f x v

def lap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Fin d → E) (f : E → V) (x : E) := ∑ i, pd (b i) (pd (b i) f) x

def leftD (b : Fin d → E) (γ : Fin d → A) (f : E → A) (x : E) :=
  ∑ i, γ i * pd (b i) f x

def rightD (b : Fin d → E) (γ : Fin d → A) (f : E → A) (x : E) :=
  ∑ i, pd (b i) f x * γ i

structure Frame (b : Fin d → E) (X : E →L[ℝ] A) : Prop where
  sq : ∀ i, X (b i) * X (b i) = 1
  anti : ∀ i j, i ≠ j → X (b i) * X (b j) = -(X (b j) * X (b i))

section Algebra
variable {b : Fin d → E} {X : E →L[ℝ] A} (h : Frame b X)
include h

theorem sandwich (j : Fin d) :
    ∑ i, X (b i) * X (b j) * X (b i) = (2 - (d : ℝ)) • X (b j) := by
  have r (i : Fin d) : X (b i) * X (b j) * X (b i) =
      (if i = j then (2 : ℝ) • X (b j) else 0) - X (b j) := by
    by_cases ij : i = j
    · subst i
      simp [h.sq, two_smul]
    · simp [ij, h.anti i j ij, mul_assoc, h.sq]
  simp_rw [r]
  rw [sum_sub_distrib]
  simp [sub_smul, Nat.cast_smul_eq_nsmul]

theorem hessian_contract (H : Fin d → Fin d → ℝ)
    (hs : ∀ i j, H i j = H j i) (hz : ∑ i, H i i = 0) :
    ∑ i, ∑ j, H i j • (X (b j) * X (b i)) = 0 := by
  let z := ∑ i, ∑ j, H i j • (X (b j) * X (b i))
  have t : z + z = 0 := by
    have e : z = ∑ i, ∑ j, H j i • (X (b i) * X (b j)) := sum_comm
    conv_lhs => rhs; rw [e]
    unfold z
    rw [← sum_add_distrib]
    calc
      _ = ∑ i, (2 * H i i) • (1 : A) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_eq_single i]
        · simp [h.sq, mul_smul, two_smul]
        · intro j _ ji
          rw [hs i j, h.anti j i ji]
          simp
        · simp
      _ = 0 := by rw [← sum_smul, ← mul_sum, hz]; simp
  exact (smul_eq_zero.mp (show (2 : ℝ) • z = 0 by rw [two_smul, t])).resolve_left (by norm_num)

theorem test_cancellation (u : Fin d → ℝ) (H : Fin d → Fin d → ℝ) (r : A)
    (hs : ∀ i j, H i j = H j i) (hz : ∑ i, H i i = 0) :
    ∑ i, (((d : ℝ) - 2) • (u i • (1 : A)) +
      ∑ j, (H i j • (r * X (b j)) + u j • (X (b i) * X (b j)))) * X (b i) = 0 := by
  simp only [add_mul, sum_mul, smul_mul_assoc, sum_add_distrib, mul_assoc]
  have c : ∑ i, ∑ j, H i j • (r * (X (b j) * X (b i))) = 0 := by
    simpa only [mul_sum, mul_smul_comm, mul_zero] using
      congrArg (fun t => r * t) (hessian_contract h H hs hz)
  rw [c, zero_add]
  rw [sum_comm (f := fun i j => u j • (X (b i) * (X (b j) * X (b i))))]
  rw [← sum_add_distrib]
  exact sum_eq_zero fun j _ => by
    simp_rw [← mul_assoc, ← Finset.smul_sum, sandwich h j, one_mul]
    module

end Algebra
end Szego
