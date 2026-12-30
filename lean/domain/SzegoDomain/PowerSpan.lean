import SzegoDomain.DirectionalMoments
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

lemma coefficients_in_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) {k : ℕ} (w : ℕ → E)
    (h : ∀ t : ℝ, (∑ i ∈ Finset.range k, t^i • w i) ∈ S)
    (j : Fin k) : w j.val ∈ S := by
  let a : Fin k → ℝ := fun i => i.val
  have ha : Function.Injective a := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective (R := ℝ) hij)
  let M := Matrix.vandermonde a
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
  have hi (i : Fin k) : (∑ l : Fin k, M i l • w l.val) ∈ S := by
    simpa only [Finset.sum_range,M,Matrix.vandermonde_apply] using h (a i)
  have he : (∑ i : Fin k, M⁻¹ j i • ∑ l : Fin k, M i l • w l.val) = w j.val := by
    simp_rw [Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul,← Matrix.mul_apply,M.nonsing_inv_mul hu,Matrix.one_apply]
    simp [ite_smul]
  exact he ▸ S.sum_mem (fun i _ => S.smul_mem _ (hi i))

def coordFn (u : V) (y : V) := ⟪u,y⟫

def powerSpace (d : ℕ) : Submodule ℝ (Space d → ℝ) :=
  Submodule.span ℝ {f | ∃ u : Space d, ∃ m : ℕ, f = (coordFn u)^m}

lemma power_mem (u : V) (m : ℕ) : coordFn u ^ m ∈ powerSpace d :=
  Submodule.subset_span ⟨u,m,rfl⟩

lemma coord_times_power (u v : V) (m : ℕ) :
    coordFn u * (coordFn v)^m ∈ powerSpace d := by
  let w := fun i : ℕ => ((m+1).choose i : ℝ) •
    (coordFn u ^ i * coordFn v ^ (m+1-i))
  have he (t : ℝ) : (∑ i ∈ Finset.range (m+2), t^i • w i) =
      coordFn (t • u + v) ^ (m+1) := by
    rw [show coordFn (t • u + v) = t • coordFn u + coordFn v by
      funext y; simp [coordFn,inner_add_left,real_inner_smul_left]]
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro i _
    ext y
    simp only [w,Pi.smul_apply,Pi.mul_apply,Pi.pow_apply,Pi.natCast_apply,smul_eq_mul,mul_pow]
    ring
  have h := coefficients_in_span (powerSpace d) w (k := m+2) (fun t => by
    rw [he];exact power_mem _ _) ⟨1,by omega⟩
  have hne : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  apply ((powerSpace d).smul_mem_iff hne).mp
  simpa only [w,Nat.choose_one_right,pow_one,Nat.add_sub_cancel] using h

lemma power_mul_coord {f : V → ℝ} (hf : f ∈ powerSpace d) (u : V) :
    coordFn u * f ∈ powerSpace d := by
  refine Submodule.span_induction (p := fun g _ => coordFn u * g ∈ powerSpace d)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨v,m,rfl⟩
    exact coord_times_power u v m
  · rw [mul_zero];exact (powerSpace d).zero_mem
  · intro g h _ _ hg hh
    rw [mul_add];exact (powerSpace d).add_mem hg hh
  · intro r g _ hg
    rw [mul_smul_comm];exact (powerSpace d).smul_mem _ hg

lemma power_constant (d : ℕ) (c : ℝ) : (fun _ : Space d => c) ∈ powerSpace d := by
  have h := (powerSpace d).smul_mem c (power_mem (0 : Space d) 0)
  rwa [show c • coordFn (0 : Space d)^0 = (fun _ : Space d => c) by ext; simp] at h

lemma power_mul_shift {f : V → ℝ} (hf : f ∈ powerSpace d) (u : V) (c : ℝ) :
    (fun x => (⟪u,x⟫-c)*f x) ∈ powerSpace d := by
  have h := (powerSpace d).sub_mem (power_mul_coord hf u) ((powerSpace d).smul_mem c hf)
  rw [show (fun x => (⟪u,x⟫-c)*f x) = coordFn u * f - c • f by funext x; simp [coordFn,sub_mul]]
  exact h

theorem radial_mem (z : V) (k : ℕ) : (fun y => (‖y-z‖^2)^k) ∈ powerSpace d := by
  induction k with
  | zero => simpa using power_constant d 1
  | succ k ih =>
    have e : (fun y => (‖y-z‖^2)^(k+1)) =
        ∑ i, fun y => (⟪axes d i,y⟫ - z i) * ((⟪axes d i,y⟫ - z i) * (‖y-z‖^2)^k) := by
      funext y
      rw [Finset.sum_apply,pow_succ',EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]
      simp [axes,EuclideanSpace.inner_single_left,sq,mul_assoc]
    rw [e]
    exact (powerSpace d).sum_mem fun i _ =>
      power_mul_shift (power_mul_shift ih (axes d i) (z i)) _ _

end Para
end Szego.Geometry
