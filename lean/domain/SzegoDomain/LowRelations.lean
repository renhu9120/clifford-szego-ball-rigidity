import SzegoDomain.LowCentre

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

open Low NT

namespace RightLow
variable {u v w : Cl n}

variable {Z : Fin (n+1) → Cl n}

structure System (Z : Fin (n+1) → Cl n) : Prop where
  left : (∑ i, gen n i * Z i) = 0
  right : (∑ i, Z i * gen n i) = 0
  null : (∑ i, Z i * Z i) = 0

def s (Z : Fin (n+1) → Cl n) (i : Fin (n+1)) := realPart n (Z i)
def j (Z : Fin (n+1) → Cl n) (i : Fin (n+1)) := imagPart n (Z i)

lemma s_com (hn : n ≤ 3) (Z : Fin (n+1) → Cl n) (i) (v : Cl n) : Commute (s Z i) v :=
  real_central hn _ _

lemma sj (Z : Fin (n+1) → Cl n) (i) : s Z i + j Z i = Z i := from_parts _
lemma bs (Z : Fin (n+1) → Cl n) (i) : barMap n (s Z i) = s Z i := real_symm _
lemma bj (Z : Fin (n+1) → Cl n) (i) : barMap n (j Z i) = -j Z i := imag_skew _

lemma System.axis (h : System Z) : j Z 0 = -∑ i : Fin n, generator i * s Z i.succ := by
  have hl := h.left
  have hr := congrArg (barMap n) h.right
  rw [Fin.sum_univ_succ,gen_zero,one_mul] at hl
  rw [Fin.sum_univ_succ,gen_zero,mul_one,map_add,map_sum,map_zero] at hr
  simp only [gen_succ,bar_mul,bar_generator,neg_mul,Finset.sum_neg_distrib] at hr hl
  have he := congrArg₂ (· - ·) hl hr
  simp only [sub_zero] at he
  have hu : ∑ i : Fin n, generator i * s Z i.succ =
      (1/2:ℝ) • ((∑ i : Fin n, generator i * Z i.succ) +
        ∑ i : Fin n, generator i * barMap n (Z i.succ)) := by
    simp only [s,real_eq,mul_smul_comm,mul_add]
    rw [← Finset.smul_sum,Finset.sum_add_distrib]
  rw [hu,j,imag_eq,real_eq]
  linear_combination (norm := module) (1/2:ℝ) • he

lemma axis_square (hn : n ≤ 3) (Z : Fin (n+1) → Cl n) :
    let P := fun i : Fin n => generator i * s Z i.succ
    (∑ i, P i) * (∑ i, P i) = -∑ i : Fin n, s Z i.succ * s Z i.succ := by
  intro P
  have he (i k) : P i * P k = (generator i * generator k) * (s Z i.succ * s Z k.succ) := by
    unfold P
    rw [mul_assoc,← mul_assoc (s Z i.succ), (s_com hn _ _ _).eq]
    simp only [mul_assoc]
  have hc (i k : Fin n) : P i * P k + P k * P i =
      if k = i then -(s Z i.succ * s Z i.succ) + -(s Z i.succ * s Z i.succ) else 0 := by
    rw [he,he]
    split
    · subst k;rw [gen_sq,neg_one_mul]
    · rename_i h
      rw [gen_anti h,neg_mul,(s_com hn Z k.succ (s Z i.succ)).eq,add_neg_cancel]
  have ht : (∑ i, P i)*(∑ i, P i) + (∑ i, P i)*(∑ i, P i) =
      -(∑ i : Fin n, s Z i.succ * s Z i.succ) + -(∑ i : Fin n, s Z i.succ * s Z i.succ) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_lhs => rhs;rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib,hc]
    simp [Finset.sum_add_distrib]
  rw [← two_smul ℝ,← two_smul ℝ] at ht
  exact (smul_right_inj (M := Cl n) (by norm_num : (2:ℝ) ≠ 0)).mp ht

lemma System.axis_sq (h : System Z) (hn : n ≤ 3) :
    j Z 0*j Z 0 = -∑ i : Fin n, s Z i.succ * s Z i.succ := by
  rw [h.axis,neg_mul_neg]
  exact axis_square hn Z

end RightLow
end Para
end Szego.Geometry
