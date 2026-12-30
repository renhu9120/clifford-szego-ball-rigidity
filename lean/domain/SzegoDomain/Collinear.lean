import SzegoDomain.LowRelations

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

lemma System.split (h : System Z) (hn : n ≤ 3) :
    (∑ i, s Z i * j Z i) = 0 ∧
    (∑ i : Fin n, j Z i.succ*j Z i.succ) = -(s Z 0*s Z 0) := by
  have h1 : (∑ i, s Z i*s Z i) + (∑ i, j Z i*j Z i) +
      ((∑ i, s Z i*j Z i)+(∑ i, s Z i*j Z i)) = 0 := by
    refine Eq.trans ?_ h.null
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [← sj Z i]
    rw [add_mul,mul_add,mul_add,(s_com hn Z i (j Z i)).eq]
    abel
  have h2 := congrArg (barMap n) h1
  simp only [map_add,map_sum,map_zero,bar_mul,bs,bj,neg_mul,mul_neg,neg_neg,Finset.sum_neg_distrib,
    fun i => (s_com hn Z i (j Z i)).symm.eq] at h2
  have h3 : (∑ i, s Z i*j Z i) = 0 := by
    linear_combination (norm := module) (1/4:ℝ) • h1 - (1/4:ℝ) • h2
  refine ⟨h3,?_⟩
  rw [h3,zero_add,add_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,h.axis_sq hn] at h1
  linear_combination (norm := abel) h1

lemma residual_product (hn : n ≤ 3) (Z : Fin (n+1) → Cl n) (i : Fin (n+1)) :
    let a := j Z 0
    let b := s Z 0
    let x := s Z i
    let y := j Z i
    barMap n (a*y - b*x) * (a*y-b*x) =
      (a*a)*(y*y) - (x*y)*(a*b) - (a*b)*(x*y) + (b*b)*(x*x) := by
  dsimp only
  have h1 (v) := (s_com hn Z 0 v).eq
  have h2 (v) := (s_com hn Z i v).eq
  have ha (v) := (symm_central hn (skew_sq (bj Z 0)) v).eq
  have he : j Z i * j Z 0 * (j Z 0 * j Z i) =
      j Z 0 * j Z 0 * (j Z i * j Z i) := by
    rw [← mul_assoc,mul_assoc (j Z i),← ha,mul_assoc]
  have hf : j Z i * j Z 0 * (s Z 0 * s Z i) =
      s Z i * j Z i * (j Z 0 * s Z 0) := by
    rw [← mul_assoc,← h2,mul_assoc (s Z i),mul_assoc (j Z i)]
  have hg : s Z 0 * s Z i * (j Z 0 * j Z i) =
      j Z 0 * s Z 0 * (s Z i * j Z i) := by
    rw [← mul_assoc,← mul_assoc,mul_assoc (s Z 0),h2 (j Z 0),← mul_assoc,h1 (j Z 0)]
  have hh : s Z 0 * s Z i * (s Z 0 * s Z i) =
      s Z 0 * s Z 0 * (s Z i * s Z i) := by
    rw [mul_assoc,h2 (s Z 0 * s Z i),mul_assoc,mul_assoc]
  rw [map_sub,bar_mul,bj,bj,neg_mul_neg,symm_mul hn (bs _ _) (bs _ _),
    sub_mul,mul_sub,mul_sub,he,hf,hg,hh]
  abel

theorem System.collinear (h : System Z) (hn : n ≤ 3) (i : Fin n) :
    j Z 0 * j Z i.succ = s Z 0 * s Z i.succ := by
  let U := fun i : Fin n => j Z 0 * j Z i.succ - s Z 0 * s Z i.succ
  apply sub_eq_zero.mp
  apply zero_squares (z := U) _ i
  unfold U
  simp_rw [residual_product hn Z]
  obtain ⟨hs,hj⟩ := h.split hn
  rw [Fin.sum_univ_succ] at hs
  have he := eq_neg_of_add_eq_zero_right hs
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
    he,hj,← neg_eq_iff_eq_neg.mpr (h.axis_sq hn)]
  have hc := (s_com hn Z 0 (j Z 0)).eq
  have swap (z) : z*s Z 0*j Z 0 = z*j Z 0*s Z 0 := by rw [mul_assoc,hc,mul_assoc]
  simp only [neg_mul,mul_neg,← mul_assoc,swap,hc]
  abel

end RightLow
end Para
end Szego.Geometry
