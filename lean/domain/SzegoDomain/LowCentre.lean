import SzegoDomain.LowLeft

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

def realPart (n : ℕ) : Cl n →L[ℝ] Cl n :=
  (1/2:ℝ) • (ContinuousLinearMap.id ℝ (Cl n) + barMap n)
def imagPart (n : ℕ) : Cl n →L[ℝ] Cl n :=
  ContinuousLinearMap.id ℝ (Cl n) - realPart n

lemma real_eq (u : Cl n) : realPart n u = (1/2:ℝ) • (u + barMap n u) := rfl
lemma imag_eq (u : Cl n) : imagPart n u = u - realPart n u := rfl

lemma invol (u : Cl n) : barMap n (barMap n u) = u := by rw [barMap_eq,conjugate_double]
lemma real_symm (u : Cl n) : barMap n (realPart n u) = realPart n u := by
  rw [real_eq,map_smul,map_add,invol,add_comm]
lemma imag_skew (u : Cl n) : barMap n (imagPart n u) = -imagPart n u := by
  rw [imag_eq,map_sub,real_symm,real_eq]
  module

lemma from_parts (u : Cl n) : realPart n u + imagPart n u = u := by
  rw [imag_eq,add_sub_cancel]

lemma symm_central (hn : n ≤ 3) (h : barMap n u = u) (v : Cl n) : Commute u v := by
  have he (i : Fin n) : Commute u (generator i) := by
    have e := (low_central hn u i.succ).symm
    rw [gen_succ,h,← two_smul ℝ] at e
    have hh := e.smul_left (2:ℝ)⁻¹
    rwa [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hh
  have hw (s : Finset (Fin n)) : Commute u (bladeBasis n s) := by
    rw [bladeBasis_apply,word]
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact he _
  conv_rhs => rw [← (bladeBasis n).sum_repr v]
  exact Commute.sum_right _ _ _ fun i _ => (hw i).smul_right _

lemma real_central (hn : n ≤ 3) (u v : Cl n) : Commute (realPart n u) v :=
  symm_central hn (real_symm u) v

lemma norm_symm (u : Cl n) : barMap n (u * barMap n u) = u * barMap n u := by
  rw [bar_mul,invol]

lemma skew_sq (hu : barMap n u = -u) : barMap n (u*u) = u*u := by
  rw [bar_mul,hu,neg_mul_neg]

lemma symm_mul (hn : n ≤ 3) (hu : barMap n u = u) (hv : barMap n v = v) :
    barMap n (u*v) = u*v := by rw [bar_mul,hu,hv,(symm_central hn hu v).eq]

lemma symm_inverse (hu : IsUnit u) (he : barMap n u = u) :
    barMap n (Ring.inverse u) = Ring.inverse u := by
  have h1 : barMap n 1 = 1 := by
    rw [barMap_eq];apply represent_injective n
    rw [represent_conjugate,map_one,transpose_one]
  have hh := congrArg (barMap n) (Ring.mul_inverse_cancel _ hu)
  rw [bar_mul,h1,he] at hh
  apply hu.mul_left_inj.mp
  rw [hh,Ring.inverse_mul_cancel _ hu]

lemma zero_squares {ι : Type} [Fintype ι] {z : ι → Cl n}
    (h : (∑ i, barMap n (z i) * z i) = 0) (i : ι) : z i = 0 := by
  let P := axes_pairing (n+1)
  have hh := congrArg (fun u => P.sc (represent n u)) h
  simp only [map_sum,map_mul,map_zero,barMap_eq,represent_conjugate] at hh
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => P.positive (represent n (z j)))).mp hh i (Finset.mem_univ _)
  apply represent_injective n
  rw [map_zero]
  exact P.definite _ hz

end RightLow
end Para
end Szego.Geometry
