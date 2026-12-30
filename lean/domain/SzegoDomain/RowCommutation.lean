import SzegoDomain.LogSystem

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

variable {F G : Space (n+1) → Cl n} {x : Space (n+1)} {U : Set (Space (n+1))}

def bracket (u v : Cl n) := u*v - v*u

lemma bracket_zero : bracket u v = 0 ↔ Commute u v := sub_eq_zero

lemma bracket_symmetric (hn : n ≤ 3) (hs : barMap n v = v) : bracket u v = 0 :=
  bracket_zero.mpr (symm_central hn hs u).symm

lemma bracket_row (hn : n ≤ 3) (Z : Fin (n+1) → Cl n) (i : Fin (n+1)) (u : Cl n) :
    bracket u (Z i) = bracket u (j Z i) := by
  conv_lhs => rw [← sj Z i]
  rw [bracket,bracket,mul_add,add_mul,(s_com hn Z i u).eq]
  abel

lemma System.factors (h : System Z) (hn : n ≤ 3) (hu : IsUnit (j Z 0)) :
    ∃ c : Fin (n+1) → Cl n, c 0 = 1 ∧ (∀ i, barMap n (c i) = c i) ∧
      ∀ i, j Z i = c i * j Z 0 := by
  let v := j Z 0
  let b := Ring.inverse (v*v)
  have hv := skew_sq (bj Z 0)
  have hb : barMap n b = b := symm_inverse (hu.mul hu) hv
  let c := Fin.cons (α := fun _ => Cl n) 1 (fun i : Fin n => b * (s Z 0 * s Z i.succ))
  refine ⟨c,rfl,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · change barMap n 1 = 1
      rw [barMap_eq];apply represent_injective n;rw [represent_conjugate,map_one,transpose_one]
    · exact symm_mul hn hb (symm_mul hn (bs _ _) (bs _ _))
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact (one_mul _).symm
    change j Z k.succ = (b * (s Z 0 * s Z k.succ)) * v
    apply hu.mul_right_inj.mp
    have he := symm_central hn (symm_mul hn hb (symm_mul hn (bs Z 0) (bs Z k.succ))) v
    change v * j Z k.succ = v * (b * (s Z 0 * s Z k.succ) * v)
    rw [show v * j Z k.succ = _ from h.collinear hn k,← mul_assoc,← he.eq,
      mul_assoc _ v v,mul_assoc b, (symm_central hn (symm_mul hn (bs Z 0) (bs Z k.succ)) (v*v)).eq,
      ← mul_assoc,show b * (v*v) = 1 from Ring.inverse_mul_cancel _ (hu.mul hu),one_mul]

lemma System.commute (h : System Z) (hn : n ≤ 3) (hu : IsUnit (j Z 0)) (i k) :
    Commute (Z i) (Z k) := by
  obtain ⟨c,_,hc,he⟩ := h.factors hn hu
  have hh (l) (u) := symm_central hn (hc l) u
  rw [← sj Z i,← sj Z k,he i,he k]
  exact (s_com hn _ _ _).add_left ((s_com hn _ _ _).symm.add_right
    ((hh _ _).symm.mul_right ((hh _ _).mul_left (Commute.refl _))))

lemma System.bracket_coeff (hn : n ≤ 3) {c : Fin (n+1) → Cl n} (hc : ∀ i, barMap n (c i) = c i)
    (he : ∀ i, j Z i = c i * j Z 0) (u : Cl n) (i) :
    bracket u (Z i) = c i * bracket u (Z 0) := by
  rw [bracket_row hn Z i,bracket_row hn Z 0,he i,bracket,bracket,mul_sub,
    ← mul_assoc u,← (symm_central hn (hc i) u).eq,mul_assoc,mul_assoc]

lemma positive_scalar_sum {c : Fin (n+1) → Cl n} (hc : ∀ i, barMap n (c i) = c i)
    (h0 : c 0 = 1) (he : (∑ i, c i * (c i * u)) = 0) : u = 0 := by
  have hh := congrArg (barMap n u * ·) he
  have h1 : (∑ i, barMap n (c i * u) * (c i * u)) = 0 := by
    rw [Finset.mul_sum,mul_zero] at hh
    simpa only [bar_mul,hc,mul_assoc] using hh
  have h := zero_squares (z := fun i => c i * u) h1 0
  simpa [h0] using h

end RightLow
end Para
end Szego.Geometry
