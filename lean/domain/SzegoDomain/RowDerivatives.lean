import SzegoDomain.RowCommutation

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

lemma bracket_swap {H K : W → Cl n} (hh : DifferentiableAt ℝ H x) (hk : DifferentiableAt ℝ K x)
    (he : ∀ᶠ y in 𝓝 x, Commute (H y) (K y)) (v : W) :
    bracket (pd v H x) (K x) = bracket (pd v K x) (H x) := by
  have h : (fun y => H y * K y) =ᶠ[𝓝 x] fun y => K y * H y := he
  have e : pd v (fun y => H y*K y) x = pd v (fun y => K y*H y) x :=
    DFunLike.congr_fun h.fderiv_eq _
  rw [pd_mul hh hk,pd_mul hk hh] at e
  unfold bracket
  linear_combination (norm := abel) e

lemma bracket_total {ι : Type} [Fintype ι] {H : ι → Cl n} (he : ∑ i, H i = 0) (w : Cl n) :
    ∑ i, bracket (H i) w = 0 := by
  simp only [bracket,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,he,
    mul_zero,zero_mul,sub_self]

namespace LocalPair
variable (h : LocalPair U F G) (hn : n ≤ 3) (hx : x ∈ U)

include h hx in
lemma vert_diff : DifferentiableAt ℝ (vertical F G) x :=
  (imagPart n).differentiableAt.comp x (h.row_diff hx 0)

include h hn hx in
lemma row_comm (hu : IsUnit (vertical F G x)) (i k) :
    ∀ᶠ y in 𝓝 x, Commute (logRow F G i y) (logRow F G k y) := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have he : ∀ᶠ y in 𝓝 x, IsUnit (vertical F G y) :=
    (h.vert_diff hx).continuousAt.eventually (Units.isOpen.mem_nhds hu)
  filter_upwards [he,h.op.mem_nhds hx] with y hy hv
  exact (h.conditions hv).commute hn hy i k

include h hn hx in
lemma partial_comm (hu : IsUnit (vertical F G x)) (k) :
    Commute (pd (axis k) (logRow F G 0) x) (vertical F G x) := by
  let P := fun i j => pd (axis i) (logRow F G j) x
  let Z := rows F G x
  have hs (i j) : P i j = P j i := by
    apply sub_eq_zero.mp
    exact (h.maurer hx i j).trans (sub_eq_zero.mpr (h.row_comm hn hx hu i j).self_of_nhds.eq)
  have bt (i j k) : bracket (P i j) (Z k) = bracket (P i k) (Z j) :=
    bracket_swap (h.row_diff hx j) (h.row_diff hx k) (h.row_comm hn hx hu j k) (axis i)
  obtain ⟨c,h0,hc,he⟩ := (h.conditions hx).factors hn hu
  have h1 (i j) : bracket (P i j) (Z 0) = c j * bracket (P i 0) (Z 0) :=
    (bt i j 0).trans (System.bracket_coeff hn hc he _ j)
  have h2 (i) : bracket (P i i) (Z 0) = c i * (c i * bracket (P 0 0) (Z 0)) := by
    rw [h1,hs i 0,h1 0 i]
  have h3 : ∑ i, bracket (P i i) (Z 0) = 0 := bracket_total (h.divergence hx) _
  have h4 := positive_scalar_sum (u := bracket (P 0 0) (Z 0)) hc h0
    ((Finset.sum_congr rfl (fun i _ => (h2 i).symm)).trans h3)
  apply bracket_zero.mp
  change bracket (P k 0) (j Z 0) = 0
  rw [← bracket_row hn Z 0,hs k 0,h1 0 k,h4,mul_zero]

include h hx in
lemma vert_pd (k) :
    pd (axis k) (vertical F G) x = imagPart n (pd (axis k) (logRow F G 0) x) :=
  pd_map (imagPart n) (h.row_diff hx 0) _

include h hn hx in
lemma rate_symmetric (hu : IsUnit (vertical F G x)) (k) :
    barMap n (pd (axis k) (vertical F G) x * Ring.inverse (vertical F G x)) =
      pd (axis k) (vertical F G) x * Ring.inverse (vertical F G x) := by
  let J := vertical F G x
  let V' := pd (axis k) (vertical F G) x
  have he : Commute V' J := by
    unfold V'
    rw [h.vert_pd hx,imag_eq]
    exact (h.partial_comm hn hx hu k).sub_left (real_central hn _ _)
  have hs : barMap n J = -J := bj _ _
  have ht : barMap n V' = -V' := by unfold V';rw [h.vert_pd hx,imag_skew]
  have h1 : barMap n 1 = 1 := by
    rw [barMap_eq];apply represent_injective n;rw [represent_conjugate,map_one,transpose_one]
  have hv := congrArg (barMap n) (Ring.mul_inverse_cancel J hu)
  rw [bar_mul,hs,h1,mul_neg] at hv
  change barMap n (V' * Ring.inverse J) = V' * Ring.inverse J
  rw [bar_mul,ht]
  apply hu.mul_left_inj.mp
  change barMap n (Ring.inverse J) * -V' * J = V' * Ring.inverse J * J
  rw [mul_assoc,neg_mul,he.eq,mul_neg,← mul_assoc,← neg_mul,hv,one_mul,mul_assoc,
    Ring.inverse_mul_cancel J hu,mul_one]

end LocalPair
end RightLow
end Para
end Szego.Geometry
