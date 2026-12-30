import Szego.Projection
import SzegoDomain.TwoPointData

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

open Variation
variable {x : Space (n+1)}

def leftSlice (ha : a ∈ D.inner) (c : Cl n) : Set (OperatorWall D) :=
  {u ∈ H D | testAt D ha u = encode n c}

def leftMinimum (ha : a ∈ D.inner) (c : Cl n) : ℝ :=
  sInf (cost D '' leftSlice ha c)

def leftConstrained (ha : a ∈ D.inner) (hx : x ∈ D.inner) (c : Cl n) : ℝ :=
  sInf (cost D '' (leftSlice ha c ∩ {u ∈ H D | testAt D hx u = 0}))

lemma diagonal_unit (ha : a ∈ D.inner) : IsUnit (kernel D ha a) := by
  rw [← encode_unit_iff,encode_kernel D ha ha]
  exact diag_unit D (Nat.succ_pos _) ha

lemma least_image {X : Type} {S : Set X} {f : X → ℝ} {v : X} (hv : v ∈ S)
    (h : ∀ u ∈ S, f v ≤ f u) : IsLeast (f '' S) (f v) :=
  ⟨⟨_,hv,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact h u hu⟩

theorem left_variation (hn : 0 < n) (ha : a ∈ D.inner) (hx : x ∈ D.inner)
    (hne : a ≠ x) (c : Cl n) :
    let b := Ring.inverse (kernel D ha a) * c
    let w := rightAction D (encode n b) (szegoTrace D ha).val
    w ∈ leftSlice ha c ∧ leftMinimum ha c = cost D w ∧
    (∃ v ∈ leftSlice ha c, testAt D hx v = 0 ∧ leftConstrained ha hx c = cost D v) ∧
    (leftMinimum ha c < leftConstrained ha hx c ↔ kernel D ha x * b ≠ 0) := by
  intro b w
  have he : szegoKernel D ha a * encode n b = encode n c := by
    unfold b
    rw [← encode_kernel D ha ha,← encode_mul,← mul_assoc,
      Ring.mul_inverse_cancel _ (diagonal_unit ha),one_mul]
  obtain ⟨hw,hv,hh⟩ := left_minimum D (Nat.succ_pos _) ha (encode n b) (represent_even b)
  rw [he] at hv hh
  have hw' : w ∈ leftSlice ha c := ⟨hw,hv⟩
  have h1 : leftMinimum ha c = cost D w :=
    (least_image hw' (f := cost D) (fun u hu => (hh u hu.2).1)).csInf_eq
  have h₀ : (leftSlice ha c ∩ {u ∈ H D | testAt D hx u = 0}).Nonempty := by
    obtain ⟨u,hu,h1,h2⟩ := two_points hn ha hx hne c
    exact ⟨u,⟨hu,h1⟩,hu,h2⟩
  obtain ⟨hc,hcv⟩ := slice_closed D (Nat.succ_pos _) ha (encode n c)
  obtain ⟨hc',hcv'⟩ := slice_closed D (Nat.succ_pos _) hx 0
  obtain ⟨v,hm,hmin⟩ := minimum (hc.inter hc') (hcv.inter hcv') h₀ 0
  simp only [add_zero] at hmin
  have h2 : leftConstrained ha hx c = cost D v :=
    (least_image hm (f := cost D) hmin).csInf_eq
  refine ⟨hw',h1,⟨v,hm.1,hm.2.2,h2⟩,?_⟩
  have heq : testAt D hx w = encode n (kernel D ha x*b) := by
    unfold w
    rw [test_action,test_value hx (szegoTrace D ha).property,encode_mul (kernel D ha x) b,encode_kernel D ha hx]
    rfl
  have htest := strict_interpolation (p := fun u => testAt D hx u = 0) (cost := cost D)
    hw' hm.1 hm.2.2 (fun u hu => (hh _ hu.2).1) (fun u hu => (hh _ hu.2).2)
    (fun u hu hz => hmin u ⟨hu,hu.1,hz⟩)
  rw [h1,h2,htest,heq]
  exact not_congr (map_eq_zero_iff _ (show Function.Injective (encode n) from represent_injective n))

lemma left_no_kernel (c : Cl n) :
    IsUnit c ↔ ∀ b : Cl n, b ≠ 0 → c*b ≠ 0 := by
  constructor
  · intro h b hn he
    exact hn (h.mul_right_inj.mp (he.trans (mul_zero _).symm))
  intro h
  have hi : Function.Injective (LinearMap.mulLeft ℝ c) := by
    intro u v he
    by_contra hn
    exact h _ (sub_ne_zero.mpr hn) (by rw [mul_sub];exact sub_eq_zero.mpr he)
  obtain ⟨b,hb⟩ := LinearMap.surjective_of_injective hi 1
  exact (inverse_pair (show c*b=1 from hb)).1

theorem left_interpolation (hn : 0 < n) (ha : a ∈ D.inner) (hx : x ∈ D.inner)
    (hne : a ≠ x) :
    IsUnit (kernel D ha x) ↔
      ∀ c : Cl n, c ≠ 0 → leftMinimum ha c < leftConstrained ha hx c := by
  simp_rw [fun c => (left_variation hn ha hx hne c).2.2.2]
  rw [left_no_kernel]
  have hu := diagonal_unit ha
  constructor
  · intro h c hc
    apply h
    intro he
    apply hc
    rw [← one_mul c,← Ring.mul_inverse_cancel _ hu,mul_assoc,he,mul_zero]
  · intro h b hb
    have he := h (kernel D ha a*b) ((left_no_kernel _).mp hu b hb)
    rwa [← mul_assoc (Ring.inverse _),Ring.inverse_mul_cancel _ hu,one_mul] at he

end Para
end Szego.Geometry
