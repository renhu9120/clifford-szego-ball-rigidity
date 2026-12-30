import SzegoDomain.BlockRigidity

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

lemma gamma_anti {i j : Fin d} (h : i ≠ j) : gamma i * gamma j = -(gamma j * gamma i) := by
  simpa only [coords_axis] using (axes_frame d).anti _ _ h

lemma gen_succ (i : Fin n) : gen n i.succ = generator i := by
  apply represent_injective n
  rw [gen,represent_para,represent_generator,paravector,coords_axis]

lemma gen_zero (n : ℕ) : gen n 0 = 1 := by
  apply represent_injective n
  rw [gen,represent_para,paravector,coords_axis,gamma_sq,map_one]

lemma gen_pair (i j : Fin n) :
    represent n (generator i * generator j) = -(gamma i.succ * gamma j.succ) := by
  have he {A : Type} [Ring A] (u v z : A) (hu : u*u = 1) (hv : v*u = -(u*v)) :
      u*v*(u*z) = -(v*z) := by
    rw [← mul_assoc,mul_assoc u v u,hv,mul_neg,← mul_assoc,hu,one_mul,neg_mul]
  rw [map_mul,represent_generator,represent_generator]
  exact he _ _ _ (gamma_sq _) (gamma_anti (Fin.succ_ne_zero i))

lemma gen_anti {i j : Fin n} (h : i ≠ j) :
    generator i * generator j = -(generator j * generator i) := by
  apply represent_injective n
  rw [map_neg,gen_pair,gen_pair,gamma_anti (show i.succ ≠ j.succ from Fin.succ_injective _ |>.ne h)]

lemma gen_sq (i : Fin n) : generator i * generator i = -1 := by
  apply represent_injective n
  rw [gen_pair,gamma_sq,map_neg,map_one]

lemma bar_generator (i : Fin n) : barMap n (generator i) = -generator i := by
  rw [barMap_eq]
  apply represent_injective n
  rw [represent_conjugate,represent_generator,transpose_mul,transpose_gamma,transpose_gamma,
    gamma_anti (Fin.succ_ne_zero i),map_neg,represent_generator]

lemma bar_mul (x y : Cl n) : barMap n (x*y) = barMap n y * barMap n x := by
  rw [barMap_eq]
  apply represent_injective n
  rw [represent_conjugate,map_mul (represent n),map_mul (represent n),represent_conjugate,represent_conjugate,transpose_mul]

lemma commute_three {A : Type} [Ring A] {u v w : A}
    (huv : u*v = -(v*u)) (huw : u*w = -(w*u)) (hvw : v*w = -(w*v)) :
    Commute u (u*(v*w)) ∧ Commute v (u*(v*w)) ∧ Commute w (u*(v*w)) := by
  have pair {a b c : A} (h1 : a*b = -(b*a)) (h2 : a*c = -(c*a)) :
      Commute a (b*c) := by
    change a*(b*c) = b*c*a
    rw [← mul_assoc,h1,neg_mul,mul_assoc,h2,mul_neg,neg_neg,mul_assoc]
  have flip {a b : A} (h : a*b = -(b*a)) : b*a = -(a*b) := by rw [h,neg_neg]
  refine ⟨(Commute.refl _).mul_right (pair huv huw),?_,?_⟩
  · rw [← mul_assoc,huv,neg_mul,mul_assoc]
    exact ((Commute.refl _).mul_right (pair (flip huv) hvw)).neg_right
  · rw [← mul_assoc]
    exact (pair (flip huw) (flip hvw)).mul_right (Commute.refl _)

lemma word_central (hn : n ≤ 3) (i : Fin n) (s : Finset (Fin n)) :
    Commute (generator i) (word s + barMap n (word s)) := by
  have hb1 : barMap n 1 = 1 := by
    rw [barMap_eq];apply represent_injective n
    rw [represent_conjugate,map_one,transpose_one]
  unfold word
  have hl (l : List (Fin n)) (hd : l.Nodup) :
      Commute (generator i) ((l.map generator).prod + barMap n (l.map generator).prod) := by
    have hlen := hd.length_le_card
    rw [Fintype.card_fin] at hlen
    match l with
    | [] =>
      simp only [List.map_nil,List.prod_nil,hb1]
      exact (Commute.one_right _).add_right (Commute.one_right _)
    | [a] =>
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
        bar_generator,add_neg_cancel]
      exact Commute.zero_right _
    | [a,b] =>
      simp at hd
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,bar_mul,
        bar_generator,neg_mul_neg,gen_anti (Ne.symm hd),add_neg_cancel]
      exact Commute.zero_right _
    | [a,b,c] =>
      have h : i = a ∨ i = b ∨ i = c := by
        by_contra! he
        have hi : (i::a::b::c::[]).Nodup := List.nodup_cons.mpr
          ⟨by simp [he.1,he.2.1,he.2.2],hd⟩
        have hh := hi.length_le_card
        simp at hh
        omega
      simp at hd
      have hh := commute_three (gen_anti hd.1.1) (gen_anti hd.1.2) (gen_anti hd.2)
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,bar_mul,
        bar_generator,neg_mul_neg]
      rw [mul_neg]
      have hv : generator c * generator b * generator a =
          -(generator a * (generator b * generator c)) := by
        rw [gen_anti (Ne.symm hd.2),neg_mul,mul_assoc,
          gen_anti (Ne.symm hd.1.2),mul_neg,← mul_assoc,gen_anti (Ne.symm hd.1.1),neg_mul,neg_neg,mul_assoc]
      rw [hv,neg_neg]
      apply Commute.add_right <;> rcases h with rfl|rfl|rfl <;> tauto
    | _::_::_::_::_ => simp at hlen;omega
  exact hl _ (Finset.sort_nodup _ _)

end Para
end Szego.Geometry
