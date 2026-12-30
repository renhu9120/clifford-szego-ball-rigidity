import SzegoDomain.ParaRange

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}

def word (s : Finset (Fin n)) : Cl n := ((s.sort (· ≤ ·)).map generator).prod

lemma list_action (s : List (Fin n)) (hs : s.Nodup) (u : Blade (n+1)) :
    ∃ (t : Blade (n+1)) (c : ℝ), c*c=1 ∧
      represent n ((s.map generator).prod) (Model.basis u) = c • Model.basis t ∧
      ∀ i : Fin n, t i.succ = if i ∈ s then !(u i.succ) else u i.succ := by
  induction s with
  | nil =>
    refine ⟨u,1,by simp,by simp,?_⟩
    simp
  | cons j s ih =>
    obtain ⟨hj,hs⟩ := List.nodup_cons.mp hs
    obtain ⟨v,c,hc,he,hv⟩ := ih hs
    let b := Model.sign j.succ v
    let a := Model.sign 0 (toggle j.succ v)
    refine ⟨toggle 0 (toggle j.succ v),c*(b*a),?_,?_,?_⟩
    · rw [show c*(b*a)*(c*(b*a)) = c*c*(b*b)*(a*a) by ring,hc,
        show b*b=1 from sign_sq _ _,show a*a=1 from sign_sq _ _]
      norm_num
    · rw [List.map_cons,List.prod_cons,map_mul,represent_generator,
        mul_apply_eq_comp,he,map_smul,mul_apply_eq_comp,
        gamma_basis,map_smul,gamma_basis,smul_smul,smul_smul,mul_assoc c]
    · intro i
      by_cases hij : i = j
      · subst i
        simp [toggle,hv,hj]
      · simp [toggle,hv,hij]

theorem word_action (s : Finset (Fin n)) (u : Blade (n+1)) :
    ∃ (t : Blade (n+1)) (c : ℝ), c*c=1 ∧
      represent n (word s) (Model.basis u) = c • Model.basis t ∧
      ∀ i : Fin n, t i.succ = if i ∈ s then !(u i.succ) else u i.succ := by
  simpa only [word,Finset.mem_sort] using list_action _ (s.sort_nodup (· ≤ ·)) u

lemma distinct_tails {s t : Finset (Fin n)} (hst : s ≠ t) (u v w : Blade (n+1))
    (hv : ∀ i : Fin n, v i.succ = if i ∈ s then !(u i.succ) else u i.succ)
    (hw : ∀ i : Fin n, w i.succ = if i ∈ t then !(u i.succ) else u i.succ) : v ≠ w := by
  intro he
  subst w
  apply hst
  ext i
  have eq := (hv i).symm.trans (hw i)
  by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [h,k] at eq ⊢

def wordVector (s : Finset (Fin n)) := flatten (n+1) (represent n (word s))

theorem word_inner (s t : Finset (Fin n)) :
    ⟪wordVector s,wordVector t⟫ =
      if s=t then (Fintype.card (Blade (n+1)) : ℝ) else 0 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  have h (u : Blade (n+1)) :
      (∑ j, ⟪represent n (word s) (Model.basis u) j,represent n (word t) (Model.basis u) j⟫) =
        if s=t then (1:ℝ) else 0 := by
    obtain ⟨v,c,hc,he,hv⟩ := word_action s u
    by_cases hs : s=t
    · subst t
      rw [he]
      simp [Model.basis,Pi.single_apply,hc,ite_mul,mul_ite,sq]
    · obtain ⟨w,b,_,hf,hw⟩ := word_action t u
      have ne := distinct_tails hs u v w hv hw
      rw [he,hf,ite_eq_right hs]
      apply Finset.sum_eq_zero
      intro i _
      by_cases h : i = v
      · subst i
        simp [Model.basis,ne]
      · simp [Model.basis,Pi.single_apply,h]
  change (∑ u : Blade (n+1), ∑ j, ⟪represent n (word s) (Model.basis u) j,
    represent n (word t) (Model.basis u) j⟫) = _
  simp_rw [h]
  split <;> simp

end Para
end Szego.Geometry
