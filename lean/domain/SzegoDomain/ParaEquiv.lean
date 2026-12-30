import SzegoDomain.BladeWords

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}

theorem independent_vectors (n : ℕ) :
    LinearIndependent ℝ (wordVector (n := n)) := by
  apply linearIndependent_of_ne_zero_of_inner_eq_zero
  · intro s hs
    have he := word_inner s s
    rw [hs,inner_zero_left,ite_eq_left rfl] at he
    exact (by positivity : 0 < (Fintype.card (Blade (n+1)) : ℝ)).ne he
  · intro s t h
    rw [word_inner,ite_eq_right h]

theorem independent_words (n : ℕ) : LinearIndependent ℝ (word (n := n)) :=
  LinearIndependent.of_comp ((flatten (n+1)).toLinearMap.comp (represent n).toLinearMap)
    (independent_vectors n)

def bladeBasis (n : ℕ) : Module.Basis (Finset (Fin n)) ℝ (Cl n) := by
  letI : FiniteDimensional ℝ (Cl n) := Module.Finite.of_basis (clBasis n)
  exact basisOfLinearIndependentOfCardEqFinrank (independent_words n)
    (Module.finrank_eq_card_basis (clBasis n)).symm

lemma bladeBasis_apply (s : Finset (Fin n)) : bladeBasis n s = word s := by
  simp [bladeBasis,coe_basisOfLinearIndependentOfCardEqFinrank]

def coefficientPair (x y : Cl n) :=
  ∑ s, (bladeBasis n).repr x s * (bladeBasis n).repr y s

lemma word_expansion (x : Cl n) :
    flatten (n+1) (represent n x) =
    ∑ s, (bladeBasis n).repr x s • wordVector s := by
  have he := congrArg (fun u => flatten (n+1) (represent n u)) ((bladeBasis n).sum_repr x)
  simp only [map_sum,map_smul,bladeBasis_apply] at he
  exact he.symm

/-- The normalizing factor between coefficient and trace inner products
is the dimension of the full regular spin module, not that of Cl n. -/
theorem trace_pair (x y : Cl n) :
    Model.tr (n+1) (Model.trans (n+1) (represent n x) * represent n y) =
      (2:ℝ)^(n+1) * coefficientPair x y := by
  rw [← frobenius,word_expansion x,word_expansion y,sum_inner,coefficientPair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [real_inner_smul_left,inner_sum]
  simp only [inner_smul_right,word_inner,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Blade,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem represent_injective (n : ℕ) : Function.Injective (represent n) := by
  intro x y he
  have e := congrArg (flatten (n+1)) (show represent n (x-y) = 0 by rw [map_sub,he,sub_self])
  rw [word_expansion,map_zero] at e
  have hz := linearIndependent_iff'.mp (independent_vectors n) Finset.univ
    (fun s => (bladeBasis n).repr (x-y) s) e
  apply sub_eq_zero.mp
  apply (bladeBasis n).repr.injective
  rw [map_zero]
  exact Finsupp.ext fun s => hz s (Finset.mem_univ _)

def evenEquiv (n : ℕ) : Cl n ≃ₐ[ℝ] evenAlg (n+1) := by
  refine AlgEquiv.ofBijective ((represent n).codRestrict _ represent_even) ⟨?_,?_⟩
  · intro x y h
    exact represent_injective n (congrArg Subtype.val h)
  · rintro ⟨x,hx⟩
    rw [← represent_range] at hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,Subtype.ext hy⟩

lemma evenEquiv_val (x : Cl n) : (evenEquiv n x).val = represent n x := rfl

end Para
end Szego.Geometry
