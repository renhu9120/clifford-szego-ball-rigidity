import SzegoDomain.MainTwo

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

open NT Variation
variable {φ F : Space (n+1) → Cl n}

namespace Euclidean
variable {r : ℝ}

/-- This embedding has exactly the manuscript's Euclidean coefficient norm.
The factor removes the multiplicity of the regular representation. -/
def vector (n : ℕ) : Cl n →L[ℝ] Coeff (n+1) :=
  (Real.sqrt ((2:ℝ)^(n+1)))⁻¹ • (flatten (n+1)).comp (encode n)

def retrieve (n : ℕ) : Coeff (n+1) →L[ℝ] Cl n :=
  Real.sqrt ((2:ℝ)^(n+1)) • (decode n).comp (assemble (n+1))

lemma retrieve_vector (z : Cl n) : retrieve n (vector n z) = z := by
  rw [retrieve,vector,smul_apply,smul_apply,map_smul,smul_inv_smul₀ (by positivity),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,assemble_flatten,decode_encode]

lemma exact_inner (u v : Cl n) : ⟪vector n u,vector n v⟫ = coefficientPair u v := by
  rw [vector,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,frobenius,
    encode_apply,encode_apply,trace_pair,← mul_assoc,← mul_inv_rev,
    Real.mul_self_sqrt (by positivity),inv_mul_cancel_left₀ (by positivity)]

lemma exact_norm (u : Cl n) : ‖vector n u‖^2 = coefficientPair u u := by
  rw [← real_inner_self_eq_norm_sq,exact_inner]

lemma square_equivalent {φ : W → Cl n} :
    MemLp φ 2 D.surfaceMeasure ↔ MemLp (vector n ∘ φ) 2 D.surfaceMeasure := by
  refine ⟨fun h => (vector n).comp_memLp' h,fun h => ?_⟩
  have hh := (retrieve n).comp_memLp' h
  rwa [show retrieve n ∘ (vector n ∘ φ) = φ from funext fun _ => retrieve_vector _] at hh

lemma maximal_equivalent :
    MaximalL2 D r F ↔ MaximalL2 D r (vector n ∘ F) := by
  rw [maximal_iff,maximal_iff]
  refine ⟨fun h => h.map _,fun h => ?_⟩
  have hh := h.map (retrieve n)
  rwa [show retrieve n ∘ (vector n ∘ F) = F from funext fun _ => retrieve_vector _] at hh

lemma maximal_le (h : MaximalL2 D r F) :
    maximalNorm D r (vector n ∘ F) ≤ ‖vector n‖ * maximalNorm D r F := by
  have hb : ∀ᵐ y ∂D.surfaceMeasure, ∀ x, InCone D r y x →
      ‖(vector n ∘ F) x‖ ≤ ‖vector n‖ * (coneSup D r F y).toReal := by
    filter_upwards [h.1] with y hy
    intro x hx
    have hh : ENNReal.ofReal ‖F x‖ ≤ coneSup D r F y :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    have hu := ENNReal.toReal_mono hy hh
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hu
    exact ((vector n).le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  refine (maximal_majorant (h.2.const_mul _) hb).trans_eq ?_
  simp only [mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

def normData (D : SmoothDomain (n+1)) (φ : SquareData D) :=
  Real.sqrt (∫ y, coefficientPair (φ.val y) (φ.val y) ∂D.surfaceMeasure)

lemma data_le (φ : SquareData D) : dataNorm D φ ≤ ‖retrieve n‖ * normData D φ := by
  have hi := (vector n).comp_memLp' φ.property
  have hh : (∫ y, ‖φ.val y‖^2 ∂D.surfaceMeasure) ≤
      ∫ y, ‖retrieve n‖^2 * ‖vector n (φ.val y)‖^2 ∂D.surfaceMeasure := by
    apply integral_mono_ae φ.property.norm.integrable_sq (hi.norm.integrable_sq.const_mul _)
    exact Eventually.of_forall fun y => by
      dsimp only [Function.comp_apply]
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (retrieve_vector (φ.val y)).symm).le.trans
        ((retrieve n).le_opNorm _)) _
  have he := Real.sqrt_le_sqrt hh
  simp only [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),exact_norm] at he
  exact he


end Euclidean

end Para
end Szego.Geometry
