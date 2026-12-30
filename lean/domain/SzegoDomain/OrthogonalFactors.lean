import SzegoDomain.SimilarityDomains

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

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

variable {T : Space (n+1) → Space (n+1)}

variable {o : Space (n+1)} {t : ℝ} {R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)}

open Submodule

def Spin (R : W ≃ₗᵢ[ℝ] W) : Prop :=
  ∃ u b : Cl n, barMap n u * u = 1 ∧ b * barMap n b = 1 ∧
    ∀ v : W, u * regPara n v * b = regPara n (R v)

lemma spin_one : Spin (1 : W ≃ₗᵢ[ℝ] W) := by
  have hh : barMap n 1 * 1 = 1 := by
    simpa only [para_axis,gen_zero,(axes (n+1)).orthonormal.1 0,one_pow,one_smul] using
      norm_para (axes (n+1) 0)
  exact ⟨1,1,hh,reverse_inverse hh,fun _ => by rw [one_mul,mul_one];rfl⟩

lemma reflect_spin {s : W} (hs : ‖s‖ = 1) (v : W) :
    regPara n ((ℝ ∙ s)ᗮ.reflection v) = regPara n s * (-grade n (regPara n v)) * regPara n s := by
  rw [← flip_para,rotation_apply hs,rotationBy,LinearIsometryEquiv.trans_apply,flip_apply,
    map_neg,conjugation_involution,map_neg,reflection_orthogonal_apply]
  rfl

lemma Spin.reflect {s : W} (hs : ‖s‖ = 1) (h : Spin R) :
    Spin ((flipTime n).trans (R.trans (ℝ ∙ s)ᗮ.reflection)) := by
  obtain ⟨u,b,hu,hb,he⟩ := h
  refine ⟨regPara n s * grade n u,grade n b * regPara n s,?_,?_,?_⟩
  · rw [bar_mul,mul_assoc,← mul_assoc _ (regPara n s),norm_para,hs,one_pow,one_smul,
      one_mul,← grade_bar,← grade_mul,hu,grade_one]
  · rw [bar_mul,mul_assoc,← mul_assoc (regPara n s),para_norm,hs,one_pow,one_smul,
      one_mul,← grade_bar,← grade_mul,hb,grade_one]
  · intro v
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,reflect_spin hs,
      ← he,flip_para,grade_mul,grade_mul,map_neg,grade_twice]
    simp only [mul_neg,neg_mul,neg_neg,mul_assoc]

lemma spin_dichotomy (R : W ≃ₗᵢ[ℝ] W) :
    Spin R ∨ Spin ((flipTime n).trans R) := by
  obtain ⟨l,hbound,hl⟩ := R.reflections_generate_dim
  rw [hl]
  clear hbound hl R
  induction l with
  | nil => exact Or.inl spin_one
  | cons v l ih =>
    rw [List.map_cons,List.prod_cons]
    by_cases hv : v = 0
    · have hz : (⊤ : Submodule ℝ W).reflection = 1 := by
        ext y : 1
        exact reflection_mem_subspace_eq_self (show y ∈ (⊤ : Submodule ℝ W) from trivial)
      simpa [hv,hz] using ih
    let s := ‖v‖⁻¹ • v
    have hu := norm_pos_iff.mpr hv
    have hs : ‖s‖ = 1 := by
      rw [show s = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hu.ne']
    have he : ℝ ∙ s = ℝ ∙ v := span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hu.ne')) _
    simp only [← he]
    rcases ih with h|h
    · exact Or.inr (Spin.reflect hs h)
    · left
      have hh := Spin.reflect hs h
      convert hh using 1
      ext y : 1
      simp only [LinearIsometryEquiv.trans_apply,flip_twice]
      rfl


end Covariance
end Para
end Szego.Geometry
