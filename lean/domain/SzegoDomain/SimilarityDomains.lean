import SzegoDomain.LiftInverse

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

def simHomeo (o : W) (t : ℝ) (ht : 0 < t) (R : W ≃ₗᵢ[ℝ] W) : W ≃ₜ W :=
  (R.toHomeomorph.trans (Homeomorph.smulOfNeZero t ht.ne')).trans (Homeomorph.addLeft o)

lemma sim_apply (ht : 0 < t) (x : W) : simHomeo o t ht R x = similarity o t R x := rfl

def revSim (o : W) (t : ℝ) (R : W ≃ₗᵢ[ℝ] W) :=
  similarity (-(t⁻¹ • R.symm o)) t⁻¹ R.symm

lemma rev_left (ht : 0 < t) (x : W) : revSim o t R (similarity o t R x) = x := by
  simp only [revSim,similarity,map_add,map_smul,LinearIsometryEquiv.symm_apply_apply,
    smul_add,inv_smul_smul₀ ht.ne',neg_add_cancel_left]

lemma rev_right (ht : 0 < t) (x : W) : similarity o t R (revSim o t R x) = x := by
  simp only [revSim,similarity,map_add,map_neg,map_smul,LinearIsometryEquiv.apply_symm_apply,
    smul_add,smul_neg,smul_inv_smul₀ ht.ne',add_neg_cancel_left]

lemma sim_symm (ht : 0 < t) :
    ⇑(simHomeo o t ht R).symm = revSim o t R := by
  funext y
  apply (simHomeo o t ht R).injective
  rw [Homeomorph.apply_symm_apply,sim_apply,rev_right ht]

lemma sim_smooth (o : W) (t : ℝ) (R : W ≃ₗᵢ[ℝ] W) :
    ContDiff ℝ ∞ (similarity o t R) :=
  contDiff_const.add ((contDiff_const (c := t)).smul R.toContinuousLinearEquiv.contDiff)

def preDomain (P : SmoothDomain (n+1)) (o : W) (t : ℝ) (ht : 0 < t)
    (R : W ≃ₗᵢ[ℝ] W) : SmoothDomain (n+1) where
  ρ := P.ρ ∘ similarity o t R
  contDiff := P.contDiff.comp (sim_smooth _ _ _)
  isCompact_le_one := by
    change IsCompact (simHomeo o t ht R ⁻¹' {x | P.ρ x ≤ 1})
    rw [← Homeomorph.image_symm]
    exact P.isCompact_le_one.image (simHomeo o t ht R).symm.continuous
  gradient_ne_zero y hy := by
    let u := gradient P.ρ (similarity o t R y)
    have h : u ≠ 0 := P.gradient_ne_zero _ hy
    have he : HasFDerivAt (similarity o t R)
        (t • R.toContinuousLinearEquiv.toContinuousLinearMap) y :=
      ((R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        (x := y)).const_smul t).const_add o
    have hh : ⟪gradient (P.ρ ∘ similarity o t R) y,R.symm u⟫ = t * ‖u‖^2 := by
      rw [inner_gradient_left,((P.differentiable _).hasFDerivAt.comp y he).fderiv,
        ContinuousLinearMap.comp_apply,smul_apply,map_smul]
      change t * fderiv ℝ P.ρ (similarity o t R y) (R (R.symm u)) = _
      rw [LinearIsometryEquiv.apply_symm_apply,← inner_gradient_left]
      exact congrArg (t * ·) (real_inner_self_eq_norm_sq u)
    intro hz
    rw [hz,inner_zero_left] at hh
    exact (mul_pos ht (pow_pos (norm_pos_iff.mpr h) 2)).ne hh
  exists_neg := by
    obtain ⟨y,hy⟩ := P.exists_neg
    exact ⟨revSim o t R y,by rw [Function.comp_apply,rev_right ht];exact hy⟩

lemma pre_image (P : SmoothDomain (n+1)) (o : W) (ht : 0 < t) (R : W ≃ₗᵢ[ℝ] W) :
    similarity o t R '' (preDomain P o t ht R).inner = P.inner :=
  (simHomeo o t ht R).image_preimage P.inner

lemma sim_data (ht : 0 < t) (hi : similarity o t R '' D.inner = P.inner) :
    BijOn (similarity o t R) D.inner P.inner ∧ MapsTo (similarity o t R) D.boundary P.boundary := by
  change ⇑(simHomeo o t ht R) '' D.inner = P.inner at hi
  constructor
  · rw [← hi]; exact (simHomeo o t ht R).injective.injOn.bijOn_image
  · rw [← D.frontier_inner,← P.frontier_inner,← hi,← Homeomorph.image_frontier]
    exact mapsTo_image _ _

lemma sim_reverse (ht : 0 < t) (hi : similarity o t R '' D.inner = P.inner) :
    revSim o t R '' P.inner = D.inner := by
  rw [← hi,image_image];simp only [rev_left ht,image_id']


end Covariance
end Para
end Szego.Geometry
