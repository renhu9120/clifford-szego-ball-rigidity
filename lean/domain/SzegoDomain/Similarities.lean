import SzegoDomain.Inversion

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

def similarity (o : W) (t : ℝ) (R : W ≃ₗᵢ[ℝ] W) (y : W) := o+t • R y

def similarityChart (D P : SmoothDomain (n+1)) (o : W) (t : ℝ) (ht : 0 < t) (R : W ≃ₗᵢ[ℝ] W)
    (hb : BijOn (similarity o t R) D.inner P.inner)
    (hw : MapsTo (similarity o t R) D.boundary P.boundary) : Chart D P where
  T := similarity o t R
  scale _ := t
  orth _ := R
  pos _ _ := ht
  reg _ _ := contDiffAt_const.add ((contDiffAt_const (c := t)).smul
    R.toContinuousLinearEquiv.contDiff.contDiffAt)
  diff y _ := ((R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    (x := y)).const_smul t).const_add o
  bij := hb
  wall := hw

def similarityWeights (D P : SmoothDomain (n+1)) (o : W) (t : ℝ) (ht : 0 < t)
    (R : W ≃ₗᵢ[ℝ] W) (hb : BijOn (similarity o t R) D.inner P.inner)
    (hw : MapsTo (similarity o t R) D.boundary P.boundary)
    (u b : Cl n) (hu : barMap n u * u = 1) (hv : b * barMap n b = 1)
    (hr : ∀ v : W, u * regPara n v * b = regPara n (R v)) :
    Weights (similarityChart D P o t ht R hb hw) where
  A _ := Real.sqrt (t^n) • u
  B _ := Real.sqrt (t^n) • b
  regA _ _ := contDiffAt_const
  regB _ _ := contDiffAt_const
  monoA _ _ := by simp [equation,rightD,pd]
  monoB _ _ := by simp [equation,leftD,pd]
  normA _ _ := by
    rw [map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hu,Real.mul_self_sqrt (by positivity)]
    rfl
  normB _ _ := by
    rw [map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,hv,Real.mul_self_sqrt (by positivity)]
    rfl
  spin _ _ v := by
    rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,hr,
      Real.mul_self_sqrt (by positivity)]
    rfl

lemma conjugation_involution (x : W) : conjugation n (conjugation n x) = x := by
  unfold conjugation reflectLine
  simp

lemma inversion_involution (x : W) : inversion (inversion x) = x := by
  by_cases hx : x = 0
  · simp [hx,inversion]
  have hp := norm_pos_iff.mpr hx
  rw [inversion,inversion,norm_smul,LinearIsometryEquiv.norm_map,map_smul,
    conjugation_involution,smul_smul,Real.norm_of_nonneg (by positivity)]
  have he : (((‖x‖^2)⁻¹*‖x‖)^2)⁻¹ * (‖x‖^2)⁻¹ = 1 := by field_simp
  rw [he,one_smul]

def rotationBy (u : W) := (conjugation n).trans (reflectLine u)

lemma rotation_apply {u : W} (hu : ‖u‖ = 1) (v : W) :
    regPara n u * regPara n v * regPara n u = regPara n (rotationBy u v) := by
  have hh : ⟪conjugation n u,v⟫ = ⟪u,conjugation n v⟫ := by
    simpa only [conjugation_involution] using
      (conjugation n).inner_map_map u (conjugation n v)
  have he := triple_para (conjugation n u) v
  rw [conj_apply,RightLow.invol,LinearIsometryEquiv.norm_map,hu,one_pow,one_smul,hh] at he
  rw [he,rotationBy,LinearIsometryEquiv.trans_apply,reflect_apply,hu,one_pow,div_one,map_sub,
    map_smul,conj_apply]

def rotationWeights (D P : SmoothDomain (n+1)) (u : W) (hu : ‖u‖ = 1)
    (hb : BijOn (similarity 0 1 (rotationBy u)) D.inner P.inner)
    (hw : MapsTo (similarity 0 1 (rotationBy u)) D.boundary P.boundary) :=
  similarityWeights D P 0 1 one_pos (rotationBy u) hb hw (regPara n u) (regPara n u)
    (by rw [norm_para,hu,one_pow,one_smul]) (by rw [para_norm,hu,one_pow,one_smul])
    (rotation_apply hu)

def translationDilationWeights (D P : SmoothDomain (n+1)) (o : W) (t : ℝ) (ht : 0 < t)
    (hb : BijOn (similarity o t (LinearIsometryEquiv.refl ℝ W)) D.inner P.inner)
    (hw : MapsTo (similarity o t (LinearIsometryEquiv.refl ℝ W)) D.boundary P.boundary) :=
  similarityWeights D P o t ht (LinearIsometryEquiv.refl ℝ W) hb hw 1 1
    (by simpa only [para_axis,gen_zero,(axes (n+1)).orthonormal.1 0,one_pow,one_smul] using norm_para (axes (n+1) 0))
    (by simpa only [para_axis,gen_zero,(axes (n+1)).orthonormal.1 0,one_pow,one_smul] using para_norm (axes (n+1) 0))
    (fun _ => by rw [one_mul,mul_one];rfl)

end Covariance
end Para
end Szego.Geometry
