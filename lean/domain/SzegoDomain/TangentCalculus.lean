import SzegoDomain.BoundaryFlatness

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

def NormalFactor (D : SmoothDomain d) (a : V → ℝ) : Prop :=
  ContDiff ℝ ∞ a ∧ ∀ x ∈ D.boundary, a x • gradient D.ρ x = D.normal x

lemma normal_factor (D : SmoothDomain d) : ∃ a, NormalFactor D a := by
  obtain ⟨r,hr,_,c,hc,h⟩ := D.exists_collar
  let χ : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  let a := fun x => χ (D.ρ x) * ‖gradient D.ρ x‖⁻¹
  refine ⟨a,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : |D.ρ x| ≤ r
    · have hχ : ContDiff ℝ ∞ χ := χ.contDiff
      have hg : gradient D.ρ x ≠ 0 := norm_pos_iff.mp (hc.trans_le (h x hx))
      exact (hχ.comp D.contDiff).contDiffAt.mul
        ((D.contDiff_gradient.contDiffAt.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const D.continuous.abs).mem_nhds
        (show x ∈ {y | r < |D.ρ y|} from lt_of_not_ge hx)] with y hy
      have he : χ (D.ρ y) = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero];change r/2 ≤ _;linarith [show r < |D.ρ y| from hy])
      unfold a
      rw [he,zero_mul]
  · intro x hx
    have he : χ (D.ρ x) = 1 := χ.one_of_mem_closedBall (by
      rw [show D.ρ x = 0 from hx];exact mem_closedBall_self χ.rIn_pos.le)
    unfold a
    rw [he,one_mul]
    rfl

def tangent (N : V → V) (i j : Fin d) (x : V) :=
  ⟪axes d i,N x⟫ • axes d j - ⟪axes d j,N x⟫ • axes d i

lemma tangent_smooth {N : V → V} (hn : ContDiff ℝ ∞ N) (i j : Fin d) :
    ContDiff ℝ ∞ (tangent N i j) := by
  have h (k l : Fin d) : ContDiff ℝ ∞ (fun x => ⟪axes d k,N x⟫ • axes d l) :=
    ((innerSL ℝ (axes d k)).contDiff.comp hn).smul contDiff_const
  exact (h i j).sub (h j i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def along (X : V → V) (f : V → E) (x : V) := fderiv ℝ f x (X x)

lemma along_smooth {X : V → V} {f : V → E} (hx : ContDiff ℝ ∞ X) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (along X f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply hx

def skewForm (f : V → E) (i j : Fin d) (x : V) : V →L[ℝ] E :=
  (innerSL ℝ (axes d i)).smulRight (pd (axes d j) f x) -
    (innerSL ℝ (axes d j)).smulRight (pd (axes d i) f x)

lemma skew_smooth {f : V → E} (hf : ContDiff ℝ ∞ f) (i j : Fin d) :
    ContDiff ℝ 1 (skewForm f i j) := by
  have h (k : Fin d) : ContDiff ℝ 1 (pd (axes d k) f) :=
    (hf.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const
  let L := fun k => (ContinuousLinearMap.smulRightL ℝ V E) (innerSL ℝ (axes d k))
  exact ((L i).contDiff.comp (h j)).sub ((L j).contDiff.comp (h i))

lemma skew_div {f : V → E} (hf : ContDiff ℝ ∞ f) (i j : Fin d) (x : V) :
    ballDiv (skewForm f i j) x = 0 := by
  have h2 : ContDiffAt ℝ 2 f x := hf.contDiffAt.of_le (by simp)
  let L := fun k => (ContinuousLinearMap.smulRightL ℝ V E) (innerSL ℝ (axes d k))
  have h (k l : Fin d) := (L k).hasFDerivAt.comp x
    (pd_differentiable h2 (axes d l)).hasFDerivAt
  have he (k : Fin d) : fderiv ℝ (skewForm f i j) x (axes d k) (axes d k) =
      ⟪axes d i,axes d k⟫ • pd (axes d k) (pd (axes d j) f) x -
      ⟪axes d j,axes d k⟫ • pd (axes d k) (pd (axes d i) f) x := by
    rw [show fderiv ℝ (skewForm f i j) x = _ from ((h i j).fun_sub (h j i)).fderiv]
    rfl
  unfold ballDiv
  simp_rw [← EuclideanSpace.basisFun_apply]
  change (∑ k, fderiv ℝ (skewForm f i j) x (axes d k) (axes d k)) = 0
  simp_rw [he,(orthonormal_iff_ite.mp (axes d).orthonormal)]
  simpa [Finset.sum_sub_distrib,ite_smul] using sub_eq_zero.mpr
    (pd_comm h2 (axes d i) (axes d j))

theorem tangent_integral [CompleteSpace E] (D : SmoothDomain d) {N : V → V}
    (hn : EqOn N D.normal D.boundary) {f : V → E} (hf : ContDiff ℝ ∞ f) (i j : Fin d) :
    (∫ y, along (tangent N i j) f y ∂D.surfaceMeasure) = 0 := by
  have he : along (tangent N i j) f =ᶠ[ae D.surfaceMeasure]
      fun y => skewForm f i j y (D.normal y) := by
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [along,tangent,hn hy,map_sub,map_smul,map_smul]
    rfl
  rw [integral_congr_ae he,← integral_inner_ballDiv D isOpen_univ (subset_univ _)
    (skew_smooth hf i j).contDiffOn]
  simp_rw [skew_div hf]
  rw [integral_zero]

end KS
end Szego.Geometry
