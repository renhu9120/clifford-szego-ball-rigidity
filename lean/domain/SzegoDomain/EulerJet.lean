import SzegoDomain.DirichletEstimate

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Euler

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G : E → A} {x a b : E} {R : E →L[ℝ] A} {β : ℝ}

def Equation (a b : E) (R : E →L[ℝ] A) (β : ℝ) (F G : E → A) :=
  ∀ᶠ y in 𝓝 a, β • F y + fderiv ℝ F y (y-a) = R (y-a) * pd b F y + G y

lemma euler_pd (hf : ContDiffAt ℝ 2 F x) (v : E) (a : E) :
    pd v (fun y => fderiv ℝ F y (y-a)) x =
      pd v F x + fderiv ℝ (pd v F) x (x-a) := by
  have hi := (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
  have hi' : HasFDerivAt (fun y => y-a) (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).sub_const a
  have he := hi.hasFDerivAt.clm_apply hi'
  have hh := (ContinuousLinearMap.apply ℝ A (x-a)).hasFDerivAt.comp x hi.hasFDerivAt
  have hp := DFunLike.congr_fun hh.fderiv v
  change pd v (pd (x-a) F) x = fderiv ℝ (fderiv ℝ F) x v (x-a) at hp
  rw [pd_comm hf] at hp
  rw [pd,he.fderiv,add_apply]
  exact congrArg (pd v F x + ·) hp.symm

lemma Equation.diff (he : Equation a b R β F G) (hf : ContDiffAt ℝ 2 F a)
    (hg : ContDiffAt ℝ 2 G a) (v : E) :
    Equation a b R (β+1) (pd v F) ((fun y => R v * pd b F y) + pd v G) := by
  filter_upwards [he.eventually_nhds,hf.eventually (by norm_num),hg.eventually (by norm_num)]
    with y h h1 h2
  have hF := h1.differentiableAt (by norm_num)
  have hG := h2.differentiableAt (by norm_num)
  have hd := (h1.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
  have ht : (fun z => β • F z + fderiv ℝ F z (z-a)) =ᶠ[𝓝 y]
      (fun z => R (z-a) * pd b F z + G z) := h
  have hu : DifferentiableAt ℝ (fun z => fderiv ℝ F z (z-a)) y :=
    hd.clm_apply (differentiableAt_id.sub_const a)
  have hr : HasFDerivAt (fun z => R (z-a)) R y :=
    R.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a)
  have hp := pd_differentiable h1 b
  have hv := (hr.differentiableAt.mul hp).hasFDerivAt.fun_add hG.hasFDerivAt
  have hi := (hF.hasFDerivAt.const_smul β).fun_add hu.hasFDerivAt
  have hf' := DFunLike.congr_fun (hi.fderiv.symm.trans (ht.fderiv_eq.trans hv.fderiv)) v
  change β • pd v F y + pd v (fun z => fderiv ℝ F z (z-a)) y =
    pd v (fun z => R (z-a) * pd b F z) y + pd v G y at hf'
  rw [euler_pd h1,pd_mul hr.differentiableAt hp,
    show pd v (fun z => R (z-a)) y = R v from DFunLike.congr_fun hr.fderiv v,
    pd_comm h1 v b] at hf'
  rw [add_smul,one_smul,add_assoc,hf',Pi.add_apply]
  abel

lemma Equation.axis (he : Equation a b R β F G) (hf : ContDiffAt ℝ 2 F a)
    (hg : ContDiffAt ℝ 2 G a) (hr : R b = 1) :
    Equation a b R β (pd b F) (pd b G) := by
  filter_upwards [he.diff hf hg b] with y hy
  rw [Pi.add_apply,hr,one_mul,add_smul,one_smul] at hy
  apply add_left_cancel (a := pd b F y)
  rw [← add_assoc,add_comm (pd b F y) _,hy]
  abel

end Szego.Geometry.Euler
