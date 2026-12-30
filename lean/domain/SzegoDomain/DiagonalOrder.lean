import SzegoDomain.TangentCalculus

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure QuadraticZero (f : V × V → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : ∀ x, f (x,x) = 0
  deriv : ∀ x, fderiv ℝ f (x,x) = 0

def joint (X : V → V) (f : V × V → E) (p : V × V) :=
  fderiv ℝ f p (X p.1,X p.2)

theorem QuadraticZero.joint {f : V × V → E} (h : QuadraticZero f)
    {X : V → V} (hx : ContDiff ℝ ∞ X) :
    QuadraticZero (KS.joint X f) := by
  let g := fun p : V × V => (X p.1,X p.2)
  have hg : ContDiff ℝ ∞ g :=
    (hx.comp contDiff_fst).prodMk (hx.comp contDiff_snd)
  have hf : ContDiff ℝ ∞ (fderiv ℝ f) := h.smooth.fderiv_right (by simp)
  refine ⟨hf.clm_apply hg,fun x => by rw [KS.joint,h.deriv];rfl,?_⟩
  intro x
  have he := (hf.differentiable (by simp) (x,x)).hasFDerivAt
  have heq : (fderiv ℝ f ∘ (fun z : V => (z,z))) = fun _ => 0 :=
    funext h.deriv
  have e := (he.comp (f := fun y : V => (y,y)) x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_id x))).fderiv
  change fderiv ℝ (fderiv ℝ f ∘ (fun z : V => (z,z))) x = _ at e
  rw [heq,(hasFDerivAt_const (𝕜 := ℝ) (0 : V × V →L[ℝ] E) x).fderiv] at e
  have hz : fderiv ℝ (fderiv ℝ f) (x,x) (g (x,x)) = 0 :=
    (DFunLike.congr_fun e (X x)).symm
  have hs := h.smooth.contDiffAt.isSymmSndFDerivAt (x := (x,x))
    (by rw [minSmoothness_of_isRCLikeNormedField];simp)
  have ht := he.clm_apply (hg.differentiable (by simp) (x,x)).hasFDerivAt
  change fderiv ℝ (fun p => fderiv ℝ f p (g p)) (x,x) = 0
  rw [ht.fderiv,h.deriv,ContinuousLinearMap.zero_comp,zero_add]
  apply ContinuousLinearMap.ext
  intro p
  exact (hs.eq p (g (x,x))).trans (DFunLike.congr_fun hz p)

lemma QuadraticZero.control {f : V × V → E} (h : QuadraticZero f) (D : SmoothDomain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, ‖f (x,y)‖ ≤ C*‖x-y‖^2 := by
  obtain ⟨R,hR⟩ := (D.isCompact_boundary.prod D.isCompact_boundary).isBounded.subset_closedBall 0
  let B := closedBall (0 : V × V) R
  have hf := h.smooth.differentiable (by simp)
  have hg : ContDiff ℝ ∞ (fderiv ℝ f) := h.smooth.fderiv_right (by simp)
  have hc : Continuous (fderiv ℝ (fderiv ℝ f)) := hg.continuous_fderiv (by simp)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:V × V) R).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) hc.continuousOn
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro x hx y hy
  have hx' : (x,x) ∈ B := hR ⟨hx,hx⟩
  have hy' : (x,y) ∈ B := hR ⟨hx,hy⟩
  let S := B ∩ closedBall (x,x) ‖x-y‖
  have h₁ : (x,x) ∈ S := ⟨hx',mem_closedBall_self (norm_nonneg _)⟩
  have e : ‖(x,y)-(x,x)‖ = ‖x-y‖ := by
    simp [Prod.norm_def,norm_sub_rev y x]
  have h₂ : (x,y) ∈ S := ⟨hy',by rw [mem_closedBall,dist_eq_norm,e]⟩
  have hsub (p) (hp : p ∈ S) : ‖fderiv ℝ f p‖ ≤ |M| * ‖x-y‖ := by
    have he := (convex_closedBall (0:V × V) R).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hg.differentiable (by simp) p) (fun p h => hM p h) hx' hp.1
    rw [h.deriv,sub_zero] at he
    have hz := hp.2
    rw [mem_closedBall,dist_eq_norm] at hz
    exact he.trans (mul_le_mul (le_abs_self _) hz (norm_nonneg _) (abs_nonneg _))
  have hs : Convex ℝ S := (convex_closedBall _ _).inter (convex_closedBall _ _)
  have he := hs.norm_image_sub_le_of_norm_fderiv_le (fun p _ => hf p) hsub h₁ h₂
  rwa [h.value,sub_zero,e,mul_assoc,← sq] at he

lemma QuadraticZero.smul {f : V × V → E} (h : QuadraticZero f)
    {g : V × V → ℝ} (hg : ContDiff ℝ ∞ g) :
    QuadraticZero (fun p => g p • f p) := by
  refine ⟨hg.smul h.smooth,fun x => by rw [h.value,smul_zero],?_⟩
  intro x
  rw [((hg.differentiable (by simp) (x,x)).hasFDerivAt.fun_smul
    (h.smooth.differentiable (by simp) (x,x)).hasFDerivAt).fderiv,h.deriv,h.value]
  apply ContinuousLinearMap.ext
  intro v
  simp

end KS
end Szego.Geometry
