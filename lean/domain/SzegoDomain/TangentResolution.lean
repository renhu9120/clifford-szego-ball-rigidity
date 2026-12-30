import SzegoDomain.LocalRetraction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {a : Space d → ℝ}

lemma resolve_tangent {N : V → V} {y v : V} (hn : ‖N y‖ = 1) (hv : ⟪v,N y⟫ = 0) :
    ∑ i, ∑ j, (⟪N y,axes d i⟫ * ⟪axes d j,v⟫) • tangent N i j y = v := by
  have hr (u : V) : ∑ i, ⟪axes d i,u⟫ • axes d i = u := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (axes d).sum_repr u
  have he (i : Fin d) : ∑ j, ⟪axes d j,v⟫ • tangent N i j y =
      ⟪axes d i,N y⟫ • v := by
    have h : ∑ j, ⟪axes d j,v⟫ * ⟪axes d j,N y⟫ = 0 := by
      simp_rw [real_inner_comm v _]
      exact ((axes d).sum_inner_mul_inner v (N y)).trans hv
    unfold tangent
    simp_rw [smul_sub,smul_smul]
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,h,zero_smul,sub_zero]
    simp_rw [mul_comm _ ⟪axes d i,N y⟫,← smul_smul]
    rw [← Finset.smul_sum,hr]
  simp_rw [← smul_smul,← Finset.smul_sum,he,smul_smul]
  rw [← Finset.sum_smul,(axes d).sum_inner_mul_inner,real_inner_self_eq_norm_sq,hn,
    one_pow,one_smul]

variable {R : Space d → Space d} {x : Space d}

lemma retract_orthogonal (_h : NormalFactor D a) (hr : DifferentiableAt ℝ R x)
    (hw : ∀ᶠ z in 𝓝 x, R z ∈ D.boundary) (v : V) :
    ⟪fderiv ℝ R x v,smoothNormal D a (R x)⟫ = 0 := by
  have he : D.ρ ∘ R =ᶠ[𝓝 x] fun _ => 0 := hw
  have hf := ((D.contDiff.differentiable (by simp) (R x)).hasFDerivAt.comp x
    hr.hasFDerivAt).fderiv
  rw [he.fderiv_eq,fderiv_const_apply] at hf
  have hh : fderiv ℝ D.ρ (R x) (fderiv ℝ R x v) = 0 := DFunLike.congr_fun hf.symm v
  rw [smoothNormal,real_inner_comm,real_inner_smul_left,inner_gradient_left,hh,mul_zero]

def pullCoeff (N R : V → V) (i j : Fin d) (x : V) : V →L[ℝ] ℝ :=
  ⟪N (R x),axes d i⟫ • ((innerSL ℝ (axes d j)).comp (fderiv ℝ R x))

abbrev ArrayWall (D : SmoothDomain d) := Fin d → Fin d → WallMap D

def pullDeriv (N R : V → V) (u : ArrayWall D) (x : V) : V →L[ℝ] Ops d :=
  ∑ i, ∑ j, (pullCoeff N R i j x).smulRight (zeroOff D (u i j) (R x))

def tanArray (h : NormalFactor D a) (f : Ambient d) : ArrayWall D :=
  fun i j => (f.tan h i j).wall D

lemma pull_deriv (h : NormalFactor D a) (f : Ambient d) (hr : DifferentiableAt ℝ R x)
    (hw : ∀ᶠ z in 𝓝 x, R z ∈ D.boundary) :
    HasFDerivAt (f.val ∘ R) (pullDeriv (smoothNormal D a) R (tanArray h f) x) x := by
  have hn : ‖smoothNormal D a (R x)‖ = 1 := by
    rw [h.onWall hw.self_of_nhds]
    exact D.norm_normal (D.gradient_ne_zero _ hw.self_of_nhds)
  have he : pullDeriv (smoothNormal D a) R (tanArray h f) x =
      (fderiv ℝ f.val (R x)).comp (fderiv ℝ R x) := by
    ext v : 1
    simp only [pullDeriv,sum_apply,ContinuousLinearMap.smulRight_apply,
      zeroOff_on _ hw.self_of_nhds]
    have hu := congrArg (fderiv ℝ f.val (R x)) (resolve_tangent hn (retract_orthogonal h hr hw v))
    simp only [map_sum,map_smul] at hu
    exact hu
  rw [he]
  exact (f.reg.differentiable (by simp) (R x)).hasFDerivAt.comp x hr.hasFDerivAt

end KS
end Szego.Geometry
