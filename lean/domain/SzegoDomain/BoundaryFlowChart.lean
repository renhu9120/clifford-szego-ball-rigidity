import SzegoDomain.BellFamilyBase

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

def quarter : E →L[ℝ] E :=
  point.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
      point.symm.toContinuousLinearEquiv.toContinuousLinearMap)

lemma quarter_apply (x : E) : quarter x = point (Complex.I * point.symm x) := rfl

lemma quarter_norm (x : E) : ‖quarter x‖ = ‖x‖ := by
  rw [quarter_apply,LinearIsometryEquiv.norm_map,norm_mul,Complex.norm_I,one_mul,
    LinearIsometryEquiv.norm_map]

lemma quarter_orthogonal (x : E) : ⟪x,quarter x⟫ = 0 := by
  rw [← point.symm.inner_map_map,quarter_apply,LinearIsometryEquiv.symm_apply_apply]
  simp [Complex.inner]
  ring

lemma frame (w : E) (hw : ‖w‖ = 1) (v : E) :
    ⟪quarter w,v⟫ • quarter w + ⟪w,v⟫ • w = v := by
  have h : Complex.normSq (point.symm w) = 1 := by
    rw [Complex.normSq_eq_norm_sq,LinearIsometryEquiv.norm_map,hw,one_pow]
  apply point.symm.injective
  rw [map_add,map_smul,map_smul,← point.symm.inner_map_map (quarter w),
    ← point.symm.inner_map_map w,quarter_apply,LinearIsometryEquiv.symm_apply_apply]
  conv_rhs => rw [← one_smul ℝ (point.symm v),← h]
  rw [Complex.inner,Complex.inner]
  apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring

def parameter (Ω : SmoothDomain 2) (p : E) : E →L[ℝ] ℝ := innerSL ℝ (tangent Ω p)

lemma local_parameter (hp : p ∈ Ω.boundary) :
    ∃ S ∈ 𝓝 p, InjOn (parameter Ω p) (S ∩ Ω.boundary) := by
  let N := Ω.normal p
  let T := tangent Ω p
  let b := ‖gradient Ω.ρ p‖⁻¹
  let f := fun y => parameter Ω p y • T + (b * Ω.ρ y) • N
  have hc : ContDiff ℝ ∞ f := ((parameter Ω p).contDiff.smul contDiff_const).add
    (((contDiff_const (c := b)).mul Ω.contDiff).smul contDiff_const)
  have hd : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap p := by
    have he := ((parameter Ω p).hasFDerivAt (x := p)).smul_const T
    have hg := (((Ω.differentiable p).hasFDerivAt).const_mul b).smul_const N
    refine (he.add hg).congr_fderiv ?_
    ext v : 1
    rw [add_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply,smul_eq_mul,← inner_gradient_left,← real_inner_smul_left]
    exact frame _ (Ω.norm_normal_of_mem_boundary hp) _
  have hh := hc.contDiffAt.hasStrictFDerivAt hd (by simp)
  let F := hh.toOpenPartialHomeomorph f
  refine ⟨F.source,F.open_source.mem_nhds hh.mem_toOpenPartialHomeomorph_source,?_⟩
  intro x hx y hy he
  apply F.injOn hx.1 hy.1
  change f x = f y
  simp only [f,he,show Ω.ρ x = 0 from hx.2,show Ω.ρ y = 0 from hy.2]


end Szego.Geometry.Para.Plane.Flow
