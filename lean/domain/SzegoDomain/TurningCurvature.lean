import SzegoDomain.TurningIdentity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

def path (γ : ℝ → E) := point.symm ∘ γ

lemma path_smooth (h : Orbit Ω γ) : ContDiff ℝ ∞ (path γ) :=
  point.symm.toContinuousLinearEquiv.contDiff.comp h.smooth

lemma path_deriv (h : Orbit Ω γ) :
    deriv (path γ) = fun t => Complex.I * point.symm (Ω.normal (γ t)) := by
  funext t
  have he := point.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t (h.velocity t)
  change deriv (path γ) t = _
  refine he.deriv.trans ?_
  change point.symm (tangent Ω (γ t)) = _
  rw [tangent,LinearIsometryEquiv.symm_apply_apply]

lemma path_regular (h : Orbit Ω γ) (t : ℝ) : deriv (path γ) t ≠ 0 := by
  rw [path_deriv h]
  exact mul_ne_zero Complex.I_ne_zero
    (norm_ne_zero_iff.mp ((normal_norm (h.wall t)).trans_ne one_ne_zero))

lemma normal_regular (hx : x ∈ Ω.boundary) : ContDiffAt ℝ ∞ Ω.normal x :=
  Ω.contDiffOn_normal.contDiffAt ((isOpen_ne_fun Ω.continuous_gradient continuous_const).mem_nhds
    (Ω.gradient_ne_zero x hx))

lemma accel (h : Orbit Ω γ) (t : ℝ) : deriv (deriv (path γ)) t =
    Complex.I * point.symm (fderiv ℝ Ω.normal (γ t) (tangent Ω (γ t))) := by
  have he := ((normal_regular (h.wall t)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t (h.velocity t)
  have hw := point.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t he
  rw [path_deriv h]
  exact (hw.const_mul Complex.I).deriv

lemma angular_curvature (h : Orbit Ω γ) (t : ℝ) :
    (deriv (deriv (path γ)) t / deriv (path γ) t).im = curvature Ω (γ t) := by
  rw [accel h t,congrFun (path_deriv h) t,mul_div_mul_left _ _ Complex.I_ne_zero,
    curvature,← point.symm.inner_map_map,Complex.inner]
  rw [show point.symm (tangent Ω (γ t)) = _ from
    point.symm_apply_apply (Complex.I * point.symm (Ω.normal (γ t)))]
  rw [Complex.div_im,Complex.normSq_eq_norm_sq,normal_norm (h.wall t)]
  simp [Complex.mul_re,Complex.mul_im]

lemma angular_flux (h : Orbit Ω γ) (t : ℝ) :
    (deriv (path γ) t / (path γ t-path γ 0)).im = -flux Ω.normal (γ 0) (γ t) 2 := by
  rw [path_deriv h,flux,← point.symm.inner_map_map,Complex.inner,
    map_sub,norm_sub_rev,← point.symm.norm_map (γ t-γ 0),map_sub]
  unfold path
  simp only [Function.comp_apply,Complex.div_im,Complex.normSq_eq_norm_sq,Complex.I_mul_im,
    Complex.I_re,Complex.I_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring


end Szego.Geometry.Para.Plane.Turning
