import SzegoDomain.BellFamilyPhase

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Complex

lemma wall_ratio (hp : p ∈ Ω.inner) (c : ℂ) (hx : x ∈ Ω.boundary) :
    poleBell hp c x / (point.symm x - point.symm p) = bellValue hp c x := by
  have hn := not_pole hp hx
  rw [poleBell_eq hp c hn,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (point.symm.injective.ne hn))]

lemma angle_deriv (hp : p ∈ Ω.inner) {c : ℂ} (hc : ‖c‖ = 1) (hx : x ∈ Ω.boundary) :
    let N := point.symm (Ω.normal x)
    let Q := point.symm (fderiv ℝ Ω.normal x (tangent Ω x))
    let u := poleBell hp c x
    let v := fderivWithin ℝ (poleBell hp c) (closure Ω.inner) x (Ω.normal x)
    let d := point.symm x - point.symm p
    Q * (u/d) + N * ((I*v*d-u*(I*N))/d^2) = -c*conj ((I*v*d-u*(I*N))/d^2) := by
  intro N Q u v d
  obtain ⟨γ,h₀,hγ,hb⟩ := tangent_curve hx
  let T (t : ℝ) := point.symm (Ω.normal (γ t))
  let U (t : ℝ) := poleBell hp c (γ t)
  let W (t : ℝ) := point.symm (γ t) - point.symm p
  have hT : HasDerivAt T Q 0 :=
    point.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0
      (((normal_smooth hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ hγ h₀.symm)
  have hU : HasDerivAt U (I*v) 0 := by
    have hd := ((poleBell_smooth hp c).differentiableOn (by simp) x
      (wall_closure _ hx)).hasFDerivWithinAt
    have he := hd.comp_hasDerivAt_of_eq 0 hγ (hb.mono fun _ hy => wall_closure Ω hy) h₀.symm
    rw [poleBell_CR hp c hx] at he
    exact he
  have hW : HasDerivAt W (I*N) 0 := by
    have he : HasDerivAt W (point.symm (tangent Ω x)) 0 :=
      (point.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt 0 hγ).sub_const _
    rw [tangent,LinearIsometryEquiv.symm_apply_apply] at he
    exact he
  have eT : T 0 = N := by unfold T;rw [h₀]
  have eU : U 0 = u := by unfold U;rw [h₀]
  have eW : W 0 = d := by unfold W;rw [h₀]
  have hw : W 0 ≠ 0 := eW ▸ (sub_ne_zero.mpr (point.symm.injective.ne (not_pole hp hx)))
  have hD := hU.fun_div hW hw
  let q := (I*v*d-u*(I*N))/d^2
  rw [eW,eU] at hD
  have hR : HasDerivAt (fun t => -c*conj (U t/W t)) (-c*conj q) 0 :=
    (conjCLE.hasFDerivAt.comp_hasDerivAt 0 hD).const_mul (-c)
  have e : (fun t => T t * (U t / W t)) =ᶠ[𝓝 0] fun t => -c*conj (U t/W t) := by
    filter_upwards [hb] with t ht
    dsimp only [T,U,W]
    rw [wall_ratio hp c ht,bell_boundary hp hc ht]
  have he := (hT.fun_mul hD).unique (hR.congr_of_eventuallyEq e)
  rw [eT,eW,eU] at he
  exact he


end Szego.Geometry.Para.Plane
