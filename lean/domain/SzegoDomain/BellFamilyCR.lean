import SzegoDomain.BellFamilyCurve

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Complex

lemma point_CR {H : E → ℂ} (hh : DifferentiableAt ℂ (H ∘ point) (point.symm x))
    (hu : DifferentiableAt ℝ H x) (w : ℂ) :
    fderiv ℝ H x (point (I*w)) = I * fderiv ℝ H x (point w) := by
  have hv : DifferentiableAt ℝ H (point (point.symm x)) := by
    rw [LinearIsometryEquiv.apply_symm_apply];exact hu
  have he (v : ℂ) :
      fderiv ℝ H x (point v) = fderiv ℂ (H ∘ point) (point.symm x) v := by
    have h := DFunLike.congr_fun (hh.fderiv_restrictScalars ℝ) v
    rw [fderiv_comp _ hv point.differentiableAt,LinearIsometryEquiv.apply_symm_apply] at h
    have h' : fderiv ℝ point (point.symm x) = point.toContinuousLinearEquiv.toContinuousLinearMap :=
      point.toContinuousLinearEquiv.hasFDerivAt.fderiv
    rw [h'] at h
    exact h
  rw [he,he,← smul_eq_mul, map_smul,smul_eq_mul]

lemma closed_CR {H : E → ℂ} (hh : ∀ z ∈ domain Ω, DifferentiableAt ℂ (H ∘ point) z)
    (hu : ContDiffOn ℝ ∞ H (closure Ω.inner)) (hx : x ∈ closure Ω.inner) (v : E) :
    fderivWithin ℝ H (closure Ω.inner) x (point (I * point.symm v)) =
      I * fderivWithin ℝ H (closure Ω.inner) x v := by
  let L := fderivWithin ℝ H (closure Ω.inner)
  let w := point (I * point.symm v)
  have hf : EqOn (fun y => L y w) (fun y => I * L y v) Ω.inner := by
    intro y hy
    have ht : closure Ω.inner ∈ 𝓝 y :=
      mem_of_superset (Ω.isOpen_inner.mem_nhds hy) subset_closure
    have hz : point.symm y ∈ domain Ω := by
      rwa [domain,mem_preimage,LinearIsometryEquiv.apply_symm_apply]
    have h := point_CR (hh _ hz) ((hu.contDiffAt ht).differentiableAt (by simp)) (point.symm v)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    dsimp only [L]
    rw [fderivWithin_of_mem_nhds ht]
    exact h
  have hc : ContinuousOn L (closure Ω.inner) :=
    hu.continuousOn_fderivWithin (unique_closure Ω) (by simp)
  exact hf.of_subset_closure (hc.clm_apply continuousOn_const)
    (continuousOn_const.mul (hc.clm_apply continuousOn_const)) subset_closure (Subset.refl _) hx

lemma poleBell_CR (hp : p ∈ Ω.inner) (c : ℂ) (hx : x ∈ Ω.boundary) :
    fderivWithin ℝ (poleBell hp c) (closure Ω.inner) x (tangent Ω x) =
    I * fderivWithin ℝ (poleBell hp c) (closure Ω.inner) x (Ω.normal x) :=
  closed_CR (fun _ hy => poleBell_hol hp c hy) (poleBell_smooth hp c)
    (wall_closure _ hx) (Ω.normal x)

lemma norm_within {H : E → ℂ} (hu : ContDiffOn ℝ ∞ H (closure Ω.inner))
    (hx : x ∈ closure Ω.inner) (v : E) :
    fderivWithin ℝ (fun y => ‖H y‖^2) (closure Ω.inner) x v =
      2 * (fderivWithin ℝ H (closure Ω.inner) x v * conj (H x)).re := by
  have hd := (hu.differentiableOn (by simp) x hx).hasFDerivWithinAt
  rw [hd.norm_sq.fderivWithin (unique_closure Ω _ hx),two_smul,add_apply,
    ContinuousLinearMap.comp_apply,innerSL_apply_apply,real_inner_eq_re_inner ℂ,
    RCLike.inner_apply,two_mul]
  rfl


end Szego.Geometry.Para.Plane
