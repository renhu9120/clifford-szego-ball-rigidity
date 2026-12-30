import SzegoDomain.ClosedKernel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma pair_derivative (X : V →L[ℝ] Ops d) (hd : 0 < d) {x y : V} (hn : x ≠ y)
    (v : V) :
    fderiv ℝ (kernelPair X) (x,y) (v,0) = -pd v (cauchy X d y) x := by
  have h := ((kernelPair_smooth X (p := (x,y)) hn).differentiableAt (by simp)).hasFDerivAt
  have hl : HasFDerivAt (fun t : V => (t,y)) (ContinuousLinearMap.inl ℝ V V) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have eq : (kernelPair X ∘ (fun t => (t,y))) = -(cauchy X d y) :=
    funext fun t => cauchy_swap X t y
  have he := h.comp x hl
  rw [eq] at he
  exact DFunLike.congr_fun (he.unique (cauchy_deriv hd hn X).1.hasFDerivAt.neg) v

lemma derivative_size (hd : 0 < d) {x y : V} (hn : x ≠ y) (i : Fin d) :
    ‖fderiv ℝ (kernelPair (coords d)) (x,y) (axes d i,0)‖ ≤
      ((1+d : ℝ)*‖coords d‖) * (1/‖y-x‖^d) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let X := coords d
  let v := axes d i
  have hv : ‖v‖ = 1 := (axes d).orthonormal.1 i
  have h1 := X.le_opNorm v
  have h2 := X.le_opNorm (x-y)
  have h3 := abs_real_inner_le_norm (x-y) v
  rw [hv,mul_one] at h1 h3
  rw [pair_derivative _ hd hn,norm_neg,(cauchy_deriv hd hn _).2,norm_sub_rev y x]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg d),
    abs_of_pos (by positivity),Real.norm_eq_abs]
  have hh := add_le_add
    (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (‖x-y‖^d)⁻¹))
    (mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
      (by positivity : 0 ≤ (d:ℝ)/‖x-y‖^(d+2)))
  refine hh.trans ?_
  unfold X
  rw [pow_add]
  exact le_of_eq (by field_simp)

lemma remainder_pd (D : SmoothDomain d) (hd : 0 < d) {h : traceSpace D (coords d)}
    {f : V → Ops d} (he : f =ᶠ[ae D.surfaceMeasure] h.val) (hf : ContinuousOn f D.boundary)
    (p : V) {x : V} (hx : x ∈ D.inner) (v : V) :
    sphereArea d • pd v (hardyField D (coords d) h) x =
      ∫ y, fderiv ℝ (kernelPair (coords d)) (x,y) (v,0) *
        (normalMatrix D y * (f y - f p)) ∂D.surfaceMeasure := by
  let w := fun y => normalMatrix D y * (f y - f p)
  have hn : ContinuousOn (normalMatrix D) D.boundary :=
    (coords d).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun _ hy => D.gradient_ne_zero _ hy)
  have hi : Integrable w D.surfaceMeasure := D.integrable_of_continuousOn (hn.mul (hf.sub continuousOn_const))
  have heq : layer D (coords d) w =ᶠ[𝓝 x] fun t =>
      sphereArea d • hardyField D (coords d) h t - sphereArea d • f p := by
    filter_upwards [D.isOpen_inner.mem_nhds hx] with t ht
    have hn' : t ∉ D.boundary := (show D.ρ t < 0 from ht).ne
    have H := (integrate_remainder D hd hf p hn').2
    rw [raw_inside D hd he,ite_eq_left ht] at H
    unfold layer w
    simpa only [remainder,mul_assoc] using H
  have hg : DifferentiableAt ℝ (hardyField D (coords d) h) x :=
    (extension_regular D hd (axes_frame d) h.val hx).1.differentiableAt (by simp)
  have h1 := ((hg.hasFDerivAt.const_smul (sphereArea d)).sub_const (sphereArea d • f p)).fderiv
  rw [← layer_pd D (coords d) hi hx v]
  unfold pd
  exact DFunLike.congr_fun (heq.fderiv_eq.trans h1).symm v

end KS
end Szego.Geometry
