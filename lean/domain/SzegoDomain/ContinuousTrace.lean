import SzegoDomain.WeakContinuity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma kernelSum_cont (D : SmoothDomain d) {x y : V} (hx : x ∈ D.boundary) (hne : x ≠ y) :
    ContinuousWithinAt (fun z => kernelSum D 0 z y) D.boundary x := by
  have hn : ContinuousOn (normalMatrix D) D.boundary :=
    (coords d).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)
  have he (z : V) : coords d (shiftVector D 0 z y) = cauchy (coords d) d y z := by
    rw [shiftVector,offset,zero_smul,add_zero,map_smul,qdist,offset,zero_smul,add_zero,
      one_div,cauchy]
  unfold kernelSum
  simp_rw [he]
  have hc : ContinuousWithinAt (cauchy (coords d) d y) D.boundary x :=
    (cauchy_smooth _ hne).continuousAt.continuousWithinAt
  exact (hc.mul continuousWithinAt_const).add ((hn x hx).mul hc)

lemma continuousOp (D : SmoothDomain d) (hd : 2 ≤ d) {f : V → Ops d}
    (hi : Integrable f D.surfaceMeasure) {b : ℝ} (hb : ∀ᵐ y ∂D.surfaceMeasure, ‖f y‖ ≤ b) :
    ContinuousOn (integralOp D 0 f) D.boundary := by
  obtain ⟨C,hC,hk⟩ := size_bound D hd
  let F := fun x y => kernelSum D 0 x y * f y
  have hs := smooth_surface D hd
  apply integral_continuity D hd F _ _ (C := C*(|b|+1)) (by positivity)
  · intro x hx
    filter_upwards [D.ae_mem_boundary,hs.nonatomic x (by rwa [D.frontier_inner]),hb] with y hy hn he
    unfold F
    refine (norm_mul_le _ _).trans ?_
    have hm : ‖f y‖ ≤ |b| + 1 := he.trans ((le_abs_self _).trans (by linarith))
    rw [mul_right_comm C]
    exact mul_le_mul (hk x hx y hy hn) hm (norm_nonneg _) (by unfold newton; positivity)
  · intro x _
    have he : Measurable (fun y => kernelSum D 0 x y) := by
      let g := fun y : V => (x,y)
      have h : Measurable g := measurable_const.prodMk measurable_id
      change Measurable ((fun p : V × V => kernelSum D 0 p.1 p.2) ∘ g)
      exact (measurableSum D 0).comp h
    exact he.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · intro x hx
    filter_upwards [hs.nonatomic x (by rwa [D.frontier_inner])] with y hn
    exact (kernelSum_cont D hx hn).mul continuousWithinAt_const

/-- Continuous wall representative of the true Szegő trace. Its
off-wall values do not specify an extension of the interior kernel. -/
def continuousTrace (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (x : V) :=
  cauchyDatum D a x - (sphereArea d)⁻¹ • integralOp D 0 (szegoTrace D ha).val x

theorem trace_continuous (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ContinuousOn (continuousTrace D ha) D.boundary := by
  obtain ⟨b,hb⟩ := kernel_bounded D hd ha
  have hi := (trace_mass D (by omega) ha).1
  exact (datum_cont D ha).sub ((continuousOn_const (c := (sphereArea d)⁻¹)).smul
    (continuousOp D hd hi hb))

theorem trace_ae (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    (continuousTrace D ha) =ᶠ[ae D.surfaceMeasure] (szegoTrace D ha).val := by
  have hp := (sphereArea_pos (by omega : 0 < d)).ne'
  filter_upwards [kernel_equation D hd ha] with x hx
  have e := congrArg ((sphereArea d)⁻¹ • ·) hx
  rw [smul_add,inv_smul_smul₀ hp,inv_smul_smul₀ hp] at e
  exact (eq_sub_of_add_eq' e).symm

theorem wall_ext (D : SmoothDomain d) (hd : 2 ≤ d)
    {f g : V → Ops d} (hf : ContinuousOn f D.boundary) (hg : ContinuousOn g D.boundary)
    (he : f =ᶠ[ae D.surfaceMeasure] g) : EqOn f g D.boundary := by
  have hs := (smooth_surface D hd).support.2 {x | f x = g x} he
  rw [D.frontier_inner] at hs
  exact (show EqOn f g ({x | f x = g x} ∩ D.boundary) from fun _ hx => hx.1).of_subset_closure
    hf hg inter_subset_right hs

theorem equation_everywhere (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    (x : V) :
    integralOp D 0 (continuousTrace D ha) x + sphereArea d • continuousTrace D ha x =
      sphereArea d • cauchyDatum D a x := by
  have h : integralOp D 0 (continuousTrace D ha) x =
      integralOp D 0 (szegoTrace D ha).val x :=
    integral_congr_ae ((trace_ae D hd ha).mono fun y hy => congrArg (kernelSum D 0 x y * ·) hy)
  rw [h,continuousTrace,smul_sub,smul_inv_smul₀ (sphereArea_pos (by omega : 0 < d)).ne',
    add_sub_cancel]

end KS
end Szego.Geometry
