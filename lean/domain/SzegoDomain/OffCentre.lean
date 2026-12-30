import SzegoDomain.KelvinPole

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def kelvinFactor (o a : V) (R : ℝ) :=
  (-((R / ‖a-o‖)^d) / (sphereArea d * R)) • coords d (a-o)

def kelvinKernel (o a : V) (R : ℝ) (x : V) :=
  cauchy (coords d) d (reflectedPole o a R) x * kelvinFactor o a R

lemma kelvin_boundary (D : SmoothDomain d) (hd : 2 ≤ d)
    {o a : V} {R : ℝ} (hr : 0 < R) (he : D.inner = ball o R) (hn : a ≠ o)
    {y : V} (hy : y ∈ frontier D.inner) :
    kelvinKernel o a R y = cauchyDatum D a y := by
  have hR := hy
  rw [he,frontier_ball o hr.ne',mem_sphere,dist_eq_norm] at hR
  have hm (z) (hz : z ∈ closure D.inner) : ‖z-o‖ ≤ ‖y-o‖ := by
    rw [he,closure_ball o hr.ne',mem_closedBall,dist_eq_norm] at hz
    rwa [hR]
  have hh := far_normal (smooth_surface D hd) hy (hR.symm ▸ hr) hm
  rw [hR] at hh
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [kelvinKernel,kelvinFactor,cauchy,smul_mul_assoc,mul_smul_comm,
    reflected_product hn hR,reflected_distance hr hn hR,hh,map_smul,smul_mul_assoc,
    cauchyDatum,normalWeight,cauchy,smul_mul_assoc,mul_smul_comm]
  simp only [smul_neg,smul_smul]
  rw [mul_pow,mul_inv_rev,div_eq_mul_inv]
  have ht : (R / ‖a-o‖)^d ≠ 0 := by positivity
  rw [div_eq_mul_inv] at ht
  have hσ := sphereArea_pos (by omega : 0 < d)
  field_simp
  exact (congrArg Neg.neg (neg_smul (1 / (‖y-a‖^d * sphereArea d))
    (coords d (D.normal y) * coords d (y-a)))).trans (neg_neg _)

theorem reflected_representative (D : SmoothDomain d) (hd : 2 ≤ d)
    {o a : V} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R)
    (he : D.inner = ball o R) (hn : a ≠ o) :
    KernelRepresentative D ha (kelvinKernel o a R) := by
  have hz : reflectedPole o a R ∉ closure D.inner := by
    rw [he]
    exact reflected_outside hr (he ▸ ha) hn
  have hne (x) (hx : x ∈ closure D.inner) : x ≠ reflectedPole o a R := fun h => hz (h ▸ hx)
  have hs (x) (hx : x ∈ closure D.inner) : ContDiffAt ℝ 2 (kelvinKernel o a R) x :=
    ((cauchy_smooth (coords d) (hne x hx)).of_le (by simp)).mul contDiffAt_const
  have hl (x) (hx : x ∈ D.inner) :
      leftD (axes d) (coords d ∘ axes d) (kelvinKernel o a R) x = 0 := by
    let K := cauchy (coords d) d (reflectedPole o a R)
    let b := kelvinFactor o a R
    have hy := hne x (subset_closure hx)
    have h (v : V) : pd v (kelvinKernel o a R) x = pd v K x * b := by
      let L := (ContinuousLinearMap.mul ℝ (Ops d)).flip b
      exact DFunLike.congr_fun (L.hasFDerivAt.comp x
        (cauchy_deriv (by omega : 0 < d) hy (coords d)).1.hasFDerivAt).fderiv v
    simp only [leftD,h,← mul_assoc,← Finset.sum_mul]
    exact (congrArg (· * b) (cauchy_left (axes_frame d) (by omega) hy)).trans (zero_mul _)
  have ht : (datumLp D ha : V → Ops d) =ᶠ[ae D.surfaceMeasure] kelvinKernel o a R := by
    filter_upwards [(datum_l2 D ha).coeFn_toLp,(smooth_surface D hd).support.1] with y hy hp
    exact hy.trans (kelvin_boundary D hd hr he hn hp).symm
  have hreg : datumLp D ha ∈ regularTraces D (coords d) :=
    ⟨_,fun x hx => (hs x hx).of_le (by norm_num),hl,ht⟩
  have hm : datumLp D ha ∈ traceSpace D (coords d) :=
    (Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure
      (Submodule.subset_span hreg)
  refine ⟨?_,hs,hl⟩
  change (szegoProjection D (datumLp D ha) : V → Ops d) =ᶠ[ae D.surfaceMeasure] _
  rwa [szego_fixed D hm]

lemma unit_vector {v : V} (hv : v ≠ 0) : IsUnit (coords d v) := by
  have h : IsUnit (coords d v * coords d v) := by
    rw [cliff_sq (axes_frame d),← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))).map _
  exact (inverse_pair (u := coords d v) (v := coords d v * Ring.inverse (coords d v * coords d v))
    (by rw [← mul_assoc,Ring.mul_inverse_cancel _ h])).1

lemma kelvin_unit (D : SmoothDomain d) (hd : 0 < d) {o a : V} (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball o R) (hn : a ≠ o)
    {x : V} (hx : x ∈ closure D.inner) : IsUnit (kelvinKernel o a R x) := by
  have hz := reflected_outside hr (show a ∈ ball o R from he ▸ ha) hn
  rw [he] at hx
  have hv : x - reflectedPole o a R ≠ 0 := sub_ne_zero.mpr (fun h => hz (h ▸ hx))
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hσ := sphereArea_pos hd
  have hpos := norm_pos_iff.mpr hv
  rw [kelvinKernel,cauchy,kelvinFactor,Algebra.smul_def,Algebra.smul_def]
  apply IsUnit.mul <;> apply IsUnit.mul
  · exact (isUnit_iff_ne_zero.mpr (by positivity)).map _
  · exact unit_vector hv
  · have hnz : -((R / ‖a-o‖)^d) / (sphereArea d * R) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
    exact (isUnit_iff_ne_zero.mpr hnz).map _
  · exact unit_vector (sub_ne_zero.mpr hn)


/-- On a ball, harmonicity of the actual inverse on just one interior
neighbourhood forces the pole to be the centre. -/
theorem ball_pole_iff (D : SmoothDomain d) (hd : 2 < d)
    {o a : V} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R) (he : D.inner = ball o R) :
    (∃ p ∈ D.inner, ∀ᶠ x in 𝓝 p,
      lap (axes d) (Ring.inverse ∘ szegoKernel D ha) x = 0) ↔ a = o := by
  have hp : 0 < d := by omega
  constructor
  · rintro ⟨p,hp',hl⟩
    by_contra hn
    have h := reflected_representative D hd.le ha hr he hn
    have hc : IsPreconnected D.inner := by rw [he];exact isPreconnected_ball
    have hi := (regular_inverse_iff D hd hc ha).mp
    have H : ∃ r : ℝ, 0 < r ∧ D.inner = ball a r := by
      refine hi ⟨_,h,fun x hx => kelvin_unit D hp ha hr he hn hx,p,hp',?_⟩
      filter_upwards [hl,D.isOpen_inner.mem_nhds hp'] with x hx hs
      have eq : Ring.inverse ∘ kelvinKernel o a R =ᶠ[𝓝 x] Ring.inverse ∘ szegoKernel D ha :=
        eventually_of_mem (D.isOpen_inner.mem_nhds hs) fun y hy =>
          congrArg Ring.inverse (h.interior hp hy).symm
      exact (lap_congr eq).trans hx
    obtain ⟨r,hR,heq⟩ := H
    exact hn (rigid_centres hr hR (he.symm.trans heq))
  · intro e
    subst o
    have h := projected_centre D hd.le ha hr he
    refine ⟨a,ha,?_⟩
    filter_upwards [D.isOpen_inner.mem_nhds ha] with x hx
    have eq : Ring.inverse ∘ szegoKernel D ha =ᶠ[𝓝 x]
        fun _ => Ring.inverse ((R * (R^d)⁻¹ / sphereArea d) • (1 : Ops d)) :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => congrArg Ring.inverse (h.interior hp hy)
    rw [lap_congr eq]
    simp [lap,pd_const_zero]

end Szego.Geometry
