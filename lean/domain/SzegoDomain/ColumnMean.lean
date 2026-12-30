import SzegoDomain.PoleEquality

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def vecKernel (z y : V) := (‖y-z‖^d)⁻¹ • (y-z)

lemma vec_integrable (D : SmoothDomain d) {z : V} (hz : z ∉ closure D.inner) :
    Integrable (vecKernel z) D.surfaceMeasure := by
  have hn (y) (hy : y ∈ D.boundary) : ‖y-z‖^d ≠ 0 := by
    have hs : D.boundary ⊆ closure D.inner := by
      rw [← D.frontier_inner];exact frontier_subset_closure
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (fun e : y = z => hz (e ▸ hs hy))))
  exact D.integrable_of_continuousOn
    ((((continuous_id.sub continuous_const).norm.pow _).continuousOn.inv₀ hn).smul
      (continuous_id.sub continuous_const).continuousOn)

lemma vector_cancel (q : Ops d) (hq : q ≠ 0) (u v : V)
    (he : coords d u * q = coords d v * q) : u = v := by
  have h : coords d (u-v) * q = 0 := by rw [map_sub,sub_mul,he,sub_self]
  have h' := congrArg (coords d (u-v) * ·) h
  rw [← mul_assoc,cliff_sq (axes_frame d),smul_mul_assoc,one_mul,mul_zero] at h'
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((smul_eq_zero.mp h').resolve_right hq)))

lemma mean_vector (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    {q : Ops d} (hq : q ≠ 0)
    (col : ∀ᵐ y ∂D.surfaceMeasure, D.surfaceMeasure.real univ • ((szegoTrace D ha).val y * q) = q)
    {z : V} (hz : z ∉ closure D.inner) :
    (∫ y, vecKernel z y ∂D.surfaceMeasure) =
      D.surfaceMeasure.real univ • vecKernel z a := by
  let M := D.surfaceMeasure.real univ
  let g := cauchy (coords d) d z
  let k := (szegoTrace D ha).val
  have hn (y) (hy : y ∈ closure D.inner) : y ≠ z := fun e => hz (e ▸ hy)
  obtain ⟨hi,he⟩ := szego_reproduces D hd ha g (fun y hy => cauchy_C1 (hn y hy) _)
    (fun y hy => cauchy_right (axes_frame d) hd (hn y (subset_closure hy)))
  have eq : (fun y => coords d (vecKernel z y) * q) =ᶠ[ae D.surfaceMeasure]
      fun y => M • (g y * k y * q) := by
    filter_upwards [col] with y hy
    have h : coords d (vecKernel z y) = g y := by rw [vecKernel,map_smul];rfl
    rw [h,mul_assoc,← mul_smul_comm,show M • (k y * q) = q from hy]
  apply vector_cancel q hq
  have hv := vec_integrable D hz
  have hg : Integrable (fun y => coords d (vecKernel z y)) D.surfaceMeasure :=
    (coords d).integrable_comp hv
  rw [← (coords d).integral_comp_comm hv,← mul_int hg,integral_congr_ae eq,integral_smul,
    mul_int hi,he,map_smul,smul_mul_assoc,vecKernel,map_smul]
  rfl

lemma mean_radial (D : SmoothDomain d) (hd : 2 ≤ d) {a : V}
    (mean : ∀ z ∉ closure D.inner, (∫ y, vecKernel z y ∂D.surfaceMeasure) =
      D.surfaceMeasure.real univ • vecKernel z a) (ha : a ∈ D.inner) :
    ExteriorMean D.inner D.surfaceMeasure a d := by
  intro z hz
  have he (y : V) : radial a z y d = innerSL ℝ (a-z) (vecKernel z y) := by
    rw [innerSL_apply_apply,vecKernel,inner_smul_right,radial,← neg_sub a z,
      ← neg_sub y z,inner_neg_left,inner_neg_right,norm_neg,div_eq_mul_inv]
    ring
  simp_rw [he]
  rw [(innerSL ℝ (a-z)).integral_comp_comm (vec_integrable D hz),mean z hz,map_smul,← he,
    radial,real_inner_self_eq_norm_sq,smul_eq_mul]
  have hne : z ≠ a := fun e => hz (e.symm ▸ subset_closure ha)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [show ‖z-a‖^d = ‖z-a‖^(d-2)*‖z-a‖^2 by rw [← pow_add,Nat.sub_add_cancel hd]]
  field_simp


/-- A uniform vector moment law already determines the sphere.
The constant auxiliary density needs no information about regularity
of the projected kernel. -/
theorem vector_mean_ball_ge_two (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    (hM : D.surfaceMeasure.real univ ≠ 0)
    (mean : ∀ z ∉ closure D.inner, (∫ y, vecKernel z y ∂D.surfaceMeasure) =
      D.surfaceMeasure.real univ • vecKernel z a) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  let M := D.surfaceMeasure.real univ
  let F := fun _ : V => M⁻¹ • (1 : Ops d)
  have fr := axes_frame d
  have wall := smooth_surface D hd
  have poles (z) (hz : z ∉ closure D.inner) : layer D (coords d) F z = cauchy (coords d) d z a := by
    have e (y) : cauchy (coords d) d z y * F y = M⁻¹ • coords d (vecKernel z y) := by
      rw [vecKernel,map_smul]
      unfold F
      rw [mul_smul_comm,mul_one]
      rfl
    unfold layer
    simp_rw [e]
    rw [integral_smul,(coords d).integral_comp_comm (vec_integrable D hz),mean z hz,map_smul,
      smul_smul,inv_mul_cancel₀ hM,one_smul,vecKernel,map_smul]
    rfl
  have comp := companion_from_poles D hd fr ha (F := F) (fun _ _ => contDiffAt_const) poles
  have col (y) (_ : y ∈ closure D.inner) : M • (F y * (1 : Ops d)) = 1 := by
    unfold F
    rw [mul_one,smul_smul,mul_inv_cancel₀ hM,one_smul]
  have hm := mean_radial D hd mean ha
  have ho := D.isOpen_inner
  have hk := D.isCompact_closure_inner
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨p,hp,hr,hmax⟩ := farthest ho hk ha (axes d i) ((axes d).orthonormal.1 i)
  have upper := upper_area_ge_two hd fr (axes_pairing d) ho hk ha wall comp one_ne_zero col hmax
  have mass : (∫ y, newton p y d ∂D.surfaceMeasure) =
      D.surfaceMeasure.real univ / ‖p-a‖^(d-2) := by
    rcases hd.eq_or_lt with h|h
    · simp [newton,show d-2 = 0 by omega]
    · exact newton_boundary h hr hk ha wall.support hmax hm
        (wall.nonatomic p hp) (wall.weak_singular p hp)
  obtain ⟨hi,hflux⟩ := farthest_flux_ge_two hd hk wall hp hr hmax hm
  refine ⟨‖p-a‖,hr,ball_of_layer_comparison_ge_two hd ho ha hr hmax wall.support
    (wall.weak_singular p hp) hi (fun _ => wall.nonatomic p hp) ?_⟩
  rw [hflux,mass]
  linarith

theorem vector_mean_ball (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    (hM : D.surfaceMeasure.real univ ≠ 0)
    (mean : ∀ z ∉ closure D.inner, (∫ y, vecKernel z y ∂D.surfaceMeasure) =
      D.surfaceMeasure.real univ • vecKernel z a) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R :=
  vector_mean_ball_ge_two D hd.le ha hM mean

end Szego.Geometry
