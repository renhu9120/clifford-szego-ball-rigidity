import SzegoDomain.HolderProjection

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
open KS

lemma det_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Ops d, u ≠ 0 →
      |u.det| ≤ C * ‖u‖ ^ Module.finrank ℝ (Spin d) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Ops d) 1).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro u hu
  have hp := norm_pos_iff.mpr hu
  have he : ‖u‖⁻¹ • u ∈ sphere (0 : Ops d) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have h := hC _ he
  change ‖LinearMap.det (‖u‖⁻¹ • u.toLinearMap)‖ ≤ C at h
  rw [LinearMap.det_smul,Real.norm_eq_abs,abs_mul,inv_pow,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity),mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (by positivity))

lemma det_prod (u v : Ops d) (he : u*v=1) : |u.det| * |v.det| = 1 := by
  have h : u.toLinearMap * v.toLinearMap = 1 := congrArg ContinuousLinearMap.toLinearMap he
  change |LinearMap.det u.toLinearMap| * |LinearMap.det v.toLinearMap| = 1
  rw [← abs_mul,← map_mul,h,map_one,abs_one]

lemma ball_small_value (D : SmoothDomain d) (hd : 0 < d) {g : V → ℝ}
    (hi : Integrable g D.surfaceMeasure) (hn : ∀ x, 0 ≤ g x)
    {p : V → Prop} (hp : ∀ᵐ y ∂D.surfaceMeasure, p y) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ x ∈ D.boundary, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ y ∈ D.boundary, y ∈ ball x r ∧ p y ∧ r^(d-1)*g y ≤ C := by
  obtain ⟨r₀,b,hr,hb,hm⟩ := D.exists_le_surfaceMeasure_ball hd
  let I := ∫ y, g y ∂D.surfaceMeasure
  have hI : 0 ≤ I := integral_nonneg hn
  let C := (I+1)/b
  have hc : 0 < C := by unfold C;positivity
  refine ⟨r₀,C,hr,hc,?_⟩
  intro x hx r h h'
  by_contra! he
  have hle : (∫ _ in ball x r, C/r^(d-1) ∂D.surfaceMeasure) ≤
      ∫ y in ball x r, g y ∂D.surfaceMeasure := by
    apply integral_mono_ae (integrable_const _) hi.integrableOn
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae D.ae_mem_boundary,
      ae_restrict_of_ae hp] with y hy hz hq
    exact (div_le_iff₀ (by positivity)).mpr ((he y hz hy hq).le.trans_eq (mul_comm _ _))
  have hh := hle.trans (setIntegral_le_integral hi (Eventually.of_forall hn))
  rw [setIntegral_const,smul_eq_mul] at hh
  have h1 := (mul_le_mul_of_nonneg_right (hm x hx r h h')
    (by positivity : 0 ≤ C/r^(d-1))).trans hh
  have e : b*r^(d-1)*(C/r^(d-1)) = I+1 := by unfold C;field_simp
  rw [e] at h1
  exact (not_lt.mpr h1) (lt_add_of_pos_right _ zero_lt_one)

def detOrder (d : ℕ) := (d-1)*Module.finrank ℝ (Spin d)

theorem determinant_floor (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hi : InteriorInverse D ha) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ x ∈ D.boundary, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ y ∈ D.boundary, y ∈ ball x r ∧ r^detOrder (n+1) ≤ C * |(closedKernel D ha y).det| := by
  let F := closedKernel D ha
  let G := fun y => Ring.inverse (F y)
  let N := Module.finrank ℝ (Spin (n+1))
  have hu : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (F y) := by
    filter_upwards [closed_ae D (by omega) ha,boundary_matrix_units D hi.1] with y hy hz
    unfold F; rwa [hy]
  have hI : Integrable (fun y => ‖G y‖) D.surfaceMeasure :=
    ((interior_inverse_l2 D hn hi).integrable (by norm_num)).norm
  obtain ⟨r₀,b,hr,hb,h⟩ := ball_small_value D (Nat.succ_pos _) hI (fun _ => norm_nonneg _) hu
  obtain ⟨K,hK,hdet⟩ := det_bound (n+1)
  refine ⟨r₀,K*b^N,hr,by positivity,?_⟩
  intro x hx r hp ht
  obtain ⟨y,hy,hxy,hunit,he⟩ := h x hx r hp ht
  refine ⟨y,hy,hxy,?_⟩
  have hid : F y * G y = 1 := Ring.mul_inverse_cancel _ hunit
  have hne : G y ≠ 0 := fun h0 => one_ne_zero (hid.symm.trans (by rw [h0,mul_zero]))
  have h1 := hdet (G y) hne
  have h2 : (r^(n+1-1)*‖G y‖)^N ≤ b^N := pow_le_pow_left₀ (by positivity) he _
  have h3 := det_prod _ _ hid
  change r^((n+1-1)*N) ≤ K*b^N*|(F y).det|
  rw [pow_mul]
  calc
    _ = (r^(n+1-1))^N * (|(F y).det| * |(G y).det|) := by rw [h3,mul_one]
    _ ≤ (r^(n+1-1))^N * (|(F y).det| * (K*‖G y‖^N)) := by gcongr
    _ = K*(r^(n+1-1)*‖G y‖)^N*|(F y).det| := by rw [mul_pow];ring
    _ ≤ _ := by gcongr

end Para
end Szego.Geometry
