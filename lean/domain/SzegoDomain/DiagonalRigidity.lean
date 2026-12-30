import SzegoDomain.ColumnMean

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- No assumed extension of the projected boundary class to the closed domain. -/
theorem trace_column_ball_ge_two (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    {q : Ops d} (hq : q ≠ 0) {c : Ops d}
    (he : ∀ᵐ y ∂D.surfaceMeasure, (szegoTrace D ha).val y * q = c) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have hp : 0 < d := by omega
  obtain ⟨hi,hm⟩ := trace_mass D hp ha
  have hmc : D.surfaceMeasure.real univ • c = q := by
    have heq : (fun y => (szegoTrace D ha).val y * q) =ᶠ[ae D.surfaceMeasure] (fun _ => c) := he
    have e := (integral_congr_ae heq.symm).trans (mul_int hi q)
    rwa [integral_const,hm,one_mul] at e
  have hM : D.surfaceMeasure.real univ ≠ 0 := by
    intro h
    rw [h,zero_smul] at hmc
    exact hq hmc.symm
  refine vector_mean_ball_ge_two D hd ha hM (fun _ hz => mean_vector D hp ha hq ?_ hz)
  filter_upwards [he] with y hy
  rw [hy,hmc]

theorem trace_column_ball (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {q : Ops d} (hq : q ≠ 0) {c : Ops d}
    (he : ∀ᵐ y ∂D.surfaceMeasure, (szegoTrace D ha).val y * q = c) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R :=
  trace_column_ball_ge_two D hd.le ha hq he

theorem pole_column_ball (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {q : Ops d} (hq : q ≠ 0)
    (he : D.surfaceMeasure.real univ • (szegoKernel D ha a * q) = q) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R :=
  trace_column_ball D hd ha hq (pole_to_wall D (by omega) ha q he)

theorem centre_diagonal (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    D.surfaceMeasure.real univ • szegoKernel D ha a = 1 := by
  have hp : 0 < d := by omega
  have rep := projected_centre D hd ha hr he
  have e := (integral_congr_ae rep.trace.symm).trans (trace_mass D hp ha).2
  rw [rep.interior hp ha]
  rwa [integral_const] at e

theorem pole_column_iff (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {q : Ops d} (hq : q ≠ 0) :
    D.surfaceMeasure.real univ • (szegoKernel D ha a * q) = q ↔
      ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  refine ⟨pole_column_ball D hd ha hq,?_⟩
  rintro ⟨R,hr,he⟩
  rw [← smul_mul_assoc,centre_diagonal D hd.le ha hr he,one_mul]

/-- On every non-centred domain the matrix M K(a,a) - I is nonsingular. -/
theorem singular_defect_iff (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner) :
    ¬ IsUnit (D.surfaceMeasure.real univ • szegoKernel D ha a - 1) ↔
      ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  let B := D.surfaceMeasure.real univ • szegoKernel D ha a - 1
  constructor
  · intro h
    by_contra hn
    have inj : Function.Injective (LinearMap.mulLeft ℝ B) := by
      intro x y eq
      change B * x = B * y at eq
      by_contra hne
      apply hn
      apply pole_column_ball D hd ha (sub_ne_zero.mpr hne)
      have e : B * (x-y) = 0 := by rw [mul_sub,eq,sub_self]
      unfold B at e
      rw [sub_mul,one_mul,smul_mul_assoc] at e
      exact sub_eq_zero.mp e
    obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj 1
    change B * w = 1 at hw
    exact h (Units.mk B w hw (reverse_inverse hw)).isUnit
  · rintro ⟨R,hr,he⟩
    rw [centre_diagonal D hd.le ha hr he,sub_self]
    exact not_isUnit_zero

end Szego.Geometry
