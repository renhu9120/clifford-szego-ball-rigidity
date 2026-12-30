import SzegoDomain.HardyMaximum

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

lemma trace_distance (u : Ops d) (m : ℝ) :
    ‖m • flatten d u - flatten d 1‖^2 =
      m^2 * Model.tr d (u * Model.trans d u) + Model.tr d 1 - 2 * (m * Model.tr d u) := by
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,frobenius,frobenius,frobenius,
    trace_cycle (Model.trans d u) u,transpose_one,mul_one,mul_one,trace_transpose]
  ring

theorem constant_norm_ball_ge_two (D : SmoothDomain d) (hd : 2 ≤ d)
    {a : V} (ha : a ∈ D.inner) (A : ℝ)
    (he : ∀ᵐ y ∂D.surfaceMeasure, Model.tr d ((szegoTrace D ha).val y *
      Model.trans d ((szegoTrace D ha).val y)) = A) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  let k := (szegoTrace D ha).val
  let M := D.surfaceMeasure.real univ
  let N := Model.tr d 1
  let b := (M^2*A+N)/2
  let l := M • Model.tr d
  have hm : 0 ≤ M := measureReal_nonneg
  have eq : ∀ᵐ y ∂D.surfaceMeasure,
      ‖M • flatten d (k y) - flatten d 1‖^2 = 2*(b-l (k y)) := by
    filter_upwards [he] with y hy
    rw [trace_distance,show Model.tr d (k y * Model.trans d (k y)) = A from hy]
    change M^2*A+N - 2*(M*Model.tr d (k y)) = 2*((M^2*A+N)/2-M*Model.tr d (k y))
    ring
  have hb : ∀ᵐ y ∂D.surfaceMeasure, l (k y) ≤ b := by
    filter_upwards [eq] with y hy
    linarith [sq_nonneg ‖M • flatten d (k y) - flatten d 1‖]
  have high : l (szegoKernel D ha a) ≤ b :=
    hardy_maximum D (by omega) l b (szegoTrace D ha) hb a ha
  have hdiag : Model.tr d (szegoKernel D ha a) = M*A := by
    rw [← szego_diagonal D ha,← (Model.tr d).integral_comp_comm (inner_integrable D k k)]
    have ht : (fun y => Model.tr d (Model.trans d (k y) * k y)) =ᶠ[ae D.surfaceMeasure]
        fun _ => A := he.mono fun y hy => (trace_cycle _ _).trans hy
    rw [integral_congr_ae ht,integral_const,smul_eq_mul]
  change M * Model.tr d (szegoKernel D ha a) ≤ (M^2*A+N)/2 at high
  rw [hdiag] at high
  have hle : b ≤ N := by unfold b;linarith
  obtain ⟨hi,h1⟩ := trace_mass D (by omega) ha
  have hl : Integrable (fun y => l (k y)) D.surfaceMeasure := l.integrable_comp hi
  have h0 : (∫ y, b-l (k y) ∂D.surfaceMeasure) ≤ 0 := by
    rw [integral_sub (integrable_const b) hl,integral_const,l.integral_comp_comm hi,h1]
    change M*b - M*N ≤ 0
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left hle hm)
  have hpos : 0 ≤ᵐ[D.surfaceMeasure] (fun y => b-l (k y)) :=
    hb.mono fun _ hy => sub_nonneg.mpr hy
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpos ((integrable_const b).sub hl)).mp
    (le_antisymm h0 (integral_nonneg_of_ae hpos))
  have hk : ∀ᵐ y ∂D.surfaceMeasure, M • k y = 1 := by
    filter_upwards [eq,hz] with y hy hv
    change b-l (k y) = 0 at hv
    rw [hv,mul_zero] at hy
    have ht := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy))
    have h := congrArg (assemble d) ht
    rwa [map_smul,assemble_flatten,assemble_flatten] at h
  have hM : M ≠ 0 := by
    intro h
    have hmass := trace_mass D (by omega) ha
    have he : D.surfaceMeasure = 0 :=
      Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h)
    have hh := congrArg (fun μ : Measure V => ∫ y, k y ∂μ) he
    change (∫ y, (szegoTrace D ha).val y ∂D.surfaceMeasure) = ∫ y, k y ∂(0 : Measure V) at hh
    rw [hmass.2,integral_zero_measure] at hh
    exact one_ne_zero hh
  apply trace_column_ball_ge_two D hd ha (q := 1) one_ne_zero (c := M⁻¹ • 1)
  filter_upwards [hk] with y hy
  rw [mul_one]
  exact (inv_smul_smul₀ hM (k y)).symm.trans (congrArg (M⁻¹ • ·) hy)

theorem constant_norm_ball (D : SmoothDomain d) (hd : 2 < d)
    {a : V} (ha : a ∈ D.inner) (A : ℝ)
    (he : ∀ᵐ y ∂D.surfaceMeasure, Model.tr d ((szegoTrace D ha).val y *
      Model.trans d ((szegoTrace D ha).val y)) = A) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R :=
  constant_norm_ball_ge_two D hd.le ha A he

theorem unweighted_iff (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    Unweighted D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  constructor
  · intro h
    obtain ⟨Q,hQ⟩ := constant_weight D hn hc h
    exact constant_norm_ball D (by omega) ha (Model.tr _ Q)
      (hQ.mono fun _ hy => congrArg (Model.tr _) hy)
  · rintro ⟨R,hr,he⟩
    exact centre_unweighted D (by omega) ha hr he

end Para
end Szego.Geometry
