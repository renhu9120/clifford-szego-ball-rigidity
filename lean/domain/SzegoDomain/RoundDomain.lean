import SzegoDomain.HalfFlux

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

def radialDef (a : V) (r : ℝ) (x : V) := ‖x-a‖^2 - r^2

lemma radial_smooth (a : V) (r : ℝ) : ContDiff ℝ ∞ (radialDef a r) :=
  ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const

lemma radial_grad (a : V) (r : ℝ) (x : V) :
    gradient (radialDef a r) x = (2:ℝ) • (x-a) := by
  apply ext_inner_right ℝ
  intro v
  have hh := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq).sub_const (r^2)
  rw [inner_gradient_left,real_inner_smul_left]
  unfold radialDef
  simp only [id_eq] at hh
  rw [hh.fderiv]
  simp only [add_apply,innerSL_apply_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,two_smul,two_mul]

def roundDomain (a : V) (r : ℝ) (hr : 0 < r) : SmoothDomain d where
  ρ := radialDef a r
  contDiff := radial_smooth a r
  isCompact_le_one := by
    have hc : IsClosed {x | radialDef a r x ≤ 1} :=
      isClosed_le (radial_smooth a r).continuous continuous_const
    apply (isCompact_closedBall a (r+1)).of_isClosed_subset hc
    intro x hx
    change ‖x-a‖^2 - r^2 ≤ 1 at hx
    rw [mem_closedBall,dist_eq_norm]; nlinarith
  gradient_ne_zero x hx := by
    change ‖x-a‖^2 - r^2 = 0 at hx
    rw [radial_grad]
    exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by nlinarith))
  exists_neg := ⟨a,by simp [radialDef,sq_pos_of_pos hr]⟩

lemma round_inner (a : V) {r : ℝ} (hr : 0 < r) :
    (roundDomain a r hr).inner = ball a r := by
  ext x
  change ‖x-a‖^2 - r^2 < 0 ↔ dist x a < r
  rw [dist_eq_norm,sub_neg,sq_lt_sq₀ (norm_nonneg _) hr.le]

lemma round_wall (a : V) {r : ℝ} (hr : 0 < r) :
    (roundDomain a r hr).boundary = sphere a r := by
  ext x
  change ‖x-a‖^2 - r^2 = 0 ↔ dist x a = r
  rw [dist_eq_norm,sub_eq_zero,sq_eq_sq₀ (norm_nonneg _) hr.le]

lemma round_normal {a y : V} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ (roundDomain a r hr).boundary) :
    (roundDomain a r hr).normal y = r⁻¹ • (y-a) := by
  rw [round_wall,mem_sphere,dist_eq_norm] at hy
  change ‖gradient (radialDef a r) y‖⁻¹ • gradient (radialDef a r) y = _
  rw [radial_grad,norm_smul,Real.norm_of_nonneg (by norm_num),hy,smul_smul,
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by norm_num),mul_one]


end Half
end Covariance
end Para
end Szego.Geometry
