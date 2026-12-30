import SzegoDomain.CayleyGeometry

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

/-- Every point in the positive half-space lies in a bounded round domain
preserved by paravector inversion, disjoint from the pole on its closure. -/
theorem stable_ball (hx : 0 < x 0) :
    ∃ Q : SmoothDomain (n+1), x ∈ Q.inner ∧ 0 ∉ closure Q.inner ∧
      BijOn inversion Q.inner Q.inner ∧ MapsTo inversion Q.boundary Q.boundary := by
  let b := (‖x‖^2+1) / x 0 + 2
  have hb : 1 < b := by
    have h : 0 < (‖x‖^2+1) / x 0 := by positivity
    unfold b; linarith
  have hr : 0 < Real.sqrt (b^2-1) := Real.sqrt_pos.2 (by nlinarith)
  let Q := roundDomain (b • north n) (Real.sqrt (b^2-1)) hr
  have he (y : W) : Q.ρ y = ‖y‖^2 - 2*b*y 0 + 1 := by
    change ‖y-b • north n‖^2 - Real.sqrt (b^2-1)^2 = _
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,north_inner,norm_smul,
      north_unit,Real.norm_of_nonneg (by linarith : 0 ≤ b),Real.sq_sqrt (by nlinarith)]
    ring
  have hi : x ∈ Q.inner := by
    change Q.ρ x < 0
    rw [he]
    have hw : b * x 0 = ‖x‖^2 + 1 + 2 * x 0 := by
      unfold b;rw [add_mul,div_mul_cancel₀ _ hx.ne']
    nlinarith [sq_nonneg ‖x‖]
  have hz : 0 ∉ closure Q.inner := by
    rw [Q.closure_inner]
    change ¬ Q.ρ 0 ≤ 0
    simp [he]
  have hm : MapsTo inversion Q.inner Q.inner := by
    intro y hy
    have hn : y ≠ 0 := fun e => hz (e ▸ subset_closure hy)
    have hp := norm_pos_iff.mpr hn
    change Q.ρ y < 0 at hy
    change Q.ρ (inversion y) < 0
    have hh : Q.ρ (inversion y) = (‖y‖^2)⁻¹ * Q.ρ y := by
      rw [he,inversion_length hn,inv_time,he]
      field_simp
      <;> ring
    rw [hh]
    exact mul_neg_of_pos_of_neg (by positivity) hy
  have hv : Function.Involutive (inversion (n := n)) := inversion_involution
  have hu : BijOn inversion Q.inner Q.inner :=
    ⟨hm,hv.injective.injOn,fun y hy => ⟨_,hm hy,hv y⟩⟩
  exact ⟨Q,hi,hz,hu,involution_wall hv (inversion_smooth hz) hu.image_eq⟩

def kelvinL (f : W → Cl n) (x : W) := invFactor x * f (inversion x)
def kelvinR (f : W → Cl n) (x : W) := f (inversion x) * -invFactor x

theorem kelvin_chain (hx : 0 < x 0) (hf : DifferentiableAt ℝ f (inversion x)) :
    DL (kelvinL f) x = (‖x‖^2)⁻¹ • (barMap n (-invFactor x) * DL f (inversion x)) ∧
    DR (kelvinR f) x = (‖x‖^2)⁻¹ • (DR f (inversion x) * barMap n (invFactor x)) := by
  obtain ⟨Q,hi,hz,hu,hw⟩ := stable_ball hx
  let q := inversionWeights Q Q hz hu hw
  exact ⟨left_chain q hi (f := f) hf,right_chain q hi (f := f) hf⟩


end Half
end Covariance
end Para
end Szego.Geometry
