import Szego.NormalLimit

/-! Construction of the tangent balls from the Taylor bound for a defining
function. The constants are uniform in the boundary point. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {Ω : Set E} {ν : E → E} {c L r : ℝ} {p y u : E}

lemma tangent_offset (hr : 0 < r) (hu : ‖u‖ = 1)
    (hy : y ∈ Metric.ball (p+r • u) r) :
    ‖y-p‖ < 2*r ∧ ‖y-p‖^2 < 2*r*⟪u,y-p⟫ := by
  rw [Metric.mem_ball,dist_eq_norm,← sub_sub] at hy
  have hn : ‖r • u‖ = r := by rw [norm_smul,hu,Real.norm_eq_abs,abs_of_pos hr,mul_one]
  have hb := norm_add_le (y-p-r • u) (r • u)
  rw [sub_add_cancel,hn] at hb
  have h := pow_lt_pow_left₀ hy (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [norm_sub_sq_real, hn, real_inner_smul_right,real_inner_comm] at h
  constructor <;> linarith

theorem tangent_positive (hr : 0 < r) (hr1 : 2*r ≤ 1) (hu : ‖u‖ = 1)
    (hL : 0 < L) (hsmall : 2*r*L ≤ c)
    {ρ : E → ℝ} (ht : ∀ z, ‖z-p‖ ≤ 1 → |ρ z - c * ⟪u,z-p⟫| ≤ L*‖z-p‖^2)
    (hy : y ∈ Metric.ball (p+r • u) r) : 0 < ρ y := by
  obtain ⟨hb,he⟩ := tangent_offset hr hu hy
  have hdir : 0 < ⟪u,y-p⟫ := pos_of_mul_pos_right ((sq_nonneg _).trans_lt he) (by positivity)
  have hlo := (abs_le.mp (ht y (hb.le.trans hr1))).1
  have h₁ := mul_lt_mul_of_pos_left he hL
  have h₂ := mul_le_mul_of_nonneg_right hsmall hdir.le
  linarith

theorem rolling_of_taylor (ρ m : E → ℝ)
    (hneg : ∀ y, ρ y < 0 → y ∈ Ω)
    (hpos : ∀ y, 0 < ρ y → y ∉ closure Ω)
    (hunit : ∀ p ∈ frontier Ω, ‖ν p‖ = 1)
    (hc : 0 < c) (hm : ∀ p ∈ frontier Ω, c ≤ m p)
    (hL : 0 < L)
    (ht : ∀ p ∈ frontier Ω, ∀ y, ‖y-p‖ ≤ 1 →
       |ρ y - m p * ⟪ν p,y-p⟫| ≤ L*‖y-p‖^2) :
    ∃ r, Rolling Ω ν r := by
  let r := min (1/2) (c/(2*L))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr1 : 2*r ≤ 1 := by
    have h : r ≤ 1/2 := min_le_left _ _
    linarith
  have hsmall (p) (hp : p ∈ frontier Ω) : 2*r*L ≤ m p := by
    have h : r ≤ c/(2*L) := min_le_right _ _
    have he := (le_div_iff₀ (by positivity : 0 < 2*L)).mp h
    linarith [hm p hp]
  refine ⟨r,hr,hunit,?_,?_⟩
  · intro p hp y hy
    have h' : 0 < -ρ y := by
      apply tangent_positive (p := p) (u := -ν p) (ρ := fun z => -ρ z)
        hr hr1 (by rw [norm_neg,hunit p hp]) hL (hsmall p hp)
      · intro z hz
        rw [inner_neg_left,mul_neg,show -ρ z - -(m p * ⟪ν p,z-p⟫) =
          -(ρ z - m p * ⟪ν p,z-p⟫) by ring,abs_neg]
        exact ht p hp z hz
      · simpa only [smul_neg,sub_eq_add_neg] using hy
    exact hneg _ (neg_pos.mp h')
  · intro p hp y hy
    exact hpos _ (tangent_positive hr hr1 (hunit p hp) hL (hsmall p hp) (ht p hp) hy)

variable [MeasurableSpace E] {μ : Measure E}

omit [InnerProductSpace ℝ E] in
/-- Lower area bound on small boundary balls gives full relative support. -/
theorem support_of_ball_mass (hc : ∀ᵐ y ∂μ, y ∈ frontier Ω)
    (h : ∀ p ∈ frontier Ω, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball p r)) :
    WallSupport Ω μ := by
  refine ⟨hc,?_⟩
  intro S hs p hp
  rw [Metric.mem_closure_iff]
  intro r hr
  by_contra hn
  have he : ∀ᵐ y ∂μ, y ∉ Metric.ball p r := by
    filter_upwards [hc,hs] with y hy hS
    intro hb
    exact hn ⟨y,⟨hS,hy⟩,by rw [dist_comm]; exact Metric.mem_ball.mp hb⟩
  exact (h p hp r hr).ne' (by simpa [Metric.ball] using ae_iff.mp he)

end Szego.Geometry
