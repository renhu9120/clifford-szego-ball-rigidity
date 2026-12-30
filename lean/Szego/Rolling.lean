import Szego.Flux

/-! Uniform two-sided tangent balls imply the geometric estimates used in
the constant-density Cauchy argument. No assumption on connectedness
or on the number of components of the boundary is needed. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {Ω : Set E} {ν : E → E} {r : ℝ} {p y : E}

structure Rolling (Ω : Set E) (ν : E → E) (r : ℝ) : Prop where
  pos : 0 < r
  unit : ∀ p ∈ frontier Ω, ‖ν p‖ = 1
  inner_ball : ∀ p ∈ frontier Ω, Metric.ball (p - r • ν p) r ⊆ Ω
  outer_ball : ∀ p ∈ frontier Ω, Metric.ball (p + r • ν p) r ⊆ (closure Ω)ᶜ

namespace Rolling

lemma sep (s : Rolling Ω ν r) (hp : p ∈ frontier Ω) (hy : y ∈ frontier Ω) :
    2*r ≤ ‖(p-y) - r • (ν p + ν y)‖ := by
  have h : Disjoint (Metric.ball (p - r • ν p) r) (Metric.ball (y + r • ν y) r) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => s.outer_ball y hy h₂
      (subset_closure (s.inner_ball p hp h₁))
  have he := (disjoint_ball_ball_iff s.pos s.pos).mp h
  rw [dist_eq_norm, show (p - r • ν p) - (y + r • ν y) =
    (p-y) - r • (ν p + ν y) by rw [smul_add]; abel] at he
  rwa [two_mul]

theorem normal_lip (s : Rolling Ω ν r) (hp : p ∈ frontier Ω) (hy : y ∈ frontier Ω) :
    ‖ν p - ν y‖ ≤ r⁻¹ * ‖p-y‖ := by
  have hr := s.pos
  have h₁ := s.sep hp hy
  have h₂ := s.sep hy hp
  rw [← norm_neg, neg_sub, add_comm (ν y) (ν p),
    show r • (ν p + ν y) - (y-p) = (p-y) + r • (ν p + ν y) by abel] at h₂
  have h := add_le_add (pow_le_pow_left₀ (by positivity) h₁ 2)
    (pow_le_pow_left₀ (by positivity) h₂ 2)
  rw [norm_sub_sq_real, norm_add_sq_real (p-y), norm_smul, Real.norm_eq_abs,
      abs_of_pos hr,mul_pow r,norm_add_sq_real,s.unit p hp,s.unit y hy] at h
  rw [← div_eq_inv_mul, le_div_iff₀ hr]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,norm_sub_sq_real,s.unit p hp,s.unit y hy]
  linarith

theorem normal_cont (s : Rolling Ω ν r) : ContinuousOn ν (frontier Ω) := by
  apply LipschitzOnWith.continuousOn (K := ⟨r⁻¹, inv_nonneg.mpr s.pos.le⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [dist_eq_norm,dist_eq_norm]
  exact s.normal_lip hz hw

theorem normal_direction (s : Rolling Ω ν r) (hp : p ∈ frontier Ω)
    (w : E) (hw : w ≠ 0) (support : ∀ y ∈ closure Ω, ⟪w,y-p⟫ ≤ 0) :
    w = ‖w‖ • ν p := by
  have hr := s.pos
  have hw' := norm_pos_iff.mpr hw
  let c := p - r • ν p
  have hball : Metric.closedBall c r ⊆ closure Ω := by
    rw [← closure_ball c hr.ne']
    exact closure_mono (s.inner_ball p hp)
  have hm : c + (r / ‖w‖) • w ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
        Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hw'.ne']
  have h := support _ (hball hm)
  rw [show c + (r / ‖w‖) • w - p = (r/‖w‖) • w - r • ν p by unfold c; abel,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show (r / ‖w‖) * ‖w‖^2 = r * ‖w‖ by field_simp] at h
  have he : ‖w‖ ≤ ⟪w,ν p⟫ := le_of_mul_le_mul_left (sub_nonpos.mp h) hr
  have he' := (le_abs_self _).trans (abs_real_inner_le_norm w (ν p))
  rw [s.unit p hp, mul_one] at he'
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff.mp)
  rw [norm_sub_sq_real,real_inner_smul_right,le_antisymm he' he,norm_smul,
      Real.norm_eq_abs,abs_of_pos hw',s.unit p hp]
  ring

theorem chord (s : Rolling Ω ν r) (ho : IsOpen Ω)
    (hp : p ∈ frontier Ω) (hy : y ∈ frontier Ω) :
    |⟪ν p,y-p⟫| ≤ (2*r)⁻¹ * ‖y-p‖^2 := by
  have hr := s.pos
  have hy' := hy
  rw [ho.frontier_eq] at hy'
  have h₁ : r ≤ dist y (p-r • ν p) :=
    le_of_not_gt fun h => hy'.2 (s.inner_ball p hp h)
  have h₂ : r ≤ dist y (p+r • ν p) :=
    le_of_not_gt fun h => s.outer_ball p hp h hy'.1
  have h := pow_le_pow_left₀ hr.le h₁ 2
  have k := pow_le_pow_left₀ hr.le h₂ 2
  rw [dist_eq_norm, show y - (p-r • ν p) = (y-p)+r • ν p by abel,norm_add_sq_real,
    real_inner_smul_right,real_inner_comm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,s.unit p hp] at h
  rw [dist_eq_norm,← sub_sub,norm_sub_sq_real,
    real_inner_smul_right,real_inner_comm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,s.unit p hp] at k
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  cases le_total 0 ⟪ν p,y-p⟫ with
  | inl hpos => rw [abs_of_nonneg hpos]; linarith
  | inr hneg => rw [abs_of_nonpos hneg]; linarith

end Rolling
end Szego.Geometry
