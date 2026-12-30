import Szego.Bridge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego
namespace Geometry

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

/-- The unnormalised radial derivative of the Newton layer at x. -/
def radial (a x y : E) (d : ℕ) : ℝ := ⟪x-a,x-y⟫ / ‖x-y‖^d

def newton (x y : E) (d : ℕ) : ℝ := 1 / ‖x-y‖^(d-2)

variable {Ω : Set E} {a p : E} {R : ℝ}

lemma farthest (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (v : E) (hv : ‖v‖ = 1) :
    ∃ p ∈ frontier Ω, 0 < ‖p-a‖ ∧ ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖ := by
  obtain ⟨p,hp,hmax⟩ := hk.exists_isMaxOn ⟨a,subset_closure ha⟩
    (show ContinuousOn (fun y => ‖y-a‖) (closure Ω) from
      (continuous_id.sub continuous_const).norm.continuousOn)
  have hle : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖ := fun _ hy => hmax hy
  have hpos : 0 < ‖p-a‖ := by
    obtain ⟨ε,he,hb⟩ := Metric.isOpen_iff.mp ho a ha
    have h : ‖(a + (ε/2) • v) - a‖ = ε/2 := by
      rw [add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
    have hm : a + (ε/2) • v ∈ Metric.ball a ε := by
      rw [Metric.mem_ball,dist_eq_norm,h]; linarith
    have := hle _ (subset_closure (hb hm))
    linarith
  refine ⟨p, ?_, hpos, hle⟩
  rw [ho.frontier_eq]
  refine ⟨hp, fun h => ?_⟩
  have hsub : Ω ⊆ Metric.closedBall a ‖p-a‖ := by
    intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hle y (subset_closure hy)
  have hmem := interior_maximal hsub ho h
  rw [interior_closedBall a hpos.ne', Metric.mem_ball, dist_eq_norm] at hmem
  exact (lt_irrefl _) hmem

theorem ball_of_radius (ho : IsOpen Ω) (ha : a ∈ Ω) (hr : 0 < R)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ R)
    (wall : ∀ y ∈ frontier Ω, ‖y-a‖ = R) :
    Ω = Metric.ball a R := by
  have hsub : Ω ⊆ Metric.closedBall a R := by
    intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hmax y (subset_closure hy)
  have hi := interior_maximal hsub ho
  rw [interior_closedBall a hr.ne'] at hi
  refine Set.Subset.antisymm hi ((convex_ball a R).isPreconnected.subset_of_closure_inter_subset
    ho ⟨a,Metric.mem_ball_self hr,ha⟩ ?_)
  rintro y ⟨hc,hb⟩
  by_contra hn
  have hw : y ∈ frontier Ω := by rw [ho.frontier_eq]; exact ⟨hc,hn⟩
  rw [Metric.mem_ball,dist_eq_norm,wall y hw] at hb
  exact (lt_irrefl _) hb

lemma chord_identity (hd : 2 ≤ d) {y : E} (hne : p ≠ y) :
    2 * radial a p y d - newton p y d =
        (‖p-a‖^2 - ‖y-a‖^2) / ‖p-y‖^d := by
  have h : 2 * ⟪p-a,p-y⟫ = ‖p-a‖^2 - ‖y-a‖^2 + ‖p-y‖^2 := by
    have en := norm_sub_sq_real (p-a) (p-y)
    rw [sub_sub_sub_cancel_left] at en
    linarith
  have hp : ‖p-y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have eq : newton p y d = ‖p-y‖^2 / ‖p-y‖^d := by
    unfold newton
    apply (div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)).mpr
    rw [one_mul, ← pow_add, Nat.add_sub_of_le hd]
  rw [eq,radial,← mul_div_assoc, ← sub_div, h]
  ring

variable [MeasurableSpace E] {μ : Measure E}

/-- Equality in the chord comparison forces the entire boundary onto the sphere.
No connectedness assumption on the boundary is needed. -/
theorem ball_of_layer_comparison_ge_two (hd : 2 ≤ d) (ho : IsOpen Ω) (ha : a ∈ Ω)
    (hr : 0 < ‖p-a‖) (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖)
    (supp : WallSupport Ω μ) (hn : Integrable (fun y => newton p y d) μ)
    (hk : Integrable (fun y => radial a p y d) μ)
    (hae : d = 2 → ∀ᵐ y ∂μ, p ≠ y)
    (bound : 2 * (∫ y, radial a p y d ∂μ) ≤ ∫ y, newton p y d ∂μ) :
    Ω = Metric.ball a ‖p-a‖ := by
  let f := fun y => 2 * radial a p y d - newton p y d
  have fn : 0 ≤ᶠ[ae μ] f := by
    have hi : ∀ᵐ y ∂μ, p = y → 2 < d := by
      by_cases he : d = 2
      · exact (hae he).mono fun _ h heq => False.elim (h heq)
      exact Eventually.of_forall fun _ _ => by omega
    filter_upwards [supp.1,hi] with y hy ht
    change 0 ≤ 2 * radial a p y d - newton p y d
    by_cases h : p = y
    · have := ht h; subst y; simp [radial, newton, show d ≠ 0 by omega, show d-2 ≠ 0 by omega]
    rw [chord_identity hd h]
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _)
      (hmax y (frontier_subset_closure hy)) _)) (by positivity)
  have hi : Integrable f μ := (hk.const_mul _).sub hn
  have hf : (∫ y, f y ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae fn)
    unfold f
    rw [integral_sub (hk.const_mul 2) hn, integral_const_mul]
    exact sub_nonpos.mpr bound
  have hzero := (integral_eq_zero_iff_of_nonneg_ae fn hi).mp hf
  let s := {y : E | ‖y-a‖ = ‖p-a‖}
  have hs : ∀ᵐ y ∂μ, y ∈ s := by
    filter_upwards [hzero] with y hy
    by_cases h : p = y
    · exact congrArg (fun x => ‖x-a‖) h.symm
    change 2 * radial a p y d - newton p y d = 0 at hy
    rw [chord_identity hd h] at hy
    have hsq := (div_eq_zero_iff.mp hy).resolve_right
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))
    change ‖y-a‖ = ‖p-a‖
    nlinarith [norm_nonneg (y-a)]
  have hcl : IsClosed s := isClosed_eq (continuous_id.sub continuous_const).norm continuous_const
  exact ball_of_radius ho ha hr hmax fun _ hy =>
    closure_minimal Set.inter_subset_left hcl (supp.2 s hs hy)

theorem ball_of_layer_comparison (hd : 2 < d) (ho : IsOpen Ω) (ha : a ∈ Ω)
    (hr : 0 < ‖p-a‖) (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖)
    (supp : WallSupport Ω μ) (hn : Integrable (fun y => newton p y d) μ)
    (hk : Integrable (fun y => radial a p y d) μ)
    (bound : 2 * (∫ y, radial a p y d ∂μ) ≤ ∫ y, newton p y d ∂μ) :
    Ω = Metric.ball a ‖p-a‖ :=
  ball_of_layer_comparison_ge_two hd.le ho ha hr hmax supp hn hk (by omega) bound

end Geometry
end Szego
