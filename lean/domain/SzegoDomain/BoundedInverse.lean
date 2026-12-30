import SzegoDomain.WeightedColumn

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma inverse_pd_norm {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A] {F U : E → A} {x : E}
    (hf : DifferentiableAt ℝ F x) (hu : DifferentiableAt ℝ U x)
    (he : ∀ᶠ y in 𝓝 x, F y * U y = 1) (hi : U x * F x = 1) (v : E) :
    ‖pd v U x‖ ≤ ‖U x‖ * (‖pd v F x‖ * ‖U x‖) := by
  have h : (fun y => F y * U y) =ᶠ[𝓝 x] (fun _ => 1) := he
  have e : pd v (fun y => F y * U y) x = 0 := by rw [pd,h.fderiv_eq];simp
  rw [pd_mul hf hu] at e
  have hh := congrArg (U x * ·) (eq_neg_of_add_eq_zero_right e)
  rw [← mul_assoc (U x) (F x),hi,one_mul,mul_neg] at hh
  rw [hh,norm_neg]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))

lemma inverse_smooth (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    {x : V} (hx : x ∈ D.inner) (hu : IsUnit (szegoKernel D ha x)) :
    ContDiffAt ℝ 2 (Ring.inverse ∘ szegoKernel D ha) x := by
  have h := contDiffAt_ringInverse ℝ (n := 2) hu.unit
  rw [hu.unit_spec] at h
  exact h.comp x ((szego_analytic D ha x hx).contDiffAt)

lemma bounded_slow (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    (hi : ∀ x ∈ D.inner, IsUnit (szegoKernel D ha x))
    {M : ℝ} (hb : ∀ x ∈ D.inner, ‖Ring.inverse (szegoKernel D ha x)‖ ≤ M) :
    SlowColumn D (Ring.inverse ∘ szegoKernel D ha) := by
  obtain ⟨C,hC,h⟩ := kernel_gradient D hd ha
  have hM := (norm_nonneg _).trans (hb a ha)
  let U := Ring.inverse ∘ szegoKernel D ha
  refine ⟨M+M*C*M,by positivity,?_⟩
  intro x p hx hp
  have h1 : ‖U x‖ ≤ M := hb x hx.1
  have hw : ‖x-p‖^(1/2:ℝ) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hp.le (by norm_num)
  constructor
  · refine (mul_le_mul hw h1 (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact le_add_of_nonneg_right (by positivity)
  intro i
  have hs := (szego_interior D (by omega : 0 < d) ha hx.1).1
  have hg : ∀ᶠ y in 𝓝 x, szegoKernel D ha y * U y = 1 :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx.1) fun _ hy => Ring.mul_inverse_cancel _ (hi _ hy)
  have he := inverse_pd_norm (hs.differentiableAt (by simp))
    ((inverse_smooth D ha hx.1 (hi x hx.1)).differentiableAt (by norm_num)) hg
      (Ring.inverse_mul_cancel _ (hi x hx.1)) (axes d i)
  have h2 := he.trans (mul_le_mul h1 (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
    (by positivity) hM)
  apply le_add_of_nonneg_of_le hM
  refine (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ‖x-p‖^(1/2:ℝ))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h x p hx i) (sq_nonneg M)]

theorem bounded_inverse_ball (D : SmoothDomain d) (hd : 2 < d)
    {a : V} (ha : a ∈ D.inner) (hi : ∀ x ∈ D.inner, IsUnit (szegoKernel D ha x))
    (harm : ∀ x ∈ D.inner, lap (axes d) (Ring.inverse ∘ szegoKernel D ha) x = 0)
    {M : ℝ} (hb : ∀ x ∈ D.inner, ‖Ring.inverse (szegoKernel D ha x)‖ ≤ M) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R :=
  slow_column_ball D hd ha one_ne_zero (fun x hx => inverse_smooth D ha hx (hi x hx))
    harm (fun x hx => Ring.mul_inverse_cancel _ (hi x hx)) (bounded_slow D hd.le ha hi hb)

theorem actual_inverse_ball (D : SmoothDomain d) (hd : 2 < d) (hc : IsPreconnected D.inner)
    {a : V} (ha : a ∈ D.inner) (hi : ∀ x ∈ closure D.inner, IsUnit (closedKernel D ha x))
    (hl : ∃ p ∈ D.inner, ∀ᶠ x in 𝓝 p, lap (axes d) (Ring.inverse ∘ szegoKernel D ha) x = 0) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have hu (x) (hx : x ∈ D.inner) : IsUnit (szegoKernel D ha x) := by
    rw [← closed_inner D ha hx]
    exact hi x (subset_closure hx)
  have he : ContinuousOn (Ring.inverse ∘ closedKernel D ha) (closure D.inner) := by
    intro x hx
    have h := contDiffAt_ringInverse ℝ (n := 1) (hi x hx).unit
    rw [(hi x hx).unit_spec] at h
    exact h.continuousAt.comp_continuousWithinAt (closed_continuous D hd.le ha x hx)
  obtain ⟨M,hM⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn he
  apply bounded_inverse_ball D hd ha hu
    (propagate_harmonic_inverse _ hc (szego_analytic D ha) hu hl) (M := M)
  intro x hx
  rw [← closed_inner D ha hx]
  exact hM x (subset_closure hx)

end KS
end Szego.Geometry
