import SzegoDomain.Layer
import ClassicalAnalysis.SmoothDomain.WeaklySingularContinuity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

/-- Only the boundary values of this Lipschitz extension will be prescribed. -/
lemma extend_density [FiniteDimensional ℝ A] (D : SmoothDomain d) (X : V →L[ℝ] A)
    {F : V → A} (hf : ∀ y ∈ D.boundary, ContDiffAt ℝ 1 F y) :
    ∃ (H : V → A) (L : NNReal), LipschitzWith L H ∧
      ∀ y ∈ D.boundary, H y = X (D.normal y) * F y := by
  obtain ⟨U,ho,hs,_,hn,_⟩ := D.exists_unit_extension
  have h : LocallyLipschitzOn D.boundary (fun y => X (D.normal y) * F y) := by
    intro y hy
    have hn' : ContDiffAt ℝ 1 D.normal y :=
      (hn.contDiffAt (ho.mem_nhds (hs hy))).of_le (by simp)
    obtain ⟨K,t,ht,hK⟩ := ((X.contDiff.contDiffAt.comp y hn').mul (hf y hy)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith_of_compact D.isCompact_boundary
  obtain ⟨H,hL,hH⟩ := hK.extend_finite_dimension
  exact ⟨H,_,hL,fun y hy => (hH hy).symm⟩

def remainderKernel (D : SmoothDomain d) (X : V →L[ℝ] A) (H : V → A) (x y : V) :=
  cauchy X d x y * X (D.normal y) * (H y - H x)

theorem regularized_continuous (D : SmoothDomain d) (hd : 2 ≤ d) (X : V →L[ℝ] A)
    {H : V → A} {L : NNReal} (hL : LipschitzWith L H) :
    (∀ x, Integrable (remainderKernel D X H x) D.surfaceMeasure) ∧
      Continuous (fun x => ∫ y, remainderKernel D X H x y ∂D.surfaceMeasure) := by
  have ha : ((d-2 : ℕ) : ℝ) < (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]
    push_cast
    linarith
  apply D.integrable_and_continuous_integral_of_weaklySingular hd
    (C := ‖X‖ * ‖X‖ * L) _ (by positivity) ha
  · intro x y hy hn _
    have hν := X.le_opNorm (D.normal y)
    rw [D.norm_normal_of_mem_boundary hy, mul_one] at hν
    have hH := hL.norm_sub_le y x
    have hK : ‖cauchy X d x y‖ ≤ (‖y-x‖ ^ d)⁻¹ * (‖X‖ * ‖y-x‖) := by
      rw [cauchy,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (X.le_opNorm _) (by positivity)
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
    rw [remainderKernel, norm_sub_rev x y, Real.rpow_neg hpos.le, Real.rpow_natCast]
    refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) hH (norm_nonneg _)
      (by positivity)).trans ?_)
    calc
      _ ≤ (‖y-x‖ ^ d)⁻¹ * (‖X‖ * ‖y-x‖) * ‖X‖ * (↑L * ‖y-x‖) := by gcongr
      _ = _ := by
        rw [show ‖y-x‖^d = ‖y-x‖^(d-2)*‖y-x‖^2 by rw [←pow_add,Nat.sub_add_cancel hd]]
        field_simp
  · let W : Set (V × V) := {q | q.1 ≠ q.2 ∧ q.2 ∈ D.boundary}
    have hk : ContinuousOn (kernelPair X) W :=
      fun _ hp => (kernelPair_smooth X hp.1).continuousAt.continuousWithinAt
    have hn : ContinuousOn (fun q : V × V => D.normal q.2) W :=
      D.continuousOn_normal.comp continuous_snd.continuousOn fun _ hp =>
        D.gradient_ne_zero _ hp.2
    exact (hk.mul (X.continuous.comp_continuousOn hn)).mul
      ((hL.continuous.comp continuous_snd).sub (hL.continuous.comp continuous_fst)).continuousOn

end Szego.Geometry
