import SzegoDomain.FlatEquivalence

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {f w : Space d → ℝ}

def concaveWeight (D : SmoothDomain d) (C : ℝ) (x : V) :=
  D.ρ x - (C/2)*(D.ρ x)^2

def concaveForm (D : SmoothDomain d) (C : ℝ) (x : V) :=
  (1-C*D.ρ x) • fderiv ℝ D.ρ x

lemma weight_diff (D : SmoothDomain d) (C : ℝ) (x : V) :
    fderiv ℝ (concaveWeight D C) x = concaveForm D C x := by
  have h := (D.differentiable x).hasFDerivAt
  unfold concaveWeight
  rw [(h.fun_sub ((h.pow 2).const_mul (C/2))).fderiv]
  ext v : 1
  simp [concaveForm]
  ring

lemma concave_reg (D : SmoothDomain d) (C : ℝ) : ContDiff ℝ 1 (concaveForm D C) := by
  have hc : ContDiff ℝ 1 (fun x => 1-C*D.ρ x) :=
    contDiff_const.sub (contDiff_const.mul (D.contDiff.of_le (by simp)))
  exact hc.smul (D.contDiff.fderiv_right (by simp))

lemma concave_div (D : SmoothDomain d) (C : ℝ) (x : V) :
    ballDiv (concaveForm D C) x =
      (1-C*D.ρ x)*ballDiv (fderiv ℝ D.ρ) x - C*‖gradient D.ρ x‖^2 := by
  have hi : HasFDerivAt (fun y => 1-C*D.ρ y) ((-C) • fderiv ℝ D.ρ x) x := by
    simpa only [zero_sub,neg_smul] using
      (hasFDerivAt_const (1:ℝ) x).fun_sub ((D.differentiable x).hasFDerivAt.const_mul C)
  have hg := (D.contDiff.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).differentiable (by simp) x
  unfold concaveForm
  rw [div_scaled hi.differentiableAt hg,sub_eq_add_neg _ (C*‖gradient D.ρ x‖^2),← neg_mul C (‖gradient D.ρ x‖^2)]
  congr 1
  unfold crossTerm
  rw [hi.fderiv,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_apply,smul_eq_mul,D.fderiv_apply,axes,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right]
  simp
  ring

lemma strict_barrier (D : SmoothDomain d) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.boundary, ballDiv (concaveForm D C) y < 0 := by
  obtain ⟨r,hr,_,c,hc,hg⟩ := D.exists_collar
  have hs : ContDiff ℝ 1 (fderiv ℝ D.ρ) := D.contDiff.fderiv_right (by simp)
  have hcont : Continuous (ballDiv (fderiv ℝ D.ρ)) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_div hs.contDiffAt
  obtain ⟨B,hB⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hcont.continuousOn
  let C := (|B|+1)/c^2
  have hC : 0 < C := by unfold C;positivity
  refine ⟨C,hC,fun y hy => ?_⟩
  rw [concave_div,show D.ρ y = 0 from hy,mul_zero,sub_zero,one_mul,sub_neg]
  have h1 := hg y (by rw [show D.ρ y = 0 from hy,abs_zero];exact hr.le)
  have h2 := hB y hy
  rw [Real.norm_eq_abs] at h2
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le h1 2) hC.le)
  unfold C
  rw [div_mul_cancel₀ _ (by positivity)]
  exact ((le_abs_self _).trans (h2.trans (le_abs_self _))).trans_lt (lt_add_one _)

lemma scalar_green (l : Level D P t) (hf : ∀ y ∈ D.inner, solvesLaplace f y) (C : ℝ) :
    (∫ y in P.inner, f y * ballDiv (concaveForm D C) y) =
      ∫ y, f y * concaveForm D C y (P.normal y) ∂P.surfaceMeasure := by
  let A := concaveForm D C
  let w := fun y => concaveWeight D C y - ((-t)-(C/2)*(-t)^2)
  let J := fun y => f y • A y - w y • fderiv ℝ f y
  have hw : ContDiff ℝ 1 w :=
    ((D.contDiff.of_le (by simp)).sub (contDiff_const.mul
      ((D.contDiff.of_le (by simp)).pow 2))).sub contDiff_const
  have hJ (y) (hy : y ∈ closure P.inner) : ContDiffAt ℝ 1 J y := by
    have hs := (hf _ (l.inside hy)).1
    exact ((hs.of_le (by norm_num)).smul (concave_reg D C).contDiffAt).sub
      (hw.contDiffAt.smul (hs.fderiv_right (by norm_num)))
  have he : EqOn (ballDiv J) (fun y => f y * ballDiv A y) P.inner := by
    intro y hy
    obtain ⟨hs,hh⟩ := hf y (l.inside (subset_closure hy))
    have h₁ := hs.differentiableAt (by norm_num)
    have h₂ := (concave_reg D C).differentiable (by simp) y
    have h₃ := hw.differentiable (by simp) y
    have h₄ := (hs.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
    have heq : ballDiv J y = ballDiv (fun z => f z • A z) y -
        ballDiv (fun z => w z • fderiv ℝ f z) y := by
      have hu := h₁.hasFDerivAt.fun_smul h₂.hasFDerivAt
      have hv := h₃.hasFDerivAt.fun_smul h₄.hasFDerivAt
      unfold ballDiv J A
      rw [← Finset.sum_sub_distrib,(hu.fun_sub hv).fderiv,hu.fderiv,hv.fderiv]
      rfl
    have hm : crossTerm (fderiv ℝ w) (fderiv ℝ f) y = crossTerm (fderiv ℝ f) A y := by
      have h : fderiv ℝ w y = A y := by
        unfold w
        rw [fderiv_sub_const,weight_diff]
      unfold crossTerm
      rw [h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [heq,div_scaled h₁ h₂,div_scaled h₃ h₄,lap_div hs,hh,mul_zero,zero_add,hm,
      add_sub_cancel_right]
  refine Eq.trans (setIntegral_congr_fun P.isOpen_inner.measurableSet he.symm)
    ((domain_divergence P hJ).trans ?_)
  apply integral_congr_ae
  filter_upwards [P.ae_mem_boundary] with y hy
  have hz : w y = 0 := by unfold w concaveWeight;rw [l.wall hy,sub_self]
  unfold J A
  rw [hz,zero_smul,sub_zero,smul_apply,smul_eq_mul]

end KS
end Szego.Geometry
