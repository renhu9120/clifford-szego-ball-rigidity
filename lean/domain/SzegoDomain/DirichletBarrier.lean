import SzegoDomain.ConeGradient

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {f : Space d → ℝ} {r : ℝ}

def energyFlux (D : SmoothDomain d) (δ : ℝ) (f : V → ℝ) (y : V) :=
  (f y*f y) • barrierForm D δ y - (barrier D δ y - δ^3) • fderiv ℝ (fun z => f z*f z) y

lemma energyFlux_reg (D : SmoothDomain d) (δ : ℝ) {x : V} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (energyFlux D δ f) x :=
  (((hf.mul hf).of_le (by norm_num)).smul (form_smooth D δ).contDiffAt).sub
    (((barrier_smooth D δ).contDiffAt.sub contDiffAt_const).smul
      ((hf.mul hf).fderiv_right (by norm_num)))

lemma green_lower (D : SmoothDomain d) {δ : ℝ} (hδ : 0 < δ)
    {y : V} (hy : y ∈ D.inner) (hs : ContDiffAt ℝ 2 f y) (hh : 0 ≤ lap (axes d) f y) :
    f y * ballDiv (barrierForm D δ) y ≤
      ballDiv (fun z => f z • barrierForm D δ z -
        (barrier D δ z - δ^3) • fderiv ℝ f z) y := by
    let A := barrierForm D δ
    let w := fun z => barrier D δ z - δ^3
    let J := fun z => f z • A z - w z • fderiv ℝ f z
    have hw : ContDiff ℝ 1 w := (barrier_smooth D δ).sub contDiff_const
    change f y * ballDiv A y ≤ ballDiv J y
    have h₁ := hs.differentiableAt (by norm_num)
    have h₂ := (form_smooth D δ).differentiable (by simp) y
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
        rw [fderiv_sub_const,(barrier_deriv D δ y).fderiv]
      unfold crossTerm
      rw [h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [heq,div_scaled h₁ h₂,div_scaled h₃ h₄,lap_div hs,hm]
    have hn : w y ≤ 0 := sub_nonpos.mpr (pow_le_pow_left₀ (le_max_right _ _)
      (max_le (by linarith [show D.ρ y < 0 from hy]) hδ.le) 3)
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hh]

lemma energyFlux_lower (D : SmoothDomain d) {δ : ℝ} (hδ : 0 < δ)
    {y : V} (hy : y ∈ D.inner) (hf : solvesLaplace f y) :
    f y^2 * ballDiv (barrierForm D δ) y ≤ ballDiv (energyFlux D δ f) y := by
  have hh : 0 ≤ lap (axes d) (fun z => f z * f z) y := by
    rw [lap_mul hf.1 hf.1,hf.2,zero_mul,mul_zero,zero_add,zero_add,smul_eq_mul]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rw [sq]
  exact green_lower D hδ hy (hf.1.mul hf.1) hh

lemma energyFlux_value (D : SmoothDomain d) (δ : ℝ) {y : V} (hf : solvesLaplace f y) (v : V) :
    energyFlux D δ f y v =
      (f y * f y)*barrierForm D δ y v -
      (barrier D δ y-δ^3)*(2*f y*pd v f y) := by
  have h := hf.1.differentiableAt (by norm_num)
  rw [energyFlux,sub_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    show fderiv ℝ (fun z => f z * f z) y v = _ from pd_mul h h v]
  ring

end Szego.Geometry.NT
