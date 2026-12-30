import SzegoDomain.BellProfileZeros

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

lemma complex_modulus (u : Cl 1) : modulus u = (‖number u‖^2)^2 := by
  have he : u * barMap 1 u = ‖number u‖^2 • (1:Cl 1) := by
    apply number.injective
    rw [map_mul,number_bar,map_smul,map_one,Complex.real_smul,mul_one,
      Complex.mul_conj',Complex.ofReal_pow]
  have hg : Covariance.grade 1 u = barMap 1 u := by
    have h : regPara 1 (point (number u)) = u := (para_point _).trans (fromC_number u)
    exact (congrArg (Covariance.grade 1) h.symm).trans ((Covariance.grade_para _).trans (congrArg (barMap 1) h))
  have hx : encode 1 (barMap 1 u) = gamma 0 * encode 1 u * gamma 0 := by
    rw [← hg,encode_apply,Covariance.grade_rep];rfl
  have hd : (gamma (d := 2) 0).det * (gamma (d := 2) 0).det = 1 := by
    rw [← det_multiply,gamma_sq]
    exact map_one (LinearMap.det (A := ℝ) (M := Spin 2))
  have hh := congrArg (fun z : Cl 1 => (encode 1 z).det) he
  rw [encode_mul,hx,det_multiply,det_multiply,det_multiply,
    mul_right_comm (gamma (d := 2) 0).det _ (gamma (d := 2) 0).det,hd,one_mul,
    map_smul,show encode 1 1 = 1 from map_one (represent 1)] at hh
  change _ = LinearMap.det (‖number u‖^2 • (1:Module.End ℝ (Spin 2))) at hh
  rw [LinearMap.det_smul,map_one,mul_one,show Module.finrank ℝ (Spin 2) = 4 by
    simp [Spin,Blade]] at hh
  apply (sq_eq_sq₀ (modulus_nonneg _) (by positivity)).mp
  rw [modulus,sq_abs,sq ((encode 1 u).det),hh,← pow_mul (‖number u‖^2) 2 2]

lemma log_profile (hs : ContDiffOn ℝ ∞ H (closure Ω.inner))
    (hh : ∀ z ∈ domain Ω, DifferentiableAt ℂ (H ∘ point) z)
    (hx : x ∈ Ω.inner) (hp : 0 < ‖H x‖^2) :
    solvesLaplace (Real.log ∘ (fun y => ‖H y‖^2)) x := by
  let F := numberL.symm ∘ H
  have hf : ContDiffOn ℝ ∞ F (closure Ω.inner) := numberL.symm.contDiff.comp_contDiffOn hs
  have he : value F = H ∘ point := by
    funext z
    rw [value,Function.comp_apply,Function.comp_apply]
    exact numberL.apply_symm_apply _
  have hu (y : E) (hy : y ∈ Ω.inner) : equation .left F y := by
    apply mono_at hf hy
    rw [he]
    exact hh _ (by rwa [domain,mem_preimage,LinearIsometryEquiv.apply_symm_apply])
  have hm (y : E) : (modulus ∘ F) y = (‖H y‖^2)^2 := by
    rw [Function.comp_apply,complex_modulus,show number (F y) = H y from numberL.apply_symm_apply _]
  have h₀ := log_modulus (Ω := Ω) (f := F)
    (fun _ hy => (hf.contDiffAt (closed_nhds hy)).of_le (by simp)) hu hx
    (by rw [hm];positivity)
  let L₀ : ℝ →L[ℝ] ℝ := (1/2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hv : L₀ ∘ (Real.log ∘ (modulus ∘ F)) = Real.log ∘ (fun y => ‖H y‖^2) := by
    funext y
    rw [Function.comp_apply,Function.comp_apply,hm,Real.log_pow]
    simp [L₀]
  rw [← hv]
  exact solves_map L₀ h₀


end Szego.Geometry.Para.Plane
