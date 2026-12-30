import SzegoDomain.CollarHessian

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

def lapValue (A : Ops d) (B : Fin d → Ops d) :=
  (2:ℝ) • (Ring.inverse A * defect A B * Ring.inverse A)

lemma lap_formula (hf : solvesLaplace F x) (hu : IsUnit (F x)) :
    lap (axes d) (Ring.inverse ∘ F) x = lapValue (F x) (jet F x) := by
  have neg_prod (A B : Ops d) : A * -B = -(A*B) := by
    ext v : 1
    exact map_neg A (B v)
  let U := Ring.inverse ∘ F
  have hc : ContDiffAt ℝ 2 U x := by
    have ht := contDiffAt_ringInverse ℝ (n := 2) hu.unit
    rw [hu.unit_spec] at ht
    exact ht.comp x hf.1
  have he : (fun y => F y * U y) =ᶠ[𝓝 x] (fun _ => 1) :=
    (hf.1.continuousAt.eventually (Units.isOpen.mem_nhds hu)).mono
      fun _ hy => Ring.mul_inverse_cancel _ hy
  have hi : U x * F x = 1 := Ring.inverse_mul_cancel _ hu
  have hd (w : V) : pd w U x = -(U x * (pd w F x * U x)) := by
    have e : pd w (fun y => F y * U y) x = 0 := by rw [pd,he.fderiv_eq];simp
    rw [pd_mul (hf.1.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num))] at e
    have hh := congrArg (U x * ·) (eq_neg_of_add_eq_zero_right e)
    rwa [← mul_assoc (U x) (F x),hi,one_mul,neg_prod] at hh
  have hh : lap (axes d) (fun y => F y * U y) x = 0 := by
    rw [lap_congr he];unfold lap pd;simp
  rw [lap_mul hf.1 hc,hf.2,zero_mul,zero_add] at hh
  have he' := congrArg (U x * ·) (eq_neg_of_add_eq_zero_left hh)
  rw [← mul_assoc (U x) (F x),hi,one_mul,neg_prod] at he'
  change lap (axes d) U x = _
  rw [he',lapValue,defect];unfold jet
  change -(U x * ((2:ℝ) • ∑ i, pd (axes d i) F x * pd (axes d i) U x)) =
    (2:ℝ) • (U x * (∑ i, pd (axes d i) F x * U x * pd (axes d i) F x) * U x)
  simp only [hd,neg_prod,Finset.sum_neg_distrib,smul_neg,neg_neg,Finset.sum_mul,
    Finset.mul_sum,mul_assoc,mul_smul_comm]

lemma lap_scale {s t : ℝ} (hs : s ≠ 0) {A : Ops d} (hu : IsUnit A) (B : Fin d → Ops d) :
    lapValue (s • A) (fun i => t • B i) =
      (s⁻¹ * (t*s⁻¹*t) * s⁻¹) • lapValue A B := by
  have hw : Ring.inverse (s • A) = s⁻¹ • Ring.inverse A := by
    apply (inverse_pair _).2
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hs,one_smul,
      Ring.mul_inverse_cancel A hu]
  have he : defect (s • A) (fun i => t • B i) = (t*s⁻¹*t) • defect A B := by
    unfold defect
    simp only [hw,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum,mul_assoc]
  rw [lapValue,lapValue,he,hw]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1; ring

lemma lap_power (hd : 2 < d) (ht : 0 < t) {A : Ops d} (hu : IsUnit A) (B : Fin d → Ops d) :
    lapValue A B = (sphereArea d * t^(d-3)) •
      lapValue ((t^(d-1)*sphereArea d) • A) (fun i => (t^d*sphereArea d) • B i) := by
  have hσ := sphereArea_pos (show 0 < d by omega)
  rw [lap_scale (by positivity) hu,smul_smul]
  have he : sphereArea d * t^(d-3) *
      ((t^(d-1)*sphereArea d)⁻¹ * (t^d*sphereArea d*(t^(d-1)*sphereArea d)⁻¹*(t^d*sphereArea d))
      * (t^(d-1)*sphereArea d)⁻¹) = 1 := by
    rw [show t^d = t^(d-3)*t^3 by rw [← pow_add];congr;omega,
      show t^(d-1) = t^(d-3)*t^2 by rw [← pow_add];congr;omega]
    field_simp
  rw [he,one_smul]


end Szego.Geometry.Pole
