import SzegoDomain.CollarHessianInverse

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

def principal (d : ℕ) : Ops d := (2*((d:ℝ)-1)*((d:ℝ)-2)) • (1:Ops d)

def leadingJet (v : V) (i : Fin d) := shape v i * coords d v

lemma model_value {v : V} (hv : ‖v‖ = 1) :
    lapValue 1 (leadingJet v) = principal d := by
  have he : coords d v * coords d v = 1 := by
    rw [cliff_sq (axes_frame d),hv,one_pow,one_smul]
  have h₁ : Ring.inverse (1:Ops d) = 1 := (inverse_pair (one_mul (1:Ops d))).2
  have hh : defect 1 (leadingJet v) = defect (coords d v) (shape v) * coords d v := by
    rw [defect,defect,Finset.sum_mul,h₁,(inverse_pair he).2]
    simp only [leadingJet,mul_one,mul_assoc]
  rw [lapValue,h₁,one_mul,mul_one,hh,shape_defect hv,smul_mul_assoc,he,smul_smul,
    principal,mul_assoc]

lemma mirror_direction (s : Rolling D.inner D.normal r) (h : Near D a p) :
    ‖a-offset D ‖a-p‖ p‖⁻¹ • (a-offset D ‖a-p‖ p) = -D.normal p := by
  have he : a-offset D ‖a-p‖ p = (2*‖a-p‖) • (-D.normal p) := by
    rw [offset,← sub_sub]
    conv_lhs => lhs; rw [near_direction s h]
    module
  rw [reflected_length s h,he,inv_smul_smul₀ (mul_pos two_pos h.pos).ne']

lemma scaled_mirror (hd : 0 < d) (s : Rolling D.inner D.normal r) (h : Near D a p) (hr : ‖a-p‖ < r) :
    ((2*‖a-p‖)^(d-1)*sphereArea d) • mirror D p ‖a-p‖ a = 1 ∧
    ∀ i, ((2*‖a-p‖)^d*sphereArea d) • jet (mirror D p ‖a-p‖) a i =
      leadingJet (-D.normal p) i := by
  let z := offset D ‖a-p‖ p
  let M := (ContinuousLinearMap.mul ℝ (Ops d)).flip (coords d (-D.normal p))
  let C := cauchy (coords d) d z
  have hn : a ≠ z := fun e => offset_outside s h.pos hr h.2.1
    (show z ∈ closure D.inner from e ▸ subset_closure h.1)
  have hlen : ‖a-z‖ = 2*‖a-p‖ := reflected_length s h
  have hv : ‖a-z‖⁻¹ • (a-z) = -D.normal p := mirror_direction s h
  have he : mirror D p ‖a-p‖ = ((sphereArea d)⁻¹ • M) ∘ C := by
    funext y
    change (-(sphereArea d)⁻¹) • (C y * normalMatrix D p) =
      (sphereArea d)⁻¹ • (C y * coords d (-D.normal p))
    have hg : C y * -coords d (D.normal p) = -(C y * coords d (D.normal p)) := by
      ext v : 1;exact map_neg (C y) _
    rw [map_neg,hg,smul_neg,neg_smul (sphereArea d)⁻¹ (C y * normalMatrix D p)];rfl
  rw [he]
  constructor
  · rw [Function.comp_apply,smul_apply,mul_smul,smul_inv_smul₀ (sphereArea_pos hd).ne',
      ← map_smul,← hlen]
    unfold C
    rw [cauchy_scaled hd hn,hv]
    change coords d (-D.normal p) * coords d (-D.normal p) = _
    rw [cliff_sq (axes_frame d),norm_neg,D.norm_normal_of_mem_boundary h.2.1,one_pow,one_smul]
  · intro i
    rw [jet,Para.pd_map _ (cauchy_deriv hd hn _).1,smul_apply,mul_smul,
      smul_inv_smul₀ (sphereArea_pos hd).ne',← map_smul,← hlen]
    unfold C
    rw [pd_scaled hd hn,hv]
    rfl


end Szego.Geometry.Pole
