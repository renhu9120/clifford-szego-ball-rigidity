import SzegoDomain.PlanarFixed

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

def affinePair (a : V) (t : ℝ) (q : V × V) := t • q + (a,a)

lemma prod_diff (a : V) (t : ℝ) (q : V × V) :
    (affinePair a t q).2 - (affinePair a t q).1 = t • (q.2-q.1) := by
  change t • q.2 + a - (t • q.1 + a) = _
  rw [add_sub_add_right_eq_sub,smul_sub]

lemma prod_ne (a : V) (ht : 0 < t) {q : V × V} (hq : q.1 ≠ q.2) :
    (affinePair a t q).1 ≠ (affinePair a t q).2 :=
  Ne.symm (sub_ne_zero.mp (by rw [prod_diff];exact smul_ne_zero ht.ne' (sub_ne_zero.mpr hq.symm)))

lemma kern_scale (a : V) (hd : 0 < d) (ht : 0 < t) (q : V × V) :
    kernelPair (coords d) (affinePair a t q) = (t^(d-1))⁻¹ • kernelPair (coords d) q := by
  rw [kernelPair,cauchy,prod_diff,norm_smul,Real.norm_of_nonneg ht.le,mul_pow,map_smul,
    kernelPair,cauchy,smul_smul,smul_smul,mul_inv_rev,
    show t^d = t^(d-1)*t by rw [← pow_succ,Nat.sub_add_cancel hd]]
  congr 1
  field_simp

lemma scaled_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : V × V → E} (a : V) (ht : 0 < t) {q : V × V}
    (h₁ : DifferentiableAt ℝ H (affinePair a t q)) (h₂ : DifferentiableAt ℝ H q)
    {m : ℕ} (he : ∀ᶠ w in 𝓝 q, H (affinePair a t w) = (t^m)⁻¹ • H w) :
    fderiv ℝ H (affinePair a t q) = (t^(m+1))⁻¹ • fderiv ℝ H q := by
  have hA : HasFDerivAt (affinePair a t) (t • ContinuousLinearMap.id ℝ (V × V)) q :=
    ((hasFDerivAt_id (𝕜 := ℝ) q).fun_const_smul t).add_const (a,a)
  have hh := (h₁.hasFDerivAt.comp q hA).unique
    ((h₂.hasFDerivAt.fun_const_smul ((t^m)⁻¹)).congr_of_eventuallyEq he)
  apply ContinuousLinearMap.ext
  intro w
  have h := DFunLike.congr_fun hh w
  rw [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_apply] at h
  rw [smul_apply,← inv_smul_smul₀ ht.ne' (fderiv ℝ H (affinePair a t q) w),h,
    smul_smul,pow_succ,mul_inv_rev]

lemma kern_deriv_scale (a : V) (hd : 0 < d) (ht : 0 < t) {q : V × V} (hq : q.1 ≠ q.2) :
    fderiv ℝ (kernelPair (coords d)) (affinePair a t q) =
      (t^d)⁻¹ • fderiv ℝ (kernelPair (coords d)) q := by
  have he := scaled_deriv a ht
    ((kernelPair_smooth (coords d) (prod_ne a ht hq)).differentiableAt (by simp))
    ((kernelPair_smooth (coords d) hq).differentiableAt (by simp))
    (Eventually.of_forall (kern_scale a hd ht))
  rwa [Nat.sub_add_cancel hd] at he

def firstKernel (v : V) (q : V × V) := fderiv ℝ (kernelPair (coords d)) q (v,0)

lemma firstKernel_reg (v : V) {q : V × V} (hq : q.1 ≠ q.2) :
    ContDiffAt ℝ ∞ (firstKernel v) q :=
  ((kernelPair_smooth (coords d) hq).fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffAt_const (c := (v,(0:V))))

lemma second_scale (a v : V) (hd : 0 < d) (ht : 0 < t) {q : V × V} (hq : q.1 ≠ q.2) :
    fderiv ℝ (firstKernel v) (affinePair a t q) = (t^(d+1))⁻¹ • fderiv ℝ (firstKernel v) q := by
  apply scaled_deriv a ht ((firstKernel_reg v (prod_ne a ht hq)).differentiableAt (by simp))
    ((firstKernel_reg v hq).differentiableAt (by simp))
  filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hq] with w hw
  rw [firstKernel,kern_deriv_scale a hd ht hw,smul_apply,firstKernel]


end Szego.Geometry.Pole
