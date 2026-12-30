import SzegoDomain.PoleEval

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}
variable {p y : Space d} {r t : ℝ}

lemma scaled_estimate (hd : 2 ≤ d) {j : ℕ} (hj : d-1 ≤ j) (h : Near D a p)
    {A C M : ℝ} (hA : 0 ≤ A) (hm : (∫ y, approxKernel ‖a-p‖ p y ∂D.surfaceMeasure) ≤ M)
    (u : traceSpace D (coords d)) (he : ‖a-p‖^(d-1)*‖u.val‖^2 ≤ C*‖a-p‖)
    (K : V → Ops d) (hK : ∀ y ∈ D.boundary, ‖K y‖ ≤ A/‖y-a‖^j) :
    ‖(2*‖a-p‖)^j • (∫ y, K y * (normalMatrix D y * u.val y) ∂D.surfaceMeasure)‖ ≤
      (M + evalConstant d j A*C)*Real.sqrt ‖a-p‖ := by
  have hp := h.pos
  let t := ‖a-p‖
  let B := evalConstant d j A
  have hB : 0 ≤ B := by unfold B evalConstant;positivity
  have hi := (mass_integrable D hp p).const_mul (Real.sqrt t)
  have hv := ((Lp.memLp u.val).norm.integrable_sq.const_mul (t^(d-1))).const_mul (B/Real.sqrt t)
  have hsum : Integrable (fun y => Real.sqrt t * approxKernel t p y +
      B/Real.sqrt t*(t^(d-1)*‖u.val y‖^2)) D.surfaceMeasure := hi.add hv
  rw [← integral_smul]
  refine (norm_integral_le_of_norm_le hsum ?_).trans ?_
  · filter_upwards [D.ae_mem_boundary] with y hy
    exact eval_point hd hj h hy hA (hK _ hy) _
  · rw [integral_add hi hv,integral_const_mul,integral_const_mul,integral_const_mul,NT.wall_energy]
    refine (add_le_add (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B/Real.sqrt t))).trans_eq ?_
    have hs := Real.sqrt_pos.mpr hp
    unfold t B
    field_simp
    nlinarith [congrArg (fun z => C*evalConstant d j A*z) (Real.sq_sqrt hp.le)]

lemma cauchy_size (hd : 0 < d) (hn : a ≠ y) :
    ‖cauchy (coords d) d a y‖ ≤ ‖coords d‖ / ‖y-a‖^(d-1) := by
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)
  rw [cauchy,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((coords d).le_opNorm _) (by positivity)).trans_eq ?_
  rw [show ‖y-a‖^d = ‖y-a‖^(d-1)*‖y-a‖ by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp

lemma kernel_size (hd : 0 < d) (hn : a ≠ y) (i : Fin d) :
    ‖fderiv ℝ (kernelPair (coords d)) (a,y) (axes d i,0)‖ ≤
      ((1+d:ℝ)*‖coords d‖) / ‖y-a‖^d := by
  rw [← mul_one_div]
  exact derivative_size hd hn i

lemma actual_eval (D : SmoothDomain d) (hd : 0 < d) (u : traceSpace D (coords d))
    (ha : a ∈ D.inner) :
    sphereArea d • hardyField D (coords d) u a =
      ∫ y, cauchy (coords d) d a y * (normalMatrix D y * u.val y) ∂D.surfaceMeasure := by
  rw [← raw_inside D hd (h := u) EventuallyEq.rfl,rawCauchy]
  simp_rw [mul_assoc]

lemma actual_pd (D : SmoothDomain d) (hd : 0 < d) (u : traceSpace D (coords d))
    (ha : a ∈ D.inner) (i : Fin d) :
    sphereArea d • jet (hardyField D (coords d) u) a i =
      ∫ y, fderiv ℝ (kernelPair (coords d)) (a,y) (axes d i,0) *
        (normalMatrix D y * u.val y) ∂D.surfaceMeasure := by
  rw [jet,hardyField,cauchyExtension,
    layer_pd D _ (layer_weight_integrable D (coords d) u.val) ha,← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  rw [normalWeight,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ (sphereArea_pos hd).ne']
  rfl

end Szego.Geometry.Pole
