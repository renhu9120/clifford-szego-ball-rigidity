import SzegoDomain.PointMass

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

def tailWeight (x : V) := 32 / (1+‖x‖)^3

lemma tail_int : Integrable tailWeight := by
  have he : (Module.finrank ℝ V : ℝ) < ((3:ℕ) : ℝ) := by norm_num
  have hh := (integrable_one_add_norm (μ := volume) he).const_mul 32
  have h (x : V) : 0 ≤ 1+‖x‖ := by positivity
  unfold tailWeight
  simpa only [div_eq_mul_inv,Real.rpow_neg (h _),
    Real.rpow_natCast] using hh

lemma loss_point (a : ℝ) (ha : 0 ≤ a) :
    Real.log (1+a^2) * (4/(1+a^2)^2) ≤ 32 / (1+a)^3 := by
  have h₁ : Real.log (1+a^2) ≤ 2*(1+a) := by
    have hl := Real.log_le_log (by positivity : 0 < 1+a^2)
      (by nlinarith : 1+a^2 ≤ (1+a)^2)
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+a)]
  refine le_trans (mul_le_mul_of_nonneg_right h₁ (by positivity)) ?_
  have h₂ := pow_le_pow_left₀ (sq_nonneg (1+a)) (show (1+a)^2 ≤ 2*(1+a^2) by
    nlinarith [sq_nonneg (1-a)]) 2
  field_simp
  nlinarith

lemma loss_scale (ht : 0 < t) (x p : V) :
    Real.log (1 + radial p x / t) * (4*t/(t+radial p x)^2) ≤
      t⁻¹ * tailWeight ((Real.sqrt t)⁻¹ • (x-p)) := by
  let v := (Real.sqrt t)⁻¹ • (x-p)
  have he : ‖v‖^2 = radial p x / t := by
    unfold v radial
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
      Real.sq_sqrt ht.le,div_eq_inv_mul]
  have hh := mul_le_mul_of_nonneg_left (loss_point _ (norm_nonneg v)) (inv_nonneg.mpr ht.le)
  rw [he,← mul_assoc,mul_comm t⁻¹, mul_assoc] at hh
  have hu : t⁻¹ * (4/(1+radial p x/t)^2) = 4*t/(t+radial p x)^2 := by
    have hp : 0 ≤ radial p x := sq_nonneg _
    field_simp
  rw [hu] at hh
  exact hh

lemma loss_uniform (D : SmoothDomain 2) (p : V) (ht : 0 < t) :
    (∫ x in D.inner, Real.log (1+radial p x/t) * Δ D (logPlus t (radial p)) x)
      ≤ ∫ y, tailWeight y := by
  let s := (Real.sqrt t)⁻¹
  have hs : 0 < s := by unfold s;positivity
  let u (x : V) := t⁻¹ * tailWeight (s • (x-p))
  have hi : Integrable u := ((tail_int.comp_smul hs.ne').comp_sub_right p).const_mul _
  have hu : (∫ x, u x) = ∫ x, tailWeight x := by
    unfold u
    rw [integral_const_mul,integral_sub_right_eq_self (fun z => tailWeight (s • z)) p,
      Measure.integral_comp_smul_of_nonneg volume tailWeight s (hR := hs.le),
      finrank_euclideanSpace_fin,smul_eq_mul]
    unfold s
    rw [inv_pow,inv_inv,Real.sq_sqrt ht.le,inv_mul_cancel_left₀ ht.ne']
  refine le_trans ?_ ((setIntegral_le_integral (s := D.inner) hi
    (Eventually.of_forall fun x => by change 0 ≤ u x; unfold u tailWeight;positivity)).trans_eq hu)
  have hr : Regular D (logPlus t (radial p)) := fun y hy =>
    (contDiffWithinAt_const.add (radial_reg p).contDiffWithinAt).log
      (add_pos_of_pos_of_nonneg ht (sq_nonneg _)).ne'
  have hc : Continuous (fun x => Real.log (1+radial p x/t)) :=
    (continuous_const.add ((radial_reg p).continuous.div_const _)).log
      (fun y => by change 1 + radial p y / t ≠ 0; unfold radial; positivity)
  have hw := inner_integrable_cont D (hc.continuousOn.mul (lap_cont hr))
  refine integral_mono_ae hw hi.integrableOn ?_
  filter_upwards [ae_restrict_mem D.isOpen_inner.measurableSet] with y hy
  rw [radial_charge hy p ht]
  exact loss_scale ht y p


end Szego.Geometry.Counting
