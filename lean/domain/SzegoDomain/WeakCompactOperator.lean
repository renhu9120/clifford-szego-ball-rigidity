import SzegoDomain.WeakCompactSchur

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Weak
open Szego.Model
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d} {f g : Space d → Ops d}
variable {u v : OperatorWall D} {A B : ℝ}


variable {K L : Space d → Space d → Ops d}

lemma Schur.square (h : Schur D K A) (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (applyK D K f) 2 D.surfaceMeasure := by
  have hm : AEStronglyMeasurable (applyK D K f) D.surfaceMeasure :=
    (h.product hf).integral_prod_left.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine ((h.mass hf.norm.integrable_sq).integral_prod_left.const_mul A).mono'
    (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.row_energy hf] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hx

lemma Schur.norm_bound (h : Schur D K A) (u : OperatorWall D) :
    ‖(h.square (Lp.memLp u)).toLp _‖ ≤ A*‖u‖ := by
  have hA := h.pos
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  let v : OperatorWall D := (h.square (Lp.memLp u)).toLp _
  change ‖v‖^2 ≤ _
  rw [← NT.wall_energy D v,mul_pow,← NT.wall_energy D u]
  have hf := h.mass (Lp.memLp u).norm.integrable_sq
  refine le_trans (integral_mono_ae (Lp.memLp v).norm.integrable_sq
    (hf.integral_prod_left.const_mul A) ?_) ?_
  · filter_upwards [(h.square (Lp.memLp u)).coeFn_toLp,h.row_energy (Lp.memLp u)] with x hv hx
    rw [show v x = _ from hv];exact hx
  · rw [integral_const_mul,integral_integral_swap hf,sq A,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hA.le
    rw [← integral_const_mul]
    refine integral_mono_ae hf.integral_prod_right ((Lp.memLp u).norm.integrable_sq.const_mul A) ?_
    filter_upwards [D.ae_mem_boundary] with y hy
    change (∫ x, ‖K x y‖ * ‖u y‖^2 ∂D.surfaceMeasure) ≤ A * ‖u y‖^2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h.col y hy).2 (sq_nonneg _)

set_option synthInstance.maxHeartbeats 120000 in
def Schur.linear (h : Schur D K A) : OperatorWall D →ₗ[ℝ] OperatorWall D where
  toFun w := (h.square (Lp.memLp w)).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(h.square (Lp.memLp (u+v))).coeFn_toLp,
      Lp.coeFn_add ((h.square (Lp.memLp u)).toLp _) ((h.square (Lp.memLp v)).toLp _),
      (h.square (Lp.memLp u)).coeFn_toLp,(h.square (Lp.memLp v)).coeFn_toLp,
      h.integrable u,h.integrable v] with x ha he hu hv hi hj
    rw [ha,he,Pi.add_apply,hu,hv,applyK,applyK,applyK,← integral_add hi hj]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v] with y hy
    rw [hy,Pi.add_apply,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(h.square (Lp.memLp (c • u : OperatorWall D))).coeFn_toLp,
      Lp.coeFn_smul c ((h.square (Lp.memLp u)).toLp _),
      (h.square (Lp.memLp u)).coeFn_toLp] with x ha he hu
    rw [RingHom.id_apply,ha,he,Pi.smul_apply,hu,applyK,applyK,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with y hy
    rw [hy,Pi.smul_apply,mul_smul_comm]

def Schur.operator (h : Schur D K A) : OperatorWall D →L[ℝ] OperatorWall D :=
  h.linear.mkContinuous A h.norm_bound

theorem Schur.operator_ae (h : Schur D K A) (u : OperatorWall D) :
    (h.operator u : V → Ops d) =ᶠ[ae D.surfaceMeasure] applyK D K u :=
  (h.square (Lp.memLp u)).coeFn_toLp

lemma Schur.op_norm (h : Schur D K A) : ‖h.operator‖ ≤ A :=
  ContinuousLinearMap.opNorm_le_bound _ h.pos.le h.norm_bound


end Szego.Geometry.KS.Weak
