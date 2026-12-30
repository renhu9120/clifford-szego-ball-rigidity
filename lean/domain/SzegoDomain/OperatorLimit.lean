import SzegoDomain.TraceOperator

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

lemma WeakFamily.error (h : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∀ ht : 0 < t,
      ‖h.op D hd t ht.le - h.op D hd 0 le_rfl‖ ≤ C * t^(1/4:ℝ) := by
  obtain ⟨A,hA,ha⟩ := h.bound D hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨B,hB,hb⟩ := D.exists_integral_rpow_neg_le (by omega : 0 < d)
    (α := (d:ℝ)-2+1/2) (by linarith) (by linarith)
  refine ⟨A*B,by positivity,?_⟩
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  rw [sub_apply,ContinuousMap.sub_apply,op_apply,op_apply,applyKernel,applyKernel,
    ← integral_sub (h.integrable hd ht.le _ x.property) (h.integrable hd le_rfl _ x.property)]
  let C := A*t^(1/4:ℝ)*‖f‖
  have hC : 0 ≤ C := by unfold C;positivity
  refine (norm_integral_le_of_norm_le ((hb x).1.const_mul C) ?_).trans ?_
  · filter_upwards [D.ae_mem_boundary,(smooth_surface D hd).nonatomic (x : V)
      (by rw [D.frontier_inner];exact x.property)] with y hy hn
    have h₀ := (ha t ht x x.property y hy hn).2
    have h₁ := mul_le_mul_of_nonneg_left (rel_weak hn ht hd) hA
    rw [mul_assoc] at h₀
    rw [← sub_mul,zeroOff_on _ hy]
    refine (norm_mul_le _ _).trans ((mul_le_mul (h₀.trans h₁)
      (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)).trans ?_)
    unfold C
    exact le_of_eq (by ring)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hb x).2 hC).trans ?_
    unfold C
    exact le_of_eq (by ring)

def WeakFamily.approxOp (h : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d)
    (t : ℝ) := h.op D hd |t| (abs_nonneg _)

theorem WeakFamily.limit (h : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d) :
    Tendsto (h.approxOp D hd) (𝓝[>] (0:ℝ)) (𝓝 (h.op D hd 0 le_rfl)) := by
  obtain ⟨C,hC,he⟩ := h.error D hd
  have ht : Continuous (fun t : ℝ => C*t^(1/4:ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have hs : Tendsto (fun t : ℝ => C*t^(1/4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0),mul_zero] using
      (ht.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hs
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  unfold approxOp
  simpa only [abs_of_pos hp] using he t hp

def WeakFamily.tailOp (h : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d)
    (b t : ℝ) := h.approxOp D hd b - h.approxOp D hd t

lemma WeakFamily.tail_limit (h : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d) (b : ℝ) :
    Tendsto (h.tailOp D hd b) (𝓝[>] (0:ℝ)) (𝓝 (h.tailOp D hd b 0)) := by
  have he : h.approxOp D hd 0 = h.op D hd 0 le_rfl := by
    unfold approxOp; simp
  unfold tailOp
  rw [he]
  exact tendsto_const_nhds.sub (h.limit D hd)

end KS
end Szego.Geometry
