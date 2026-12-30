import SzegoDomain.JumpPairIdentities
import SzegoDomain.TruncatedHardy
import SzegoDomain.SmoothCauchy

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {z y p : Space d} {r t : ℝ}

variable {f g H : Space d → Ops d} {L : NNReal}

open NT

def Bad (D : SmoothDomain d) (h : traceSpace D (coords d)) (ε : ℝ) :=
  {p | ¬ ∀ᶠ t in 𝓝[>] (0:ℝ), dist (cutLeft D t h.val p) ((1/2:ℝ) • h.val p) < ε}

lemma regular_pv (hd : 2 ≤ d) (k : traceSpace D (coords d))
    (hk : k.val ∈ regularTraces D (coords d)) :
    ∀ᵐ p ∂D.surfaceMeasure,
      Tendsto (fun t => cutLeft D t k.val p) (𝓝[>] 0) (𝓝 ((1/2:ℝ) • k.val p)) := by
  obtain ⟨F,hf,_,he⟩ := hk
  have h := smooth_class D (fun y hy => hf y (wall_closure D hy))
  filter_upwards [D.ae_mem_boundary,he,smooth_trace_fixed hd h he.symm k.property] with p hp hu hv
  simp_rw [cutLeft_congr D _ he]
  have hh : principal D F p = (1/2:ℝ) • k.val p := by
    have h1 : regularPart D F p + F p = F p := hv.trans hu
    rw [principal,hu,add_right_cancel (h1.trans (zero_add _).symm),zero_add]
  rw [← hh]
  exact principal_value hd h hp

lemma bad_cut (D : SmoothDomain d) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (h k : traceSpace D (coords d)) (hk : k.val ∈ regularTraces D (coords d))
    {g : V → ℝ} (hg : MemLp g 2 D.surfaceMeasure)
    (hm : ∀ᵐ p ∂D.surfaceMeasure, ∀ t : ℝ, 0 < t → ‖cutLeft D t (h-k).val p‖ ≤ g p) :
    (ε/3)^2 * D.surfaceMeasure.real (Bad D h ε) ≤
      (∫ p, g p^2 ∂D.surfaceMeasure) + ‖h.val-k.val‖^2 := by
  let w := fun p => g p^2 + ‖(h.val-k.val : OperatorWall D) p‖^2
  have hs : Bad D h ε ≤ᵐ[D.surfaceMeasure] {p | (ε/3)^2 ≤ w p} := by
    filter_upwards [regular_pv hd k hk,hm,Lp.coeFn_sub h.val k.val] with p hp hb hi
    intro hbad
    by_contra hnot
    have hh : g p^2 + ‖h.val p-k.val p‖^2 < (ε/3)^2 := by
      have h1 : w p < (ε/3)^2 := lt_of_not_ge hnot
      unfold w at h1
      rwa [hi,Pi.sub_apply] at h1
    have h₂ : g p < ε/3 := by nlinarith [sq_nonneg ‖h.val p-k.val p‖]
    have h₃ : dist ((1/2:ℝ) • k.val p) ((1/2:ℝ) • h.val p) < ε/3 := by
      rw [dist_comm,dist_eq_norm,← smul_sub (1/2:ℝ) (h.val p) (k.val p),norm_smul,Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_nonneg (g p),norm_nonneg (h.val p-k.val p)]
    apply hbad
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp hp (ε/3) (by positivity)] with t ht hu
    have h₁ : dist (cutLeft D t h.val p) (cutLeft D t k.val p) < ε/3 := by
      have hv : ((h-k).val : V → Ops d) =ᶠ[ae D.surfaceMeasure]
          (h.val : V → Ops d) - (k.val : V → Ops d) := Lp.coeFn_sub h.val k.val
      rw [dist_eq_norm,← cutLeft_sub ht ((Lp.memLp h.val).integrable (by norm_num))
        ((Lp.memLp k.val).integrable (by norm_num)),← cutLeft_congr D t hv]
      exact (hb _ ht).trans_lt h₂
    exact (dist_triangle _ (cutLeft D t k.val p) _).trans_lt (by
      linarith [dist_triangle (cutLeft D t k.val p) ((1/2:ℝ) • k.val p) ((1/2:ℝ) • h.val p)])
  have h1 := hg.integrable_sq
  have h2 := (Lp.memLp (h.val-k.val : OperatorWall D)).norm.integrable_sq
  have hi : Integrable w D.surfaceMeasure := h1.add h2
  have hf' : 0 ≤ᵐ[D.surfaceMeasure] w :=
    Eventually.of_forall fun p => add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae hs)) (sq_nonneg _)).trans ?_
  have hi' := mul_meas_ge_le_integral_of_nonneg hf' hi ((ε/3)^2)
  unfold w at hi'
  rw [integral_add h1 h2,wall_energy] at hi'
  exact hi'

lemma cut_null (D : SmoothDomain d) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (h : traceSpace D (coords d)) : D.surfaceMeasure (Bad D h ε) = 0 := by
  obtain ⟨C,_,hc⟩ := truncated_hardy D (by omega)
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (regular_dense D h.property)
  have hl : Tendsto (fun n => ‖h.val-v n‖^2) atTop (𝓝 0) := by
    have h0 := ((tendsto_const_nhds (x := h.val)).sub ht).norm.pow 2
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] using h0
  have hh := (hl.const_mul C).add hl
  rw [mul_zero,zero_add] at hh
  have hbound (n : ℕ) : (ε/3)^2 * D.surfaceMeasure.real (Bad D h ε) ≤
      C * ‖h.val-v n‖^2 + ‖h.val-v n‖^2 := by
    let k : traceSpace D (coords d) :=
      ⟨v n,(Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure
        (Submodule.subset_span (hv n))⟩
    obtain ⟨g,hg,_,he,hm⟩ := hc (h-k)
    rw [wall_energy] at he
    exact (bad_cut D hd hε h k (hv n) hg hm).trans (add_le_add he le_rfl)
  have he := ge_of_tendsto hh (Eventually.of_forall hbound)
  rw [← measureReal_eq_zero_iff]
  exact (mul_eq_zero.mp (le_antisymm he (mul_nonneg (sq_nonneg _)
    measureReal_nonneg))).resolve_left (by positivity)


theorem hardy_pv (hd : 2 ≤ d) (h : traceSpace D (coords d)) :
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun t => cutLeft D t h.val p) (𝓝[>] 0)
      (𝓝 ((1/2:ℝ) • h.val p)) := by
  have he (n) : ∀ᵐ p ∂D.surfaceMeasure, p ∉ Bad D h (scaleTime n) := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using cut_null D hd (scale_pos n) h
  filter_upwards [ae_all_iff.mpr he] with p hp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := (scale_limit.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε))).exists
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), dist (cutLeft D t h.val p) ((1/2:ℝ) • h.val p) <
      scaleTime n := not_not.mp (hp n)
  exact hh.mono fun _ ht => ht.trans hn


end Szego.Geometry.Jump
