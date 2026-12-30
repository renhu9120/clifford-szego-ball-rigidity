import SzegoDomain.TraceError

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

lemma bad_null (D : SmoothDomain d) (hd : 0 < d) {a ε : ℝ} (ha : 1 < a) (hε : 0 < ε)
    (h : traceSpace D (coords d)) : D.surfaceMeasure (BadLimit D h a ε) = 0 := by
  obtain ⟨C,_,hc⟩ := cone_maximal D hd ha
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (regular_dense D h.property)
  have hl : Tendsto (fun n => ‖h.val-v n‖^2) atTop (𝓝 0) := by
    have h0 := ((tendsto_const_nhds (x := h.val)).sub ht).norm.pow 2
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] using h0
  have hh := (hl.const_mul C).add hl
  rw [mul_zero,zero_add] at hh
  have hbound (n : ℕ) : (ε/3)^2 * D.surfaceMeasure.real (BadLimit D h a ε) ≤
      C * ‖h.val-v n‖^2 + ‖h.val-v n‖^2 := by
    let k : traceSpace D (coords d) :=
      ⟨v n,(Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure
        (Submodule.subset_span (hv n))⟩
    obtain ⟨g,hg,_,he,hm⟩ := hc (h-k)
    rw [wall_energy] at he
    exact (bad_bound D hd hε h k (hv n) hg hm).trans (add_le_add he le_rfl)
  have he := ge_of_tendsto hh (Eventually.of_forall hbound)
  rw [← measureReal_eq_zero_iff]
  exact (mul_eq_zero.mp (le_antisymm he (mul_nonneg (sq_nonneg _)
    measureReal_nonneg))).resolve_left (by positivity)

theorem angular_trace (D : SmoothDomain d) (hd : 0 < d) (h : traceSpace D (coords d)) :
    ∀ᵐ p ∂D.surfaceMeasure, angularLimit D (hardyField D (coords d) h) p (h.val p) := by
  have he (n k : ℕ) : ∀ᵐ p ∂D.surfaceMeasure, p ∉ BadLimit D h (n+2) (scaleTime k) := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using bad_null D hd
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1:ℝ) < n+2) (scale_pos k) h
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (he n))] with p hp
  intro a ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt a
  obtain ⟨k,hk⟩ := (scale_limit.eventually
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε))).exists
  have hb : ∀ᶠ x in coneFilter D p (n+2), dist (hardyField D (coords d) h x) (h.val p) <
      scaleTime k := not_not.mp (hp n k)
  have hm : coneFilter D p a ≤ coneFilter D p (n+2) := by
    apply nhdsWithin_mono
    intro x hx
    exact ⟨hx.1,hx.2.trans_le (mul_le_mul_of_nonneg_right (by linarith) infDist_nonneg)⟩
  exact (hb.filter_mono hm).mono fun _ hx => hx.trans hk

def Controlled (D : SmoothDomain d) (u : V → Ops d) :=
  ∀ a : ℝ, 1 < a → ∃ g : V → ℝ, MemLp g 2 D.surfaceMeasure ∧
    ∀ᵐ p ∂D.surfaceMeasure, ∀ x, InCone D a p x → ‖u x‖ ≤ g p

theorem controlled (D : SmoothDomain d) (hd : 0 < d) (h : traceSpace D (coords d)) :
    Controlled D (hardyField D (coords d) h) := by
  intro a ha
  obtain ⟨_,_,hc⟩ := cone_maximal D hd ha
  obtain ⟨g,hg,_,_,he⟩ := hc h
  exact ⟨g,hg,he⟩

end Szego.Geometry.NT
