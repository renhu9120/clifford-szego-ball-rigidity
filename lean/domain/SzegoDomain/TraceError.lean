import SzegoDomain.ConeMaximal

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

lemma wall_energy (D : SmoothDomain d) (h : OperatorWall D) :
    (∫ y, ‖h y‖^2 ∂D.surfaceMeasure) = ‖h‖^2 := by
  let u := (Lp.memLp h).norm.toLp _
  have he : ‖u‖ = ‖h‖ := by
    unfold u
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.memLp h).aestronglyMeasurable,Lp.norm_def]
  rw [← he,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(Lp.memLp h).norm.coeFn_toLp] with y hy
  rw [real_inner_self_eq_norm_sq,show u y = ‖h y‖ from hy,Real.norm_of_nonneg (norm_nonneg _)]

lemma field_sub (D : SmoothDomain d) (h k : traceSpace D (coords d))
    {x : V} (hx : x ∈ D.inner) :
    hardyField D (coords d) (h-k) x = hardyField D (coords d) h x - hardyField D (coords d) k x := by
  rw [← hardy_reproducing D hx,← hardy_reproducing D hx,← hardy_reproducing D hx,
    ← integral_sub (inner_integrable D _ _) (inner_integrable D _ _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub h.val k.val] with y hy
  change _ * (h.val-k.val : OperatorWall D) y = _
  rw [hy,Pi.sub_apply,mul_sub]

def BadLimit (D : SmoothDomain d) (h : traceSpace D (coords d)) (a ε : ℝ) :=
  {p | ¬ ∀ᶠ x in coneFilter D p a, dist (hardyField D (coords d) h x) (h.val p) < ε}

lemma bad_bound (D : SmoothDomain d) (hd : 0 < d) {a ε : ℝ} (hε : 0 < ε)
    (h k : traceSpace D (coords d)) (hk : k.val ∈ regularTraces D (coords d))
    {g : V → ℝ} (hg : MemLp g 2 D.surfaceMeasure)
    (hm : ∀ᵐ p ∂D.surfaceMeasure, ∀ x, InCone D a p x →
      ‖hardyField D (coords d) (h-k) x‖ ≤ g p) :
    (ε/3)^2 * D.surfaceMeasure.real (BadLimit D h a ε) ≤
      (∫ p, g p^2 ∂D.surfaceMeasure) + ‖h.val-k.val‖^2 := by
  obtain ⟨F,hf,hl,he⟩ := hk
  have heq := extend_trace_field D hd (axes_frame d) hf hl he
  let w := fun p => g p^2 + ‖(h.val-k.val : OperatorWall D) p‖^2
  have hs : BadLimit D h a ε ≤ᵐ[D.surfaceMeasure] {p | (ε/3)^2 ≤ w p} := by
    filter_upwards [D.ae_mem_boundary,hm,he,Lp.coeFn_sub h.val k.val] with p hp hb hu hi
    intro hbad
    by_contra hnot
    have hh : g p^2 + ‖h.val p - F p‖^2 < (ε/3)^2 := by
      have h1 : w p < (ε/3)^2 := lt_of_not_ge hnot
      unfold w at h1
      rwa [hi,Pi.sub_apply,hu] at h1
    have h₂ : g p < ε/3 := by nlinarith [sq_nonneg ‖h.val p - F p‖]
    have h₃ : dist (F p) (h.val p) < ε/3 := by
      rw [dist_comm,dist_eq_norm];nlinarith [sq_nonneg (g p)]
    have hc := (hf p (wall_closure D hp)).continuousAt
    apply hbad
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hc.eventually (ball_mem_nhds _ (by positivity : 0 < ε/3)))] with x hx hx'
    have h₁ : dist (hardyField D (coords d) h x) (F x) < ε/3 := by
      have he' : hardyField D (coords d) k x = F x := heq hx.1
      rw [dist_eq_norm,← he',← field_sub D h k hx.1]
      exact (hb x hx).trans_lt h₂
    exact (dist_triangle _ (F x) _).trans_lt (by
      linarith [dist_triangle (F x) (F p) (h.val p),hx'])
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

end Szego.Geometry.NT
