import SzegoDomain.TraceLimit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- Bounded truncation lets the interior estimate pass to the closure
without any maximal-function estimate for the limiting data. -/
lemma collar_limit (D : SmoothDomain d) {δ : ℝ}
    (hp : ∀ x ∈ D.inner, 0 ≤ ballDiv (barrierForm D δ) x ∧
      (-δ < D.ρ x → 0 < ballDiv (barrierForm D δ) x))
    (f : OperatorWall D → V → ℝ)
    (hc : ∀ h, ContinuousOn (f h) D.inner)
    (hc' : ∀ x ∈ D.inner, Continuous (fun h => f h x))
    (b : OperatorWall D → ℝ) (hb : Continuous b)
    (he : ∀ h ∈ regularTraces D (coords d),
      (∫ x in D.inner, min (f h x ^ 2 * ballDiv (barrierForm D δ) x) 1) ≤ b h)
    {k : OperatorWall D} (hk : k ∈ traceSpace D (coords d)) (hz : b k = 0) :
    ∀ x ∈ D.inner, -δ < D.ρ x → f k x = 0 := by
  let g := fun h x => min (f h x ^ 2 * ballDiv (barrierForm D δ) x) 1
  have hd : Continuous (ballDiv (barrierForm D δ)) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_div (form_smooth D δ).contDiffAt
  have hg (h) : ContinuousOn (g h) D.inner := by
    unfold g
    have := hc h
    fun_prop
  have hmeas (h) : AEStronglyMeasurable (g h) (volume.restrict D.inner) :=
    (hg h).aestronglyMeasurable D.isOpen_inner.measurableSet
  have hn (h) : 0 ≤ᵐ[volume.restrict D.inner] g h := by
    filter_upwards [ae_restrict_mem D.isOpen_inner.measurableSet] with x hx
    exact le_min (mul_nonneg (sq_nonneg _) (hp x hx).1) zero_le_one
  have hbound (h) : ∀ᵐ x ∂volume.restrict D.inner, ‖g h x‖ ≤ 1 := by
    filter_upwards [hn h] with x hx
    rw [Real.norm_of_nonneg hx]
    exact min_le_right _ _
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict D.inner) :=
    inner_integrable_cont D continuousOn_const
  have hcG : Continuous (fun h => ∫ x in D.inner, g h x) := by
    refine continuous_of_dominated hmeas hbound hi ?_
    filter_upwards [ae_restrict_mem D.isOpen_inner.measurableSet] with x hx
    unfold g
    have hcont := hc' x hx
    fun_prop
  have hle : (∫ x in D.inner, g k x) ≤ b k :=
    closure_minimal (show regularTraces D (coords d) ⊆
      {h | (∫ x in D.inner, g h x) ≤ b h} from fun h hh => he h hh)
        (isClosed_le hcG hb) (regular_dense D hk)
  have hgi := hi.mono' (hmeas k) (hbound k)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae (hn k) hgi).mp
    (le_antisymm (hle.trans_eq hz) (integral_nonneg_of_ae (hn k)))
  have eq := Measure.eqOn_open_of_ae_eq hzero D.isOpen_inner (hg k) continuousOn_const
  intro x hx hv
  by_contra h
  have hpos : 0 < g k x := lt_min (mul_pos (sq_pos_of_ne_zero h) ((hp x hx).2 hv)) zero_lt_one
  exact hpos.ne' (eq hx)

end Szego.Geometry
