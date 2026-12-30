import SzegoDomain.LogComparison

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Angular
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {u : Space 2 → ℝ}

/-- Almost-everywhere angular uniqueness with no bound on the rate of growth.
It suffices that the logarithm be harmonic wherever the continuous magnitude
is positive. The surface measure includes every boundary component. -/
theorem uniqueness (hu : ContinuousOn u D.inner)
    (hp : ∀ x ∈ D.inner, 0 ≤ u x)
    (hl : ∀ x ∈ D.inner, 0 < u x → solvesLaplace (Real.log ∘ u) x)
    (hz : ∀ᵐ p ∂D.surfaceMeasure, Tendsto u (coneFilter D p 2) (𝓝 0)) :
    EqOn u (fun _ => 0) D.inner := by
  intro a ha
  by_contra hne
  have ha' : 0 < u a := lt_of_le_of_ne (hp a ha) (Ne.symm hne)
  obtain ⟨r,hr⟩ := smooth_rolling D
  obtain ⟨c,hc,hfloor⟩ := potential_floor hr
  have ht : 0 < c/8 := by positivity
  obtain ⟨j,hj⟩ := ((high_limit ha r hu hz).eventually (gt_mem_nhds ht)).exists
  let P := shadow D (fun y => (j:ℝ) < u y)
  let M := (j:ℝ) + 2*|Real.log (u a)| + 1
  have hM : 0 < M := by unfold M; positivity
  have hB : (j:ℝ) < Real.exp M := lt_of_lt_of_le
    (by unfold M;linarith [abs_nonneg (Real.log (u a))]) (Real.add_one_le_exp _)
  obtain ⟨k,hk⟩ := ((low_limit ha r (Real.exp_pos (-M)) hz).eventually (gt_mem_nhds ht)).exists
  let Q := shadow D (fun y => Real.exp (-M) < u y ∧ infDist y D.boundary < scaleTime k)
  let H (x : V) := potential D r P x + potential D r Q x
  have hH (x) (hx : x ∈ D.inner) : solvesLaplace H x :=
    lap_sum (potential_harmonic hx r (shadow_meas _ _)) (potential_harmonic hx r (shadow_meas _ _))
  have hnn (x) (hx : x ∈ D.inner) : 0 ≤ H x :=
    add_nonneg (potential_nonneg hr hx P) (potential_nonneg hr hx Q)
  have h₁ (x) (hx : x ∈ D.inner) (h : H x < c) : u x ≤ j := by
    by_contra! he
    have hw := hfloor x hx P (fun y hy => ⟨x,hx,he,hy⟩)
    exact h.not_ge (le_add_of_le_of_nonneg hw (potential_nonneg hr hx Q))
  have h₂ (x) (hx : x ∈ D.inner) (h : H x < c) (hs : infDist x D.boundary < scaleTime k) :
      u x ≤ Real.exp (-M) := by
    by_contra! he
    have hw := hfloor x hx Q (fun y hy => ⟨x,hx,⟨he,hs⟩,hy⟩)
    exact h.not_ge (le_add_of_nonneg_of_le (potential_nonneg hr hx P) hw)
  have hsmall : H a < c/4 := by
    change potential D r P a < c/8 at hj
    change potential D r Q a < c/8 at hk
    unfold H;linarith
  have he := (Real.log_le_iff_le_exp ha').mpr (comparison hu hl hH hnn
    (scale_pos k) hM h₁ h₂ hB hc ha (by linarith))
  have hmul := mul_lt_mul_of_pos_left hsmall (show 0 < 2*M/c by positivity)
  rw [show 2*M/c * (c/4) = M/2 by field_simp;norm_num] at hmul
  unfold M at he hmul
  linarith [neg_le_abs (Real.log (u a)),Nat.cast_nonneg (α := ℝ) j]


end Szego.Geometry.Angular
