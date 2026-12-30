import SzegoDomain.AngularBarrier

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Angular
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {u : Space 2 → ℝ}

def shadow (D : SmoothDomain 2) (P : V → Prop) : Set V :=
  {y | ∃ x ∈ D.inner, P x ∧ dist x y < 2*infDist x D.boundary}

lemma shadow_meas (D : SmoothDomain 2) (P : V → Prop) : MeasurableSet (shadow D P) := by
  refine IsOpen.measurableSet (isOpen_iff_mem_nhds.mpr ?_)
  rintro y ⟨x,hx,he,hd⟩
  have hc : ContinuousAt (fun w => dist x w) y := continuousAt_const.dist continuousAt_id
  exact (hc.eventually (gt_mem_nhds hd)).mono fun _ hw => ⟨x,hx,he,hw⟩

lemma small_shadow (ha : a ∈ D.inner) (r : ℝ) (P : ℕ → V → Prop)
    (hz : ∀ᵐ y ∂D.surfaceMeasure, ∀ᶠ j in atTop, y ∉ shadow D (P j)) :
    Tendsto (fun j => potential D r (shadow D (P j)) a) atTop (𝓝 0) := by
  let K := barrierKernel D r a
  have hi : Integrable K D.surfaceMeasure := D.integrable_of_continuousOn (kernel_cont ha r)
  have he := tendsto_integral_of_dominated_convergence (fun y => ‖K y‖)
    (F := fun j => (shadow D (P j)).indicator K) (f := fun _ => 0)
    (fun j => (hi.indicator (shadow_meas D (P j))).aestronglyMeasurable) hi.norm
    (fun j => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _) (by
      filter_upwards [hz] with y hy
      exact tendsto_const_nhds.congr' (hy.mono fun _ hh => (indicator_of_notMem hh _).symm))
  rw [integral_zero] at he
  exact he.congr' (Eventually.of_forall fun j => integral_indicator (shadow_meas D (P j)))

lemma core_subset (D : SmoothDomain 2) {t : ℝ} (ht : 0 < t) :
    closure D.inner ∩ {x | t ≤ infDist x D.boundary} ⊆ D.inner := by
  rintro y ⟨hy,hh⟩
  by_contra hn
  have hw : y ∈ D.boundary := by
    rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hy,hn⟩
  exact ht.not_ge ((show t ≤ infDist y D.boundary from hh).trans_eq (infDist_zero_of_mem hw))

lemma angular_bound (hu : ContinuousOn u D.inner)
    (hz : Tendsto u (coneFilter D p 2) (𝓝 0)) :
    ∃ M : ℝ, ∀ x ∈ D.inner, dist x p < 2*infDist x D.boundary → u x ≤ M := by
  obtain ⟨δ,hδ,H⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz 1 one_pos
  have hc := D.isCompact_closure_inner.inter_right
    (isClosed_le (continuous_const (y := δ/2)) (continuous_infDist_pt D.boundary))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hu.mono (core_subset D (half_pos hδ)))
  refine ⟨max B 1,fun x hx h => ?_⟩
  by_cases hd : dist x p < δ
  · have hh := H ⟨hx,h⟩ hd
    rw [dist_zero_right,Real.norm_eq_abs] at hh
    exact ((le_abs_self _).trans hh.le).trans (le_max_right _ _)
  · exact ((le_abs_self _).trans (hB x ⟨subset_closure hx,show δ/2 ≤ infDist x D.boundary
      from by linarith⟩)).trans (le_max_left _ _)

lemma high_limit (ha : a ∈ D.inner) (r : ℝ) (hu : ContinuousOn u D.inner)
    (hz : ∀ᵐ p ∂D.surfaceMeasure, Tendsto u (coneFilter D p 2) (𝓝 0)) :
    Tendsto (fun j : ℕ => potential D r (shadow D (fun x => (j:ℝ) < u x)) a) atTop (𝓝 0) := by
  refine small_shadow ha r _ (hz.mono fun p hp => ?_)
  obtain ⟨M,hM⟩ := angular_bound hu hp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)] with j hj
  rintro ⟨x,hx,h₁,h₂⟩
  exact h₁.not_ge ((hM x hx h₂).trans hj)

lemma low_limit (ha : a ∈ D.inner) (r : ℝ) {b : ℝ} (hb : 0 < b)
    (hz : ∀ᵐ p ∂D.surfaceMeasure, Tendsto u (coneFilter D p 2) (𝓝 0)) :
    Tendsto (fun j => potential D r (shadow D (fun x => b < u x ∧
      infDist x D.boundary < scaleTime j)) a) atTop (𝓝 0) := by
  refine small_shadow ha r _ (hz.mono fun p hp => ?_)
  obtain ⟨δ,hδ,H⟩ := Metric.tendsto_nhdsWithin_nhds.mp hp b hb
  filter_upwards [(tendsto_nhdsWithin_iff.mp scale_limit).1.eventually
    (gt_mem_nhds (half_pos hδ))] with j hj
  rintro ⟨x,hx,⟨h₁,h₂⟩,h₃⟩
  have h := H ⟨hx,h₃⟩ (by linarith [show scaleTime j < δ/2 from hj])
  rw [dist_zero_right,Real.norm_eq_abs] at h
  exact h₁.not_ge ((le_abs_self _).trans h.le)


end Szego.Geometry.Angular
