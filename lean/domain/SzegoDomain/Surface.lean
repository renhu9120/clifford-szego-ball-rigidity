import SzegoDomain.Gauss

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The actual unweighted surface measure of the defining-function domain.
The Gauss integrals, half jump and size bounds are conclusions, not hypotheses. -/
theorem smooth_surface (D : SmoothDomain d) (hd : 2 ≤ d) :
    Surface D.inner D.surfaceMeasure D.normal (sphereArea d) d := by
  have hd' : 0 < d := by omega
  obtain ⟨δ,hδ,_,c,hc,hgrad⟩ := D.exists_collar
  obtain ⟨L,hL,hT⟩ := D.exists_taylor_at_boundary
  obtain ⟨C,hC,hup⟩ := D.exists_surfaceMeasure_ball_le_ofReal hd'
  obtain ⟨r₀,b,hr,hb,hlo⟩ := D.exists_le_surfaceMeasure_ball hd'
  have pos (y : V) (hy : 0 < D.ρ y) : y ∉ closure D.inner := by
    rw [D.closure_inner]
    exact not_le.mpr hy
  refine surface_of_estimates (C := C) hd D.isOpen_inner D.ρ
    (fun y => ‖gradient D.ρ y‖) (fun _ hy => hy) pos ?_ hc ?_ hL ?_ ?_ ?_ ?_
    (sphereArea_pos hd') (gauss_off_domain D hd')
  · rw [D.frontier_inner]
    exact fun _ hy => D.norm_normal_of_mem_boundary hy
  · rw [D.frontier_inner]
    intro p hp
    exact hgrad p (by rw [show D.ρ p = 0 from hp,abs_zero];exact hδ.le)
  · rw [D.frontier_inner]
    intro p hp y hy
    have h := hT p hp y hy
    rw [real_inner_comm, D.inner_gradient_eq, real_inner_comm] at h
    exact h
  · rw [D.frontier_inner]
    exact D.ae_mem_boundary
  · rw [D.frontier_inner]
    intro p hp t ht
    let r := min r₀ t
    have h : 0 < r := lt_min hr ht
    have h1 := hlo p hp r h (min_le_left _ _)
    have h2 := h1.trans (measureReal_mono (μ := D.surfaceMeasure)
      (ball_subset_ball (min_le_right r₀ t)))
    have h3 : 0 < D.surfaceMeasure.real (ball p t) :=
      lt_of_lt_of_le (by positivity) h2
    exact ENNReal.toReal_pos_iff.mp h3 |>.1
  · intro p _ t ht
    rw [measureReal_def]
    exact (ENNReal.toReal_mono (by finiteness) (hup p t ht)).trans
      (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

end Szego.Geometry
