import SzegoDomain.ArcMeasureCurvature

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


open Turning
variable {a : Space 2}

variable {b : Space 2}

lemma shift_inside {r ε : ℝ} (h : Rolling Ω.inner Ω.normal r) (hε : 0 < ε)
    (hr : ε < r) (hp : p ∈ Ω.boundary) : p - ε • Ω.normal p ∈ Ω.inner := by
  apply h.inner_ball p (by rwa [Ω.frontier_inner])
  rw [mem_ball,dist_eq_norm,sub_sub_sub_cancel_left,← sub_smul,
    norm_smul,Ω.norm_normal_of_mem_boundary hp,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr hr.le)]
  linarith

/-- Transfer a branch of the logarithm from an open domain to each closed
boundary trajectory. A small normal shift moves all evaluation points
inside; a single principal logarithm corrects the shift. -/
lemma Orbit.log_on_curve (h : Orbit Ω γ) (hb : b ∉ closure Ω.inner)
    (hp : Function.Periodic γ T) {L : E → ℂ} (hl : ContinuousOn L Ω.inner)
    (he : ∀ y ∈ Ω.inner, Complex.exp (L y) = point.symm y-point.symm b) :
    ∃ H : ℝ → ℂ, Continuous H ∧ Function.Periodic H T ∧
      ∀ s, Complex.exp (H s) = path γ s - point.symm b := by
  obtain ⟨r,hr⟩ := smooth_rolling Ω
  obtain ⟨δ,hδ,hsep⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hb)
  let ε := min r δ / 2
  have hε : 0 < ε := half_pos (lt_min hr.pos hδ)
  have h1 : ε < r := by unfold ε;linarith [hr.pos,min_le_left r δ]
  have h2 : ε < δ := by unfold ε;linarith [min_le_right r δ]
  let η (s) := γ s - ε • Ω.normal (γ s)
  have hη (s) : η s ∈ Ω.inner := shift_inside hr hε h1 (h.wall s)
  have hn : Continuous (fun s => Ω.normal (γ s)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (normal_regular (h.wall s)).continuousAt.comp h.continuous.continuousAt
  have hc : Continuous η := h.continuous.sub ((continuous_const (y := ε)).smul hn)
  let u (s) := point.symm (γ s) - point.symm b
  let v (s) := point.symm (η s) - point.symm b
  have hu (s) : ε < ‖u s‖ := by
    unfold u
    rw [← map_sub,LinearIsometryEquiv.norm_map,← dist_eq_norm]
    exact h2.trans_le (le_of_not_gt fun hh => hsep (mem_ball.mpr hh)
      (wall_closure Ω (h.wall _)))
  have hne (s) := norm_pos_iff.mp (hε.trans (hu s))
  have hs (s) : v s / u s ∈ Complex.slitPlane := by
    apply close_ratio (hne s)
    unfold v u
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← map_sub,LinearIsometryEquiv.norm_map,
      show η s - γ s = -(ε • Ω.normal (γ s)) by unfold η;abel,norm_neg,norm_smul,
      Ω.norm_normal_of_mem_boundary (h.wall s),mul_one,Real.norm_of_nonneg hε.le]
    exact hu s
  let H (s) := L (η s) - Complex.log (v s / u s)
  have hv : Continuous v := (point.symm.continuous.comp hc).sub continuous_const
  have hw : Continuous u := (point.symm.continuous.comp h.continuous).sub continuous_const
  refine ⟨H,(hl.comp_continuous hc hη).sub ((hv.div hw hne).clog hs),?_,?_⟩
  · intro s
    simp only [H,v,u,η,hp s]
  · intro s
    change Complex.exp (L (η s) - Complex.log (v s / u s)) = u s
    have hv' : v s ≠ 0 := by
      change point.symm (η s) - point.symm b ≠ 0
      rw [← he _ (hη s)];exact Complex.exp_ne_zero _
    rw [Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero (hs s)),he _ (hη s)]
    change v s / (v s / u s) = u s
    have hh := hne s
    field_simp


end Szego.Geometry.Para.Plane.Flow
