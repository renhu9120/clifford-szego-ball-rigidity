import SzegoDomain.LogWall

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

structure BoundaryData (D : SmoothDomain 2) (f k : V → ℝ) : Prop where
  regular : Regular D f
  nn : ∀ x ∈ closure D.inner, 0 ≤ f x
  nz : ∀ᵐ x ∂D.surfaceMeasure, 0 < f x
  integ : Integrable k D.surfaceMeasure
  robin : ∀ x ∈ D.boundary, outward D f x = k x * f x

lemma Profile.data (h : Profile D f k) : BoundaryData D f k :=
  ⟨h.smooth,h.nonneg,h.wall_positive,D.integrable_of_continuousOn h.continuous,h.slope⟩

namespace BoundaryData

lemma reg (h : BoundaryData D f k) (ht : 0 < t) : Regular D (logPlus t f) :=
  fun _ hy => ((contDiffWithinAt_const (c := t)).add (h.regular _ hy)).log
    (add_pos_of_pos_of_nonneg ht (h.nn _ hy)).ne'

lemma flux (h : BoundaryData D f k) (ht : 0 < t) (hy : y ∈ D.boundary) :
    outward D (logPlus t f) y = k y * (f y / (t+f y)) := by
  have hp := h.nn y (wall_closure D hy)
  rw [log_out h.regular (wall_closure D hy) (by positivity),h.robin y hy,div_eq_mul_inv]
  ring

lemma outward_bound (h : BoundaryData D f k) (ht : 0 < t) (hy : y ∈ D.boundary) :
    ‖outward D (logPlus t f) y‖ ≤ ‖k y‖ := by
  have hp := h.nn y (wall_closure D hy)
  rw [h.flux ht hy,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ f y / (t+f y))]
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (by positivity)).mpr
    (le_add_of_nonneg_left ht.le))

theorem total (h : BoundaryData D f k) {s : ℕ → ℝ}
    (hs : ∀ j, 0 < s j) (ht : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in D.inner, Δ D (logPlus (s j) f) x) atTop
      (𝓝 (∫ y, k y ∂D.surfaceMeasure)) := by
  simp_rw [fun j => gauss (h.reg (hs j))]
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    (D.integrable_of_continuousOn (outward_cont (h.reg (hs j)))).aestronglyMeasurable)
    h.integ.norm (fun j => D.ae_mem_boundary.mono fun _ hy => h.outward_bound (hs j) hy) ?_
  filter_upwards [D.ae_mem_boundary,h.nz] with y hy hp
  have hh := (tendsto_const_nhds (x := f y)).div (ht.add_const (f y))
    (by rw [zero_add];exact hp.ne')
  rw [zero_add,div_self hp.ne'] at hh
  simpa only [fun j => h.flux (hs j) hy,mul_one,Pi.div_apply] using hh.const_mul (k y)

lemma cross_limit {l : V → ℝ} (h : BoundaryData D f k) (h' : BoundaryData D g l)
    {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) :
    Tendsto (fun j => ∫ y, normalized j f y * outward D (logPlus (s j) g) y ∂D.surfaceMeasure)
      atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn h.regular.continuousOn
  have hh := tendsto_integral_of_dominated_convergence _
    (F := fun j y => normalized j f y * outward D (logPlus (s j) g) y) (f := fun _ => 0)
    (fun j => (D.integrable_of_continuousOn ((((h.reg (tiny_pos j)).continuousOn.mono
      (wall_closure D)).div_const _).mul (outward_cont (h'.reg (hs j))))).aestronglyMeasurable)
    (h'.integ.norm.const_mul (1+|C|)) (by
      intro j
      filter_upwards [D.ae_mem_boundary] with y hy
      rw [norm_mul]
      exact mul_le_mul (normalized_bound j (h.nn _ (wall_closure D hy))
        ((le_abs_self _).trans (hC _ (wall_closure D hy)))) (h'.outward_bound (hs j) hy)
        (norm_nonneg _) (by positivity)) (by
      filter_upwards [D.ae_mem_boundary,h.nz] with y hy hp
      have ht := (normalized_pos hp).norm.mul_const ‖l y‖
      rw [norm_zero,zero_mul] at ht
      apply squeeze_zero_norm _ ht
      intro j
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h'.outward_bound (hs j) hy) (norm_nonneg _))
  rwa [integral_zero] at hh

end BoundaryData

end Szego.Geometry.Counting
