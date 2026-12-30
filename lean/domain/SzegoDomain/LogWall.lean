import SzegoDomain.LogScale

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

lemma rho_reg (D : SmoothDomain 2) : Regular D D.ρ :=
  (D.contDiff.of_le (by simp)).contDiffOn

lemma rho_pos (hy : y ∈ D.boundary) : 0 < outward D D.ρ y := by
  have hh := (D.differentiable y).hasFDerivAt.hasFDerivWithinAt
    (s := closure D.inner)
  rw [outward,diff,hh.fderivWithin (unique_closure D _ (wall_closure D hy)),
    ← inner_gradient_left,real_inner_comm,D.inner_gradient_eq,real_inner_self_eq_norm_sq,
    D.norm_normal_of_mem_boundary hy,one_pow,mul_one]
  exact norm_pos_iff.mpr (D.gradient_ne_zero _ hy)

lemma Profile.log_flux (h : Profile D f k) (j : ℕ) :
    (∫ x in D.inner, normalized j f x * Δ D D.ρ x) ≤
      ∫ y, normalized j f y * outward D D.ρ y ∂D.surfaceMeasure := by
  let u := logPlus (tiny j) f
  have h1 : (∫ y, D.ρ y * outward D u y ∂D.surfaceMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [show D.ρ y = 0 from hy,zero_mul];rfl
  have h2 : (∫ x in D.inner, D.ρ x * Δ D u x) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem D.isOpen_inner.measurableSet,h.charge_nn (tiny_pos j)] with x hx hz
    exact mul_nonpos_of_nonpos_of_nonneg (show D.ρ x < 0 from hx).le hz
  have he := green (h.reg (tiny_pos j)) (rho_reg D)
  change (∫ x in D.inner, u x * Δ D D.ρ x) - (∫ x in D.inner, D.ρ x * Δ D u x) =
    (∫ y, u y * outward D D.ρ y ∂D.surfaceMeasure) -
    (∫ y, D.ρ y * outward D u y ∂D.surfaceMeasure) at he
  rw [h1,sub_zero] at he
  simp only [normalized,div_mul_eq_mul_div,integral_div]
  have hh : (∫ x in D.inner, u x * Δ D D.ρ x) ≤
      ∫ y, u y * outward D D.ρ y ∂D.surfaceMeasure := by linarith
  exact div_le_div_of_nonneg_right hh (height_pos j).le

theorem Profile.wall_positive (h : Profile D f k) :
    ∀ᵐ y ∂D.surfaceMeasure, 0 < f y := by
  let Z := D.boundary ∩ f ⁻¹' ({0} : Set ℝ)
  have hz : MeasurableSet Z := ((h.smooth.continuousOn.mono (wall_closure D)).preimage_isClosed_of_isClosed
    D.isCompact_boundary.isClosed isClosed_singleton).measurableSet
  let g := outward D D.ρ
  have hg : ContinuousOn g D.boundary := outward_cont (rho_reg D)
  have hi := D.integrable_of_continuousOn hg
  obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn h.smooth.continuousOn
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun j y => normalized j f y * g y) (f := fun y => -(Z.indicator g y))
    (fun y => (1+|C|)*‖g y‖) (fun j =>
      (D.integrable_of_continuousOn ((((h.reg (tiny_pos j)).continuousOn.mono
        (wall_closure D)).div_const _).mul hg)).aestronglyMeasurable)
    (hi.norm.const_mul _) (by
      intro j
      filter_upwards [D.ae_mem_boundary] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (normalized_bound j (h.nonneg _ (wall_closure D hy))
        ((le_abs_self _).trans (hC _ (wall_closure D hy)))) (norm_nonneg _)) (by
      filter_upwards [D.ae_mem_boundary] with y hy
      rcases (h.nonneg y (wall_closure D hy)).eq_or_lt with he|hp
      · have hm : y ∈ Z := ⟨hy,he.symm⟩
        simp only [normalized_zero he.symm,neg_one_mul,indicator_of_mem hm]
        exact tendsto_const_nhds
      · have hm : y ∉ Z := fun h' => hp.ne' h'.2
        simpa only [indicator_of_notMem hm,neg_zero,zero_mul] using (normalized_pos hp).mul_const (g y))
  have h1 := le_of_tendsto_of_tendsto (normalized_bulk h (lap_cont (rho_reg D))) ht
    (Eventually.of_forall h.log_flux)
  rw [integral_neg,neg_nonneg] at h1
  have hp : 0 ≤ᵐ[D.surfaceMeasure] Z.indicator g := by
    filter_upwards [D.ae_mem_boundary] with y hy
    by_cases hm : y ∈ Z
    · rw [indicator_of_mem hm]; exact (rho_pos hy).le
    rw [indicator_of_notMem hm];exact le_rfl
  have hh := (integral_eq_zero_iff_of_nonneg_ae hp (hi.indicator hz)).mp
    (le_antisymm h1 (integral_nonneg_of_ae hp))
  filter_upwards [D.ae_mem_boundary,hh] with y hy hw
  refine (h.nonneg _ (wall_closure D hy)).lt_of_ne fun he => ?_
  rw [indicator_of_mem (show y ∈ Z from ⟨hy,he.symm⟩)] at hw
  exact (rho_pos hy).ne' hw


end Szego.Geometry.Counting
