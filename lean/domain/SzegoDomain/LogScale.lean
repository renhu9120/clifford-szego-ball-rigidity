import SzegoDomain.LogCharge

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

def height (j : ℕ) : ℝ := j + 1
def tiny (j : ℕ) := Real.exp (-height j)
def normalized (j : ℕ) (f : V → ℝ) (x : V) := logPlus (tiny j) f x / height j

lemma height_ge (j : ℕ) : 1 ≤ height j := by unfold height; simp
lemma height_pos (j : ℕ) : 0 < height j := lt_of_lt_of_le one_pos (height_ge j)
lemma tiny_pos (j : ℕ) : 0 < tiny j := Real.exp_pos _
lemma tiny_le (j : ℕ) : tiny j ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (height_pos j).le)
lemma log_tiny (j : ℕ) : Real.log (tiny j) = -height j := Real.log_exp _
lemma height_inf : Tendsto height atTop atTop :=
  tendsto_atTop_mono (fun j => (le_add_of_nonneg_right zero_le_one : (j:ℝ) ≤ height j))
    tendsto_natCast_atTop_atTop

lemma tiny_zero : Tendsto tiny atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp height_inf)

lemma normalized_bound {C : ℝ} (j : ℕ) (hx : 0 ≤ f x) (he : f x ≤ C) :
    ‖normalized j f x‖ ≤ 1 + |C| := by
  have hp := tiny_pos j
  have h₁ := Real.log_le_log hp (le_add_of_nonneg_right hx)
  rw [log_tiny] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg hp hx)
  rw [Real.norm_eq_abs,abs_le,normalized,logPlus,le_div_iff₀ (height_pos j),
    div_le_iff₀ (height_pos j)]
  have hm := mul_le_mul_of_nonneg_right (height_ge j) (abs_nonneg C)
  constructor <;> nlinarith [height_ge j,le_abs_self C,tiny_le j]

lemma normalized_pos (hx : 0 < f x) :
    Tendsto (fun j => normalized j f x) atTop (𝓝 0) := by
  have he := tiny_zero.add_const (f x)
  rw [zero_add] at he
  exact (he.log hx.ne').div_atTop height_inf

lemma normalized_zero (hx : f x = 0) (j : ℕ) : normalized j f x = -1 := by
  rw [normalized,logPlus,hx,add_zero,log_tiny,neg_div,div_self (height_pos j).ne']

lemma normalized_bulk (h : Profile D f k) (hg : ContinuousOn g (closure D.inner)) :
    Tendsto (fun j => ∫ y in D.inner, normalized j f y * g y) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn h.smooth.continuousOn
  have hi := (inner_integrable_cont D hg).norm.const_mul (1 + |C|)
  have he := tendsto_integral_of_dominated_convergence _
    (F := fun j y => normalized j f y * g y) (f := fun _ => 0)
    (fun j => (inner_integrable_cont D
      (((h.reg (tiny_pos j)).continuousOn.div_const _).mul hg)).aestronglyMeasurable)
    hi (by
      intro j
      filter_upwards [ae_restrict_mem D.isOpen_inner.measurableSet] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (normalized_bound j (h.nonneg _ (subset_closure hy))
        ((le_abs_self _).trans (hC _ (subset_closure hy)))) (norm_nonneg _))
    (h.pos.mono fun y hy => by simpa only [zero_mul] using (normalized_pos hy).mul_const (g y))
  rwa [integral_zero] at he


end Szego.Geometry.Counting
