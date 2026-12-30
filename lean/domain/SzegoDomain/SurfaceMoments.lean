import SzegoDomain.PoleQuantifier

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Low
open KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

lemma level_test (hq : Exhaustion D a Q) {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0))
    (hl : ∀ i, Level D (Q i) (τ i))
    {f : V → ℝ} (hc : ContinuousOn f (closure D.inner))
    (hs : ∀ ε : ℝ, 0 < ε → ∃ g : V → ℝ, ContDiff ℝ 1 g ∧
      ∀ p ∈ D.boundary, |f p-g p| < ε) :
    Tendsto (fun i => ∫ x, f x ∂(Q i).surfaceMeasure) atTop (𝓝 (∫ x, f x ∂D.surfaceMeasure)) := by
  let M := D.surfaceMeasure.real univ
  have hM : 0 ≤ M := measureReal_nonneg
  have hb (g : V → ℝ) (hg : ContDiff ℝ 1 g) (P : SmoothDomain d)
      (hP : P.boundary ⊆ closure D.inner)
      (ε : ℝ) (he : ∀ y ∈ P.boundary, |f y-g y| < ε) :
      dist (∫ x, f x ∂P.surfaceMeasure) (∫ x, g x ∂P.surfaceMeasure) ≤ ε*P.surfaceMeasure.real univ := by
    rw [dist_eq_norm,← integral_sub (P.integrable_of_continuousOn (hc.mono hP))
      (P.integrable_of_continuousOn hg.continuous.continuousOn)]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [P.ae_mem_boundary] with y hy
    rw [Real.norm_eq_abs]
    exact (he _ hy).le
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε/(4*(M+1))
  have hp : 0 < η := by unfold η;positivity
  obtain ⟨g,hg,he⟩ := hs η hp
  have hy := hb g hg D (wall_closure D) η he
  have hw : ∀ᶠ i in atTop, ∀ y ∈ (Q i).boundary, y ∈ closure D.inner → |f y-g y| < η := by
    apply hq.neighborhood
    intro y h
    have h1 := ((hc y (wall_closure _ h)).sub hg.continuous.continuousWithinAt).abs
    exact eventually_nhdsWithin_iff.mp (h1.tendsto.eventually (gt_mem_nhds (he y h)))
  filter_upwards [hw,hq.area.eventually (gt_mem_nhds (lt_add_one M)),
    (Metric.tendsto_nhds.mp (level_integrals hq ht hl hg)) (ε/4) (by positivity)] with i hw' hhi hh
  have hP : (Q i).boundary ⊆ closure D.inner :=
    ((wall_closure (Q i)).trans (hq.inside i)).trans subset_closure
  have hi := hb g hg (Q i) hP η (fun y h => hw' y h (hP h))
  have h1 := mul_lt_mul_of_pos_left (show (Q i).surfaceMeasure.real univ < M+1 from hhi) hp
  have h2 : η*(4*(M+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have h3 : dist (∫ x, g x ∂D.surfaceMeasure) (∫ x, f x ∂D.surfaceMeasure) ≤ η*M := by
    rw [dist_comm];exact hy
  refine (dist_triangle _ (∫ x, g x ∂(Q i).surfaceMeasure) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add hi (dist_triangle _ (∫ x, g x ∂D.surfaceMeasure) _)) ?_
  linarith

lemma test_composition (hd : 2 ≤ d) (ha : a ∈ D.inner)
    {H : Ops d → ℝ} (hh : ContDiff ℝ 1 H) :
    ∀ ε : ℝ, 0 < ε → ∃ g : V → ℝ, ContDiff ℝ 1 g ∧
      ∀ p ∈ D.boundary, |H (closedKernel D ha p)-g p| < ε := by
  obtain ⟨_,hs⟩ := normal_factor D
  obtain ⟨f,hf,_⟩ := smooth_approximation hs hd ha
  let L := H
  let T : WallMap D → C(D.boundary,ℝ) := fun u => ⟨L ∘ u,hh.continuous.comp u.continuous⟩
  have ht : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T
      (hh.continuous.comp (continuous_fst.eval continuous_snd))
  intro ε hε
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp ((ht.tendsto _).comp hf) ε hε).exists
  refine ⟨H ∘ (f i).val,hh.comp ((f i).reg.of_le (by simp)),fun y hy => ?_⟩
  let u := restrictWall D (trace_continuous D hd ha)
  have h : dist (T u) (T ((f i).wall D)) < ε := by rw [dist_comm];exact hi
  have he := (ContinuousMap.dist_apply_le_dist (⟨y,hy⟩ : D.boundary)).trans_lt h
  rw [Real.dist_eq] at he
  rw [closed_wall D ha hy]
  exact he

end Low
end Szego.Geometry
