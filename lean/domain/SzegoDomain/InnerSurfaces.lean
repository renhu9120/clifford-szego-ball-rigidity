import SzegoDomain.ApproximatingField

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma collar_normal (D : SmoothDomain d) :
    ∃ η : V → V, ContDiff ℝ 1 η ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ x, |D.ρ x| ≤ δ → η x = D.normal x := by
  obtain ⟨r,hr,_,c,hc,h⟩ := D.exists_collar
  let χ : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  let η := fun x => χ (D.ρ x) • D.normal x
  refine ⟨η,contDiff_iff_contDiffAt.mpr ?_,r/4,by positivity,?_⟩
  · intro x
    by_cases hx : |D.ρ x| ≤ r
    · have hχ : ContDiff ℝ 1 χ := χ.contDiff
      have hg : gradient D.ρ x ≠ 0 := norm_pos_iff.mp (hc.trans_le (h x hx))
      have hs : {y | gradient D.ρ y ≠ 0} ∈ 𝓝 x :=
        (isOpen_ne_fun D.continuous_gradient continuous_const).mem_nhds hg
      exact (hχ.comp (D.contDiff.of_le (by simp))).contDiffAt.smul
        ((D.contDiffOn_normal.contDiffAt hs).of_le (by simp))
    · refine (contDiffAt_const (c := (0:V))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const D.continuous.abs).mem_nhds
        (show x ∈ {y | r < |D.ρ y|} from lt_of_not_ge hx)] with y hy
      have he : χ (D.ρ y) = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero];change r/2 ≤ _;linarith [show r < |D.ρ y| from hy])
      unfold η
      rw [he,zero_smul]
  · intro x hx
    have he : χ (D.ρ x) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero];exact hx)
    unfold η
    rw [he,one_smul]

lemma normal_flux_area (P : SmoothDomain d) {η : V → V} (hs : ContDiff ℝ 1 η)
    (he : ∀ y ∈ P.boundary, η y = P.normal y) :
    (∫ x in P.inner, ballDiv (innerSL ℝ ∘ η) x) = P.surfaceMeasure.real univ := by
  have hc : ContDiff ℝ 1 (innerSL ℝ ∘ η) := (innerSL ℝ (E := V)).contDiff.comp hs
  rw [domain_divergence P (fun _ _ => hc.contDiffAt)]
  have h : (fun x => (innerSL ℝ ∘ η) x (P.normal x)) =ᶠ[ae P.surfaceMeasure]
      fun _ => (1:ℝ) := by
    filter_upwards [P.ae_mem_boundary] with y hy
    rw [Function.comp_apply,he y hy,innerSL_apply_apply,real_inner_self_eq_norm_sq,
      P.norm_normal_of_mem_boundary hy,one_pow]
  rw [integral_congr_ae h,integral_const,smul_eq_mul,mul_one]

structure Exhaustion (D : SmoothDomain d) (a : V) (P : ℕ → SmoothDomain d) : Prop where
  inside : ∀ i, closure (P i).inner ⊆ D.inner
  pole : ∀ i, a ∈ (P i).inner
  normal : ∀ i, (P i).normal = D.normal
  mono : Monotone (fun i => (P i).inner)
  cover : (⋃ i, (P i).inner) = D.inner
  area : Tendsto (fun i => (P i).surfaceMeasure.real univ) atTop (𝓝 (D.surfaceMeasure.real univ))

theorem exhaustion_levels (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    ∃ (P : ℕ → SmoothDomain d) (t : ℕ → ℝ), Exhaustion D a P ∧
      Tendsto t atTop (𝓝 0) ∧ (∀ i, 0 < t i) ∧ ∀ i, (P i).ρ = fun y => D.ρ y + t i := by
  obtain ⟨η,hη,δ,hδ,he⟩ := collar_normal D
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp (shifted_domain D)
  have hneg : 0 < -D.ρ a := neg_pos.mpr ha
  obtain ⟨t,ht,hl,htend⟩ := exists_seq_strictAnti_tendsto' (lt_min (lt_min hr hδ) hneg)
  have hP (i : ℕ) : ∃ P : SmoothDomain d, P.ρ = fun y => D.ρ y + t i := by
    have h1 := (hl i).1
    have h2 := lt_of_lt_of_le (hl i).2 ((min_le_left _ _).trans (min_le_left _ _))
    exact hs ⟨by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos h1];exact h2,h1⟩
  choose P hP using hP
  have hn (i) : (P i).normal = D.normal := by
    funext y
    have hg : gradient (P i).ρ y = gradient D.ρ y := by
      unfold gradient
      rw [hP i,((D.differentiable y).hasFDerivAt.add_const (t i)).fderiv]
    rw [SmoothDomain.normal,hg]
    rfl
  have hm : Monotone (fun i => (P i).inner) := by
    intro i j hij y hy
    change (P i).ρ y < 0 at hy
    change (P j).ρ y < 0
    rw [hP i] at hy
    rw [hP j]
    exact lt_of_le_of_lt (add_le_add_right (ht.antitone hij) _) hy
  have hi (i) : closure (P i).inner ⊆ D.inner := by
    rw [(P i).closure_inner,hP i]
    exact fun _ hy => show _ < (0:ℝ) from lt_of_lt_of_le (lt_add_of_pos_right _ (hl i).1) hy
  have hu : (⋃ i, (P i).inner) = D.inner := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hx⟩
      exact hi i (subset_closure hx)
    · intro hx
      obtain ⟨i,hx'⟩ := (htend.eventually (gt_mem_nhds (show 0 < -D.ρ x from neg_pos.mpr hx))).exists
      refine ⟨i,?_⟩
      change (P i).ρ x < 0
      rw [hP i];linarith [show t i < -D.ρ x from hx']
  refine ⟨P,t,⟨hi,?_,hn,hm,hu,?_⟩,htend,fun i => (hl i).1,hP⟩
  · intro i
    change (P i).ρ a < 0
    rw [hP i]
    linarith [lt_of_lt_of_le (hl i).2 (min_le_right _ _)]
  · have h0 := normal_flux_area D hη (fun y hy => he y (by
      rw [show D.ρ y = 0 from hy,abs_zero];exact hδ.le))
    have hp (i) : (∫ x in (P i).inner, ballDiv (innerSL ℝ ∘ η) x) = (P i).surfaceMeasure.real univ := by
      apply normal_flux_area _ hη
      intro y hy
      rw [hn i]
      apply he
      change (P i).ρ y = 0 at hy
      rw [hP i] at hy
      rw [show D.ρ y = -t i by linarith,abs_neg,abs_of_pos (hl i).1]
      exact (hl i).2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hJ : ContDiff ℝ 1 (innerSL ℝ ∘ η) := (innerSL ℝ (E := V)).contDiff.comp hη
    have hI : IntegrableOn (ballDiv (innerSL ℝ ∘ η)) (⋃ i, (P i).inner) := by
      rw [hu]
      exact inner_integrable_cont D fun _ _ => (continuous_div hJ.contDiffAt).continuousWithinAt
    have H := tendsto_setIntegral_of_monotone (fun i => (P i).isOpen_inner.measurableSet) hm hI
    simp_rw [hp,hu,h0] at H
    exact H

theorem exhaustion (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    ∃ P : ℕ → SmoothDomain d, Exhaustion D a P := by
  obtain ⟨P,_,hp,_⟩ := exhaustion_levels D ha
  exact ⟨P,hp⟩

end KS
end Szego.Geometry
