import SzegoDomain.DiagonalBound

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Variation

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


lemma approx_scalar {s : Set V} (hs : IsCompact s) {f : V → ℝ} (hc : ContinuousOn f s)
    (ε : ℝ) (hε : 0 < ε) : ∃ g : V → ℝ, ContDiff ℝ 1 g ∧ ∀ y ∈ s, |f y - g y| < ε := by
  let P := fun T : Set V => ∃ χ g : V → ℝ, ContDiff ℝ 1 χ ∧ ContDiff ℝ 1 g ∧
    (∀ y, χ y ∈ Icc (0:ℝ) 1) ∧ (∀ y ∈ T, χ y = 1) ∧
    ∀ y ∈ s, |χ y*f y-g y| ≤ χ y * (ε/2)
  suffices h : P s by
    obtain ⟨χ,g,_,hg,_,he,hh⟩ := h
    refine ⟨g,hg,fun y hy => ?_⟩
    have hv := hh y hy
    rw [he y hy,one_mul,one_mul] at hv
    exact hv.trans_lt (half_lt_self hε)
  apply hs.induction_on (p := P)
  · exact ⟨fun _ => 0,fun _ => 0,contDiff_const,contDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩,
      fun _ h => False.elim h,fun _ _ => by simp⟩
  · rintro u v huv ⟨χ,g,hχ,hg,hb,he,hh⟩
    exact ⟨χ,g,hχ,hg,hb,fun _ hy => he _ (huv hy),hh⟩
  · rintro u v ⟨χ,g,hχ,hg,hb,he,hh⟩ ⟨φ,w,hφ,hw,hd,ht,hk⟩
    refine ⟨fun y => χ y + (1-χ y)*φ y,fun y => g y + (1-χ y)*w y,
      hχ.add ((contDiff_const.sub hχ).mul hφ),hg.add ((contDiff_const.sub hχ).mul hw),?_,?_,?_⟩
    · intro y
      obtain ⟨h1,h2⟩ := hb y
      obtain ⟨h3,h4⟩ := hd y
      exact ⟨by nlinarith,by nlinarith⟩
    · rintro y (hy|hy)
      · simp [he _ hy]
      · simp [ht _ hy]
    · intro y hy
      dsimp only
      rw [show (χ y+(1-χ y)*φ y)*f y - (g y+(1-χ y)*w y) =
        (χ y*f y-g y)+(1-χ y)*(φ y*f y-w y) by ring]
      have hu := sub_nonneg.mpr (hb y).2
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hu]
      refine (add_le_add (hh y hy) (mul_le_mul_of_nonneg_left (hk y hy) hu)).trans_eq ?_
      ring
  · intro y hy
    obtain ⟨r,hr,h⟩ := Metric.continuousWithinAt_iff.mp (hc y hy) (ε/2) (half_pos hε)
    let χ : ContDiffBump y := ⟨r/2,r,by positivity,by linarith⟩
    refine ⟨closedBall y χ.rIn,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y χ.rIn_pos),
      χ,fun z => χ z * f y,χ.contDiff,χ.contDiff.mul contDiff_const,fun _ => ⟨χ.nonneg,χ.le_one⟩,
      fun _ hz => χ.one_of_mem_closedBall hz,?_⟩
    intro z hz
    dsimp only
    rw [← mul_sub,abs_mul,abs_of_nonneg χ.nonneg]
    by_cases hv : dist z y < r
    · exact mul_le_mul_of_nonneg_left (by rw [← Real.dist_eq];exact (h hz hv).le) χ.nonneg
    · simp [χ.zero_of_le_dist (le_of_not_gt hv)]

lemma boundary_limit {Q : ℕ → SmoothDomain d} (hq : Exhaustion D a Q)
    {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) (hl : ∀ i, Level D (Q i) (τ i))
    {f : V → ℝ} (hc : ContinuousOn f (closure D.inner)) :
    Tendsto (fun i => ∫ x, f x ∂(Q i).surfaceMeasure) atTop (𝓝 (∫ x, f x ∂D.surfaceMeasure)) :=
  Low.level_test hq ht hl hc (approx_scalar D.isCompact_boundary (hc.mono (wall_closure D)))


end Szego.Geometry.Variation
