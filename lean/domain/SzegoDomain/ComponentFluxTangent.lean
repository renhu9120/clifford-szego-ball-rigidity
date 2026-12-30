import SzegoDomain.ComponentFluxDerivative

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.ComponentFlux
open KS Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y z p a : Space 2} {C : Set (Space 2)}


lemma separate_compact {S U : Set V} (hs : IsCompact S) (ho : IsOpen U) (hsu : S ⊆ U) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ S, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      ∀ x ∉ U, χ x = 0 := by
  apply hs.induction_on (p := fun T => ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x ∈ T, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ ∀ x ∉ U, χ x = 0)
  · exact ⟨fun _ => 0,contDiff_const,fun _ hx => False.elim hx,fun _ _ => rfl⟩
  · rintro s t h ⟨χ,hχ,he,hz⟩
    exact ⟨χ,hχ,fun x hx => he x (h hx),hz⟩
  · rintro s t ⟨f,hf,h1,h2⟩ ⟨g,hg,h3,h4⟩
    refine ⟨fun x => 1-(1-f x)*(1-g x),contDiff_const.sub
      ((contDiff_const.sub hf).mul (contDiff_const.sub hg)),?_,?_⟩
    · rintro x (hx|hx)
      · filter_upwards [h1 x hx] with y hy
        simp [hy]
      · filter_upwards [h3 x hx] with y hy
        simp [hy]
    · intro x hx
      simp [h2 x hx,h4 x hx]
  · intro y hy
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hsu hy))
    let χ : ContDiffBump y := ⟨r/2,r,by positivity,by linarith⟩
    refine ⟨ball y χ.rIn,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y χ.rIn_pos),
      χ,χ.contDiff,fun x hx => ?_,fun _ hx =>
        χ.zero_of_le_dist (le_of_not_gt (fun hh => hx (h hh)))⟩
    exact eventually_of_mem (isOpen_ball.mem_nhds hx) fun _ h' => χ.one_of_mem_closedBall
      (ball_subset_closedBall h')

lemma Piece.cut (h : Piece D C) (hz : z ∉ C) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, χ y = 1) ∧
      ∀ x ∈ (D.boundary \ C) ∪ {z}, ∀ᶠ y in 𝓝 x, χ y = 0 := by
  have he : Disjoint C ((D.boundary \ C) ∪ {z}) := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    rcases h₂ with h₂|rfl
    · exact h₂.2 h₁
    · exact hz h₁
  obtain ⟨U,W,ho,hw,hsub,hsub',hd⟩ :=
    normal_separation h.compact.isClosed (h.other.isClosed.union isClosed_singleton) he
  obtain ⟨χ,hχ,h₁,h₂⟩ := separate_compact h.compact ho hsub
  exact ⟨χ,hχ,h₁,fun _ hx => eventually_of_mem (hw.mem_nhds (hsub' hx))
    fun _ hy => h₂ _ (fun hu => disjoint_left.mp hd hu hy)⟩

lemma Piece.tangent_zero (h : Piece D C) (hz : z ∉ C) {f : V → ℝ}
    (hf : ∀ y ≠ z, ContDiffAt ℝ ∞ f y) (i j : Fin 2) :
    (∫ y in C, along (tangent D.normal i j) f y ∂D.surfaceMeasure) = 0 := by
  obtain ⟨χ,hχ,he,hw⟩ := h.cut hz
  let F := fun y => χ y * f y
  have hh : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y = z
    · subst y
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hw z (Or.inr rfl)] with w he
      simp [F,he]
    exact hχ.contDiffAt.mul (hf _ hy)
  rw [← integral_indicator h.compact.measurableSet]
  refine Eq.trans (integral_congr_ae ?_) (tangent_integral D (N := D.normal) (fun _ _ => rfl) hh i j)
  filter_upwards [D.ae_mem_boundary] with y hy
  by_cases hc : y ∈ C
  · have hf' : f =ᶠ[𝓝 y] F := by
      filter_upwards [he _ hc] with q hq
      simp [F,hq]
    rw [indicator_of_mem hc,along,along,hf'.fderiv_eq]
  · have hf' : F =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [hw y (Or.inl ⟨hy,hc⟩)] with q hq
      simp [F,hq]
    rw [indicator_of_notMem hc,along,hf'.fderiv_eq]
    simp


end Szego.Geometry.ComponentFlux
