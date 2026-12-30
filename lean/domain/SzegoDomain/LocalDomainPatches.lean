import SzegoDomain.LocalDomainNormals

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.LocalDomain
open KS Para.Covariance
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {U S W : Set (Space d)} {x y p : Space d}
variable {ρ f g : Space d → ℝ}


structure Fits (U S : Set V) (f : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  outside : ∀ y ∉ U, 0 ≤ f y
  inside : ∀ y ∈ U, f y ≤ 0
  wall : ∀ y ∈ frontier U, f y = 0
  negative : ∀ y ∈ S, y ∈ U → f y < 0
  positive : ∀ y ∈ S, y ∉ closure U → 0 < f y
  normal : ∀ y ∈ S, y ∈ frontier U → gradient f y ≠ 0

lemma Fits.mono (h : Fits U S f) (hs : W ⊆ S) : Fits U W f :=
  ⟨h.smooth,h.outside,h.inside,h.wall,fun _ hy => h.negative _ (hs hy),
    fun _ hy => h.positive _ (hs hy),fun _ hy => h.normal _ (hs hy)⟩

lemma Fits.combine (h : Fits U S f) (k : Fits U W g) (hl : LocalBoundary U) :
    Fits U (S ∪ W) (fun y => f y + g y) := by
  refine ⟨h.smooth.add k.smooth,fun y hy => add_nonneg (h.outside _ hy) (k.outside _ hy),
    fun y hy => add_nonpos (h.inside _ hy) (k.inside _ hy),
    fun y hy => by rw [h.wall _ hy,k.wall _ hy,add_zero],?_,?_,?_⟩
  · rintro y (hs|hw) hy
    · exact add_neg_of_neg_of_nonpos (h.negative y hs hy) (k.inside _ hy)
    · exact add_neg_of_nonpos_of_neg (h.inside _ hy) (k.negative y hw hy)
  · rintro y (hs|hw) hy
    · exact add_pos_of_pos_of_nonneg (h.positive y hs hy) (k.outside _ (fun hh => hy (subset_closure hh)))
    · exact add_pos_of_nonneg_of_pos (h.outside _ (fun hh => hy (subset_closure hh))) (k.positive y hw hy)
  · intro y hy hm
    obtain ⟨v,hv⟩ := hl.axis hm
    have hf := h.smooth.differentiable (by simp) y
    have hg := k.smooth.differentiable (by simp) y
    have h₁ := hv f hf (h.wall y hm) h.outside
    have h₂ := hv g hg (k.wall y hm) k.outside
    have hp : 0 < pd v (fun z => f z + g z) y := by
      rw [pd,(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv,add_apply]
      rcases hy with h'|h'
      · exact add_pos_of_pos_of_nonneg (h₁.2 (h.normal y h' hm)) h₂.1
      · exact add_pos_of_nonneg_of_pos h₁.1 (h₂.2 (k.normal y h' hm))
    intro he
    rw [pd,← inner_gradient_left,he,inner_zero_left] at hp
    exact lt_irrefl _ hp

lemma local_data (ho : IsOpen U) (hl : LocalBoundary U) (p : V) :
    ∃ ρ : V → ℝ, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ ρ y ∧
      (y ∈ U ↔ ρ y < 0) ∧ (y ∈ frontier U ↔ ρ y = 0) ∧
      (y ∈ frontier U → gradient ρ y ≠ 0) := by
  by_cases hm : p ∈ U
  · refine ⟨fun _ => -1,?_⟩
    filter_upwards [ho.mem_nhds hm] with y hy
    have hn : y ∉ frontier U := by rw [ho.frontier_eq];exact fun h => h.2 hy
    simp [contDiffAt_const,hy,hn]
  by_cases hc : p ∈ closure U
  · have hp : p ∈ frontier U := by rw [ho.frontier_eq];exact ⟨hc,hm⟩
    obtain ⟨W,ρ,hw,hs,hρ,_,hn,he⟩ := hl p hp
    have hg : ContinuousAt (gradient ρ) p :=
      (toDual ℝ V).symm.continuous.continuousAt.comp
        ((hρ.contDiffAt (hw.mem_nhds hs)).continuousAt_fderiv (by simp))
    refine ⟨ρ,?_⟩
    filter_upwards [hw.mem_nhds hs,hg.eventually (isOpen_ne.mem_nhds hn)] with y hy hy'
    have hd := hρ.contDiffAt (hw.mem_nhds hy)
    refine ⟨hd,he _ hy,regular_side ho (hd.differentiableAt (by simp)) hy' ?_,fun _ => hy'⟩
    exact eventually_of_mem (hw.mem_nhds hy) he
  · refine ⟨fun _ => 1,?_⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    have hn : y ∉ frontier U := fun h => hy (frontier_subset_closure h)
    have h' : y ∉ U := fun h => hy (subset_closure h)
    simp [contDiffAt_const,h',hn]


end Szego.Geometry.LocalDomain
