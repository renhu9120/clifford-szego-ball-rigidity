import SzegoDomain.MainTheorems

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.LocalDomain
open KS Para.Covariance
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {U S W : Set (Space d)} {x y p : Space d}
variable {ρ f g : Space d → ℝ}


/-- The local defining function convention, with no global defining function
and no prescribed normal field. -/
def LocalBoundary (U : Set V) : Prop :=
  ∀ p ∈ frontier U, ∃ (W : Set V) (ρ : V → ℝ), IsOpen W ∧ p ∈ W ∧
    ContDiffOn ℝ ∞ ρ W ∧ ρ p = 0 ∧ gradient ρ p ≠ 0 ∧
    ∀ x ∈ W, (x ∈ U ↔ ρ x < 0)

lemma on_line (p v : V) :
    Tendsto (fun t : ℝ => p+t • v) (𝓝[>] 0) (𝓝 p) := by
  have h : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

lemma gradient_axis (hp : gradient ρ p ≠ 0) : 0 < pd (gradient ρ p) ρ p := by
  rw [pd,← inner_gradient_left,real_inner_self_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp)

lemma LocalBoundary.axis (h : LocalBoundary U) (hp : p ∈ frontier U) :
    ∃ v : V, ∀ f : V → ℝ, DifferentiableAt ℝ f p → f p = 0 →
      (∀ y ∉ U, 0 ≤ f y) → 0 ≤ pd v f p ∧ (gradient f p ≠ 0 → 0 < pd v f p) := by
  obtain ⟨W,ρ,ho,hw,hc,hz,hn,he⟩ := h p hp
  let v := gradient ρ p
  have hd := (hc.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)
  refine ⟨v,fun f hf h₀ h₁ => ?_⟩
  have hu (w : V) (hx : 0 < pd w ρ p) : 0 ≤ pd w f p := by
    by_contra! hh
    obtain ⟨t,h₂,h₃,h₄⟩ := ((descend hf hh).and ((rises hd hx).and
      ((on_line p w).eventually (ho.mem_nhds hw)))).exists
    have ht : p + t • w ∉ U := fun h' => ((he _ h₄).mp h').not_ge (hz.symm.trans_le h₃.le)
    exact (h₁ _ ht).not_gt (h₂.trans_eq h₀)
  have hv : 0 < pd v ρ p := gradient_axis hn
  have hb := hu v hv
  refine ⟨hb,fun hne => ?_⟩
  by_contra! hneg
  have hfz := le_antisymm hneg hb
  have hrf : pd (gradient f p) ρ p = 0 := by
    rw [pd,← inner_gradient_left,real_inner_comm,inner_gradient_left]
    exact hfz
  have h₅ : 0 < pd (v - gradient f p) ρ p := by
    rw [pd,map_sub]
    change 0 < pd v ρ p - pd (gradient f p) ρ p
    rwa [hrf,sub_zero]
  have h₆ := hu _ h₅
  rw [pd,map_sub] at h₆
  change 0 ≤ pd v f p - pd (gradient f p) f p at h₆
  linarith [gradient_axis hne]

lemma regular_side (ho : IsOpen U) (hd : DifferentiableAt ℝ ρ p)
    (hn : gradient ρ p ≠ 0)
    (he : ∀ᶠ y in 𝓝 p, y ∈ U ↔ ρ y < 0) :
    p ∈ frontier U ↔ ρ p = 0 := by
  constructor
  · intro hp
    rw [ho.frontier_eq] at hp
    have hh := mem_closure_iff_nhdsWithin_neBot.mp hp.1
    have hu : ρ p ≤ 0 := by
      apply le_of_tendsto (hd.continuousAt.tendsto.mono_left
        (show 𝓝[U] p ≤ 𝓝 p from nhdsWithin_le_nhds))
      filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with y hy ht
      exact ((ht.mp hy)).le
    exact le_antisymm hu (le_of_not_gt (fun hy => hp.2 (he.self_of_nhds.mpr hy)))
  · intro hz
    rw [ho.frontier_eq]
    refine ⟨?_,fun hu => (he.self_of_nhds.mp hu).ne hz⟩
    have hh : pd (-gradient ρ p) ρ p < 0 := by
      rw [pd,map_neg,neg_lt_zero];exact gradient_axis hn
    have ht := on_line p (-gradient ρ p)
    have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), p+t • (-gradient ρ p) ∈ U := by
      filter_upwards [descend hd hh,ht.eventually he] with t h₁ h₂
      exact h₂.mpr (h₁.trans_eq hz)
    exact isClosed_closure.mem_of_tendsto ht (hw.mono fun _ hy => subset_closure hy)


end Szego.Geometry.LocalDomain
