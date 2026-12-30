import SzegoDomain.BoundaryFlowLocal

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

namespace Orbit

lemma return_time (h : Orbit Ω γ) : ∃ b : ℝ, 0 < b ∧ γ b = γ 0 := by
  letI : CompactSpace Ω.boundary := isCompact_iff_compactSpace.mp Ω.isCompact_boundary
  let U (R : ℝ) := (Subtype.val : Ω.boundary → E) ⁻¹' (γ '' Ioo (-R) R)
  have hm : Monotone U := fun _ _ hst =>
    preimage_mono (image_mono (Ioo_subset_Ioo (neg_le_neg hst) hst))
  obtain ⟨R,hR⟩ := h.range_clopen.1.isCompact.elim_directed_cover U
    (fun _ => h.image_open isOpen_Ioo) (by
      rintro x ⟨t,ht⟩
      exact mem_iUnion.mpr ⟨|t|+1,t,abs_lt.mp (lt_add_one _),ht⟩) hm.directed_le
  obtain ⟨t,ht,he⟩ := hR (show (⟨γ R,h.wall R⟩ : Ω.boundary) ∈
    (Subtype.val : Ω.boundary → E) ⁻¹' range γ from mem_range_self R)
  refine ⟨R-t,sub_pos.mpr ht.2,?_⟩
  simpa using (h.period_of_eq (show γ R = γ t from he.symm) 0)

lemma minimal_return (h : Orbit Ω γ) :
    ∃ T : ℝ, 0 < T ∧ γ T = γ 0 ∧ ∀ u, 0 < u → γ u = γ 0 → T ≤ u := by
  obtain ⟨b,hb,he⟩ := h.return_time
  obtain ⟨U,hu,hi⟩ := h.locally_injective 0
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
  have lower (u) (hu : 0 < u) (he : γ u = γ 0) : r ≤ u := by
    by_contra! hlt
    have hm : u ∈ ball (0:ℝ) r := by
      rwa [mem_ball_zero_iff,Real.norm_of_nonneg hu.le]
    exact hu.ne' (hi (hsub hm) (hsub (mem_ball_self hr)) he)
  have hc := (isCompact_Icc (a := r) (b := b)).inter_right
    (isClosed_eq h.continuous (continuous_const (y := γ 0)))
  obtain ⟨T,hT,hmin⟩ := hc.exists_isMinOn ⟨b,⟨lower b hb he,le_rfl⟩,he⟩ continuousOn_id
  refine ⟨T,hr.trans_le hT.1.1,hT.2,fun u hu hu' => ?_⟩
  rcases le_total u b with hle|hle
  · exact hmin (show u ∈ Icc r b ∩ {x | γ x = γ 0} from ⟨⟨lower _ hu hu',hle⟩,hu'⟩)
  · exact hT.1.2.trans hle

theorem positive_period (h : Orbit Ω γ) :
    ∃ T : ℝ, 0 < T ∧ Function.Periodic γ T ∧
      ∀ a : ℝ, BijOn γ (Ico a (a+T)) (range γ) := by
  obtain ⟨T,ht,he,hmin⟩ := h.minimal_return
  have hp : Function.Periodic γ T := by simpa only [sub_zero] using h.period_of_eq he
  refine ⟨T,ht,hp,fun a => ⟨fun s _ => mem_range_self _,?_,?_⟩⟩
  · intro u hu v hv h₁
    have bound (x y : ℝ) (hs : γ x = γ y) (hx : x ∈ Ico a (a+T)) (hy : y ∈ Ico a (a+T)) :
        x ≤ y := by
      by_contra! hlt
      have h₂ := hmin (x-y) (sub_pos.mpr hlt) (by simpa using (h.period_of_eq hs) 0)
      linarith [hx.2,hy.1]
    exact le_antisymm (bound u v h₁ hu hv) (bound v u h₁.symm hv hu)
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,he'⟩ := hp.exists_mem_Ico ht x a
    exact ⟨y,hy,he'.symm⟩

end Orbit


end Szego.Geometry.Para.Plane.Flow
