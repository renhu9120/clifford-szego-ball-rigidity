import SzegoDomain.ComponentFluxRay

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.ComponentFlux
open KS Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y z p a : Space 2} {C : Set (Space 2)}


lemma Piece.possible (h : Piece D C) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner) :
    value D C a = 0 ∨ value D C a = -sphereArea 2 := by
  rcases C.eq_empty_or_nonempty with h₁ | h₁
  · left
    simp [value,h₁]
  obtain ⟨p,hp,hmax⟩ := h.compact.exists_isMaxOn h₁
    (show ContinuousOn (fun y => ‖y-a‖) C from (continuous_id.sub continuous_const).norm.continuousOn)
  have hm (y) (hy : y ∈ C) : ‖y-a‖ ≤ ‖p-a‖ := hmax hy
  have hn : p ≠ a := fun e => (show D.ρ a < 0 from ha).ne (e ▸ h.sub hp)
  have hr : 0 < ‖p-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hu : p ∉ D.boundary \ C := fun he => he.2 hp
  have ht : Tendsto (ray a p) (𝓝[>] (1:ℝ)) (𝓝 p) := by
    simpa only [ray_one] using (ray_cont a p).continuousWithinAt
      (x := 1) (s := Ioi 1) |>.tendsto
  have ha' := ht.eventually (h.compl.local_value hu)
  have hb' : ∀ᶠ t in 𝓝[>] (1:ℝ), ray a p t ∉ D.boundary \ C :=
    ht.eventually (h.other.isClosed.isOpen_compl.mem_nhds hu)
  obtain ⟨t,h₁,h₂,h₃⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t from self_mem_nhdsWithin).and (ha'.and hb')).exists
  have hz : ray a p t ∉ D.boundary := fun hw => h₃ ⟨hw,h.ray_avoids h₁ hr hm⟩
  have hw : value D D.boundary (ray a p t) = value D (D.boundary \ C) a := by
    rw [← h.add,h.ray_zero h₁ hr hm,zero_add,h₂,h.wall_other hc ha hp]
  have he := h.add a
  rw [whole_inside ha,← hw] at he
  rcases (whole_off hz).2 with h'|h'
  · left;linarith [h'.1]
  · right;linarith [h'.1]

/-- On any clopen portion of the smooth boundary, including unions of components,
the interior integral is either zero or the total interior flux. -/
theorem Piece.values (h : Piece D C) (hc : IsPreconnected D.inner) :
    ∃ c : ℝ, (c = 0 ∨ c = -sphereArea 2) ∧
      (∀ z ∈ D.inner, value D C z = c) ∧
      (∀ z ∈ C, value D C z = c + sphereArea 2 / 2) := by
  obtain ⟨a,ha⟩ := D.exists_neg
  exact ⟨_,h.possible hc ha,fun _ hz => h.inner hc hz ha,fun _ hz => h.half hc ha hz⟩

variable {ι : Type} [Fintype ι] {S : ι → Set V}

lemma total (h : ∀ i, Piece D (S i)) (hp : Pairwise (Function.onFun Disjoint S))
    (hu : ⋃ i, S i = D.boundary) (z : V) :
    ∑ i, value D (S i) z = value D D.boundary z := by
  have hi := whole_integrable D z
  have he := integral_iUnion_fintype (fun i => (h i).compact.measurableSet) hp
    (fun _ => hi.integrableOn)
  rw [hu] at he
  exact he.symm

theorem sum_inside (h : ∀ i, Piece D (S i)) (hp : Pairwise (Function.onFun Disjoint S))
    (hu : ⋃ i, S i = D.boundary) (ha : a ∈ D.inner) :
    ∑ i, value D (S i) a = -sphereArea 2 :=
  (total h hp hu _).trans (whole_inside ha)


end Szego.Geometry.ComponentFlux
