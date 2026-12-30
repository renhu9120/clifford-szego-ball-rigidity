import SzegoDomain.ComponentFluxValues

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.ComponentFlux
open KS Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y z p a : Space 2} {C : Set (Space 2)}


lemma piece_of_clopen (hd : C ⊆ D.boundary)
    (hc : IsClopen ((Subtype.val : D.boundary → V) ⁻¹' C)) : Piece D C := by
  have hm := D.isCompact_boundary.isClosed.isClosedMap_subtype_val
  have h₁ := hm _ hc.isClosed
  have h₂ := hm _ hc.compl.isClosed
  rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe];exact hd)] at h₁
  have he : (Subtype.val : D.boundary → V) '' ((Subtype.val : D.boundary → V) ⁻¹' C)ᶜ =
      D.boundary \ C := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property,hu⟩
    · rintro ⟨hu,hn⟩
      exact ⟨⟨x,hu⟩,hn,rfl⟩
  rw [he] at h₂
  exact ⟨hd,D.isCompact_boundary.of_isClosed_subset h₁ hd,
    D.isCompact_boundary.of_isClosed_subset h₂ sdiff_subset⟩

lemma Piece.wall_away (h : Piece D C) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    (hz : z ∈ D.boundary) (hu : z ∉ C) : value D C z = value D C a := by
  simpa only [sdiff_sdiff_cancel_left h.sub] using h.compl.wall_other hc ha
    (show z ∈ D.boundary \ C from ⟨hz,hu⟩)

variable {ι : Type} [Fintype ι] {S : ι → Set V}

lemma finite_piece (h : ∀ i, IsClosed (S i)) (hp : Pairwise (Function.onFun Disjoint S))
    (hu : ⋃ i, S i = D.boundary) (i : ι) : Piece D (S i) := by
  have hs (j : ι) : S j ⊆ D.boundary := by rw [← hu]; exact subset_iUnion _ j
  refine ⟨hs i,D.isCompact_boundary.of_isClosed_subset (h i) (hs i),?_⟩
  have he : D.boundary \ S i = ⋃ j : {j // j ≠ i}, S j.val := by
    ext y
    constructor
    · rintro ⟨hy,hn⟩
      rw [← hu,mem_iUnion] at hy
      obtain ⟨j,hj⟩ := hy
      exact mem_iUnion.mpr ⟨⟨j,fun e => hn (e ▸ hj)⟩,hj⟩
    · intro hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact ⟨hs _ hj,disjoint_left.mp (hp j.property) hj⟩
  refine D.isCompact_boundary.of_isClosed_subset ?_ sdiff_subset
  rw [he]
  exact isClosed_iUnion_of_finite (fun j => h j.val)

theorem unique_inside (hc : IsPreconnected D.inner)
    (h : ∀ i, Piece D (S i)) (hp : Pairwise (Function.onFun Disjoint S))
    (hu : ⋃ i, S i = D.boundary) (ha : a ∈ D.inner) :
    ∃! i, value D (S i) a = -sphereArea 2 := by
  classical
  have hσ := sphereArea_pos (by decide : 0 < 2)
  have hh := sum_inside h hp hu ha
  have ex : ∃ i, value D (S i) a = -sphereArea 2 := by
    by_contra! hn
    have he (i) := ((h i).possible hc ha).resolve_right (hn i)
    rw [Finset.sum_eq_zero (fun i _ => he i)] at hh
    linarith
  obtain ⟨i,hi⟩ := ex
  have hn (j) : value D (S j) a ≤ 0 := by
    rcases (h j).possible hc ha with hz|hz <;> linarith
  refine ⟨i,hi,fun j hj => ?_⟩
  by_contra hne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi] at hh
  have hv := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp (add_eq_left.mp hh)
  have hz := hv j (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ j⟩)
  linarith

theorem wall_matrix [DecidableEq ι] (hc : IsPreconnected D.inner)
    (h : ∀ i, Piece D (S i)) (hp : Pairwise (Function.onFun Disjoint S))
    (ha : a ∈ D.inner) (i j : ι) (hz : z ∈ S j) :
    value D (S i) z = value D (S i) a + if i = j then sphereArea 2 / 2 else 0 := by
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl];exact (h i).half hc ha hz
  rw [ite_eq_right he,add_zero]
  exact (h i).wall_away hc ha ((h j).sub hz) (disjoint_left.mp (hp (Ne.symm he)) hz)


end Szego.Geometry.ComponentFlux
