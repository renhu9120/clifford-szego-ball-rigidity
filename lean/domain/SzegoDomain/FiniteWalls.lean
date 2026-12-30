import SzegoDomain.BoundaryFlowComponents
import SzegoDomain.ComponentFluxPartition
import SzegoDomain.BellProfileChoice
import SzegoDomain.DisjointCharges

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

open ComponentFlux Para

abbrev Wall (D : SmoothDomain 2) := ↥(connectedComponentIn D.boundary '' D.boundary)

instance wallFinite (D : SmoothDomain 2) : Fintype (Wall D) :=
  (Flow.finite_components_in D).fintype

def walls (D : SmoothDomain 2) := Fintype.card (Wall D)
def part (D : SmoothDomain 2) (i : Wall D) : Set V := i.val

def atWall (hy : y ∈ D.boundary) : Wall D := ⟨_,y,hy,rfl⟩

lemma wall_point (hy : y ∈ D.boundary) : y ∈ part D (atWall hy) :=
  mem_connectedComponentIn hy

lemma wall_base (i : Wall D) : ∃ x ∈ D.boundary, connectedComponentIn D.boundary x = part D i :=
  i.property

lemma wall_piece (i : Wall D) : Piece D (part D i) := by
  obtain ⟨x,hx,he⟩ := wall_base i
  rw [← he]
  exact piece_of_clopen (connectedComponentIn_subset _ _) (Flow.relative_clopen hx)

lemma wall_disjoint (D : SmoothDomain 2) : Pairwise (Function.onFun Disjoint (part D)) := by
  intro i j hn
  change Disjoint (part D i) (part D j)
  rw [Set.disjoint_left]
  intro y hy hz
  obtain ⟨u,_,hu⟩ := wall_base i
  obtain ⟨v,_,hv⟩ := wall_base j
  rw [← hu] at hy
  rw [← hv] at hz
  apply hn
  apply Subtype.ext
  exact hu.symm.trans ((connectedComponentIn_eq hy).trans ((connectedComponentIn_eq hz).symm.trans hv))

lemma wall_union (D : SmoothDomain 2) : (⋃ i, part D i) = D.boundary := by
  exact Set.Subset.antisymm (iUnion_subset fun i => (wall_piece i).sub)
    fun x hx => mem_iUnion.mpr ⟨_,wall_point hx⟩

lemma walls_pos (D : SmoothDomain 2) : 0 < walls D := by
  obtain ⟨p,hp⟩ := D.boundary_nonempty (by decide)
  exact Fintype.card_pos_iff.mpr ⟨atWall hp⟩

lemma one_wall : walls D = 1 ↔ IsPreconnected D.boundary := by
  rw [walls,Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨i,hi⟩
    have he : D.boundary = part D i :=
      Set.Subset.antisymm (fun y hy => by rw [← hi (atWall hy)];exact wall_point hy)
        (wall_piece i).sub
    obtain ⟨x,_,hx⟩ := wall_base i
    exact (he.trans hx.symm).symm ▸ isPreconnected_connectedComponentIn
  · intro h
    obtain ⟨p,hp⟩ := D.boundary_nonempty (by decide)
    refine ⟨atWall hp,fun i => ?_⟩
    obtain ⟨x,hx,he⟩ := wall_base i
    exact Subtype.ext (he.symm.trans (connectedComponentIn_eq
      (h.subset_connectedComponentIn hx (Set.Subset.refl _) hp)))

lemma part_sum {g : V → ℝ} (hg : Integrable g D.surfaceMeasure) :
    (∫ y, g y ∂D.surfaceMeasure) =
      ∑ i, ∫ y in part D i, g y ∂D.surfaceMeasure := by
  have he := integral_iUnion_fintype (fun i => (wall_piece i).compact.measurableSet)
    (wall_disjoint D) (fun _ => hg.integrableOn)
  rw [wall_union] at he
  rwa [Measure.restrict_eq_self_of_ae_mem D.ae_mem_boundary] at he


end Szego.Geometry.Counting
