import SzegoDomain.FiniteWalls

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

open ComponentFlux Para

lemma integrated_slope (hD : IsPreconnected D.inner) (hp : p ∈ D.inner)
    (ht : ∀ i : Wall D, ∃ y ∈ part D i,
      (∫ x in part D i, curvature D x ∂D.surfaceMeasure) = -2 * ComponentFlux.value D (part D i) y) :
    (∫ y, bellSlope D p y ∂D.surfaceMeasure) = walls D * sphereArea 2 := by
  have hi := D.integrable_of_continuousOn (curvature_cont D)
  have hf := ComponentFlux.whole_integrable D p
  have hh (i : Wall D) : (∫ x in part D i, bellSlope D p x ∂D.surfaceMeasure) = sphereArea 2 := by
    obtain ⟨y,hy,he⟩ := ht i
    rw [(wall_piece i).half hD hp hy] at he
    unfold ComponentFlux.value at he
    unfold bellSlope
    rw [integral_sub (show IntegrableOn (fun y => -curvature D y) (part D i) D.surfaceMeasure
      from hi.neg.integrableOn) ((hf.const_mul 2).integrableOn),integral_neg,integral_const_mul]
    linarith
  rw [part_sum (D.integrable_of_continuousOn (bellSlope_cont hp))]
  simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,walls]

lemma choose_points {G : V → ℂ} (hz : ∀ i : Wall D, ∃ y ∈ part D i, G y = 0) :
    ∃ s : Finset V, s.card = walls D ∧ ∀ y ∈ s, y ∈ D.boundary ∧ G y = 0 := by
  classical
  choose Y hy he using hz
  have hinj : Function.Injective Y := by
    intro i j h
    by_contra hn
    exact disjoint_left.mp (wall_disjoint D hn) (hy i) (by rw [h];exact hy j)
  refine ⟨Finset.univ.image Y,by rw [Finset.card_image_of_injective _ hinj,Finset.card_univ];rfl,?_⟩
  intro y hu
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨(wall_piece i).sub (hy i),he i⟩

lemma mass_wall (hy : y ∈ D.boundary) : mass D y = sphereArea 2 := by
  have hn : y ∉ D.inner := fun h => (show D.ρ y < 0 from h).ne hy
  rw [mass,ite_eq_right hn]

lemma wall_sum {s : Finset V} (hs : ∀ y ∈ s, y ∈ D.boundary) :
    ∑ y ∈ s, ((1:ℕ):ℝ)*mass D y = s.card * sphereArea 2 := by
  rw [Finset.sum_congr rfl (g := fun _ => sphereArea 2) (fun y hy => by
    rw [mass_wall (hs _ hy),Nat.cast_one,one_mul]),Finset.sum_const,nsmul_eq_mul]

lemma no_extra (h : Profile D f g) {s : Finset V}
    (hs : ∀ y ∈ s, y ∈ D.boundary ∧ AtLeast D f y 1)
    (he : (∫ y, g y ∂D.surfaceMeasure) = s.card * sphereArea 2)
    {m : ℕ} (hp : AtLeast D f p m) : p ∈ s ∧ m = 1 := by
  classical
  let n := fun y : V => if y = p then m else 1
  have hn : n p = m := ite_eq_left rfl
  have hh (y) (hy : y ∈ insert p s) : AtLeast D f y (n y) := by
    by_cases h' : y = p
    · rwa [h',hn]
    rw [show n y = 1 from ite_eq_right h']
    exact (hs _ ((Finset.mem_insert.mp hy).resolve_left h')).2
  have hσ := sphereArea_pos (by decide : 0 < 2)
  have hm : sphereArea 2 ≤ mass D p := by unfold mass;split <;> linarith
  have H := count_bound h _ n hh
  rw [he,← Finset.add_sum_erase (insert p s) _ (Finset.mem_insert_self _ _),
    Finset.erase_insert_eq_erase,hn] at H
  have ht : (∑ y ∈ s.erase p, (n y:ℝ)*mass D y) = (s.erase p).card * sphereArea 2 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (wall_sum (s := s.erase p)
      (fun y hy => (hs _ (Finset.mem_erase.mp hy).2).1))
    intro y hy
    rw [show n y = 1 from ite_eq_right (Finset.mem_erase.mp hy).1]
  rw [ht] at H
  by_cases hy : p ∈ s
  · refine ⟨hy,?_⟩
    rcases hp.2.1 with h1|rfl
    · exact h1
    have hw := congrArg (Nat.cast (R := ℝ)) (Finset.card_erase_add_one hy)
    push_cast at H hw
    nlinarith
  · rw [Finset.erase_eq_of_notMem hy] at H
    rcases hp.2.1 with rfl|rfl <;> push_cast at H <;> exfalso <;> linarith


end Szego.Geometry.Counting
