import SzegoDomain.ArcMeasureCurvature
import SzegoDomain.TurningParityBell
import SzegoDomain.WallContribution

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

open ComponentFlux Para

open Flow Turning
variable {c : ℂ}

theorem bell_total (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    (∫ y, bellSlope D p y ∂D.surfaceMeasure) = walls D * sphereArea 2 := by
  apply integrated_slope hD hp
  intro i
  obtain ⟨x,hx,he⟩ := wall_base i
  have hh : x ∈ part D i := he ▸ mem_connectedComponentIn hx
  refine ⟨x,hh,?_⟩
  have hv := component_curvature hD hx hp
  rw [he] at hv
  rw [hv,(wall_piece i).half hD hp hh,sphere_two]
  ring

theorem bell_wall (hD : IsPreconnected D.inner) (hp : p ∈ D.inner)
    (hc : ‖c‖ = 1) (i : Wall D) : ∃ y ∈ part D i, poleBell hp c y = 0 := by
  obtain ⟨x,hx,he⟩ := wall_base i
  obtain ⟨γ,hγ,h⟩ := orbit_exists hx
  obtain ⟨T,hT,hp',hi⟩ := h.positive_period
  have hv := h.range_component 0
  rw [hγ,he] at hv
  have hu := h.curvature_period hD hT hp' (by simpa only [zero_add] using (hi 0).injOn)
  obtain ⟨y,hy,_,hz⟩ := bell_zero h hT hp' hu hp hc
  exact ⟨y,hv ▸ hy,hz⟩

lemma bell_simple (hD : IsPreconnected D.inner) (hp : p ∈ D.inner)
    (hc : ‖c‖ = 1) {m : ℕ} (hy : AtLeast D (fun x => ‖poleBell hp c x‖^2) y m) :
    y ∈ D.boundary ∧ m = 1 := by
  obtain ⟨s,hs,hz⟩ := choose_points (bell_wall hD hp hc)
  have hw (z) (h : z ∈ s) :
      z ∈ D.boundary ∧ AtLeast D (fun x => ‖poleBell hp c x‖^2) z 1 := by
    obtain ⟨h1,h2⟩ := hz z h
    have hb := wall_closure D h1
    obtain ⟨K,hK,hu⟩ := poleBell_growth hp c hb h2
    exact ⟨h1,hb,Or.inl rfl,K,hK,fun t ht => by rw [pow_one];exact hu t ht⟩
  obtain ⟨h₁,h₂⟩ := no_extra (poleBell_profile hp hD hc) hw (by rw [hs,bell_total hD hp]) hy
  exact ⟨(hz y h₁).1,h₂⟩

theorem bell_free (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) : NoBellZeros hp := by
  rw [no_bell_iff]
  intro c hc x hx hz
  obtain ⟨K,hK,hu⟩ := poleBell_growth hp c (subset_closure hx) hz
  have hh := bell_simple hD hp hc (y := x) (m := 1)
    ⟨subset_closure hx,Or.inl rfl,K,hK,fun t ht => by rw [pow_one];exact hu t ht⟩
  exact (show D.ρ x < 0 from hx).ne hh.1

theorem garabedian_free (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    ∀ x ∈ D.inner, x ≠ p → rightKernel D hp x ≠ 0 :=
  (bell_free hD hp).garabedian_ne hD

theorem szego_wall_free (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    ∀ x ∈ D.boundary, closed D hp x ≠ 0 := by
  intro x hx hz
  obtain ⟨c,hc,_,K,hK,hu⟩ := double_bell hp hx hz
  have hh := bell_simple hD hp hc (y := x) (m := 2)
    ⟨wall_closure D hx,Or.inr rfl,K,hK,fun t ht => by
      rw [radial,← pow_mul];exact hu t ht⟩
  exact (by decide : (2:ℕ) ≠ 1) hh.2

theorem first_both (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    First D hp ↔ Both D hp :=
  (first_iff (szego_wall_free hD hp) (garabedian_free hD hp)).trans
    (both_iff (szego_wall_free hD hp)).symm


end Szego.Geometry.Counting
