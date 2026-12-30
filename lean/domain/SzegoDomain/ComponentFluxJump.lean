import SzegoDomain.ComponentFluxLocal

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.ComponentFlux
open KS Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y z p a : Space 2} {C : Set (Space 2)}


lemma whole (D : SmoothDomain 2) (z : V) :
    value D D.boundary z = ∫ y, flux D.normal z y 2 ∂D.surfaceMeasure := by
  rw [value,← integral_indicator D.isCompact_boundary.measurableSet]
  exact integral_congr_ae (D.ae_mem_boundary.mono fun _ hy => indicator_of_mem hy _)

lemma whole_off (hz : z ∉ D.boundary) :
    Integrable (fun y => flux D.normal z y 2) D.surfaceMeasure ∧
      (value D D.boundary z = -sphereArea 2 ∧ z ∈ D.inner ∨
        value D D.boundary z = 0 ∧ z ∉ D.inner) := by
  classical
  obtain ⟨hi,he⟩ := gauss_off_domain D (by decide) z (by rwa [D.frontier_inner])
  rw [whole,he]
  by_cases hh : z ∈ D.inner <;> simp [hi,hh]

lemma whole_inside (hz : z ∈ D.inner) : value D D.boundary z = -sphereArea 2 := by
  have hn : z ∉ D.boundary := (show D.ρ z < 0 from hz).ne
  exact ((whole_off hn).2.resolve_right fun h => h.2 hz).1

lemma whole_boundary (hz : z ∈ D.boundary) : value D D.boundary z = -sphereArea 2 / 2 := by
  rw [whole]
  exact ((smooth_surface D (by decide)).half z (by rwa [D.frontier_inner])).2

lemma whole_integrable (D : SmoothDomain 2) (z : V) :
    Integrable (fun y => flux D.normal z y 2) D.surfaceMeasure := by
  by_cases hz : z ∈ D.boundary
  · exact ((smooth_surface D (by decide)).half z (by rwa [D.frontier_inner])).1
  exact (whole_off hz).1

lemma Piece.add (h : Piece D C) (z : V) :
    value D C z + value D (D.boundary \ C) z = value D D.boundary z := by
  have hh : Disjoint C (D.boundary \ C) := disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hu : C ∪ (D.boundary \ C) = D.boundary := by
    ext y
    simp only [mem_union,Set.mem_sdiff]
    exact ⟨fun hy => hy.elim (fun a => h.sub a) And.left,
      fun hy => or_iff_not_imp_left.mpr (fun h' => ⟨hy,h'⟩)⟩
  have hi := whole_integrable D z
  rw [value,value,← setIntegral_union hh h.other.measurableSet hi.integrableOn hi.integrableOn,hu]
  rfl

lemma Piece.inner (h : Piece D C) (hc : IsPreconnected D.inner)
    (hx : x ∈ D.inner) (hy : y ∈ D.inner) : value D C x = value D C y :=
  h.constant D.isOpen_inner hc
    (fun z hz he => (show D.ρ z < 0 from hz).ne (h.sub he)) hx hy

lemma Piece.local_value (h : Piece D C) (hz : z ∉ C) :
    ∀ᶠ w in 𝓝 z, value D C w = value D C z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (h.compact.isClosed.isOpen_compl.mem_nhds hz)
  exact eventually_of_mem (ball_mem_nhds z hr) fun _ hw =>
    h.constant isOpen_ball isPreconnected_ball hs hw (mem_ball_self hr)

lemma Piece.wall_other (h : Piece D C) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    (hz : z ∈ C) : value D (D.boundary \ C) z = value D (D.boundary \ C) a := by
  have hs : z ∈ closure D.inner := wall_closure D (h.sub hz)
  have := mem_closure_iff_nhdsWithin_neBot.mp hs
  have he := h.compl.local_value (z := z) (fun hh => hh.2 hz)
  obtain ⟨y,hy,hu⟩ := ((show ∀ᶠ u in 𝓝[D.inner] z, u ∈ D.inner from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact hu.symm.trans (h.compl.inner hc hy ha)

theorem Piece.half (h : Piece D C) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    (hz : z ∈ C) : value D C z = value D C a + sphereArea 2 / 2 := by
  linarith [h.add z,h.add a,whole_boundary (h.sub hz),whole_inside ha,h.wall_other hc ha hz]


end Szego.Geometry.ComponentFlux
