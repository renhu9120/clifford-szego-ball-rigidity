import SzegoDomain.ProjectionSmooth

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

theorem projection_preserves (side : Side) (hd : 2 ≤ n+1) (D : SmoothDomain (n+1))
    {φ : W → Cl n} (hf : ContDiff ℝ ∞ φ) {u : OperatorWall D}
    (hu : encode n ∘ φ =ᶠ[ae D.surfaceMeasure] u) :
    ∃ G : W → Cl n, ContDiffOn ℝ ∞ G (closure D.inner) ∧
      EqOn G (recoverField side D (sideProjection side D u)) D.inner ∧
      G =ᶠ[ae D.surfaceMeasure] decode n ∘ sideProjection side D u := by
  let v := shiftSide side D u
  let f : Ambient (n+1) := ⟨_,(toLeft side n).contDiff.comp hf⟩
  have h : (v : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] f.val := shift_ae side hu
  obtain ⟨G,hg,hi,he⟩ := projection_smooth D hd f h
  have hm : shiftSide side D (sideProjection side D u) = szegoProjection D v := by
    cases side with
    | left => rfl
    | right => exact turn_twice D 0 _
  refine ⟨fromLeft side n ∘ G,(fromLeft side n).contDiff.comp_contDiffOn hg,?_,?_⟩
  · intro x hx
    rw [recoverField,hm,Function.comp_apply,hi hx]
    rfl
  · have ht := shift_ae side (φ := decode n ∘ sideProjection side D u)
      (u := sideProjection side D u)
    have hv : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1) := by
      filter_upwards [hu] with y hy
      rw [← hy];exact represent_even (φ y)
    have hp : ∀ᵐ y ∂D.surfaceMeasure, sideProjection side D u y ∈ evenAlg (n+1) := by
      cases side with
      | left => exact projected_even D (Nat.succ_pos _) hv
      | right => exact right_projected_even D 0 hv
    have h₁ := ht (hp.mono fun _ h => encode_of_mem (n := n) h)
    rw [hm] at h₁
    filter_upwards [EventuallyEq.trans he h₁] with y hy
    rw [Function.comp_apply,hy,Function.comp_apply,from_to]

theorem smooth_projection (side : Side) (hd : 2 ≤ n+1) (D : SmoothDomain (n+1))
    (φ : Data n) {r : ℝ} (hr : 1 < r) :
    ∃ G : W → Cl n, ContDiffOn ℝ ∞ G (closure D.inner) ∧
      HardyProjection side D r φ.val G G := by
  have hu : encode n ∘ φ.val =ᶠ[ae D.surfaceMeasure] inputLp D φ := (inputLp_ae D φ).symm
  obtain ⟨G,hg,hi,he⟩ := projection_preserves side hd D φ.property hu
  obtain ⟨h1,h2,⟨hm,hb,hl⟩,ho⟩ := projection_realized side hd hr hu
  refine ⟨G,hg,h1,MemLp.ae_eq he.symm h2,⟨?_,maximal_iff.mpr ?_,?_⟩,?_⟩
  · intro x hx
    have he' := eventually_of_mem (D.isOpen_inner.mem_nhds hx) (fun _ hy => hi hy)
    have h : G =ᶠ[𝓝 x] recoverField side D (sideProjection side D (inputLp D φ)) := he'
    refine ⟨(hm x hx).1.congr_of_eventuallyEq h,?_⟩
    have eq := (hm x hx).2
    cases side <;> unfold equation at eq ⊢ <;> first
      | unfold leftD pd at eq ⊢;rw [h.fderiv_eq];exact eq
      | unfold rightD pd at eq ⊢;rw [h.fderiv_eq];exact eq
  · obtain ⟨g,hg',h⟩ := maximal_iff.mp hb
    refine ⟨g,hg',h.mono fun p hp x hx => ?_⟩
    rw [hi hx.1];exact hp _ hx
  · filter_upwards [he,hl] with p hp ht
    rw [hp]
    exact ht.congr' (eventually_of_mem ((cone_inside D p r) self_mem_nhdsWithin)
      fun _ hy => (hi hy).symm)
  · intro g F hm hp
    refine (integral_congr_ae ?_).trans (ho g F hm hp)
    filter_upwards [he] with y hy
    rw [hy]

theorem regular_remainder (hd : 2 ≤ n+1) (ha : a ∈ D.inner) :
    ∃ R : W → Cl n, ContDiffOn ℝ ∞ R (closure D.inner) ∧
      EqOn R (decode n ∘ rightField D 0 (regularRightTrace D 0 ha)) D.inner ∧
      R =ᶠ[ae D.surfaceMeasure] decode n ∘ regularRightTrace D 0 ha := by
  obtain ⟨J,hj,he⟩ := wall_test_field D (x := a) (show D.ρ a < 0 from ha).ne
  let T := (sphereArea (n+1))⁻¹ • (ContinuousLinearMap.mul ℝ (Ops (n+1))).flip (gamma 0)
  let f := decode n ∘ T ∘ J
  have hf : ContDiff ℝ ∞ f := (decode n).contDiff.comp (T.contDiff.comp hj)
  have hu : encode n ∘ f =ᶠ[ae D.surfaceMeasure] fundamentalLp D 0 ha := by
    filter_upwards [fundamental_ae D 0 ha,D.ae_mem_boundary] with y hy hw
    unfold f
    simp only [Function.comp_apply,(he y hw).self_of_nhds]
    exact (encode_of_mem (fundamental_even a y)).trans hy.symm
  exact projection_preserves .right hd D hf hu

theorem kernel_regularity (hd : 2 ≤ n+1) (ha : a ∈ D.inner) :
    ContDiffOn ℝ ∞ (closed D ha) (closure D.inner) :=
  (decode n).contDiff.comp_contDiffOn (kernel_smooth_on D hd ha)

end Para
end Szego.Geometry
