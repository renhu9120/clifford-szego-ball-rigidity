import SzegoDomain.PlanarClassification

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.SmoothClosure
open KS Szego.Model NT Variation Joint
variable {n d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}
variable {side : Side} {φ ψ F : Space (n+1) → Cl n} {u : OperatorWall D}


/-- Smooth on the full closed domain; monogenicity is an interior equation. -/
def SmoothField (s : Side) (D : SmoothDomain (n+1)) (F : W → Cl n) :=
  ContDiffOn ℝ ∞ F (closure D.inner) ∧ ∀ x ∈ D.inner, equation s F x

lemma SmoothField.mem (h : SmoothField side D F) : MemLp F 2 D.surfaceMeasure :=
  wall_l2 D (h.1.continuousOn.mono (wall_closure D))

lemma SmoothField.hardy (h : SmoothField side D F) (r : ℝ) : HardyTrace side D r F F := by
  obtain ⟨K,hK⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn h.1.continuousOn
  refine ⟨fun x hx => ⟨(h.1.contDiffAt (mem_of_superset (D.isOpen_inner.mem_nhds hx)
    subset_closure)).of_le (by simp),h.2 x hx⟩,maximal_iff.mpr ?_,?_⟩
  · exact ⟨fun _ => K,memLp_const K,Eventually.of_forall fun y x hx =>
      hK x (subset_closure hx.1)⟩
  · filter_upwards [D.ae_mem_boundary] with y hy
    exact (h.1.continuousOn y (wall_closure _ hy)).tendsto.mono_left
      ((cone_inside D y r).trans (nhdsWithin_mono _ subset_closure))

lemma SmoothField.pair (h : SmoothField side D F) : CliffordPair side D F F :=
  (h.hardy 2).to_pair (by norm_num)

lemma SmoothField.trace (h : SmoothField side D F) : traceClass side D F :=
  ⟨h.mem,_,h.pair⟩

lemma smooth_projected (side : Side) (hd : 2 ≤ n+1)
    {f : W → Ops (n+1)} (hf : ContDiff ℝ ∞ f)
    (hu : (u : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] f)
    (he : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1)) :
    ∃ G, SmoothField side D G ∧ Coordinates side D (szegoProjection D u) G := by
  obtain ⟨P,hP,hi,hh⟩ := projection_smooth D hd ⟨f,hf⟩ hu
  let G := fromLeft side n ∘ P
  have hs : ContDiffOn ℝ ∞ G (closure D.inner) := (fromLeft side n).contDiff.comp_contDiffOn hP
  have ht : Coordinates side D (szegoProjection D u) G := by
    filter_upwards [hh,projected_even D (Nat.succ_pos _) he] with y hy hv
    change szegoProjection D u y = toLeft side n (fromLeft side n (P y))
    rw [hy,to_from side hv]
  have hk := from_left_pair side D (φ := G) (projected D u) ht
  refine ⟨G,⟨hs,?_⟩,ht⟩
  intro x hx
  have hv : G =ᶠ[𝓝 x] fromLeft side n ∘ hardyField D (coords (n+1)) (projected D u) :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy =>
      congrArg (fromLeft side n) (hi hy)
  have heq := (hk.1 x hx).2
  cases side <;> unfold equation at heq ⊢ <;> first
    | unfold leftD pd at heq ⊢;rw [hv.fderiv_eq];exact heq
    | unfold rightD pd at heq ⊢;rw [hv.fderiv_eq];exact heq


end Szego.Geometry.Para.SmoothClosure
