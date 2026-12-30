import SzegoDomain.SmoothClosureApprox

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


/-- Traces of fields that are C∞ on the closed domain and monogenic in
the prescribed order in the interior. -/
def smoothTraces (s : Side) (D : SmoothDomain (n+1)) : Set (Lp (Cl n) 2 D.surfaceMeasure) :=
  {v | ∃ G, ∃ hg : SmoothField s D G, traceLp D G hg.mem = v}

lemma trace_coordinates (s : Side) (hm : MemLp φ 2 D.surfaceMeasure) :
    Coordinates s D ((toLeft s n).compLpL 2 D.surfaceMeasure (traceLp D φ hm)) φ := by
  filter_upwards [(toLeft s n).coeFn_compLpL (traceLp D φ hm),hm.coeFn_toLp] with y hy hv
  rw [hy,Function.comp_apply]
  exact congrArg (toLeft s n) hv

theorem closure_iff (s : Side) (hd : 2 ≤ n+1) (hm : MemLp φ 2 D.surfaceMeasure) :
    traceLp D φ hm ∈ closure (smoothTraces s D) ↔ traceClass s D φ := by
  constructor
  · intro he
    let L := (toLeft s n).compLpL 2 D.surfaceMeasure
    have h : smoothTraces s D ⊆ L ⁻¹' (H D : Set (OperatorWall D)) := by
      rintro v ⟨G,hG,rfl⟩
      exact ((trace_coordinates s hG.mem).membership hd).mpr hG.trace
    exact ((trace_coordinates s hm).membership hd).mp
      (closure_minimal h ((H_closed D (Nat.succ_pos _)).preimage L.continuous) he)
  · rintro ⟨_,F,hF⟩
    obtain ⟨G,hg,_,ht⟩ := approximate hd hm hF
    exact mem_closure_iff_seq_limit.mpr ⟨_,fun i => ⟨G i,hg i,rfl⟩,ht⟩

theorem closure_nt_iff (s : Side) (hd : 2 ≤ n+1) (hm : MemLp φ 2 D.surfaceMeasure)
    {r : ℝ} (hr : 1 < r) :
    traceLp D φ hm ∈ closure (smoothTraces s D) ↔ ∃ F, HardyTrace s D r F φ := by
  rw [closure_iff s hd hm]
  constructor
  · rintro ⟨_,F,hF⟩
    exact ⟨F,hardy_trace_all hd ((encode n).comp_memLp' hm).coeFn_toLp.symm hF hr⟩
  · rintro ⟨F,hF⟩
    exact ⟨hm,F,hF.to_pair hr⟩

def smoothMatrices (s : Side) (D : SmoothDomain (n+1)) : Set (OperatorWall D) :=
  {v | ∃ G, SmoothField s D G ∧
    (v : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] encode n ∘ G}

lemma shift_continuous (s : Side) (D : SmoothDomain (n+1)) : Continuous (shiftSide s D) := by
  cases s
  · exact continuous_id
  · exact (turn D 0).continuous

lemma shift_twice (s : Side) (D : SmoothDomain (n+1)) (w : OperatorWall D) :
    shiftSide s D (shiftSide s D w) = w := by
  cases s
  · rfl
  · exact turn_twice D 0 w

lemma shift_back (he : Coordinates side D u φ) :
    (shiftSide side D u : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] encode n ∘ φ := by
  cases side with
  | left => exact he
  | right =>
    filter_upwards [turn_ae D 0 u,he] with y hy hz
    rw [shiftSide,hy,Function.comp_apply,hz,Function.comp_apply,toLeft,
      ContinuousLinearMap.comp_apply,rotate_twice,Function.comp_apply]

/-- The C¹ trace-closure realization used in the preceding development and
the C∞ trace closure are equal as subspaces of the boundary matrix L² space. -/
theorem closure_eq (s : Side) (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1) :
    closure (smoothMatrices s D) = closureSpace s D := by
  refine Subset.antisymm (closure_minimal ?_ ?_) ?_
  · rintro v ⟨G,hG,he⟩
    exact (clifford_trace_iff s hd he.symm).mp hG.trace
  · cases s <;> exact isClosed_closure
  · intro v hv
    have hm := (even_trace_iff D (Nat.succ_pos _) _).mp ((shift_mem s D v).mp hv)
    obtain ⟨G,w,hg,hw,ht⟩ := approximate_matrices s hd ((mem_H D _).mpr hm)
    have hs := ((shift_continuous s D).tendsto _).comp ht
    rw [shift_twice] at hs
    exact mem_closure_iff_seq_limit.mpr ⟨_,fun i => ⟨G i,hg i,shift_back (hw i)⟩,hs⟩


end Szego.Geometry.Para.SmoothClosure
