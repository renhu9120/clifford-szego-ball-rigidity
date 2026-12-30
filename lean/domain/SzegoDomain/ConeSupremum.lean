import SzegoDomain.CliffordTraces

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

open NT
variable {E : Type} [NormedAddCommGroup E] {Ω : SmoothDomain d} {r : ℝ} {F : Space d → E}

def coneSup (D : SmoothDomain d) (r : ℝ) (F : V → E) (p : V) : ENNReal :=
  ⨆ (x : V) (_ : InCone D r p x), ENNReal.ofReal ‖F x‖

lemma coneSup_lsc (D : SmoothDomain d) (r : ℝ) (F : V → E) :
    LowerSemicontinuous (coneSup D r F) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change t < coneSup D r F p at hp
  obtain ⟨x,hx⟩ := lt_iSup_iff.mp hp
  obtain ⟨hi,ht⟩ := lt_iSup_iff.mp hx
  have h : IsOpen {q : V | dist x q < r*infDist x D.boundary} :=
    isOpen_lt (continuous_const.dist continuous_id) continuous_const
  filter_upwards [h.mem_nhds hi.2] with q hq
  exact show t < coneSup D r F q from
    lt_iSup_iff.mpr ⟨x,lt_iSup_iff.mpr ⟨⟨hi.1,hq⟩,ht⟩⟩

def MaximalL2 (D : SmoothDomain d) (r : ℝ) (F : V → E) :=
  (∀ᵐ y ∂D.surfaceMeasure, coneSup D r F y ≠ ⊤) ∧
    MemLp (fun y => (coneSup D r F y).toReal) 2 D.surfaceMeasure

theorem maximal_iff : MaximalL2 Ω r F ↔ HasConeBound Ω r F := by
  constructor
  · rintro ⟨he,hm⟩
    refine ⟨_,hm,?_⟩
    filter_upwards [he] with y hy
    intro x hx
    have h : ENNReal.ofReal ‖F x‖ ≤ coneSup Ω r F y :=
      le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    simpa using ENNReal.toReal_mono hy h
  · rintro ⟨g,hg,he⟩
    have ha : ∀ᵐ y ∂Ω.surfaceMeasure, coneSup Ω r F y ≤ ENNReal.ofReal ‖g y‖ := by
      filter_upwards [he] with y hy
      exact iSup_le fun x => iSup_le fun hx =>
        ENNReal.ofReal_le_ofReal ((hy x hx).trans (le_abs_self _))
    refine ⟨ha.mono fun _ h => ne_top_of_le_ne_top ENNReal.ofReal_ne_top h,
      hg.mono (coneSup_lsc Ω r F).measurable.ennreal_toReal.aestronglyMeasurable ?_⟩
    filter_upwards [ha] with y hy
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hy).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))

def HardyTrace (side : Side) (D : SmoothDomain (n+1)) (r : ℝ) (G φ : W → Cl n) : Prop :=
  (∀ x ∈ D.inner, ContDiffAt ℝ 1 G x ∧ equation side G x) ∧ MaximalL2 D r G ∧
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto G (coneFilter D p r) (𝓝 (φ p))

theorem hardy_trace_all {side : Side} {G φ : W → Cl n} {u : OperatorWall D}
    (hd : 2 ≤ n+1) (he : encode n ∘ φ =ᶠ[ae D.surfaceMeasure] u)
    (hG : CliffordPair side D G φ) (hr : 1 < r) :
    HardyTrace side D r G φ := by
  have hu := shift_ae side he
  obtain ⟨hm,hi⟩ := hG.recovery hd hu
  let v : traceSpace D (coords (n+1)) := ⟨_,hm⟩
  have hc := controlled D (Nat.succ_pos _) v r hr
  obtain ⟨g,hg,hb⟩ := HasConeBound.map (F := hardyField D (coords (n+1)) v)
    (Ω := D) (r := r) hc (fromLeft side n)
  refine ⟨hG.1,maximal_iff.mpr ⟨g,hg,?_⟩,?_⟩
  · filter_upwards [hb] with y hy
    intro x hx
    rw [← hi hx.1]
    exact hy _ hx
  · filter_upwards [angular_trace D (Nat.succ_pos _) v,hu] with y hy hz
    have hl := ((fromLeft side n).continuous.tendsto _).comp (hy r hr)
    have heq : v.val y = toLeft side n (φ y) := hz
    rw [heq,from_to] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hi hx.1

end Para
end Szego.Geometry
