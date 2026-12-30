import SzegoDomain.CliffordPair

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

def traceClass (side : Side) (D : SmoothDomain (n+1)) (φ : W → Cl n) : Prop :=
  MemLp φ 2 D.surfaceMeasure ∧ ∃ F, CliffordPair side D F φ

def closureSpace (side : Side) (D : SmoothDomain (n+1)) : Set (OperatorWall D) :=
  match side with
  | .left => closure (evenRegular D)
  | .right => closure (rightRegular D 0)

def shiftSide (side : Side) (D : SmoothDomain (n+1)) (u : OperatorWall D) : OperatorWall D :=
  match side with
  | .left => u
  | .right => turn D 0 u

def recoverField (side : Side) (D : SmoothDomain (n+1)) (u : OperatorWall D) :=
  fromLeft side n ∘ cauchyExtension D (coords (n+1)) (shiftSide side D u)

lemma shift_ae (side : Side) {u : OperatorWall D} {φ : W → Cl n}
    (he : encode n ∘ φ =ᶠ[ae D.surfaceMeasure] u) :
    (shiftSide side D u : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] toLeft side n ∘ φ := by
  cases side with
  | left => exact he.symm
  | right => exact (turn_ae D 0 u).trans (he.symm.fun_comp _)

lemma shift_mem (side : Side) (D : SmoothDomain (n+1)) (u : OperatorWall D) :
    u ∈ closureSpace side D ↔ shiftSide side D u ∈ closure (evenRegular D) := by
  cases side with
  | left => rfl
  | right => exact right_trace_iff D 0 u

theorem clifford_trace_iff (side : Side) (hd : 2 ≤ n+1) {u : OperatorWall D} {φ : W → Cl n}
    (he : encode n ∘ φ =ᶠ[ae D.surfaceMeasure] u) :
    traceClass side D φ ↔ u ∈ closureSpace side D := by
  have hu := shift_ae side he
  rw [shift_mem,even_trace_iff D (Nat.succ_pos _) _]
  constructor
  · rintro ⟨_,F,hF⟩
    refine ⟨(hF.recovery hd hu).1,?_⟩
    filter_upwards [hu] with y hy
    rw [hy]
    exact to_even side (φ y)
  · rintro ⟨hm,_⟩
    exact ⟨mem_of_rep D he,_,from_left_pair side D ⟨_,hm⟩ hu⟩

theorem clifford_recovery (side : Side) (hd : 2 ≤ n+1) {u : OperatorWall D} {F φ : W → Cl n}
    (he : encode n ∘ φ =ᶠ[ae D.surfaceMeasure] u) (hf : CliffordPair side D F φ) :
    EqOn (recoverField side D u) F D.inner := (hf.recovery hd (shift_ae side he)).2

def sideProjection (side : Side) (D : SmoothDomain (n+1)) (u : OperatorWall D) : OperatorWall D :=
  match side with
  | .left => szegoProjection D u
  | .right => rightProjection D 0 u

set_option maxHeartbeats 500000 in
theorem projected_nt (side : Side) {u : OperatorWall D} {φ : W → Cl n}
    (he : encode n ∘ φ =ᶠ[ae D.surfaceMeasure] u) :
    let v := sideProjection side D u
    let ψ := decode n ∘ v
    MemLp ψ 2 D.surfaceMeasure ∧ CliffordPair side D (recoverField side D v) ψ ∧
      ∀ g, traceClass side D g → ∀ hd : 2 ≤ n+1,
        (∫ y, coefficientPair (g y) (φ y - ψ y) ∂D.surfaceMeasure) = 0 := by
  intro v ψ
  have hp := Nat.succ_pos n
  have hu : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1) := by
    filter_upwards [he] with y hy
    rw [← hy];exact represent_even (φ y)
  have hv : v ∈ closureSpace side D ∧
      ∀ w ∈ closureSpace side D, ⟪toHilbert D w,toHilbert D (u-v)⟫ = 0 := by
    unfold v
    cases side with
    | left => exact even_orthogonal_projection D hp hu
    | right => exact right_orthogonal_projection D 0 hu
  have hw : ∀ᵐ y ∂D.surfaceMeasure, v y ∈ evenAlg (n+1) := by
    unfold v
    cases side with
    | left => exact projected_even D hp (f := u) hu
    | right => exact right_projected_even D 0 (u := u) hu
  have he' : encode n ∘ ψ =ᶠ[ae D.surfaceMeasure] v :=
    hw.mono fun _ h => encode_of_mem (n := n) h
  have hm := ((even_trace_iff D hp _).mp ((shift_mem side D v).mp hv.1)).1
  refine ⟨mem_of_rep D he',from_left_pair side D ⟨_,hm⟩ (shift_ae side he'),?_⟩
  intro g hg hd
  have h := (encode n).comp_memLp' hg.1
  let w := h.toLp _
  have hg' : encode n ∘ g =ᶠ[ae D.surfaceMeasure] w := h.coeFn_toLp.symm
  have hsub : encode n ∘ (fun y => φ y - ψ y) =ᶠ[ae D.surfaceMeasure] (u-v : OperatorWall D) := by
    filter_upwards [he,he',Lp.coeFn_sub u v] with y hy hz ht
    simp only [Function.comp_apply] at hy hz
    rw [Function.comp_apply,map_sub,hy,hz,ht,Pi.sub_apply]
  have ho := hv.2 w ((clifford_trace_iff side hd hg').mp hg)
  rw [inner_transfer D hg' hsub] at ho
  exact (mul_eq_zero.mp ho).resolve_left (by positivity)

end Para
end Szego.Geometry
