import SzegoDomain.Interpolation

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

open Variation
variable {x : Space (n+1)}

open NT

variable {φ F : Space (n+1) → Cl n} {u : OperatorWall D} {side : Side}

def Coordinates (side : Side) (D : SmoothDomain (n+1)) (u : OperatorWall D)
    (φ : W → Cl n) := (u : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] toLeft side n ∘ φ

theorem all_coordinates (side : Side) (hm : MemLp φ 2 D.surfaceMeasure) :
    ∃ u : OperatorWall D, Coordinates side D u φ :=
  ⟨((toLeft side n).comp_memLp' hm).toLp _,((toLeft side n).comp_memLp' hm).coeFn_toLp⟩

lemma Coordinates.energy (he : Coordinates side D u φ) :
    cost D u = ∫ y, coefficientPair (φ y) (φ y) ∂D.surfaceMeasure := by
  have hi : ‖toHilbert D u‖^2 = 2^(n+1) * ∫ y, coefficientPair (φ y) (φ y) ∂D.surfaceMeasure := by
    rw [← real_inner_self_eq_norm_sq]
    cases side with
    | left => exact inner_transfer D (f := φ) (g := φ) he.symm he.symm
    | right =>
      have h : encode n ∘ φ =ᶠ[ae D.surfaceMeasure] turn D 0 u := by
        filter_upwards [turn_ae D 0 u,he] with y hy hz
        rw [hy,Function.comp_apply,Function.comp_apply,hz,Function.comp_apply,toLeft,
          ContinuousLinearMap.comp_apply,rotate_twice]
      rw [← turn_inner D 0 u u,inner_transfer D h h]
  rw [cost,hi,mul_div_cancel_left₀ _ (by positivity)]

lemma Coordinates.membership (hd : 2 ≤ n+1) (he : Coordinates side D u φ) :
    u ∈ H D ↔ traceClass side D φ := by
  rw [mem_H]
  constructor
  · rintro ⟨hm,_⟩
    have h : φ =ᶠ[ae D.surfaceMeasure] fromLeft side n ∘ u := by
      filter_upwards [he] with y hy
      rw [Function.comp_apply,hy,Function.comp_apply,from_to]
    exact ⟨MemLp.ae_eq h.symm ((fromLeft side n).comp_memLp u),
      _,from_left_pair side D ⟨u,hm⟩ he⟩
  · rintro ⟨_,F,h⟩
    refine ⟨(h.recovery hd he).1,?_⟩
    filter_upwards [he] with y hy
    rw [hy]
    exact to_even side (φ y)

lemma Coordinates.evaluation (hd : 2 ≤ n+1) (he : Coordinates side D u φ)
    (hf : CliffordPair side D F φ) (hx : x ∈ D.inner) :
    testAt D hx u = toLeft side n (F x) :=
  (test_value hx (hf.recovery hd he).1).trans (((hf.encode_pair he).recover hd).2 hx)

def poleData (n : ℕ) (a : Space (n+1)) := decode n ∘ fundamental (n+1) 0 a

lemma right_coordinate (_ha : a ∈ D.inner) (c : Cl n) (y : W) :
    toLeft .right n (c * poleData n a y) = rotate 0 (fundamental (n+1) 0 a y) * toLeft .right n c := by
  rw [toLeft_mul]
  have h : toLeft .right n (poleData n a y) = rotate 0 (fundamental (n+1) 0 a y) :=
    congrArg (rotate (0 : Fin (n+1))) (encode_of_mem (fundamental_even a y))
  rw [h]

theorem Coordinates.right_energy (ha : a ∈ D.inner) (c : Cl n) (he : Coordinates .right D u φ) :
    rightCost ha c u = ∫ y, coefficientPair (c*poleData n a y+φ y)
      (c*poleData n a y+φ y) ∂D.surfaceMeasure := by
  apply Coordinates.energy (side := .right) (φ := fun y => c*poleData n a y+φ y)
  filter_upwards [Lp.coeFn_add u (background ha c),he,
    action_ae D (toLeft .right n c) (turn D 0 (fundamentalLp D 0 ha)),
    turn_ae D 0 (fundamentalLp D 0 ha),fundamental_ae D 0 ha] with y hy hv h1 h2 h3
  rw [hy,Pi.add_apply,hv,background,h1,h2,Function.comp_apply,Function.comp_apply,
    Function.comp_apply,map_add,right_coordinate ha,h3]
  exact add_comm _ _

lemma Coordinates.extra (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (hx : x ∈ D.inner)
    (c : Cl n) (he : Coordinates .right D u φ) (hf : CliffordPair .right D F φ) :
    testAt D hx u = rightTarget n a x c ↔ F x = -(c*poleData n a x) := by
  rw [he.evaluation hd hf hx,rightTarget,← right_coordinate ha,← map_neg]
  exact (toLeft_injective .right).eq_iff

end Para
end Szego.Geometry
