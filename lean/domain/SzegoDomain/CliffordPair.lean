import SzegoDomain.HardyTraces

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

def fromLeft (side : Side) (n : ℕ) : Ops (n+1) →L[ℝ] Cl n :=
  match side with
  | .left => decode n
  | .right => (decode n).comp (rotate 0)

lemma from_to (side : Side) (z : Cl n) : fromLeft side n (toLeft side n z) = z := by
  cases side <;> simp only [fromLeft,toLeft,ContinuousLinearMap.comp_apply,rotate_twice,decode_encode]

lemma to_even (side : Side) (z : Cl n) : toLeft side n z ∈ evenAlg (n+1) := by
  cases side with
  | left => exact represent_even z
  | right => exact rotate_even (0 : Fin (n+1)) (represent_even z)

lemma to_from (side : Side) {z : Ops (n+1)} (he : z ∈ evenAlg (n+1)) :
    toLeft side n (fromLeft side n z) = z := by
  cases side with
  | left => exact encode_of_mem he
  | right =>
    change rotate 0 (encode n (decode n (rotate 0 z))) = z
    rw [encode_of_mem (rotate_even _ he),rotate_twice]

def HasConeBound {E : Type} [NormedAddCommGroup E] (D : SmoothDomain d)
    (r : ℝ) (F : V → E) : Prop :=
  ∃ g : V → ℝ, MemLp g 2 D.surfaceMeasure ∧
    ∀ᵐ p ∂D.surfaceMeasure, ∀ x, InCone D r p x → ‖F x‖ ≤ g p

lemma HasConeBound.map {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Ω : SmoothDomain d} {F : V → E} {r : ℝ}
    (hf : HasConeBound Ω r F) (L : E →L[ℝ] H) : HasConeBound Ω r (L ∘ F) := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨fun x => ‖L‖*g x,hg.const_mul _,?_⟩
  filter_upwards [he] with y hy
  intro x hx
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hy x hx) (norm_nonneg L))

def CliffordPair (side : Side) (D : SmoothDomain (n+1)) (F φ : W → Cl n) : Prop :=
  (∀ y ∈ D.inner, ContDiffAt ℝ 1 F y ∧ equation side F y) ∧
  ∃ r : ℝ, 1 < r ∧ HasConeBound D r F ∧
    ∀ᵐ y ∂D.surfaceMeasure, Tendsto F (coneFilter D y r) (𝓝 (φ y))

variable {F φ : Space (n+1) → Cl n} {side : Side} {u : OperatorWall D}

lemma CliffordPair.encode_pair (h : CliffordPair side D F φ)
    (hu : (u : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] toLeft side n ∘ φ) :
    HardyPair D (toLeft side n ∘ F) u := by
  obtain ⟨he,r,hr,hb,ht⟩ := h
  refine ⟨⟨r,hr,hb.map _,?_⟩,fun x hx => ⟨(toLeft side n).contDiff.contDiffAt.comp x (he x hx).1,
    (equation_iff side ((he x hx).1.differentiableAt (by simp))).mp (he x hx).2⟩⟩
  filter_upwards [hu,ht] with y hy hh
  rw [hy]
  exact ((toLeft side n).continuous.tendsto _).comp hh

lemma CliffordPair.recovery (h : CliffordPair side D F φ) (hd : 2 ≤ n+1)
    (hu : (u : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] toLeft side n ∘ φ) :
    u ∈ traceSpace D (coords (n+1)) ∧
    EqOn (fromLeft side n ∘ cauchyExtension D (coords (n+1)) u) F D.inner := by
  obtain ⟨hm,he⟩ := (h.encode_pair hu).recover hd
  refine ⟨hm,fun x hx => ?_⟩
  rw [Function.comp_apply,he hx,Function.comp_apply,from_to]

theorem from_left_pair (side : Side) (D : SmoothDomain (n+1)) {φ : W → Cl n}
    (u : traceSpace D (coords (n+1)))
    (hu : (u.val : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] toLeft side n ∘ φ) :
    CliffordPair side D (fromLeft side n ∘ hardyField D (coords (n+1)) u) φ := by
  have hd := Nat.succ_pos n
  let H := hardyField D (coords (n+1)) u
  let G := fromLeft side n ∘ H
  have he : ∀ᵐ y ∂D.surfaceMeasure, u.val y ∈ evenAlg (n+1) :=
    hu.mono fun _ hy => hy.symm ▸ to_even side _
  have hval : projected D u.val = u := Subtype.ext (szego_fixed D u.property)
  have eq : EqOn (toLeft side n ∘ G) H D.inner := by
    intro x hx
    have h := projected_field_even D hd he hx
    rw [hval] at h
    exact to_from side h
  obtain ⟨⟨r,hr,hb,ht⟩,hs⟩ := hardy_pair D hd u
  refine ⟨fun x hx => ?_,r,hr,HasConeBound.map hb (fromLeft side n),?_⟩
  · have hg : ContDiffAt ℝ 1 G x := (fromLeft side n).contDiff.contDiffAt.comp x (hs x hx).1
    refine ⟨hg,(equation_iff side (hg.differentiableAt (by simp))).mpr ?_⟩
    have hv : toLeft side n ∘ G =ᶠ[𝓝 x] H :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => eq hy
    change leftD _ _ (toLeft side n ∘ G) x = 0
    unfold leftD pd
    rw [hv.fderiv_eq]
    exact (hs x hx).2
  · filter_upwards [hu,ht] with y hy hh
    have h := ((fromLeft side n).continuous.tendsto _).comp hh
    rw [hy,Function.comp_apply,from_to] at h
    exact h

end Para
end Szego.Geometry
