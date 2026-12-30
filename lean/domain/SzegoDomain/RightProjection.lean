import SzegoDomain.RightRotation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def turn (D : SmoothDomain d) (j : Fin d) := (rotate j).compLpL 2 D.surfaceMeasure

lemma turn_ae (D : SmoothDomain d) (j : Fin d) (h : OperatorWall D) :
    (turn D j h : V → Ops d) =ᶠ[ae D.surfaceMeasure] rotate j ∘ h :=
  (rotate j).coeFn_compLpL h

lemma turn_twice (D : SmoothDomain d) (j : Fin d) (h : OperatorWall D) :
    turn D j (turn D j h) = h := by
  apply Lp.ext
  filter_upwards [turn_ae D j (turn D j h),turn_ae D j h] with y hy hz
  rw [hy,Function.comp_apply,hz,Function.comp_apply,rotate_twice]

lemma turn_inner (D : SmoothDomain d) (j : Fin d) (f g : OperatorWall D) :
    ⟪toHilbert D (turn D j f),toHilbert D (turn D j g)⟫ =
      ⟪toHilbert D f,toHilbert D g⟫ := by
  rw [surface_inner,surface_inner]
  apply integral_congr_ae
  filter_upwards [turn_ae D j f,turn_ae D j g] with y hy hz
  rw [hy,hz,Function.comp_apply,Function.comp_apply,rotate_isometry]

def rightRegular (D : SmoothDomain d) (j : Fin d) : Set (OperatorWall D) :=
  {h | ∃ f : V → Ops d, (∀ y, f y ∈ evenAlg d) ∧
    (∀ y ∈ closure D.inner, ContDiffAt ℝ 1 f y) ∧
    (∀ y ∈ D.inner, rightD (axes d) (paraGenerator j) f y = 0) ∧
    (h : V → Ops d) =ᶠ[ae D.surfaceMeasure] f}

lemma right_to_even (D : SmoothDomain d) (j : Fin d) {h : OperatorWall D}
    (hh : h ∈ rightRegular D j) : turn D j h ∈ evenRegular D := by
  obtain ⟨f,hv,hf,hl,he⟩ := hh
  exact ⟨rotate j ∘ f,fun y => rotate_even j (hv y),
    fun y hy => (rotate j).contDiff.contDiffAt.comp y (hf y hy),
    fun y hy => (rotate_dirac_iff j ((hf y (subset_closure hy)).differentiableAt
      (by simp))).mpr (hl y hy),(turn_ae D j h).trans (he.fun_comp _)⟩

lemma even_to_right (D : SmoothDomain d) (j : Fin d) {h : OperatorWall D}
    (hh : h ∈ evenRegular D) : turn D j h ∈ rightRegular D j := by
  obtain ⟨f,hv,hf,hl,he⟩ := hh
  have hs (y) (hy : y ∈ closure D.inner) : ContDiffAt ℝ 1 (rotate j ∘ f) y :=
    (rotate j).contDiff.contDiffAt.comp y (hf y hy)
  refine ⟨rotate j ∘ f,fun y => rotate_even j (hv y),hs,?_,
    (turn_ae D j h).trans (he.fun_comp _)⟩
  intro y hy
  apply (rotate_dirac_iff j ((hs y (subset_closure hy)).differentiableAt (by simp))).mp
  rw [show rotate j ∘ rotate j ∘ f = f from funext fun x => rotate_twice j (f x)]
  exact hl y hy

theorem right_trace_iff (D : SmoothDomain d) (j : Fin d) (h : OperatorWall D) :
    h ∈ closure (rightRegular D j) ↔ turn D j h ∈ closure (evenRegular D) := by
  constructor
  · intro hh
    have hs : rightRegular D j ⊆ (turn D j) ⁻¹' closure (evenRegular D) :=
      fun _ hu => subset_closure (right_to_even D j hu)
    exact closure_minimal hs (isClosed_closure.preimage (turn D j).continuous) hh
  · intro hh
    have hs : evenRegular D ⊆ (turn D j) ⁻¹' closure (rightRegular D j) :=
      fun _ hu => subset_closure (even_to_right D j hu)
    rw [← turn_twice D j h]
    exact closure_minimal hs (isClosed_closure.preimage (turn D j).continuous) hh

def rightProjection (D : SmoothDomain d) (j : Fin d) (h : OperatorWall D) : OperatorWall D :=
  turn D j (szegoProjection D (turn D j h))

theorem right_orthogonal_projection (D : SmoothDomain d) (j : Fin d) {f : OperatorWall D}
    (hf : ∀ᵐ y ∂D.surfaceMeasure, f y ∈ evenAlg d) :
    rightProjection D j f ∈ closure (rightRegular D j) ∧
    ∀ h ∈ closure (rightRegular D j),
      ⟪toHilbert D h,toHilbert D (f-rightProjection D j f)⟫ = 0 := by
  have hv : ∀ᵐ y ∂D.surfaceMeasure, turn D j f y ∈ evenAlg d := by
    filter_upwards [turn_ae D j f,hf] with y hy hz
    rw [hy]
    exact rotate_even j hz
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have he := even_orthogonal_projection D hd hv
  have eq : turn D j (rightProjection D j f) = szegoProjection D (turn D j f) :=
    turn_twice D j _
  constructor
  · rw [right_trace_iff,eq]
    exact he.1
  · intro h hh
    rw [← turn_inner D j,map_sub,eq]
    exact he.2 _ ((right_trace_iff D j h).mp hh)

def rightField (D : SmoothDomain d) (j : Fin d) (h : OperatorWall D) (x : V) :=
  rotate j (cauchyExtension D (coords d) (turn D j h) x)

theorem right_recovers (D : SmoothDomain d) (j : Fin d) {f : V → Ops d} {h : OperatorWall D}
    (hf : ∀ y ∈ closure D.inner, ContDiffAt ℝ 1 f y)
    (hm : ∀ y ∈ D.inner, rightD (axes d) (paraGenerator j) f y = 0)
    (he : (h : V → Ops d) =ᶠ[ae D.surfaceMeasure] f) :
    EqOn (rightField D j h) f D.inner := by
  have ht : (turn D j h : V → Ops d) =ᶠ[ae D.surfaceMeasure] rotate j ∘ f :=
    (turn_ae D j h).trans (he.fun_comp _)
  have eq := extend_trace_field D (Nat.zero_lt_of_lt j.isLt) (axes_frame d)
    (fun y hy => (rotate j).contDiff.contDiffAt.comp y (hf y hy))
    (fun y hy => (rotate_dirac_iff j ((hf y (subset_closure hy)).differentiableAt
      (by simp))).mpr (hm y hy)) ht
  intro x hx
  rw [rightField,eq hx,Function.comp_apply,rotate_twice]

end Szego.Geometry
