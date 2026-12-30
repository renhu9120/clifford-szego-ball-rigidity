import SzegoDomain.ActualRightKernel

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

lemma scalar_at (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (U C : V → Ops d)
    (x : V) (hx : x ∈ D.inner)
    (hs : ∀ (ψ : V → ℝ) (hψ : ContDiff ℝ ∞ ψ),
      solvesLaplace (combined D ha U C (scalarInput d ψ hψ)) x)
    (φ : SmoothData d) :
    solvesLaplace (combined D ha U C φ) x := by
  let e := Module.finBasis ℝ (Ops d)
  let l := fun j => (e.coord j).toContinuousLinearMap
  let w := fun j => combined D ha U C (scalarCoordinate φ (l j))
  have hw (j) : solvesLaplace (w j) x := hs _ _
  have hr (z : Ops d) : ∑ j, l j z • e j = z := e.sum_repr z
  have eq : combined D ha U C φ =ᶠ[𝓝 x] fun y => ∑ j, w j y * e j :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy =>
      combined_expansion D ha U C φ e l hr hy
  have h := laplace_sum Finset.univ e w x hw
  exact ⟨h.1.congr_of_eventuallyEq eq,(lap_congr eq).trans h.2⟩

theorem right_multiplier_test (ha : a ∈ D.inner) (hu : boundaryUnits D ha)
    {x : W} (hx : x ∈ D.inner) {B : W → Cl n} (hb : ContDiffAt ℝ 2 B x)
    (ht : ∀ φ : Data n, solvesLaplace (fun y => conjugate (rightInput D ha φ y * B y)) x) :
    solvesLaplace B x := by
  let C := multiplierRight n ∘ B
  let Z := fun _ : W => (0 : Ops (n+1))
  have hm (φ) : solvesLaplace (combined D ha Z C φ) x := by
    apply scalar_at D ha Z C x hx _ φ
    intro ψ hψ
    let p := scalarInput (n+1) ψ hψ
    have hp : evenDatum D p := scalar_even D ψ hψ
    refine (solves_transfer ?_).mp (ht (fromData p))
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    change encode n (conjugate (rightInput D ha (fromData p) y * B y)) = combined D ha Z C p y
    rw [encode_bar,encode_mul,lift_right D ha hp hy,transpose_mul,
      right_numerator_conversion D 0 ha p hy,← mul_assoc _ (gamma 0),
      combined,show Z y = 0 from rfl,zero_mul,zero_add]
    rfl
  let T := hardyExtension D (Nat.succ_pos _) (axes_frame _)
  have h0 : ∃ h, T.ext h = fun _ => 0 := hardy_zero D (coords (n+1))
  obtain ⟨u,h⟩ := hardy_unit D (Nat.succ_pos _) (axes_frame (n+1))
  have he : T.ext u x = 1 := h hx
  have hs := separate_harmonic_sum T T (U := Z) («V» := C)
    (pair_dense D ha (boundary_matrix_units D hu)) hx h0 ⟨u,he⟩ h0
    ⟨u,by rw [he];exact isUnit_one⟩ hm
  have heq : C =ᶠ[𝓝 x] fun y => C y * T.ext u y := by
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    rw [show T.ext u y = 1 from h hy,mul_one]
  have hl : lap (axes (n+1)) C x = 0 := (lap_congr heq).trans (hs.2.2 u)
  unfold C at hl
  rw [lap_map _ hb] at hl
  exact ⟨hb,multiplierRight_injective n (hl.trans (map_zero _).symm)⟩

theorem direct_inverse (hn : 1 < n) (ha : a ∈ D.inner) (hu : boundaryUnits D ha) :
    ∀ᶠ x in 𝓝[≠] a, x ∈ D.inner ∧ IsUnit (rightKernel D ha x) ∧
      ¬ solvesLaplace (Ring.inverse ∘ rightKernel D ha) x ∧
      ∃ φ : Data n, ¬solvesLaplace (fun y =>
        conjugate (rightInput D ha φ y * Ring.inverse (rightKernel D ha y))) x := by
  filter_upwards [right_inverse_obstruction hn ha,self_mem_nhdsWithin] with x hx hne
  refine ⟨hx.1,hx.2.1,hx.2.2,?_⟩
  by_contra! hh
  exact hx.2.2 (right_multiplier_test ha hu hx.1
    (rightKernel_inverse_regular ha hx.1 hne hx.2.1) hh)

end Para
end Szego.Geometry
