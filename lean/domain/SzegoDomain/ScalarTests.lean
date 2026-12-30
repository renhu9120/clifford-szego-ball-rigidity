import SzegoDomain.Numerators

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def solvesLaplace {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (f : V → A) (x : V) := ContDiffAt ℝ 2 f x ∧ lap (axes d) f x = 0

lemma laplace_sum {ι A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (s : Finset ι) (e : ι → A)
    (w : ι → V → A) (x : V) (hw : ∀ j, solvesLaplace (w j) x) :
    solvesLaplace (fun y => ∑ j ∈ s, w j y * e j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [solvesLaplace,lap,pd_const_zero];exact contDiffAt_const
  | @insert j s hj ih =>
    have hc : ContDiffAt ℝ 2 (fun _ : V => e j) x := contDiffAt_const
    have hm := (hw j).1.mul hc
    simp only [Finset.sum_insert hj]
    refine ⟨hm.add ih.1,?_⟩
    rw [lap_add_algebra hm ih.1,ih.2,lap_mul (hw j).1 hc,(hw j).2]
    simp [lap,pd_const_zero]

def combined (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    (U C : V → Ops d) (φ : SmoothData d) (x : V) :=
  U x * firstNumerator D ha φ x + C x * secondNumerator D ha φ x

lemma combined_expansion {ι : Type*} [Fintype ι] (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    (U C : V → Ops d) (φ : SmoothData d) (e : ι → Ops d) (l : ι → Ops d →L[ℝ] ℝ)
    (hr : ∀ z, ∑ j, l j z • e j = z) {x : V} (hx : x ∈ D.inner) :
    combined D ha U C φ x = ∑ j, combined D ha U C (scalarCoordinate φ (l j)) x * e j := by
  let k := (szegoTrace D ha).val
  let u := fun j => weighted D k (scalarCoordinate φ (l j))
  have h1 : firstNumerator D ha φ x =
      ∑ j, firstNumerator D ha (scalarCoordinate φ (l j)) x * e j := by
    change hardyField D (coords d) (projected D (weighted D k φ)) x = _
    rw [decompose_weighted D k φ e l hr,project_decomposition D hx]
    rfl
  have h2 : secondNumerator D ha φ x =
      ∑ j, secondNumerator D ha (scalarCoordinate φ (l j)) x * e j := by
    change hardyField D (coords d) (projected D (normalAction D (weighted D k φ))) x = _
    rw [decompose_weighted D k φ e l hr,map_sum]
    simp_rw [normal_action_commutes]
    exact project_decomposition D hx e (fun j => normalAction D (u j))
  unfold combined
  rw [h1,h2,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [add_mul,mul_assoc,mul_assoc]

theorem scalar_suffices (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (U C : V → Ops d)
    (hs : ∀ (ψ : V → ℝ) (hψ : ContDiff ℝ ∞ ψ), ∀ x ∈ D.inner,
      solvesLaplace (combined D ha U C (scalarInput d ψ hψ)) x)
    (φ : SmoothData d) (x : V) (hx : x ∈ D.inner) :
    solvesLaplace (combined D ha U C φ) x := by
  let e := Module.finBasis ℝ (Ops d)
  let l := fun j => (e.coord j).toContinuousLinearMap
  let w := fun j => combined D ha U C (scalarCoordinate φ (l j))
  have hw (j) : solvesLaplace (w j) x := hs _ _ _ hx
  have hr (z : Ops d) : ∑ j, l j z • e j = z := e.sum_repr z
  have eq : combined D ha U C φ =ᶠ[𝓝 x] fun y => ∑ j, w j y * e j :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy =>
      combined_expansion D ha U C φ e l hr hy
  have h := laplace_sum Finset.univ e w x hw
  exact ⟨h.1.congr_of_eventuallyEq eq,(lap_congr eq).trans h.2⟩

theorem scalar_first_ball {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    (U : Space (n+1) → Ops (n+1)) (ht : inverseLimit D ha U)
    (h : ∀ (ψ : Space (n+1) → ℝ) (hψ : ContDiff ℝ ∞ ψ), ∀ x ∈ D.inner,
      solvesLaplace (fun y => U y * firstNumerator D ha (scalarInput _ ψ hψ) y) x) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  apply (first_iff_centre D hn hc ha).mp
  refine ⟨U,ht,?_⟩
  have e (φ : SmoothData (n+1)) :
      combined D ha U 0 φ = fun y => U y * firstNumerator D ha φ y := by
    funext y; simp [combined]
  intro φ x hx
  have he := scalar_suffices D ha U 0 (fun ψ hψ z hz => by rw [e];exact h ψ hψ z hz) φ x hx
  rw [e] at he
  exact he

theorem scalar_sum_ball {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    (U C : Space (n+1) → Ops (n+1))
    (ht : PairTrace D.inner D.surfaceMeasure D.normal (coords (n+1)) U C (szegoTrace D ha).val)
    (h : ∀ (ψ : Space (n+1) → ℝ) (hψ : ContDiff ℝ ∞ ψ), ∀ x ∈ D.inner,
      solvesLaplace (combined D ha U C (scalarInput _ ψ hψ)) x) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R :=
  (sum_iff_centre D hn hc ha).mp ⟨U,C,ht,scalar_suffices D ha U C h⟩

end Szego.Geometry
