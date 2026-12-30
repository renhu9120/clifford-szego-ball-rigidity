import SzegoDomain.PairDensity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def secondNumerator (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (φ : SmoothData d) :=
  hardyField D (coords d) (pairInput D ha φ).2

def sumCondition (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) : Prop :=
  ∃ U C : V → Ops d, PairTrace D.inner D.surfaceMeasure D.normal (coords d)
        U C (szegoTrace D ha).val ∧
    ∀ φ : SmoothData d, ∀ x ∈ D.inner,
      ContDiffAt ℝ 2 (fun y => U y * firstNumerator D ha φ y + C y * secondNumerator D ha φ y) x ∧
      lap (axes d) (fun y => U y * firstNumerator D ha φ y + C y * secondNumerator D ha φ y) x = 0

/-- Separation of the original smooth matrix data is independent of
any extra boundary regularity of the projected class. -/
theorem sum_implies_first (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    (h : sumCondition D ha) : firstCondition D ha := by
  obtain ⟨U,C,htr,ht⟩ := h
  have hi : inverseLimit D ha U := by
    filter_upwards [htr] with y hy
    obtain ⟨l,c,hl,hs,he,hu,_⟩ := hy
    exact ⟨l,c,hl,hs,he,hu⟩
  have dense := pair_dense D ha (limit_units D hi)
  let T := hardyExtension D hd (axes_frame d)
  have h0 : ∃ h, T.ext h = fun _ => 0 := hardy_zero D (coords d)
  obtain ⟨t,ht'⟩ := hardy_unit D hd (axes_frame d)
  refine ⟨U,hi,?_⟩
  intro φ x hx
  have he : T.ext t x = 1 := ht' hx
  have sep := separate_harmonic_sum T T (U := U) («V» := C) dense hx h0
    ⟨t,he⟩ h0 ⟨t,by rw [he];exact isUnit_one⟩ (fun j => ht j x hx)
  exact ⟨sep.1.1.mul (T.smooth (firstInput D ha φ) x hx),sep.2.1 (firstInput D ha φ)⟩

theorem sum_centre {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    sumCondition D ha := by
  have hd : 2 ≤ n+1 := by omega
  have reg := projected_centre D hd ha hr he
  obtain ⟨_,hi,_⟩ := first_centre D hd ha hr he
  have dense := pair_dense D ha (limit_units D hi)
  obtain ⟨U,C,htr,ht⟩ := (smooth_sum_iff D hn hc ha (axes_frame _) (axes_pairing _)
    (reg.reproduces (Nat.succ_pos _)) reg.smooth reg.mono_closed dense).mpr ⟨R,hr,he⟩
  refine ⟨U,C,?_,ht⟩
  filter_upwards [htr,reg.trace] with y hy heq
  rw [heq]
  exact hy

theorem sum_regular_iff {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    {F : Space (n+1) → Ops (n+1)} (reg : KernelRepresentative D ha F) :
    sumCondition D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  refine ⟨fun h => (first_regular_iff D hn hc ha reg).mp
    (sum_implies_first D (Nat.succ_pos _) ha h),?_⟩
  rintro ⟨R,hr,he⟩
  exact sum_centre D hn hc ha hr he

end Szego.Geometry
