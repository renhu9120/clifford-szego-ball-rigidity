import SzegoDomain.Density

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- A prescribed inverse limit along an interior approach at almost
every wall point. Ordinary interior limits imply this formulation. -/
def inverseLimit (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (U : V → Ops d) : Prop :=
  ∀ᵐ y ∂D.surfaceMeasure, ∃ (l : Filter V) (c : Ops d), l.NeBot ∧ l ≤ 𝓝[D.inner] y ∧
    c * (szegoTrace D ha).val y = 1 ∧ Tendsto U l (𝓝 c)

def firstNumerator (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (φ : SmoothData d) :=
  hardyField D (coords d) (firstInput D ha φ)

def firstCondition (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) : Prop :=
  ∃ U : V → Ops d, inverseLimit D ha U ∧
    ∀ φ : SmoothData d, ∀ x ∈ D.inner, ContDiffAt ℝ 2 (fun y => U y * firstNumerator D ha φ y) x ∧
      lap (axes d) (fun y => U y * firstNumerator D ha φ y) x = 0

theorem limit_units (D : SmoothDomain d) {a : V} {ha : a ∈ D.inner} {U : V → Ops d}
    (h : inverseLimit D ha U) : ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y) := by
  filter_upwards [h] with y hy
  obtain ⟨_,c,_,_,hc,_⟩ := hy
  exact (Units.mk _ c (reverse_inverse hc) hc).isUnit

theorem first_centre (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) : firstCondition D ha := by
  have h := projected_centre D hd ha hr he
  let c := D.surfaceMeasure.real univ • (1 : Ops d)
  have hp : 0 < d := by omega
  refine ⟨fun _ => c,?_,?_⟩
  · have hw := smooth_surface D hd
    filter_upwards [hw.support.1,h.trace] with y hy ht
    refine ⟨𝓝[D.inner] y,c,mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hy),
      le_rfl,?_,tendsto_const_nhds⟩
    have hc := centre_diagonal D hd ha hr he
    rw [h.interior hp ha] at hc
    rw [ht]
    unfold c
    rw [smul_mul_assoc,one_mul]
    exact hc
  · intro φ x hx
    let T := hardyExtension D hp (axes_frame d)
    let u := firstInput D ha φ
    have hs : ContDiffAt ℝ 2 (firstNumerator D ha φ) x := T.smooth u x hx
    refine ⟨contDiffAt_const.mul hs,?_⟩
    have hz : lap (axes d) (firstNumerator D ha φ) x = 0 := T.harmonic u x hx
    rw [lap_mul (show ContDiffAt ℝ 2 (fun _ : V => c) x from contDiffAt_const) hs,hz]
    simp [lap,pd_const_zero]

theorem first_regular_iff {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    {F : Space (n+1) → Ops (n+1)} (reg : KernelRepresentative D ha F) :
    firstCondition D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  constructor
  · rintro ⟨U,htr,ht⟩
    have h := smooth_first_iff D hn hc ha (axes_frame _) (axes_pairing _)
      (reg.reproduces (Nat.succ_pos _)) reg.smooth reg.mono_closed
      (first_dense D ha (limit_units D htr))
    refine h.mp ⟨U,?_,ht⟩
    have wall := smooth_surface D (by omega)
    filter_upwards [htr,wall.support.1,reg.trace] with y hy hw he
    obtain ⟨l,c,hl,hly,hc',hu⟩ := hy
    rw [he] at hc'
    have hfy := ((reg.smooth y (frontier_subset_closure hw)).continuousAt.tendsto).mono_left
      (hly.trans nhdsWithin_le_nhds)
    exact ⟨l,hl,hly,by simpa only [hc'] using hu.mul hfy⟩
  · rintro ⟨R,hr,he⟩
    exact first_centre D (by omega) ha hr he

end Szego.Geometry
