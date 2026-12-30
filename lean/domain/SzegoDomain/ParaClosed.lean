import SzegoDomain.BallBoundary

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

/-- The explicit regular representative version of condition (iv). -/
def ClosedInverse (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) : Prop :=
  ∃ F : W → Cl n, (∀ x ∈ closure D.inner, ContDiffAt ℝ 2 F x) ∧
    EqOn F (kernel D ha) D.inner ∧ (F =ᶠ[ae D.surfaceMeasure] leftBoundary D ha) ∧
    (∀ x ∈ closure D.inner, IsUnit (F x)) ∧
    ∃ p ∈ D.inner, ∀ᶠ x in 𝓝 p, lap (axes (n+1)) (Ring.inverse ∘ F) x = 0

theorem compatible_representative (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner)
    {F : W → Cl n} (hs : ∀ x ∈ closure D.inner, ContDiffAt ℝ 2 F x)
    (he : EqOn F (kernel D ha) D.inner) (hw : F =ᶠ[ae D.surfaceMeasure] leftBoundary D ha) :
    KernelRepresentative D ha (encode n ∘ F) := by
  constructor
  · filter_upwards [hw,trace_even D (Nat.succ_pos _) ha] with y hy ht
    rw [Function.comp_apply,hy]
    exact (encode_of_mem ht).symm
  · exact fun x hx => (encode n).contDiff.contDiffAt.comp x (hs _ hx)
  · intro x hx
    have eq : encode n ∘ F =ᶠ[𝓝 x] szegoKernel D ha := by
      filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
      rw [Function.comp_apply,he hy,encode_kernel D ha hy]
    unfold leftD pd
    rw [eq.fderiv_eq]
    exact (szego_interior D (Nat.succ_pos _) ha hx).2

theorem kernel_centre (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    ∃ c : ℝ, 0 < c ∧ (∀ᵐ y ∂D.surfaceMeasure, leftBoundary D ha y = c • (1 : Cl n)) ∧
      ∀ x ∈ D.inner, kernel D ha x = c • (1 : Cl n) := by
  obtain ⟨c,hc,hw,hi⟩ := centre_class D hd ha hr he
  have e : decode n (c • (1 : Ops (n+1))) = c • (1 : Cl n) := by
    rw [show c • (1 : Ops (n+1)) = encode n (c • (1 : Cl n)) from
      (map_smul (represent n) c 1 |>.trans (congrArg (c • ·) (map_one _))).symm,decode_encode]
  exact ⟨c,hc,hw.mono fun y hy => (congrArg (decode n) hy).trans e,
    fun _ hx => (congrArg (decode n) (hi _ hx)).trans e⟩

theorem closed_iff (D : SmoothDomain (n+1)) (hn : 1 < n) (hc : IsPreconnected D.inner)
    {a : W} (ha : a ∈ D.inner) :
    ClosedInverse D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  constructor
  · rintro ⟨F,hs,he,hw,hi,p,hp,hl⟩
    refine (regular_inverse_iff D (by omega) hc ha).mp
      ⟨_,compatible_representative D ha hs he hw,fun x hx => (encode_unit_iff _).mpr (hi x hx),
        p,hp,?_⟩
    filter_upwards [D.isOpen_inner.mem_nhds hp,hl] with x hx h
    have eq : Ring.inverse ∘ (encode n ∘ F) =ᶠ[𝓝 x] encode n ∘ Ring.inverse ∘ F := by
      filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
      exact (encode_inverse (hi y (subset_closure hy))).symm
    have hu := hi x (subset_closure hx)
    letI : CompleteSpace (Cl n) := FiniteDimensional.complete ℝ (Cl n)
    have hI := contDiffAt_ringInverse ℝ (n := 2) hu.unit
    rw [hu.unit_spec] at hI
    have hs' : ContDiffAt ℝ 2 (Ring.inverse ∘ F) x := hI.comp x (hs x (subset_closure hx))
    rw [lap_congr eq,lap_map _ hs',h,map_zero]
  · rintro ⟨R,hr,he⟩
    obtain ⟨c,hc',hw,hi⟩ := kernel_centre D (by omega) ha hr he
    refine ⟨fun _ => c • 1,fun _ _ => contDiffAt_const,fun _ hx => (hi _ hx).symm,
      hw.mono (fun _ hy => hy.symm),fun _ _ => scalar_unit hc'.ne',a,ha,?_⟩
    filter_upwards with x
    simp [lap,Function.comp_def,pd_const_zero]

end Para
end Szego.Geometry
