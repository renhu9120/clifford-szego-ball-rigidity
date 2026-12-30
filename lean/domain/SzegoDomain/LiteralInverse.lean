import SzegoDomain.BoundedInverse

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
open KS

/-- The canonical continuous extension constructed from the true
surface trace and the Cauchy integral, with no regularity witness. -/
def closed (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  decode n ∘ closedKernel D ha

lemma closed_cont (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1) {a : W} (ha : a ∈ D.inner) :
    ContinuousOn (closed D ha) (closure D.inner) :=
  (decode n).continuous.comp_continuousOn (closed_continuous D hd ha)

lemma encode_closed (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} (ha : a ∈ D.inner) {x : W} (hx : x ∈ closure D.inner) :
    encode n (closed D ha x) = closedKernel D ha x := by
  have he : EqOn (encode n ∘ closed D ha) (closedKernel D ha) D.inner := by
    intro y hy
    simp only [Function.comp_apply,closed,closed_inner D ha hy]
    exact encode_kernel D ha hy
  exact he.of_subset_closure ((encode n).continuous.comp_continuousOn (closed_cont D hd ha))
    (closed_continuous D hd ha) subset_closure (Subset.refl _) hx

lemma closed_eq (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner)
    {x : W} (hx : x ∈ D.inner) : closed D ha x = kernel D ha x :=
  congrArg (decode n) (closed_inner D ha hx)

lemma closed_trace (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1) {a : W} (ha : a ∈ D.inner) :
    closed D ha =ᶠ[ae D.surfaceMeasure] leftBoundary D ha :=
  (closed_ae D hd ha).fun_comp (decode n)

/-- Condition (iv) of the manuscript. -/
def LocalInverse (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) : Prop :=
  (∀ x ∈ closure D.inner, IsUnit (closed D ha x)) ∧
    ∃ p ∈ D.inner, ∀ᶠ x in 𝓝 p, lap (axes (n+1)) (Ring.inverse ∘ kernel D ha) x = 0

theorem lap_inverse_transfer (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner)
    (hu : ∀ x ∈ D.inner, IsUnit (kernel D ha x)) {x : W} (hx : x ∈ D.inner)
    (hl : lap (axes (n+1)) (Ring.inverse ∘ kernel D ha) x = 0) :
    lap (axes (n+1)) (Ring.inverse ∘ szegoKernel D ha) x = 0 := by
  have he : Ring.inverse ∘ szegoKernel D ha =ᶠ[𝓝 x] encode n ∘ Ring.inverse ∘ kernel D ha := by
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    simp only [Function.comp_apply,encode_inverse (hu y hy),encode_kernel D ha hy]
  have hs : ContDiffAt ℝ 2 (kernel D ha) x :=
    (decode n).contDiff.contDiffAt.comp x (szego_analytic D ha x hx).contDiffAt
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hI := contDiffAt_ringInverse ℝ (n := 2) (hu x hx).unit
  rw [(hu x hx).unit_spec] at hI
  have hs' : ContDiffAt ℝ 2 (Ring.inverse ∘ kernel D ha) x := hI.comp x hs
  rw [lap_congr he,lap_map _ hs',hl,map_zero]

theorem local_inverse_iff (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    LocalInverse D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have hd : 2 < n+1 := by omega
  constructor
  · rintro ⟨hi,p,hp,hl⟩
    have hu (x) (hx : x ∈ D.inner) : IsUnit (kernel D ha x) := by
      rw [← closed_eq D ha hx]
      exact hi x (subset_closure hx)
    apply actual_inverse_ball D hd hc ha
    · intro x hx
      rw [← encode_closed D hd.le ha hx]
      exact (encode_unit_iff _).mpr (hi x hx)
    · refine ⟨p,hp,?_⟩
      filter_upwards [D.isOpen_inner.mem_nhds hp,hl] with x hx h
      exact lap_inverse_transfer D ha hu hx h
  · rintro ⟨R,hr,he⟩
    obtain ⟨c,hc',_,hi⟩ := kernel_centre D hd.le ha hr he
    have hv : EqOn (closed D ha) (fun _ => c • (1 : Cl n)) D.inner :=
      fun x hx => (closed_eq D ha hx).trans (hi x hx)
    have heq := hv.of_subset_closure (closed_cont D hd.le ha) continuousOn_const subset_closure
      (Subset.refl _)
    refine ⟨fun x hx => by rw [heq hx];exact scalar_unit hc'.ne',a,ha,?_⟩
    filter_upwards [D.isOpen_inner.mem_nhds ha] with x hx
    exact ((centre_interior D hd.le ha hr he).2.2.1 x hx).2

theorem five_conditions (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    let centred := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
    (First D ha ↔ centred) ∧ (Both D ha ↔ centred) ∧ (LocalInverse D ha ↔ centred) ∧
    (Unweighted D ha ↔ centred) ∧ (centred → InteriorInverse D ha) :=
  ⟨(representations D hn hc ha).1,(representations D hn hc ha).2,local_inverse_iff D hn hc ha,
    unweighted_iff D hn hc ha,(main_directions D hn hc ha).2.2.2.1⟩

end Para
end Szego.Geometry
