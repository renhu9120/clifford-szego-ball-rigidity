import SzegoDomain.TraceSpace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

variable [CompleteSpace A] [FiniteDimensional ℝ A]
theorem smooth_column_ball (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    (fr : Szego.Frame (axes d) X) (P : Pairing X (axes d)) {F : V → A}
    (rep : Reproduces D.inner D.surfaceMeasure a (axes d) X F)
    (hf : ∀ x ∈ D.boundary, ContDiffAt ℝ 1 F x)
    {q : A} (hq : q ≠ 0) (hcol : ∀ y ∈ closure D.inner, F y * q = F a * q) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have comp := companion_from_poles D hd.le fr ha hf (by
    intro z hz
    have hn (y) (hy : y ∈ closure D.inner) : y ≠ z := fun he => hz (he ▸ hy)
    exact (rep (cauchy X d z) (fun y hy => cauchy_C1 (hn y hy) X)
      (fun y hy => cauchy_right fr (by omega) (hn y (subset_closure hy)))).2)
  exact constant_column_ball hd D.isOpen_inner D.isCompact_closure_inner ha fr P
    (smooth_surface D hd.le) rep comp hq hcol

variable [Nontrivial A]

theorem smooth_closed_iff (D : SmoothDomain d) (hd : 2 < d)
    (hc : IsPreconnected D.inner) {a : V} (ha : a ∈ D.inner)
    (fr : Szego.Frame (axes d) X) (P : Pairing X (axes d)) {F : V → A}
    (rep : Reproduces D.inner D.surfaceMeasure a (axes d) X F)
    (hf : ∀ x ∈ closure D.inner, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure D.inner, leftD (axes d) (X ∘ axes d) F x = 0)
    (han : AnalyticOnNhd ℝ F D.inner) :
    ((∀ x ∈ closure D.inner, IsUnit (F x)) ∧
       ∃ p ∈ D.inner, ∀ᶠ x in 𝓝 p, lap (axes d) (Ring.inverse ∘ F) x = 0) ↔
      ∃ R : ℝ, 0 < R ∧ D.inner = ball a R :=
  closed_iff_ball hd D.isOpen_inner hc D.isCompact_closure_inner ha fr P
    (smooth_surface D hd.le) (smooth_boundary D hd.le fr) rep hf hF han

section DenseData
variable {n : ℕ} {J : Type*} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    {Y : Space (n+1) →L[ℝ] A} (fr : Szego.Frame (axes (n+1)) Y) (P : Pairing Y (axes (n+1)))
    {F : Space (n+1) → A} (rep : Reproduces D.inner D.surfaceMeasure a (axes (n+1)) Y F)
    (hf : ∀ x ∈ closure D.inner, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure D.inner, leftD (axes (n+1)) (Y ∘ axes (n+1)) F x = 0)
include hn hc ha fr P rep hf hF

theorem smooth_first_iff {data : J → traceSpace D Y} (dense : DenseRange data) :
    (∃ U : Space (n+1) → A, UnitTrace D.inner D.surfaceMeasure U F ∧
      ∀ j x, x ∈ D.inner → ContDiffAt ℝ 2 (fun y => U y * hardyField D Y (data j) y) x ∧
        lap (axes (n+1)) (fun y => U y * hardyField D Y (data j) y) x = 0) ↔
      ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have hd : 2 ≤ n+1 := by omega
  have hp := Nat.succ_pos n
  exact first_term_iff_ball hn D.isOpen_inner hc D.isCompact_closure_inner ha (axes _) fr P
    (smooth_surface D hd) (smooth_boundary D hd fr) rep hf hF (hardyExtension D hp fr) dense
    (hardy_unit D hp fr) (hardy_linear D fr)
    (hardy_range D hp fr (fun x hx => (hf x hx).of_le (by norm_num))
      (fun x hx => hF x (subset_closure hx)))

theorem smooth_sum_iff {pairs : J → traceSpace D Y × traceSpace D Y} (dense : DenseRange pairs) :
    (∃ U C : Space (n+1) → A, PairTrace D.inner D.surfaceMeasure D.normal Y U C F ∧
       ∀ j x, x ∈ D.inner → ContDiffAt ℝ 2
          (fun y => U y * hardyField D Y (pairs j).1 y + C y * hardyField D Y (pairs j).2 y) x ∧
         lap (axes (n+1))
          (fun y => U y * hardyField D Y (pairs j).1 y + C y * hardyField D Y (pairs j).2 y) x = 0) ↔
      ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have hd : 2 ≤ n+1 := by omega
  have hp := Nat.succ_pos n
  obtain ⟨k,hk⟩ := hardy_unit D hp fr
  exact sum_iff_ball hn D.isOpen_inner hc D.isCompact_closure_inner ha (axes _) fr P
    (smooth_surface D hd) (smooth_boundary D hd fr) rep hf hF
    (hardyExtension D hp fr) (hardyExtension D hp fr) dense
    (hardy_unit D hp fr) (hardy_linear D fr)
    (hardy_range D hp fr (fun x hx => (hf x hx).of_le (by norm_num))
      (fun x hx => hF x (subset_closure hx))) (hardy_zero D Y) (hardy_zero D Y)
    (fun x hx => ⟨k,show IsUnit (hardyField D Y k x) by rw [hk hx];exact isUnit_one⟩)
    (hardy_monogenic D hp fr)
end DenseData

end Szego.Geometry
