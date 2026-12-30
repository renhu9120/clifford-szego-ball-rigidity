import SzegoDomain.DirichletClass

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

lemma inverseTrace.limit {k A : W → Cl n} (h : inverseTrace D k A) {r : ℝ} (hr : 1 < r) :
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto A (coneFilter D p r) (𝓝 (Ring.inverse (k p))) := by
  filter_upwards [h] with p hp
  obtain ⟨c,hc,ht⟩ := hp
  rw [(inverse_pair (reverse_inverse hc)).2]
  exact ht r hr

def ballSolution (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (R : ℝ) (φ : SquareData D) (x : W) :=
  decode n (ballA D x) * leftSquare hd ha φ x +
    conjugate (rightSquare hd ha φ x * decode n (ballB D 0 a R x))

theorem dirichlet_ball (hd : 2 ≤ n+1) (ha : a ∈ D.inner) {R : ℝ}
    (hR : 0 < R) (he : D.inner = ball a R) (φ : SquareData D) {r : ℝ} (hr : 1 < r) :
    DirichletSolution D r φ.val (ballSolution hd ha R φ) := by
  obtain ⟨h1,h2⟩ := nt_numerators hd ha hr φ
  obtain ⟨_,hL,hl⟩ := h1.2.2.1
  obtain ⟨_,hK,hk⟩ := h2.2.2.1
  let A := decode n ∘ ballA D
  let B := decode n ∘ ballB D 0 a R
  have hA : Continuous A := by unfold A ballA; exact (decode n).continuous.comp continuous_const
  have hB : Continuous B := (decode n).continuous.comp (by
    unfold ballB paravector
    fun_prop)
  have ha' : inverseTrace D (leftBoundary D ha) A :=
    lower_trace D (trace_even D (Nat.succ_pos _) ha) (ballA_prescribed D hd ha hR he)
  have hb' : inverseTrace D (rightBoundary D ha) B :=
    lower_trace D (right_even D ha) (ballB_prescribed D hd 0 ha hR he)
  have hb : Continuous (conjugate (n := n)) := by
    rw [← barMap_eq];exact (barMap n).continuous
  refine ⟨?_,maximal_iff.mpr ?_,?_⟩
  · intro x hx
    obtain ⟨h,k⟩ := square_separate hd ha R φ hx
    exact ⟨h.1.add k.1,by unfold ballSolution;rw [lap_add_algebra h.1 k.1,h.2,k.2,add_zero]⟩
  · obtain ⟨hu,hv⟩ := hasCone_mul (maximal_iff.mp hL) (maximal_iff.mp hK) hA hB
    have h := hasCone_add hu (hv.map (barMap n))
    simp only [Function.comp_def,barMap_eq] at h
    exact h
  · have hw := (centre_square_orthogonal D hd ha hR he).1
    filter_upwards [hl,hk,ha'.limit hr,hb'.limit hr,hw,square_decomposition hd ha φ]
      with p h₁ h₂ h₃ h₄ hp hsum
    have hleft := h₃.mul h₁
    have hright := (hb.tendsto _).comp (h₂.mul h₄)
    have ht := hleft.add hright
    rw [← hsum hp]
    exact ht

theorem unique_ball_solution (hd : 2 ≤ n+1) (ha : a ∈ D.inner) {R : ℝ}
    (hR : 0 < R) (he : D.inner = ball a R) (φ : SquareData D) {r : ℝ} (hr : 1 < r) :
    DirichletSolution D r φ.val (ballSolution hd ha R φ) ∧
      ∀ F, DirichletSolution D r φ.val F → EqOn F (ballSolution hd ha R φ) D.inner :=
  ⟨dirichlet_ball hd ha hR he φ hr,fun _ h =>
    h.unique hr (dirichlet_ball hd ha hR he φ hr)⟩

end Para
end Szego.Geometry
