import SzegoDomain.FixedUniqueness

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

lemma DirichletSolution.congr {r : ℝ} {φ U G : W → Cl n}
    (h : DirichletSolution D r φ U) (he : EqOn U G D.inner) :
    DirichletSolution D r φ G := by
  refine ⟨fun x hx => solves_congr (eventually_of_mem (D.isOpen_inner.mem_nhds hx)
    (fun _ hy => he hy)) (h.1 _ hx),maximal_iff.mpr ?_,?_⟩
  · obtain ⟨g,hg,hh⟩ := maximal_iff.mp h.2.1
    refine ⟨g,hg,hh.mono fun p hp x hx => ?_⟩
    rw [← he hx.1]
    exact hp x hx
  · filter_upwards [h.2.2] with p hp
    exact hp.congr' (eventually_of_mem ((cone_inside D p r) self_mem_nhdsWithin)
      fun _ hx => he hx)

theorem centre_admissible (hd : 2 ≤ n+1) (ha : a ∈ D.inner) {R : ℝ}
    (hR : 0 < R) (he : D.inner = ball a R) :
    Admissible D ha (decode n ∘ ballA D) (decode n ∘ ballB D 0 a R) := by
  refine ⟨lower_trace D (trace_even D (Nat.succ_pos _) ha) (ballA_prescribed D hd ha hR he),
    lower_trace D (right_even D ha) (ballB_prescribed D hd 0 ha hR he),?_⟩
  intro φ x hx
  have h := (dirichlet_ball hd ha hR he (includeSmooth D φ) (by norm_num : (1:ℝ)<2)).1 x hx
  unfold ballSolution at h
  rw [smooth_left_eq,smooth_right_eq] at h
  exact h

theorem fixed_formula (hn : 1 < n) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    {A B : W → Cl n} (h : Admissible D ha A B) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R ∧
      (∀ x ∈ D.inner, A x = D.surfaceMeasure.real univ • (1 : Cl n)) ∧
      (∀ x ∈ D.inner, B x = (D.surfaceMeasure.real univ/R) • paraElement (x-a)) := by
  obtain ⟨R,hr,he⟩ := (representations D hn hc ha).2.mp ⟨A,B,h⟩
  obtain ⟨h1,h2⟩ := h.unique hn hc (centre_admissible (by omega) ha hr he)
  refine ⟨R,hr,he,fun x hx => ?_,fun x hx => ?_⟩
  · rw [h1 hx,Function.comp_apply,ballA,map_smul]
    have hu : decode n 1 = 1 := by
      rw [← show encode n 1 = 1 from map_one (represent n),decode_encode]
    rw [hu]
  · rw [h2 hx,Function.comp_apply,ballB,map_smul,← represent_para]
    exact congrArg ((D.surfaceMeasure.real univ / R) • ·) (decode_encode _)

def fixedField (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (A B : W → Cl n) (φ : SquareData D)
    (x : W) := A x * leftSquare hd ha φ x + conjugate (rightSquare hd ha φ x * B x)

theorem fixed_dirichlet (hn : 1 < n) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    {A B : W → Cl n} (h : Admissible D ha A B) (φ : SquareData D)
    {r : ℝ} (hr : 1 < r) :
    let hd : 2 ≤ n+1 := by omega
    DirichletSolution D r φ.val (fixedField hd ha A B φ) ∧
      ∀ G, DirichletSolution D r φ.val G → EqOn G (fixedField hd ha A B φ) D.inner := by
  intro hd
  obtain ⟨R,hR,he⟩ := (representations D hn hc ha).2.mp ⟨A,B,h⟩
  obtain ⟨h1,h2⟩ := (centre_admissible hd ha hR he).unique hn hc h
  have heq : EqOn (ballSolution hd ha R φ) (fixedField hd ha A B φ) D.inner := by
    intro x hx
    unfold ballSolution fixedField
    rw [← h1 hx,← h2 hx]
    rfl
  have hs := (dirichlet_ball hd ha hR he φ hr).congr heq
  exact ⟨hs,fun _ hg => hg.unique hr hs⟩

end Para
end Szego.Geometry
