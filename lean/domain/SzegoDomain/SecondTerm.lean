import SzegoDomain.RightVanishing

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

set_option synthInstance.maxHeartbeats 120000 in
lemma right_zero_iff (hd : 2 ≤ n+1) (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R)
    (he : D.inner = ball a R) (φ : SquareData D) :
    EqOn (rightSquare hd ha φ) (fun _ => 0) D.inner ↔ traceClass .left D φ.val := by
  have hm := (encode n).comp_memLp' φ.property
  let u : OperatorWall D := hm.toLp _
  have hu : encode n ∘ φ.val =ᶠ[ae D.surfaceMeasure] u := hm.coeFn_toLp.symm
  have hv : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1) := by
    filter_upwards [hu] with y hy
    rw [← hy];exact represent_even (φ.val y)
  obtain ⟨c,hc,hk,_⟩ := centre_class D hd ha hr he
  have hs : squareWeight hd ha φ = c • u := by
    apply Lp.ext
    filter_upwards [squareWeight_ae hd ha φ,hk,hu,Lp.coeFn_smul c u] with y hy hz ht h1
    rw [hy,hz,smul_mul_assoc,one_mul,h1,Pi.smul_apply,← ht]
    rfl
  rw [rightWeight_zero,hs,clifford_trace_iff .left hd hu,closureSpace,
    even_trace_iff D (Nat.succ_pos _) u,and_iff_left hv]
  constructor
  · intro h
    have h' := (traceSpace D (coords (n+1))).smul_mem c⁻¹ h
    rwa [inv_smul_smul₀ hc.ne'] at h'
  · exact fun h => (traceSpace D _).smul_mem _ h

def secondProduct (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (R : ℝ)
    (φ : SquareData D) (y : W) :=
  rightSquare hd ha φ y * ((D.surfaceMeasure.real univ / R) • paraElement (y-a))

lemma conjugate_double (z : Cl n) : conjugate (conjugate z) = z := by
  apply represent_injective n
  rw [represent_conjugate,represent_conjugate,transpose_twice]

theorem second_term (hn : 1 < n) (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R)
    (he : D.inner = ball a R) (φ : SquareData D) :
    let hd : 2 ≤ n+1 := by omega
    let P := secondProduct hd ha R φ
    ((∀ x ∈ D.inner, equation .right P x) ↔ EqOn (conjugate ∘ P) (fun _ => 0) D.inner) ∧
    (EqOn (conjugate ∘ P) (fun _ => 0) D.inner ↔ traceClass .left D φ.val) := by
  intro hd P
  have hc : IsPreconnected D.inner := by rw [he];exact (convex_ball _ _).isPreconnected
  have hM : D.surfaceMeasure.real univ ≠ 0 := by
    intro h
    have hh := centre_diagonal D hd ha hr he
    rw [h,zero_smul] at hh
    exact zero_ne_one hh
  have hp := (nt_numerators hd ha (by norm_num : (1:ℝ)<2) φ).2
  have hk := hp.2.2.1.to_pair (by norm_num)
  have h1 : (∀ x ∈ D.inner, equation .right P x) → traceClass .left D φ.val := by
    intro h
    exact (right_zero_iff hd ha hr he φ).mp (right_product_zero hn hc ha
      (fun _ hx => (hk.1 _ hx).1.differentiableAt (by simp)) (fun _ hx => (hk.1 _ hx).2)
      (hk.analytic hd hp.2.1) (div_ne_zero hM hr.ne') h)
  have h2 : traceClass .left D φ.val → EqOn (conjugate ∘ P) (fun _ => 0) D.inner := by
    intro ht x hx
    have hz := (right_zero_iff hd ha hr he φ).mpr ht hx
    rw [Function.comp_apply]
    unfold P secondProduct
    rw [hz,zero_mul,← barMap_eq,map_zero]
  have h3 : EqOn (conjugate ∘ P) (fun _ => 0) D.inner → ∀ x ∈ D.inner, equation .right P x := by
    intro h x hx
    have hz : P =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
      have h' : conjugate (P y) = 0 := h hy
      rw [← conjugate_double (P y),h',← barMap_eq,map_zero]
    simp only [equation,rightD,pd,hz.fderiv_eq,fderiv_const_apply,zero_apply,zero_mul,
      Finset.sum_const_zero]
  exact ⟨⟨h2 ∘ h1,h3⟩,⟨h1 ∘ h3,h2⟩⟩

end Para
end Szego.Geometry
