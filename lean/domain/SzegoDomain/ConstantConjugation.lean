import SzegoDomain.RowDerivatives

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

open Low NT

namespace RightLow
variable {u v w : Cl n}

variable {Z : Fin (n+1) → Cl n}

variable {F G : Space (n+1) → Cl n} {x : Space (n+1)} {U : Set (Space (n+1))}

lemma constant_of_axes (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ y ∈ U, DifferentiableAt ℝ F y)
    (hp : ∀ y ∈ U, ∀ i, pd (axis i) F y = 0)
    {x y : W} (hx : x ∈ U) (hy : y ∈ U) : F x = F y := by
  have hz : EqOn (fderiv ℝ F) 0 U := by
    intro z hz
    ext v : 1
    have hv := congrArg (fderiv ℝ F z) ((axes (n+1)).sum_repr v)
    simp only [map_sum,map_smul,show ∀ i, fderiv ℝ F z (axes (n+1) i) = 0 from hp z hz,
      smul_zero,Finset.sum_const_zero] at hv
    exact hv.symm
  exact ho.is_const_of_fderiv_eq_zero hc (fun z hz => (hf z hz).differentiableWithinAt) hz hx hy

lemma conjugation_constant (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ y ∈ U, DifferentiableAt ℝ F y) (hg : ∀ y ∈ U, DifferentiableAt ℝ G y)
    (hfg : ∀ y ∈ U, F y * G y = 1) (hgf : ∀ y ∈ U, G y * F y = 1)
    (c : Cl n) (he : ∀ y ∈ U, ∀ i, Commute (pd (axis i) F y * G y) c)
    {x y : W} (hx : x ∈ U) (hy : y ∈ U) :
    (G x * c) * F x = (G y * c) * F y := by
  refine constant_of_axes (F := fun z => G z*c*F z) ho hc
    (fun z hz => ((hg z hz).mul_const _).mul (hf z hz)) ?_ hx hy
  intro z hz i
  have h0 : (fun z => G z * F z) =ᶠ[𝓝 z] (fun _ => 1) :=
    eventually_of_mem (ho.mem_nhds hz) hgf
  have h₁ : pd (axis i) (fun z => G z * F z) z = 0 := by rw [pd,h0.fderiv_eq];simp
  rw [pd_mul (hg z hz) (hf z hz)] at h₁
  have hi := congrArg (· * G z) (eq_neg_of_add_eq_zero_left h₁)
  rw [mul_assoc,hfg _ hz,mul_one,neg_mul,mul_assoc] at hi
  have ht := congrArg (· * F z) (he _ hz i).eq
  rw [mul_assoc c,mul_assoc (pd _ F z) (G z) (F z),hgf _ hz,mul_one] at ht
  have h₂ : pd (axis i) (fun y => G y*c) z = pd (axis i) G z * c := by
    rw [pd_mul (hg z hz) (differentiableAt_const _)]
    simp [pd]
  rw [pd_mul ((hg z hz).mul_const _) (hf z hz),h₂,hi,neg_mul,neg_mul,
    mul_assoc (G z) (_ * G z),mul_assoc (G z),ht,mul_assoc,neg_add_cancel]

lemma System.comm_of_axis (h : System Z) (hn : n ≤ 3) (hu : IsUnit (j Z 0))
    {c : Cl n} (he : Commute (j Z 0) c) (i) : Commute (Z i) c := by
  obtain ⟨u,_,hs,hj⟩ := h.factors hn hu
  rw [← sj Z i,hj]
  exact (s_com hn _ _ _).add_left ((symm_central hn (hs i) c).mul_left he)

lemma LocalPair.fixed_axis (h : LocalPair U F G) (hn : n ≤ 3) (hc : IsPreconnected U)
    (hu : ∀ z ∈ U, IsUnit (vertical F G z)) {x y : W} (hx : x ∈ U) (hy : y ∈ U) :
    Commute (vertical F G y) (vertical F G x) := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  let J := vertical F G
  have hg (z) (hz : z ∈ U) : DifferentiableAt ℝ (Ring.inverse ∘ J) z := by
    have he := contDiffAt_ringInverse ℝ (n := 1) (hu _ hz).unit
    rw [(hu _ hz).unit_spec] at he
    exact (he.differentiableAt (by simp)).comp z (h.vert_diff hz)
  have he := conjugation_constant (F := J) (G := Ring.inverse ∘ J)
    h.op hc (fun _ hz => h.vert_diff hz) hg
    (fun _ hz => Ring.mul_inverse_cancel _ (hu _ hz))
    (fun _ hz => Ring.inverse_mul_cancel _ (hu _ hz))
    (J x) (fun z hz i => symm_central hn (h.rate_symmetric hn hz (hu z hz) i) _) hx hy
  simp only [Function.comp_apply,Ring.inverse_mul_cancel _ (show IsUnit (J x) from hu _ hx),
    one_mul] at he
  have ht := congrArg (J y * ·) he
  rw [← mul_assoc,← mul_assoc,Ring.mul_inverse_cancel _ (show IsUnit (J y) from hu _ hy),
    one_mul] at ht
  exact ht

end RightLow
end Para
end Szego.Geometry
