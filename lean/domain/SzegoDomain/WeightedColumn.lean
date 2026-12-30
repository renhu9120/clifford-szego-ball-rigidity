import SzegoDomain.ProbeTransfer

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def testBound (d : ℕ) (R C L : ℝ) :=
  ‖(d:ℝ)-2‖ * C * L + R * (d * (‖coords d‖ * C * L))

lemma test_estimate {x a : V} {C R L t : ℝ} (ht : 0 < t) (hr : 0 ≤ R)
    (hC : 0 ≤ C) (_hL : 0 ≤ L) (hx : ‖coords d (x-a)‖ ≤ R)
    {U : V → Ops d} (hu : t^(1/2:ℝ) * ‖U x‖ ≤ L)
    (hd : ∀ i : Fin d, t^(1/2:ℝ) * ‖pd (axes d i) U x‖ ≤ L)
    {z : Ops d} (hz : ‖z‖ ≤ C*t^(3/4:ℝ)) :
    ‖testValue (axes d) (coords d) a U x z‖ ≤ testBound d R C L * t^(1/4:ℝ) := by
  have he (v : Ops d) (h : t^(1/2:ℝ) * ‖v‖ ≤ L) : ‖z*v‖ ≤ C*L*t^(1/4:ℝ) := by
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_)
    rw [show (3:ℝ)/4 = 1/2+1/4 by norm_num,Real.rpow_add ht]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ C*t^(1/4:ℝ) by positivity)]
  have hi (i : Fin d) :
      ‖coords d (axes d i) * (z * pd (axes d i) U x)‖ ≤ ‖coords d‖*(C*L*t^(1/4:ℝ)) := by
    have e := (coords d).le_opNorm (axes d i)
    rw [(axes d).orthonormal.1 i,mul_one] at e
    exact (norm_mul_le _ _).trans (mul_le_mul e (he _ (hd i)) (norm_nonneg _) (norm_nonneg (coords d)))
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  unfold testValue
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have hl := mul_le_mul_of_nonneg_left (he _ hu) (norm_nonneg ((d:ℝ)-2))
  have hq := (norm_mul_le _ _).trans (mul_le_mul hx hsum (norm_nonneg _) hr)
  unfold testBound
  exact (add_le_add hl hq).trans (le_of_eq (by ring))

def SlowColumn (D : SmoothDomain d) (U : V → Ops d) :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x p, Near D x p → ‖x-p‖ < 1 →
    ‖x-p‖^(1/2:ℝ) * ‖U x‖ ≤ L ∧
    ∀ i : Fin d, ‖x-p‖^(1/2:ℝ) * ‖pd (axes d i) U x‖ ≤ L

/-- A boundary growth regime in which the error is pointwise small,
without distributional limits of the inverse. -/
theorem slow_column_ball (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {U : V → Ops d} {q : Ops d} (hq : q ≠ 0) (hs : ∀ x ∈ D.inner, ContDiffAt ℝ 2 U x)
    (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0)
    (hi : ∀ x ∈ D.inner, szegoKernel D ha x * U x = q) (hb : SlowColumn D U) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  obtain ⟨G,hG,hl,r,C,hr,hC,hest⟩ := approximating_field D hd.le ha
  obtain ⟨L,hL,hU⟩ := hb
  obtain ⟨P,hP⟩ := exhaustion D ha
  have hp : 0 < d := by omega
  let F := szegoKernel D ha
  let T := testValue (axes d) (coords d) a U
  let w := surfaceWeight D a G
  let f := fun y => T y (w y)
  have hrep (i : ℕ) := integrate_test (U := U) (axes_frame d)
    ((P i).ae_mem_boundary.mono (fun _ hy => wall_closure (P i) hy))
    (hP.reproduces hd.le hG hl i) (fun _ hx => hs _ (hP.inside i hx))
    (fun _ hx => hh _ (hP.inside i (subset_closure hx)))
  have e (x : V) (hx : x ∈ D.inner) : T x (F x) = ((d:ℝ)-2) • q := by
    have heq : (fun y => F y * U y) =ᶠ[𝓝 x] fun _ => q :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) hi
    have h0 : leftD (axes d) (coords d ∘ axes d) (fun y => F y * U y) x = 0 := by
      unfold leftD pd
      rw [heq.fderiv_eq]
      simp
    have h1 := szego_interior D hp ha hx
    unfold T testValue
    rw [← dirac_prod (h1.1.differentiableAt (by simp))
      ((hs x hx).differentiableAt (by norm_num)) h1.2,h0,mul_zero,add_zero]
    exact congrArg (((d:ℝ)-2) • ·) (hi x hx)
  obtain ⟨R,hR⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => coords d (x-a)) (closure D.inner) from
      ((coords d).continuous.comp (continuous_id.sub continuous_const)).continuousOn)
  have h0 : ((d:ℝ)-2) • U a = D.surfaceMeasure.real univ • (((d:ℝ)-2) • q) := by
    refine inner_constant hP (f := f) (fun i => (hrep i).1) (fun i => (hrep i).2) ?_
    intro ε hε
    have ht : Tendsto (fun t : ℝ => testBound d |R| C L * t^(1/4:ℝ)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => testBound d |R| C L * t^(1/4:ℝ)) :=
        continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 1/4))
      simpa only [Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0),mul_zero] using hc.tendsto 0
    obtain ⟨δ,hδ,hlim⟩ := Metric.mem_nhds_iff.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨min r (min 1 δ),lt_min hr (lt_min zero_lt_one hδ),?_⟩
    intro x p hn hsmall
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hsmall
    obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
    have h5 : ‖x-p‖ ∈ ball (0:ℝ) δ := by rwa [mem_ball,Real.dist_eq,sub_zero,abs_norm]
    have h6 : testBound d |R| C L * ‖x-p‖^(1/4:ℝ) < ε := hlim h5
    unfold f
    rw [← e x hn.1]
    unfold T
    rw [test_sub]
    exact (test_estimate hn.pos (abs_nonneg R) hC hL
      ((hR x (subset_closure hn.1)).trans (le_abs_self R))
      (hU x p hn h3).1 (hU x p hn h3).2 (hest x p hn h1)).trans h6.le
  rw [smul_comm] at h0
  have hd' : (2:ℝ) < d := by exact_mod_cast hd
  have he := (smul_right_inj (M := Ops d) (sub_ne_zero.mpr hd'.ne')).mp h0
  apply pole_column_ball D hd ha hq
  rw [← mul_smul_comm,← he]
  exact hi a ha

end KS
end Szego.Geometry
