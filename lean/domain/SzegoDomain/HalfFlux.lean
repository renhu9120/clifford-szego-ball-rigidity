import SzegoDomain.HalfSlices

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

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma half_integrable {g : W → E} (hg : ContinuousOn g (closedUpper n))
    {R : ℝ} (hc : ∀ x ∈ upper n, R < ‖x‖ → g x = 0) : IntegrableOn g (upper n) := by
  let K := closedUpper n ∩ closedBall (0 : W) R
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_left upper_closed
  have hm := (upper_open (n := n)).measurableSet
  have hi : IntegrableOn g K := (hg.mono inter_subset_left).integrableOn_compact hk
  have hs : Function.support ((upper n).indicator g) ⊆ K := by
    intro x hx
    by_cases hy : x ∈ upper n
    · refine ⟨upper_sub hy,mem_closedBall_zero_iff.mpr (le_of_not_gt fun ht => ?_)⟩
      exact hx ((indicator_of_mem hy g).trans (hc x hy ht))
    exact False.elim (hx (indicator_of_notMem hy g))
  exact (integrable_indicator_iff hm).mp
    ((integrableOn_iff_integrable_of_support_subset hs).mp (hi.indicator hm))

omit [CompleteSpace E] in
lemma pd_int {g : W → E} (hg : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 g x)
    {R : ℝ} (hc : ∀ x ∈ closedUpper n, R < ‖x‖ → g x = 0) (v : W) :
    IntegrableOn (fun x => pd v g x) (upper n) := by
  refine half_integrable (R := R) (fun x hx =>
    (((hg x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt) ?_
  intro x hx hr
  have he : g =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [upper_open.mem_nhds hx,continuousAt_id.norm.eventually (lt_mem_nhds hr)]
      with y hy hu
    exact hc y (upper_sub hy) hu
  simp [pd,he.fderiv_eq]

lemma half_flux {J : W → W →L[ℝ] E}
    (hj : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 J x)
    {R : ℝ} (hc : ∀ x ∈ closedUpper n, R < ‖x‖ → J x = 0) :
    (∫ x in upper n, ballDiv J x) = -(∫ z : Fin n → ℝ, J (spatial n z) (axes (n+1) 0)) := by
  let g (i : Fin (n+1)) (x : W) := J x (axes (n+1) i)
  have hg (i) (x) (hx : x ∈ closedUpper n) : ContDiffAt ℝ 1 (g i) x :=
    (hj x hx).clm_apply contDiffAt_const
  have hs (i x) (hx : x ∈ closedUpper n) (hr : R < ‖x‖) : g i x = 0 := by
    simp [g,hc x hx hr]
  have hi (i) := pd_int (hg i) (hs i) (axes (n+1) i)
  have he (x) (hx : x ∈ upper n) : ballDiv J x =
      ∑ i, pd (axes (n+1) i) (g i) x := by
    apply Finset.sum_congr rfl
    intro i _
    let v := axes (n+1) i
    have hh := (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x
      ((hj x (upper_sub hx)).differentiableAt one_ne_zero).hasFDerivAt
    have hv : fderiv ℝ J x v v = pd v (g i) x := (DFunLike.congr_fun hh.fderiv v).symm
    simpa only [v,axes,EuclideanSpace.basisFun_apply] using hv
  rw [setIntegral_congr_fun upper_open.measurableSet he,integral_finsetSum _ (fun i _ => hi i)]
  have hm (i) := half_pd i (hg i) (hs i) (hi i)
  simp only [hm,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl


end Half
end Covariance
end Para
end Szego.Geometry
