import SzegoDomain.CollarBarrier

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma inner_integrable_cont (D : SmoothDomain d) {f : V → ℝ}
    (hf : ContinuousOn f (closure D.inner)) : IntegrableOn f D.inner :=
  (hf.integrableOn_compact D.isCompact_closure_inner).mono_set subset_closure

lemma domain_divergence (D : SmoothDomain d) {J : V → V →L[ℝ] ℝ}
    (hj : ∀ y ∈ closure D.inner, ContDiffAt ℝ 1 J y) :
    (∫ y in D.inner, ballDiv J y) = ∫ y, J y (D.normal y) ∂D.surfaceMeasure := by
  let U := {y | ContDiffAt ℝ 1 J y}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 1 J y from hy).eventually (by simp)
  have hu : {y | D.ρ y ≤ 0} ⊆ U := by rw [← D.closure_inner];exact fun _ hy => hj _ hy
  exact integral_inner_ballDiv D ho hu (fun _ hy =>
    (show ContDiffAt ℝ 1 J _ from hy).contDiffWithinAt)

lemma shifted_domain (D : SmoothDomain d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ P : SmoothDomain d, P.ρ = fun y => D.ρ y + t := by
  obtain ⟨r,hr,_,c,hc,hg⟩ := D.exists_collar
  obtain ⟨a,ha⟩ := D.exists_neg
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min hr (neg_pos.mpr ha)))] with t ht htr
  have hp : 0 < t := ht
  have h1 : t < r := lt_of_lt_of_le htr (min_le_left _ _)
  have h2 : t < -D.ρ a := lt_of_lt_of_le htr (min_le_right _ _)
  have hk : IsCompact {y | D.ρ y + t ≤ 1} := by
    simp only [← le_sub_iff_add_le]
    exact D.isCompact_le (by linarith)
  have hn (y : V) (hy : D.ρ y + t = 0) :
      gradient (fun x => D.ρ x + t) y ≠ 0 := by
    have he : gradient (fun x => D.ρ x + t) y = gradient D.ρ y := by
      unfold gradient
      rw [((D.differentiable y).hasFDerivAt.add_const t).fderiv]
    rw [he]
    exact norm_pos_iff.mp (hc.trans_le (hg y (by rw [abs_of_neg (by linarith : D.ρ y < 0)];linarith)))
  exact ⟨⟨fun y => D.ρ y + t,D.contDiff.add contDiff_const,hk,hn,⟨a,by linarith⟩⟩,rfl⟩

lemma interior_limit_nonneg (D : SmoothDomain d) {f : V → ℝ}
    (hi : IntegrableOn f D.inner)
    (h : ∀ (P : SmoothDomain d) (t : ℝ), 0 < t →
      P.ρ = (fun y => D.ρ y + t) → 0 ≤ ∫ y in P.inner, f y) :
    0 ≤ ∫ y in D.inner, f y := by
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let S := fun n => {y | D.ρ y + t n < 0}
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall (fun n => show 0 < t n by unfold t; positivity)⟩
  have he : (⋃ n, S n) = D.inner := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      have hp : 0 < t n := by unfold t;positivity
      exact show D.ρ y < 0 from lt_trans (lt_add_of_pos_right _ hp) hn
    · intro hy
      have hp : 0 < -D.ρ y := neg_pos.mpr hy
      obtain ⟨n,hn⟩ := (ht.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp))).exists
      exact ⟨n,show D.ρ y + t n < 0 from by linarith [show t n < -D.ρ y from hn]⟩
  have hm : Monotone S := by
    intro i j hij y hy
    have he : t j ≤ t i := by unfold t;gcongr
    exact lt_of_le_of_lt (add_le_add_right he (D.ρ y)) hy
  have hs (n) : MeasurableSet (S n) :=
    (isOpen_lt (D.continuous.add continuous_const) continuous_const).measurableSet
  have lim := tendsto_setIntegral_of_monotone hs hm (show IntegrableOn f (⋃ n, S n) by rwa [he])
  rw [he] at lim
  apply ge_of_tendsto lim
  filter_upwards [ht.eventually (shifted_domain D)] with n hn
  obtain ⟨P,hP⟩ := hn
  have e : S n = P.inner := by unfold SmoothDomain.inner;rw [hP]
  rw [e]
  exact h P (t n) (by unfold t;positivity) hP


lemma lap_div {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    ballDiv (fderiv ℝ f) x = lap (axes d) f x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have he (v : V) : pd v (pd v f) x = fderiv ℝ (fderiv ℝ f) x v v :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      (hd.differentiableAt (by simp)).hasFDerivAt).fderiv v
  simp only [lap,he,ballDiv,axes,EuclideanSpace.basisFun_apply]

lemma cross_positive (D : SmoothDomain d) (δ : ℝ) {f : V → ℝ}
    (hc : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 f x)
    (hf : ∀ x ∈ D.inner, ContDiffAt ℝ 2 f x)
    (hs : ∀ x ∈ D.inner, 0 ≤ lap (axes d) f x) :
    0 ≤ ∫ x in D.inner, crossTerm (fderiv ℝ f) (barrierForm D δ) x := by
  let g := crossTerm (fderiv ℝ f) (barrierForm D δ)
  have hg : ContinuousOn g (closure D.inner) := by
    have h : ContinuousOn (fderiv ℝ f) (closure D.inner) :=
      fun _ hx => ((hc _ hx).continuousAt_fderiv (by simp)).continuousWithinAt
    unfold g crossTerm
    exact continuousOn_finsetSum _ fun i _ => (h.clm_apply continuousOn_const).mul
      ((form_smooth D δ).continuous.continuousOn.clm_apply continuousOn_const)
  refine interior_limit_nonneg D (inner_integrable_cont D hg) ?_
  intro P t ht he
  have sub : closure P.inner ⊆ D.inner := by
    rw [P.closure_inner,he]
    intro y hy
    exact show D.ρ y < 0 from lt_of_lt_of_le (lt_add_of_pos_right _ ht) hy
  let c := (max (-t+δ) 0)^3
  let u := fun y => barrier D δ y - c
  let J := fun y => u y • fderiv ℝ f y
  have hu : ContDiff ℝ 1 u := (barrier_smooth D δ).sub contDiff_const
  have hj (x) (hx : x ∈ closure P.inner) : ContDiffAt ℝ 1 J x :=
    hu.contDiffAt.smul ((hf x (sub hx)).fderiv_right (by norm_num))
  have hz : (∫ y in P.inner, ballDiv J y) = 0 := by
    rw [domain_divergence P hj]
    apply integral_eq_zero_of_ae
    filter_upwards [P.ae_mem_boundary] with y hy
    have h : D.ρ y = -t := by
      change P.ρ y = 0 at hy
      rw [he] at hy
      linarith
    simp [J,u,c,barrier,h]
  have hi := inner_integrable_cont P (f := ballDiv J)
    (fun _ hx => (continuous_div (hj _ hx)).continuousWithinAt)
  rw [← hz]
  apply setIntegral_mono_on hi (inner_integrable_cont P
    (hg.mono (sub.trans subset_closure))) P.isOpen_inner.measurableSet
  intro y hy
  have hm := sub (subset_closure hy)
  have hn : u y ≤ 0 := by
    have h : D.ρ y + t < 0 := by change P.ρ y < 0 at hy;rwa [he] at hy
    unfold u barrier c
    apply sub_nonpos.mpr
    gcongr
    linarith
  have hdu : fderiv ℝ u y = barrierForm D δ y := ((barrier_deriv D δ y).sub_const c).fderiv
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) y := (hf y hm).fderiv_right (by norm_num)
  unfold J g
  rw [div_scaled (hu.differentiable (by simp) y) (hd.differentiableAt (by simp)),lap_div (hf y hm)]
  have eq : crossTerm (fderiv ℝ u) (fderiv ℝ f) y = crossTerm (fderiv ℝ f) (barrierForm D δ) y := by
    unfold crossTerm
    rw [hdu]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq]
  exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hn (hs y hm))

end Szego.Geometry
