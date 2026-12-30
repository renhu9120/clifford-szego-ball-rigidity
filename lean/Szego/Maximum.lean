import Szego.Reproduction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Dirichlet uniqueness by a strict quadratic perturbation. -/
noncomputable section
open Filter Finset Set
open scoped Topology
namespace Szego

lemma second_nonpos {f g : ℝ → ℝ} {r : ℝ} (hm : IsLocalMax f 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) (hg : HasDerivAt g r 0) :
    r ≤ 0 := by
  have eg := hm.hasDerivAt_eq_zero hd.self_of_nhds
  by_contra! hr
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * g t := by
    simpa [eg, smul_eq_mul] using hg.tendsto_slope_zero.eventually (lt_mem_nhds hr)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    (hd.and (eventually_nhdsWithin_iff.mp hp))
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 ε from Ioo_mem_nhdsGT hε).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0 from
      (show ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 from hm).filter_mono nhdsWithin_le_nhds)).exists
  have ball (u : ℝ) (hu : u ∈ Icc 0 t) : dist u 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_lt ht.2
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun u h' => (h (ball u h')).1.continuousAt.continuousWithinAt)
    (fun u h' => (h (ball u (Ioo_subset_Icc_self h'))).1)
  have hpos := (h (ball u (Ioo_subset_Icc_self hu))).2 (ne_of_gt hu.1)
  rw [he] at hpos
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hu.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht') (sub_nonneg.mpr ht.1.le)))) hpos

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : E → ℝ} {Ω : Set E} {x : E} {b : Fin d → E}

lemma lineDeriv (v : E → ℝ) (x w : E) (t : ℝ)
    (h : DifferentiableAt ℝ v (x + t • w)) :
    HasDerivAt (fun s : ℝ => v (x + s • w)) (pd w v (x + t • w)) t := by
  have e : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add x
  exact h.hasFDerivAt.comp_hasDerivAt t e

lemma lap_nonpos (hm : IsLocalMax v x) (hv : ContDiffAt ℝ 2 v x) : lap b v x ≤ 0 := by
  refine sum_nonpos fun i _ => ?_
  let line := fun t : ℝ => x + t • b i
  have he : line 0 = x := by simp [line]
  have hline : Tendsto line (𝓝 0) (𝓝 x) := by
    rw [← he]
    exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  apply second_nonpos (f := v ∘ line) (g := pd (b i) v ∘ line)
  · have h' := hline.eventually (show ∀ᶠ y in 𝓝 x, v y ≤ v x from hm)
    change ∀ᶠ t in 𝓝 (0 : ℝ), v (line t) ≤ v (line 0)
    rwa [he]
  · filter_upwards [hline.eventually (hv.eventually (by norm_num))] with t ht
    exact lineDeriv v x (b i) t (ht.differentiableAt (by norm_num))
  · have h' : DifferentiableAt ℝ (pd (b i) v) (x + (0 : ℝ) • b i) := by
      simpa using pd_differentiable hv (b i)
    simpa only [zero_smul, add_zero, Function.comp_def, line] using lineDeriv (pd (b i) v) x (b i) 0 h'

lemma lap_add {w : E → ℝ} (hv : ContDiffAt ℝ 2 v x) (hw : ContDiffAt ℝ 2 w x) :
    lap b (fun y => v y + w y) x = lap b v x + lap b w x := by
  unfold lap
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : pd (b i) (fun y => v y + w y) =ᶠ[𝓝 x] fun y => pd (b i) v y + pd (b i) w y := by
    filter_upwards [hv.eventually (by norm_num), hw.eventually (by norm_num)] with y hy hz
    unfold pd
    rw [fderiv_fun_add (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))]
    rfl
  change fderiv ℝ (pd (b i) (fun y => v y + w y)) x (b i) = _
  rw [he.fderiv_eq, fderiv_fun_add (pd_differentiable hv _) (pd_differentiable hw _)]
  rfl


lemma lap_strict (L : E →L[ℝ] ℝ) (ε : ℝ) (x : E) :
    lap b (fun y => ε * (L y * L y)) x = ∑ i, ε * (2 * (L (b i))^2) := by
  refine sum_congr rfl fun i _ => ?_
  have e : pd (b i) (fun y => ε * (L y * L y)) =
      fun y => (ε * (2 * L (b i))) * L y := by
    funext y
    have H := ((L.hasFDerivAt (x := y)).fun_mul L.hasFDerivAt).const_mul ε
    unfold pd
    rw [H.fderiv]
    simp
    ring
  rw [e]
  unfold pd
  rw [((L.hasFDerivAt (x := x)).const_mul _).fderiv]
  simp
  ring

theorem maximum_le (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (L : E →L[ℝ] ℝ) (i : Fin d) (hi : L (b i) = 1)
    (hc : ContinuousOn v (closure Ω)) (hv : ∀ y ∈ Ω, ContDiffAt ℝ 2 v y)
    (hz : ∀ y ∈ Ω, lap b v y = 0) (c : ℝ) (hb : ∀ y ∈ frontier Ω, v y ≤ c)
    (hx : x ∈ closure Ω) : v x ≤ c := by
  obtain ⟨C, bound⟩ := hk.exists_bound_of_continuousOn
    (L.continuous.mul L.continuous).continuousOn
  have he (ε : ℝ) (hε : 0 < ε) : v x ≤ c + ε * C := by
    let g := fun y => ε * (L y * L y)
    have hs : ContDiff ℝ 2 g :=
      contDiff_const.mul (L.contDiff.mul L.contDiff)
    obtain ⟨y, hy, hmax⟩ := hk.exists_isMaxOn ⟨x,hx⟩ (hc.add hs.continuous.continuousOn)
    have hyb : y ∈ frontier Ω := by
      rw [ho.frontier_eq]
      refine ⟨hy, fun h => ?_⟩
      have hl : lap b (fun z => v z + g z) y ≤ 0 :=
        lap_nonpos (hmax.isLocalMax (mem_of_superset (ho.mem_nhds h) subset_closure)) ((hv y h).add hs.contDiffAt)
      rw [lap_add (hv y h) hs.contDiffAt, hz y h, zero_add] at hl
      unfold g at hl
      rw [lap_strict] at hl
      exact (not_lt_of_ge hl) (Finset.sum_pos' (fun j _ => mul_nonneg hε.le
        (mul_nonneg (by norm_num) (sq_nonneg _))) ⟨i,mem_univ _,by simp [hi, hε]⟩)
    have hbound : L y * L y ≤ C := le_trans (le_abs_self _) (by
      simpa only [Pi.mul_apply, Real.norm_eq_abs] using bound y hy)
    exact (le_add_of_nonneg_right (mul_nonneg hε.le (mul_self_nonneg (L x)))).trans
      ((show v x + g x ≤ v y + g y from hmax hx).trans
        (add_le_add (hb y hyb) (mul_le_mul_of_nonneg_left hbound hε.le)))
  have lim : Tendsto (fun ε : ℝ => c + ε * C) (𝓝[>] 0) (𝓝 c) := by
    have L0 : Tendsto (fun ε : ℝ => c + ε * C) (𝓝[>] 0) (𝓝 (c + 0 * C)) :=
      (continuous_const.add (continuous_id.mul continuous_const) :
        Continuous (fun ε : ℝ => c + ε * C)).continuousWithinAt
    simpa only [zero_mul, add_zero] using L0
  exact ge_of_tendsto lim (Filter.eventually_of_mem self_mem_nhdsWithin he)


/-- Dirichlet uniqueness with constant continuous trace, component by component. -/
theorem dirichlet_constant {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] {f : E → A} {c : A}
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (L : E →L[ℝ] ℝ) (i : Fin d) (hi : L (b i) = 1)
    (hc : ContinuousOn f (closure Ω)) (hf : ∀ y ∈ Ω, ContDiffAt ℝ 2 f y)
    (hz : ∀ y ∈ Ω, lap b f y = 0) (hb : ∀ y ∈ frontier Ω, f y = c)
    (hx : x ∈ closure Ω) : f x = c := by
  have bound (l : A →L[ℝ] ℝ) : l (f x) ≤ l c := by
    refine maximum_le (v := fun y => l (f y)) ho hk L i hi
      (l.continuous.comp_continuousOn hc)
      (fun y hy => l.contDiff.contDiffAt.comp y (hf y hy)) ?_ (l c) ?_ hx
    · intro y hy
      rw [linear_lap l (hf y hy), hz y hy, map_zero]
    · intro y hy
      exact le_of_eq (congrArg l (hb y hy))
  have eq (l : A →L[ℝ] ℝ) : l (f x) = l c :=
    le_antisymm (bound l) (by simpa using bound (-l))
  let e := Module.finBasis ℝ A
  have h (j) : e.repr (f x) j = e.repr c j := eq (e.coord j).toContinuousLinearMap
  exact e.repr.injective (Finsupp.ext h)

end Szego
