import SzegoDomain.ExceptionalSets

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Angular
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {u : Space 2 → ℝ}

/-- Local comparison on an open superlevel set. Only this set needs a
continuous logarithm on its closure. -/
theorem comparison (hu : ContinuousOn u D.inner)
    (hl : ∀ x ∈ D.inner, 0 < u x → solvesLaplace (Real.log ∘ u) x)
    {H : V → ℝ} (hH : ∀ x ∈ D.inner, solvesLaplace H x)
    (hp : ∀ x ∈ D.inner, 0 ≤ H x)
    {c B M δ : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (h₁ : ∀ x ∈ D.inner, H x < c → u x ≤ B)
    (h₂ : ∀ x ∈ D.inner, H x < c → infDist x D.boundary < δ → u x ≤ Real.exp (-M))
    (hB : B < Real.exp M) (hc : 0 < c)
    (ha : a ∈ D.inner) (ht : H a < c) :
    u a ≤ Real.exp (-M+(2*M/c)*H a) := by
  let K := 2*M/c
  have hk : 0 < K := by unfold K; positivity
  let g (x : V) := Real.exp (-M+K*H x)
  let W := {x | x ∈ D.inner ∧ H x < c ∧ g x < u x}
  have hC (x) (hx : x ∈ D.inner) := (hH x hx).1.continuousAt
  have hg (x) (hx : x ∈ D.inner) : ContinuousAt g x :=
    (continuousAt_const.add (continuousAt_const.mul (hC x hx))).rexp
  have ho : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hi := D.isOpen_inner.mem_nhds hx.1
    obtain ⟨w,hw,hw'⟩ := exists_between hx.2.2
    exact (show ∀ᶠ y in 𝓝 x, y ∈ D.inner from hi).and
      (((hC x hx.1).eventually (gt_mem_nhds hx.2.1)).and
        ((((hg x hx.1).eventually (gt_mem_nhds hw)).and
          ((hu.continuousAt hi).eventually (lt_mem_nhds hw'))).mono fun _ h => lt_trans h.1 h.2))
  have hsub : closure W ⊆ D.inner := by
    refine Subset.trans (closure_minimal ?_ (isClosed_closure.inter
      (isClosed_le continuous_const (continuous_infDist_pt D.boundary)))) (core_subset D hδ)
    rintro x ⟨hx,hc',hv⟩
    refine ⟨subset_closure hx,show δ ≤ infDist x D.boundary from le_of_not_gt fun h => ?_⟩
    have hh : Real.exp (-M) ≤ g x := Real.exp_le_exp.mpr
      (le_add_of_nonneg_right (mul_nonneg hk.le (hp _ hx)))
    exact hv.not_ge ((h₂ x hx hc' h).trans hh)
  have hb (x) (hx : x ∈ closure W) : g x ≤ u x ∧ u x ≤ B := by
    have : (𝓝[W] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hux := hu.continuousAt (D.isOpen_inner.mem_nhds (hsub hx))
    have ht := hux.tendsto.mono_left (nhdsWithin_le_nhds (s := W))
    exact ⟨le_of_tendsto_of_tendsto ((hg x (hsub hx)).tendsto.mono_left nhdsWithin_le_nhds)
      ht (eventually_of_mem self_mem_nhdsWithin fun _ h => h.2.2.le),
      le_of_tendsto ht (eventually_of_mem self_mem_nhdsWithin fun _ h => h₁ _ h.1 h.2.1)⟩
  have hu' (x) (hx : x ∈ closure W) : 0 < u x := (Real.exp_pos _).trans_le (hb x hx).1
  let v (x : V) := Real.log (u x) + (-K)*H x
  have hvc : ContinuousOn v (closure W) :=
    ((hu.mono hsub).log (fun x hx => (hu' x hx).ne')).add
      (continuousOn_const.mul (fun x hx => (hC x (hsub hx)).continuousWithinAt))
  have hv (x) (hx : x ∈ W) : solvesLaplace v x :=
    lap_sum (hl x hx.1 (hu' _ (subset_closure hx))) (lap_scale _ (hH x hx.1))
  have hw (x) (hx : x ∈ frontier W) : v x ≤ -M := by
    have hcl := frontier_subset_closure hx
    obtain ⟨h3,h4⟩ := hb _ hcl
    have h5 : -M + K * H x < M := Real.exp_lt_exp.mp ((h3.trans h4).trans_lt hB)
    have h6 : H x < c := by
      apply lt_of_mul_lt_mul_left _ hk.le
      have h7 : K*c = 2*M := div_mul_cancel₀ _ hc.ne'
      linarith
    have hm : u x ≤ g x := le_of_not_gt fun h =>
      (show x ∉ W from (ho.frontier_eq ▸ hx : x ∈ closure W \ W).2) ⟨hsub hcl,h6,h⟩
    have hg' := (Real.log_le_iff_le_exp (hu' x hcl)).mpr hm
    unfold v;linarith
  by_contra! hh
  have hai : a ∈ W := ⟨ha,ht,hh⟩
  have hK : IsCompact (closure W) := D.isCompact_closure_inner.of_isClosed_subset
    isClosed_closure (hsub.trans subset_closure)
  have hi : innerSL ℝ (axes 2 0) (axes 2 0) = 1 := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,(axes 2).orthonormal.1 0,one_pow]
  have ht' := maximum_le (v := v) (b := ⇑(axes 2)) ho hK _ _ hi hvc
    (fun _ hx => (hv _ hx).1) (fun _ hx => (hv _ hx).2) (-M) hw (subset_closure hai)
  apply hh.not_ge
  apply (Real.log_le_iff_le_exp (hu' _ (subset_closure hai))).mp
  unfold v K at ht'
  linarith


end Szego.Geometry.Angular
