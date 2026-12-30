import SzegoDomain.BoundaryFlowComponents

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

lemma close_ratio {u v : ℂ} (hv : v ≠ 0) (h : dist u v < ‖v‖) :
    u / v ∈ Complex.slitPlane := by
  have hh : ‖u/v-1‖ < 1 := by
    rw [div_sub_one hv,norm_div,div_lt_one (norm_pos_iff.mpr hv),← dist_eq_norm]
    exact h
  have he := (Complex.abs_re_le_norm (u/v-1)).trans_lt hh
  rw [Complex.sub_re,Complex.one_re,abs_lt] at he
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))

/-- Logarithm constructed by finitely many small radial steps. -/
theorem compact_log {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} (hs : IsCompact S) (h0 : 0 ∈ S) (hstar : StarConvex ℝ 0 S)
    {f : X → ℂ} (hf : ContinuousOn f S) (hn : ∀ x ∈ S, f x ≠ 0) :
    ∃ L : X → ℂ, ContinuousOn L S ∧ ∀ x ∈ S, Complex.exp (L x) = f x := by
  obtain ⟨p,hp,hmin⟩ := hs.exists_isMinOn ⟨0,h0⟩ hf.norm
  have hpos := norm_pos_iff.mpr (hn p hp)
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hf) _ hpos
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨N,hN⟩ := exists_nat_gt (|C|/δ)
  have hn' : 0 < (N:ℝ) := (by positivity : 0 ≤ |C|/δ).trans_lt hN
  let r (j : ℕ) := (j:ℝ)/(N:ℝ)
  have hm (j) (hj : j ≤ N) : MapsTo (fun x => r j • x) S S :=
    fun x hx => hstar.smul_mem hx (by unfold r; positivity)
      ((div_le_one hn').mpr (by exact_mod_cast hj))
  have hc (j) (hj : j ≤ N) : ContinuousOn (fun x => f (r j • x)) S :=
    hf.comp (continuous_const.smul continuous_id).continuousOn (hm j hj)
  have ex (j : ℕ) (hj : j ≤ N) :
      ∃ L : X → ℂ, ContinuousOn L S ∧ ∀ x ∈ S, Complex.exp (L x) = f (r j • x) := by
    induction j with
    | zero =>
      exact ⟨fun _ => Complex.log (f 0),continuousOn_const,
        fun _ _ => by simp [r,Complex.exp_log (hn _ h0)]⟩
    | succ j ih =>
      have hj' := (Nat.le_succ j).trans hj
      obtain ⟨L,hL,he⟩ := ih hj'
      let z (x : X) := f (r (j+1) • x)/f (r j • x)
      have hz : ContinuousOn z S := (hc _ hj).div (hc _ hj') (fun _ hx => hn _ (hm j hj' hx))
      have ha (x) (hx : x ∈ S) : z x ∈ Complex.slitPlane := by
        apply close_ratio (hn _ (hm j hj' hx))
        refine lt_of_lt_of_le (hclose _ (hm _ hj hx) _ (hm _ hj' hx) ?_) (hmin (hm _ hj' hx))
        have hd : r (j+1) - r j = (N:ℝ)⁻¹ := by unfold r;push_cast;ring
        rw [dist_eq_norm,← sub_smul,hd,norm_smul,Real.norm_of_nonneg (by positivity),
          inv_mul_lt_iff₀ hn']
        exact (hC x hx).trans_lt ((le_abs_self C).trans_lt ((div_lt_iff₀ hδ).mp hN))
      refine ⟨fun x => Complex.log (z x) + L x,(hz.clog ha).add hL,fun x hx => ?_⟩
      have hb := hn _ (hm _ hj' hx)
      rw [Complex.exp_add,he x hx,Complex.exp_log (div_ne_zero (hn _ (hm _ hj hx)) hb),
        div_mul_cancel₀ _ hb]
  simpa only [r,div_self hn'.ne',one_smul] using ex N le_rfl


end Szego.Geometry.Para.Plane.Turning
