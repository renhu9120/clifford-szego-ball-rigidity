import SzegoDomain.CollarModel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}
variable {p y : Space d} {r t : ℝ}

lemma small_eval {ε : ℝ} (hε : 0 < ε) (d : ℕ) (M : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ → M*Real.sqrt t*‖coords d‖ < ε := by
  have hc : Continuous (fun t : ℝ => M*Real.sqrt t*‖coords d‖) :=
    (continuous_const.mul Real.continuous_sqrt).mul continuous_const
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto 0).eventually
    (gt_mem_nhds (by simp [hε] : M*Real.sqrt 0*‖coords d‖ < ε)))
  exact ⟨δ,hδ,fun t ht hs => h (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht];exact hs)⟩

theorem collar_obstruction (D : SmoothDomain d) (hd : 2 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : V) (ha : a ∈ D.inner) (p : V), Near D a p → ‖a-p‖ < δ →
      Obstructed (szegoKernel D ha a) (jet (szegoKernel D ha) a) := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hd' : 0 < d := by omega
  obtain ⟨C,hC,hc⟩ := mirror_energy D hd.le s
  obtain ⟨M,_,hm⟩ := mass_upper D hd'
  obtain ⟨ε,hε,hε'⟩ := stable_shape hd
  let A := (1+(d:ℝ))*‖coords d‖
  obtain ⟨b,hb,h₀⟩ := small_eval hε d (M+evalConstant d (d-1) ‖coords d‖*C)
  obtain ⟨c,hh,h₁⟩ := small_eval hε d (M+evalConstant d d A*C)
  refine ⟨min r (min b c),lt_min s.pos (lt_min hb hh),?_⟩
  intro a ha p h ht
  obtain ⟨hr,ht⟩ := lt_min_iff.mp ht
  obtain ⟨ht₀,ht₁⟩ := lt_min_iff.mp ht
  let t := ‖a-p‖
  let R := 2*t
  let z := offset D t p
  let B := mirror D p t
  let F := szegoKernel D ha
  let T := normalize D p
  have hp : 0 < t := h.pos
  have hR : 0 < R := by unfold R;positivity
  have hσ := sphereArea_pos hd'
  have hz : a ≠ z := fun e => offset_outside s h.pos hr h.2.1
    (show z ∈ closure D.inner from e ▸ subset_closure ha)
  have hf : DifferentiableAt ℝ B a :=
    (((cauchy_deriv hd' hz (coords d)).1.mul_const (normalMatrix D p)).const_smul (- (sphereArea d)⁻¹))
  have hfn : T ∘ B = cauchy (coords d) d z := normalize_mirror D hd' h.2.1 t
  let v := ‖a-z‖⁻¹ • (a-z)
  have hv : ‖v‖ = 1 := direction_unit (sub_ne_zero.mpr hz)
  have hlen : ‖a-z‖ = R := reflected_length s h
  have hval : R^(d-1) • T (B a) = coords d v := by
    rw [show T (B a) = _ from congrFun hfn a,← hlen]
    exact cauchy_scaled hd' hz
  have hder (i : Fin d) : R^d • T (jet B a i) = shape v i := by
    rw [jet,← Para.pd_map T hf,hfn,← hlen]
    exact pd_scaled hd' hz i
  obtain ⟨u,hu,he⟩ := hc a ha p h hr
  have hn (y) (hy : y ∈ D.boundary) : a ≠ y :=
    fun eq => (show D.ρ a < 0 from ha).ne (eq.symm ▸ hy)
  have ho : Obstructed (R^(d-1) • T (F a)) (fun i => R^d • T (jet F a i)) := by
    refine hε' v hv _ _ ?_ ?_
    · rw [← hval]
      refine (normalize_error D h.2.1 (F a) (B a) _).trans_lt ?_
      change ‖R^(d-1) • sphereArea d • (szegoKernel D ha a - mirror D p ‖a-p‖ a)‖ * _ < _
      have hE := he ha
      dsimp only at hE
      rw [← hE,actual_eval D hd' u ha]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (scaled_estimate hd.le le_rfl h
        (norm_nonneg (coords d)) (hm _ hp p) u hu (cauchy (coords d) d a)
        (fun y hy => cauchy_size hd' (hn _ hy))) (norm_nonneg (coords d))) (h₀ _ hp.le ht₀)
    · intro i
      rw [← hder]
      refine (normalize_error D h.2.1 (jet F a i) (jet B a i) _).trans_lt ?_
      unfold F B t
      rw [← jet_error hd.le ha h s hr u he i,actual_pd D hd' u ha]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (scaled_estimate hd.le (Nat.sub_le d 1) h
        (by unfold A;positivity : 0 ≤ A) (hm _ hp p) u hu
        (fun y => fderiv ℝ (kernelPair (coords d)) (a,y) (axes d i,0))
        (fun y hy => kernel_size hd' (hn _ hy) i)) (norm_nonneg (coords d))) (h₁ _ hp.le ht₁)
  change Obstructed (R^(d-1) • (-sphereArea d) • (F a * normalMatrix D p))
    (fun i => R^d • (-sphereArea d) • (jet F a i * normalMatrix D p)) at ho
  simp only [smul_smul] at ho
  exact Obstructed.unscale (s := R^(d-1)*(-sphereArea d)) (t := R^d*(-sphereArea d))
    (mul_ne_zero (pow_ne_zero _ hR.ne') (neg_ne_zero.mpr hσ.ne')) (normal_sq D h.2.1) ho

end Szego.Geometry.Pole
