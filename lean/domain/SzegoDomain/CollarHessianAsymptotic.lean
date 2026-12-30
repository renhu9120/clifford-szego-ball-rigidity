import SzegoDomain.CollarHessianStability

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

lemma sqrt_small {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ → M*Real.sqrt t < ε := by
  have hc : Continuous (fun t : ℝ => M*Real.sqrt t) := by fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto 0).eventually
    (gt_mem_nhds (by simp [hε] : M*Real.sqrt 0 < ε)))
  exact ⟨δ,hδ,fun t ht hs => h (by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht];exact hs)⟩

lemma shape_limit (D : SmoothDomain d) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (a : V) (ha : a ∈ D.inner) (p : V), Near D a p → ‖a-p‖ < δ →
      ‖((2*‖a-p‖)^(d-1)*sphereArea d) • szegoKernel D ha a - 1‖ < ε ∧
      ∀ i, ‖((2*‖a-p‖)^d*sphereArea d) • jet (szegoKernel D ha) a i -
        leadingJet (-D.normal p) i‖ < ε := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hd' : 0 < d := by omega
  obtain ⟨C,_,hc⟩ := mirror_energy D hd s
  obtain ⟨M,_,hm⟩ := mass_upper D hd'
  let A := (1+(d:ℝ))*‖coords d‖
  obtain ⟨b,hb,h₀⟩ := sqrt_small hε (M+evalConstant d (d-1) ‖coords d‖*C)
  obtain ⟨c,hh,h₁⟩ := sqrt_small hε (M+evalConstant d d A*C)
  refine ⟨min r (min b c),lt_min s.pos (lt_min hb hh),?_⟩
  intro a ha p h ht
  obtain ⟨hr,ht⟩ := lt_min_iff.mp ht
  obtain ⟨ht₀,ht₁⟩ := lt_min_iff.mp ht
  have hp := h.pos
  obtain ⟨u,hu,he⟩ := hc a ha p h hr
  obtain ⟨hv,hj⟩ := scaled_mirror hd' s h hr
  have hn (y) (hy : y ∈ D.boundary) : a ≠ y :=
    fun eq => (show D.ρ a < 0 from ha).ne (eq.symm ▸ hy)
  have hsub (q : ℝ) (X Y : Ops d) :
      (q*sphereArea d) • X - (q*sphereArea d) • Y = q • sphereArea d • (X-Y) :=
    by rw [smul_smul,smul_sub]
  constructor
  · have hE := he ha
    dsimp only at hE
    rw [← hv,hsub,← hE,actual_eval D hd' u ha]
    exact (scaled_estimate hd le_rfl h (norm_nonneg (coords d)) (hm _ hp p) u hu
      (cauchy (coords d) d a) (fun y hy => cauchy_size hd' (hn y hy))).trans_lt (h₀ _ hp.le ht₀)
  · intro i
    rw [← hj i,hsub,← jet_error hd ha h s hr u he i,actual_pd D hd' u ha]
    exact (scaled_estimate hd (Nat.sub_le d 1) h
      (by unfold A;positivity : 0 ≤ A) (hm _ hp p) u hu
      (fun y => fderiv ℝ (kernelPair (coords d)) (a,y) (axes d i,0))
      (fun y hy => kernel_size hd' (hn _ hy) i)).trans_lt (h₁ _ hp.le ht₁)

/-- The precise coefficient of the inverse Laplacian, with a remainder
uniform over all nearest boundary points and of order o(s^(d-3)). -/
theorem lap_asymptotic (D : SmoothDomain d) (hd : 2 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (a : V) (ha : a ∈ D.inner) (p : V), Near D a p → ‖a-p‖ < δ →
      ‖lap (axes d) (Ring.inverse ∘ szegoKernel D ha) a -
        (sphereArea d * (2*‖a-p‖)^(d-3)) • principal d‖ < ε * ‖a-p‖^(d-3) := by
  have h₀ : 0 < d := by omega
  have hσ := sphereArea_pos h₀
  obtain ⟨b,hb,H⟩ := lap_stability d (by positivity : 0 < ε / (sphereArea d * 2^(d-3)))
  obtain ⟨δ,hδ,hδ'⟩ := shape_limit D hd.le hb
  refine ⟨δ,hδ,fun a ha p h ht => ?_⟩
  have hp := h.pos
  have hv : ‖-D.normal p‖ = 1 := by rw [norm_neg,D.norm_normal_of_mem_boundary h.2.1]
  obtain ⟨h₁,h₂⟩ := hδ' a ha p h ht
  have hh := H _ hv _ _ h₁ h₂
  have hf := (szego_interior D h₀ ha ha).1.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  have hs : solvesLaplace (szegoKernel D ha) a :=
    ⟨hf,harmonic_of_left D.isOpen_inner (axes_frame d)
      (fun _ hy => (szego_interior D h₀ ha hy).2) ha hf⟩
  have hu := Variation.diag_unit D h₀ ha
  have factor (s : ℝ) (u v : Ops d) : s • u - s • v = s • (u-v) := by rw [smul_sub]
  rw [lap_formula hs hu,lap_power hd (mul_pos two_pos hp) hu,factor,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_lt_mul_of_pos_left hh (by positivity : 0 < sphereArea d * (2*‖a-p‖)^(d-3))).trans_eq ?_
  rw [mul_pow]
  field_simp


end Szego.Geometry.Pole
