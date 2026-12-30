import Szego.Separation

/-! The sum-only formulation of Theorem 3.1(iii).
The second input is represented as γ₀ conjugate(k). -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable [MeasurableSpace E] [OpensMeasurableSpace E] [CompleteSpace A]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [Nontrivial A]
    {Ω : Set E} {μ : Measure E} [IsFiniteMeasure μ] {a : E}
    {F : E → A} {ν : E → E} {σ : ℝ} {X : E →L[ℝ] A}
    {n : ℕ} {H K J : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {pairs : J → H × K}

/-- With the order of multiplication in (5.7), the inverse traces
become c and c N in these coordinates. -/
def PairTrace (Ω : Set E) (μ : Measure E) (ν : E → E)
    (X : E →L[ℝ] A) (U C F : E → A) : Prop :=
  ∀ᵐ y ∂μ, ∃ (l : Filter E) (c : A), l.NeBot ∧ l ≤ 𝓝[Ω] y ∧ c * F y = 1 ∧
    Tendsto U l (𝓝 c) ∧ Tendsto C l (𝓝 (c * X (ν y)))

theorem sum_iff_ball (hn : 1 < n) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (e : OrthonormalBasis (Fin (n+1)) ℝ E) (frame : Frame e X) (P : Pairing X e)
    (wall : Surface Ω μ ν σ (n+1)) (theory : BoundaryTheory Ω μ ν σ e X)
    (rep : Reproduces Ω μ a e X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD e (X ∘ e) F x = 0)
    (T : HardyExtension H Ω e A) (W : HardyExtension K Ω e A)
    (dense : DenseRange pairs)
    (unit : ∃ h, Set.EqOn (T.ext h) (fun _ => 1) Ω)
    (linear : ∀ j : Fin n, ∃ h,
      Set.EqOn (T.ext h) (linearTest e.toBasis (para e.toBasis X) j) Ω)
    (kernel : ∃ h, Set.EqOn (T.ext h) F Ω)
    (h0 : ∃ h, T.ext h = fun _ => 0) (k0 : ∃ k, W.ext k = fun _ => 0)
    (k1 : ∀ x ∈ Ω, ∃ k, IsUnit (W.ext k x))
    (mono : ∀ k x, x ∈ Ω → leftD e (X ∘ e) (W.ext k) x = 0) :
    (∃ U C : E → A, PairTrace Ω μ ν X U C F ∧
       ∀ j x, x ∈ Ω → ContDiffAt ℝ 2
          (fun y => U y * T.ext (pairs j).1 y + C y * W.ext (pairs j).2 y) x ∧
         lap e (fun y => U y * T.ext (pairs j).1 y + C y * W.ext (pairs j).2 y) x = 0) ↔
      ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  constructor
  · rintro ⟨U,C,trc,test⟩
    have trace : UnitTrace Ω μ U F := by
      filter_upwards [trc,wall.support.1] with y hy hwall
      obtain ⟨l,c,hl,hly,hc',hu,_⟩ := hy
      refine ⟨l,hl,hly,?_⟩
      have hfy := ((hf y (frontier_subset_closure hwall)).continuousAt.tendsto).mono_left
        (hly.trans nhdsWithin_le_nhds)
      simpa only [hc'] using hu.mul hfy
    apply first_term_ball hn ho hc hk ha e frame P wall theory rep hf hF T
      (data := fun z : H => z) denseRange_id unit linear kernel _ trace
    intro h x hx
    obtain ⟨t,ht⟩ := unit
    have sep := separate_harmonic_sum T W (U := U) (V := C) dense hx h0
      ⟨t,ht hx⟩ k0 (k1 x hx) (fun j => test j x hx)
    exact ⟨sep.1.1.mul (T.smooth h x hx),sep.2.1 h⟩
  rintro ⟨R,hr,he⟩
  have heq := centred_constant (by omega : 2 < n+1) ho hk hr he frame wall theory rep hf hF P
  let r := R * (R^(n+1))⁻¹ / σ
  have hσ := wall.sigma_pos
  have hr' : r ≠ 0 := by unfold r; positivity
  let c := r⁻¹ • (1 : A)
  let C := fun z => (r⁻¹ / R) • X (z-a)
  have hX : ContDiff ℝ 2 (fun z => X (z-a)) :=
    X.contDiff.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun _ => c, C, ?_,?_⟩
  · filter_upwards [wall.support.1] with y hy
    have h := hy
    rw [he,frontier_ball a hr.ne',Metric.mem_sphere,dist_eq_norm] at h
    have hm (z) (hz : z ∈ closure Ω) : ‖z-a‖ ≤ ‖y-a‖ := by
      rw [he,closure_ball a hr.ne',Metric.mem_closedBall,dist_eq_norm] at hz
      rwa [h]
    have hn' := far_normal wall hy (h.symm ▸ hr) hm
    rw [h] at hn'
    refine ⟨𝓝[Ω] y,c,mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hy),
      le_rfl,?_,tendsto_const_nhds,?_⟩
    · rw [heq y (frontier_subset_closure hy)]
      change (r⁻¹ • (1 : A)) * (r • (1 : A)) = 1
      rw [smul_mul_assoc,one_mul,smul_smul,inv_mul_cancel₀ hr',one_smul]
    · have hC : C y = c * X (ν y) := by
        unfold C c
        rw [hn',map_smul,smul_smul,div_mul_cancel₀ _ hr.ne',smul_mul_assoc,one_mul]
      rw [← hC]
      exact (hX.continuous.const_smul (r⁻¹ / R)).continuousWithinAt
  · intro j x hx
    let v := T.ext (pairs j).1
    let w := W.ext (pairs j).2
    have hv : ContDiffAt ℝ 2 (fun y => c * v y) x :=
      contDiffAt_const.mul (T.smooth _ x hx)
    have hw : ContDiffAt ℝ 2 (fun y => C y * w y) x :=
      (hX.contDiffAt.const_smul _).mul (W.smooth _ x hx)
    refine ⟨hv.add hw,?_⟩
    have hl : lap e (fun y => c * v y) x = 0 := by
      rw [lap_mul (show ContDiffAt ℝ 2 (fun _ : E => c) x from contDiffAt_const)
        (T.smooth (pairs j).1 x hx), T.harmonic _ _ hx]
      simp [lap,pd_const_zero]
    have hrp : lap e (fun y => C y * w y) x = 0 := by
      have l := radial_product frame ho (W.smooth (pairs j).2) (mono (pairs j).2) a hx
      have h' : ContDiffAt ℝ 2 (fun y => X (y-a) * w y) x :=
        hX.contDiffAt.mul (W.smooth _ _ hx)
      have e' : (fun y => C y * w y) =
          fun y => ((r⁻¹ / R) • (1 : A)) * (X (y-a) * w y) := by
        funext y
        simp [C]
      rw [e', lap_mul (show ContDiffAt ℝ 2 (fun _ : E => (r⁻¹ / R) • (1 : A)) x
        from contDiffAt_const) h',l]
      simp [lap,pd_const_zero]
    rw [lap_add_algebra hv hw,hl,hrp,add_zero]

end Szego.Geometry
