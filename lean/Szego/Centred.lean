import Szego.Euclidean

/-! The centred ball and the converse direction. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

lemma pd_const_zero (v : E) (c : A) : pd v (fun _ : E => c) = fun _ => 0 := by
  funext x
  simp [pd]

variable [MeasurableSpace E] [CompleteSpace A]
  {b : OrthonormalBasis (Fin d) ℝ E} {X : E →L[ℝ] A}
  {Ω : Set E} {a : E} {μ : Measure E} {ν : E → E} {σ : ℝ} {F : E → A}

theorem ball_trace {R : ℝ} (hr : 0 < R) (he : Ω = Metric.ball a R)
    (fr : Frame b X) (s : Surface Ω μ ν σ d)
    (theory : BoundaryTheory Ω μ ν σ b X) (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    (P : Pairing X b) : F =ᶠ[ae μ] (fun _ => (R * (R^d)⁻¹ / σ) • (1 : A)) := by
  have ha : a ∈ Ω := he.symm ▸ Metric.mem_ball_self hr
  let r := R * (R^d)⁻¹ / σ
  let c := r • (1 : A)
  have heval (y) (hy : y ∈ frontier Ω) :
      X (ν y) * cauchy X d a y = σ • c := by
    have hy' := hy
    rw [he, frontier_ball a hr.ne', Metric.mem_sphere, dist_eq_norm] at hy'
    have hm (z) (hz : z ∈ closure Ω) : ‖z-a‖ ≤ ‖y-a‖ := by
      rw [he,closure_ball a hr.ne',Metric.mem_closedBall,dist_eq_norm] at hz
      rwa [hy']
    have hn := far_normal s hy (hy'.symm ▸ hr) hm
    unfold cauchy c r
    rw [hy'] at hn
    rw [hy',hn,map_smul,mul_smul_comm,mul_smul_comm,cliff_sq fr,s.normal y hy]
    simp only [one_pow,one_smul,smul_smul]
    congr 1
    have hσ := s.sigma_pos
    field_simp
  let g := fun y => P.rev (F y - c)
  have smooth (x) (hx : x ∈ closure Ω) : ContDiffAt ℝ 1 g x :=
    P.rev.contDiff.contDiffAt.comp x (((hf x hx).of_le (by norm_num)).sub contDiffAt_const)
  have mono (x) (hx : x ∈ Ω) : rightD b (X ∘ b) g x = 0 :=
    rev_mono P c ((hf x (subset_closure hx)).differentiableAt (by norm_num))
      (hF x (subset_closure hx))
  obtain ⟨hi,hi'⟩ := rep g smooth mono
  obtain ⟨hj,hj'⟩ := theory.evaluation a ha g smooth mono
  let w := fun y => σ • (g y * F y) - g y * (X (ν y) * cauchy X d a y)
  have hw : Integrable w μ := (hi.smul σ).sub hj
  have hw0 : (∫ y, w y ∂μ) = 0 := by
    unfold w
    have hiσ : Integrable (fun y => σ • (g y * F y)) μ := hi.smul σ
    rw [integral_sub hiσ hj,integral_smul, hi',hj',sub_self]
  have hw' (y) (hy : y ∈ frontier Ω) : P.sc (w y) = σ * P.sc (g y * (F y - c)) := by
    unfold w
    rw [heval y hy, mul_smul_comm, ← smul_sub, ← mul_sub, map_smul,smul_eq_mul]
  have hn : 0 ≤ᶠ[ae μ] (fun y => P.sc (w y)) := by
    filter_upwards [s.support.1] with y hy
    rw [hw' y hy]
    exact mul_nonneg s.sigma_pos.le (P.positive _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (P.sc.integrable_comp hw)).mp
    (by rw [P.sc.integral_comp_comm hw,hw0,map_zero])
  filter_upwards [hz,s.support.1] with y h hy
  change P.sc (w y) = 0 at h
  rw [hw' y hy] at h
  exact sub_eq_zero.mp (P.definite _ ((mul_eq_zero.mp h).resolve_left s.sigma_pos.ne'))

theorem centred_constant [FiniteDimensional ℝ A] (hd : 2 < d) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    {R : ℝ} (hr : 0 < R) (he : Ω = Metric.ball a R)
    (fr : Frame b X) (s : Surface Ω μ ν σ d)
    (theory : BoundaryTheory Ω μ ν σ b X) (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    (P : Pairing X b) :
    ∀ y ∈ closure Ω, F y = (R * (R^d)⁻¹ / σ) • (1 : A) := by
  let c := (R * (R^d)⁻¹ / σ) • (1 : A)
  have htr := ball_trace hr he fr s theory rep hf hF P
  have hc : ContinuousOn F (closure Ω) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hy : Set.EqOn F (fun _ => c) ({x | F x = c} ∩ frontier Ω) :=
    fun _ hx => hx.1
  have heq := hy.of_subset_closure (hc.mono frontier_subset_closure)
    continuousOn_const Set.inter_subset_right (s.support.2 {x | F x = c} htr)
  let i : Fin d := ⟨0,by omega⟩
  have hunit : innerSL ℝ (b i) (b i) = 1 := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow]
  exact fun _ hx => dirichlet_constant ho hk _ i hunit hc
    (fun x h => hf x (subset_closure h))
    (fun x h => harmonic_of_left ho fr (fun y hy => hF y (subset_closure hy)) h
      (hf x (subset_closure h))) (fun _ h => heq h) hx



variable [OpensMeasurableSpace E] [IsFiniteMeasure μ] [Nontrivial A]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]

/-- Theorem 3.1 (i) ↔ (iv) under the surface and boundary hypotheses.
The inverse may initially be harmonic just on a neighbourhood of a point. -/
theorem closed_iff_ball (hd : 2 < d) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (fr : Frame b X) (P : Pairing X b)
    (wall : Surface Ω μ ν σ d) (theory : BoundaryTheory Ω μ ν σ b X)
    (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    (han : AnalyticOnNhd ℝ F Ω) :
    ((∀ x ∈ closure Ω, IsUnit (F x)) ∧
       ∃ p ∈ Ω, ∀ᶠ x in 𝓝 p, lap b (Ring.inverse ∘ F) x = 0) ↔
      ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  constructor
  · rintro ⟨hi,hl⟩
    exact harmonic_inverse_ball hd ho hk ha fr P wall theory rep hf hF hi
      (propagate_harmonic_inverse _ hc han (fun _ hx => hi _ (subset_closure hx)) hl)
  rintro ⟨R,hr,he⟩
  have heq := centred_constant hd ho hk hr he fr wall theory rep hf hF P
  let r := R * (R^d)⁻¹ / σ
  have hσ := wall.sigma_pos
  have hn : r ≠ 0 := by unfold r; positivity
  refine ⟨?_,a,ha,?_⟩
  · intro x hx
    rw [heq x hx]
    change IsUnit (r • (1 : A))
    have h : (r • (1 : A)) * (r⁻¹ • (1 : A)) = 1 := by
      rw [smul_mul_assoc,one_mul,smul_smul,mul_inv_cancel₀ hn,one_smul]
    exact (Units.mk _ _ h (reverse_inverse h)).isUnit
  · filter_upwards [ho.mem_nhds ha] with x hx
    have h : Ring.inverse ∘ F =ᶠ[𝓝 x] (fun _ => Ring.inverse (r • (1 : A))) :=
      eventually_of_mem (ho.mem_nhds hx) fun y hy => congrArg Ring.inverse (heq y (subset_closure hy))
    rw [lap_congr h]
    simp [lap,pd_const_zero]

variable {n : ℕ} {H J : Type*} [TopologicalSpace H] {data : J → H}

/-- Theorem 3.1 (i) ↔ (ii) with a dense family of Hardy inputs. -/
theorem first_term_iff_ball (hn : 1 < n) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (e : OrthonormalBasis (Fin (n+1)) ℝ E) (frame : Frame e X) (P : Pairing X e)
    (wall : Surface Ω μ ν σ (n+1)) (theory : BoundaryTheory Ω μ ν σ e X)
    (rep : Reproduces Ω μ a e X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD e (X ∘ e) F x = 0)
    (T : HardyExtension H Ω e A) (dense : DenseRange data)
    (unit : ∃ h, Set.EqOn (T.ext h) (fun _ => 1) Ω)
    (linear : ∀ j : Fin n, ∃ h,
      Set.EqOn (T.ext h) (linearTest e.toBasis (para e.toBasis X) j) Ω)
    (kernel : ∃ h, Set.EqOn (T.ext h) F Ω) :
    (∃ U : E → A, UnitTrace Ω μ U F ∧
       ∀ j x, x ∈ Ω → ContDiffAt ℝ 2 (fun y => U y * T.ext (data j) y) x ∧
         lap e (fun y => U y * T.ext (data j) y) x = 0) ↔
      ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  constructor
  · rintro ⟨U,trc,test⟩
    exact first_term_ball hn ho hc hk ha e frame P wall theory rep hf hF T dense
      unit linear kernel test trc
  rintro ⟨R,hr,he⟩
  have heq := centred_constant (by omega : 2 < n+1) ho hk hr he frame wall theory rep hf hF P
  let r := R * (R^(n+1))⁻¹ / σ
  have hσ := wall.sigma_pos
  have hr' : r ≠ 0 := by unfold r; positivity
  let c := r⁻¹ • (1 : A)
  refine ⟨fun _ => c, ?_,?_⟩
  · filter_upwards [wall.support.1] with y hy
    refine ⟨𝓝[Ω] y, mem_closure_iff_nhdsWithin_neBot.mp (frontier_subset_closure hy),
      le_rfl, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [heq z (subset_closure hz)]
    change 1 = (r⁻¹ • (1 : A)) * (r • (1 : A))
    rw [smul_mul_assoc,one_mul,smul_smul,inv_mul_cancel₀ hr',one_smul]
  · intro j x hx
    have h := T.smooth (data j) x hx
    refine ⟨contDiffAt_const.mul h,?_⟩
    rw [lap_mul (show ContDiffAt ℝ 2 (fun _ : E => c) x from contDiffAt_const)
      h, T.harmonic _ _ hx]
    simp [lap,pd_const_zero]

end Szego.Geometry
