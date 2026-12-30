import Szego.Reproduction

/-! The analytic and algebraic part of closed-domain rigidity (§3).
No assumption of constancy or of spherical geometry is made. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace Szego

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {Ω : Set E} {a : E} {b : Fin d → E} {X : E →L[ℝ] A} {F U : E → A}

/-- A product equal to a constant in an open set has zero derivative even at
boundary points where it has a C¹ extension. -/
lemma derivative_closed (ho : IsOpen Ω) {f : E → A} {c : A}
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 f x)
    (hc : ∀ x ∈ Ω, f x = c) {x : E} (hx : x ∈ closure Ω) :
    fderiv ℝ f x = 0 := by
  have h : Set.EqOn (fderiv ℝ f) (fun _ => 0) Ω := by
    intro y hy
    have eq : f =ᶠ[𝓝 y] (fun _ => c) := Filter.eventually_of_mem (ho.mem_nhds hy) hc
    exact eq.fderiv_eq.trans (hasFDerivAt_const c y).fderiv
  exact h.of_subset_closure
    (fun y hy => ((hf y hy).continuousAt_fderiv (by norm_num)).continuousWithinAt)
    continuousOn_const subset_closure (Set.Subset.refl _) hx

variable [MeasurableSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ A] [CompleteSpace A]

/-- Inverse evaluation at the pole. Only the product in the interior is used. -/
theorem pole_value (hd : 2 < d) (ho : IsOpen Ω) (frame : Frame b X)
    (wall : ∀ᵐ x ∂μ, x ∈ closure Ω) (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 U x)
    (harm : ∀ x ∈ Ω, lap b U x = 0) (inv : ∀ x ∈ Ω, F x * U x = 1) :
    U a = μ.real Set.univ • (1 : A) := by
  have hprod (x) (hx : x ∈ closure Ω) : ContDiffAt ℝ 1 (fun y => F y * U y) x :=
    (hf x hx).mul ((hu x hx).of_le (by norm_num))
  have hon : Set.EqOn (fun y => F y * U y) (fun _ => 1) Ω := inv
  have he := hon.of_subset_closure
    (fun x hx => (hprod x hx).continuousAt.continuousWithinAt) continuousOn_const
    subset_closure (Set.Subset.refl _)
  have hzero : (fun x => integrand b X a F U x) =ᶠ[ae μ]
      (fun _ => ((d : ℝ) - 2) • (1 : A)) := by
    filter_upwards [wall] with x hx
    have e : F x * U x = 1 := he hx
    have z := derivative_closed ho hprod inv hx
    simp [integrand, leftD, pd, z, e]
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  apply (smul_right_inj (M := A) (sub_ne_zero.mpr hd'.ne')).mp
  rw [← first_order frame wall rep (fun x hx => (hf x hx).differentiableAt (by norm_num))
    hF hu harm, integral_congr_ae hzero, integral_const, smul_comm]

/-- Reversal and a faithful positive scalar functional on the representation. -/
structure Pairing (X : E →L[ℝ] A) (b : Fin d → E) where
  rev : A →L[ℝ] A
  sc : A →L[ℝ] ℝ
  rev_mul : ∀ x y, rev (x*y) = rev y * rev x
  rev_gen : ∀ i, rev (X (b i)) = X (b i)
  positive : ∀ z : A, 0 ≤ sc (rev z * z)
  definite : ∀ z : A, sc (rev z * z) = 0 → z = 0

variable (P : Pairing X b)

omit [MeasurableSpace E] [FiniteDimensional ℝ A] [CompleteSpace A] in
lemma rev_mono (c : A) {x : E} (hf : DifferentiableAt ℝ F x)
    (hF : leftD b (X ∘ b) F x = 0) :
    rightD b (X ∘ b) (fun y => P.rev (F y - c)) x = 0 := by
  have hd := P.rev.hasFDerivAt.comp x (hf.hasFDerivAt.sub_const c)
  have h := congrArg P.rev hF
  unfold leftD at h
  simp only [Function.comp_apply, map_sum, P.rev_mul, P.rev_gen, map_zero] at h
  unfold rightD
  have he (i : Fin d) :
      pd (b i) (fun y => P.rev (F y - c)) x = P.rev (pd (b i) F x) :=
    congrArg (fun L : E →L[ℝ] A => L (b i)) hd.fderiv
  simp only [he, Function.comp_apply]
  exact h


variable [IsFiniteMeasure μ]

include P in
omit [FiniteDimensional ℝ A] in
theorem trace_constant (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    (hdiag : μ.real Set.univ • F a = 1) :
    F =ᶠ[ae μ] (fun _ => F a) := by
  have hu := rep (fun _ => 1) (fun _ _ => contDiffAt_const)
    (fun _ _ => by simp [rightD, pd])
  simp only [one_mul] at hu
  let g := fun y => P.rev (F y - F a)
  have hg := rep g
    (fun x hx => P.rev.contDiff.contDiffAt.comp x ((hf x hx).sub contDiffAt_const))
    (fun x hx => rev_mono P (F a) ((hf x (subset_closure hx)).differentiableAt (by norm_num)) (hF x (subset_closure hx)))
  have hi : Integrable g μ := P.rev.integrable_comp (hu.1.sub (integrable_const (F a)))
  have hi0 : (∫ x, g x ∂μ) = 0 := by
    rw [show (∫ x, g x ∂μ) = P.rev (∫ x, F x - F a ∂μ) from
      P.rev.integral_comp_comm (hu.1.sub (integrable_const (F a)))]
    rw [integral_sub hu.1 (integrable_const _), hu.2, integral_const, hdiag,
        sub_self, map_zero]
  have hz : (∫ x, g x * (F x - F a) ∂μ) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub hg.1 (hi.mul_const _), hg.2]
    have hright : (∫ x, g x * F a ∂μ) = (∫ x, g x ∂μ) * F a :=
      ((ContinuousLinearMap.mul ℝ A).flip (F a)).integral_comp_comm hi
    rw [hright, hi0]
    simp [g]
  have hint : Integrable (fun x => g x * (F x - F a)) μ := by
    simp_rw [mul_sub]
    exact hg.1.sub (hi.mul_const _)
  have hpos : 0 ≤ᶠ[ae μ] (fun x => P.sc (g x * (F x - F a))) :=
    Eventually.of_forall fun _ => P.positive _
  have hz' := (integral_eq_zero_iff_of_nonneg_ae hpos (P.sc.integrable_comp hint)).mp
    (by rw [P.sc.integral_comp_comm hint, hz, map_zero])
  filter_upwards [hz'] with x hx
  exact sub_eq_zero.mp (P.definite _ hx)

include P in
/-- From the reproducing identity to the constant boundary kernel, §3. -/
theorem inverse_constant (hd : 2 < d) (ho : IsOpen Ω) (ha : a ∈ Ω)
    (frame : Frame b X) (wall : ∀ᵐ x ∂μ, x ∈ closure Ω)
    (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 U x)
    (harm : ∀ x ∈ Ω, lap b U x = 0) (inv : ∀ x ∈ Ω, F x * U x = 1) :
    F =ᶠ[ae μ] (fun _ => F a) ∧ μ.real Set.univ • F a = 1 := by
  have e := inv a ha
  rw [pole_value hd ho frame wall rep hf hF hu harm inv, mul_smul_comm, mul_one] at e
  exact ⟨trace_constant P rep hf hF e, e⟩

end Szego
