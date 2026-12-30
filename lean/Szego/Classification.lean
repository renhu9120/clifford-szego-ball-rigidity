import Szego.Ball

/-! Passing from the ordinary boundary formulas to rigidity.
The two trace inputs here are independent of any candidate F. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable [MeasurableSpace E] {Ω : Set E} {a : E} {ν : E → E}
  {μ : Measure E} {σ : ℝ} {F : E → A}
  {b : OrthonormalBasis (Fin d) ℝ E} {X : E →L[ℝ] A}

/-- Ordinary right Cauchy evaluation and the Hardy orthogonal-complement
property for C¹ traces. -/
structure BoundaryTheory (Ω : Set E) (μ : Measure E) (ν : E → E) (σ : ℝ)
    (b : Fin d → E) (X : E →L[ℝ] A) : Prop where
  normal_smooth : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 ν x
  evaluation : ∀ a ∈ Ω, ∀ g : E → A,
    (∀ x ∈ closure Ω, ContDiffAt ℝ 1 g x) →
    (∀ x ∈ Ω, rightD b (X ∘ b) g x = 0) →
    Integrable (fun y => g y * (X (ν y) * cauchy X d a y)) μ ∧
    (∫ y, g y * (X (ν y) * cauchy X d a y) ∂μ) = σ • g a
  complement : ∀ h : E → A, (∀ x ∈ frontier Ω, ContDiffAt ℝ 1 h x) →
    (∀ g : E → A, (∀ x ∈ closure Ω, ContDiffAt ℝ 1 g x) →
      (∀ x ∈ Ω, rightD b (X ∘ b) g x = 0) →
      Integrable (fun y => g y * h y) μ ∧ (∫ y, g y * h y ∂μ) = 0) →
    ∃ V : E → A, ContinuousOn V (closure Ω) ∧
      (∀ x ∈ Ω, ContDiffAt ℝ 2 V x) ∧ (∀ x ∈ Ω, leftD b (X ∘ b) V x = 0) ∧
      ∀ x ∈ frontier Ω, V x = X (ν x) * h x

theorem companion_of_boundary (_hd : 0 < d) (fr : Frame b X) (ho : IsOpen Ω) (ha : a ∈ Ω)
    (wall : Surface Ω μ ν σ d) (theory : BoundaryTheory Ω μ ν σ b X)
    (rep : Reproduces Ω μ a b X F) (hf : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 F x) :
    Companion Ω a ν σ b X F := by
  let h := fun y => σ • F y - X (ν y) * cauchy X d a y
  have hc (y) (hy : y ∈ frontier Ω) : ContDiffAt ℝ 1 h y := by
    have hne : y ≠ a := by
      rw [ho.frontier_eq] at hy
      exact fun eq => hy.2 (eq.symm ▸ ha)
    exact ((contDiffAt_const (c := σ)).smul (hf y hy)).sub
      ((X.contDiff.contDiffAt.comp y (theory.normal_smooth y hy)).mul (cauchy_C1 hne X))
  have orth (g : E → A) (hg : ∀ x ∈ closure Ω, ContDiffAt ℝ 1 g x)
      (hr : ∀ x ∈ Ω, rightD b (X ∘ b) g x = 0) :
      Integrable (fun y => g y * h y) μ ∧ (∫ y, g y * h y ∂μ) = 0 := by
    obtain ⟨hi,hi'⟩ := rep g hg hr
    obtain ⟨hj,hj'⟩ := theory.evaluation a ha g hg hr
    have hσ : Integrable (fun y => σ • (g y * F y)) μ := hi.smul σ
    simp only [h, mul_sub, mul_smul_comm]
    exact ⟨hσ.sub hj, by rw [integral_sub hσ hj, integral_smul, hi', hj', sub_self]⟩
  obtain ⟨V,c,s,l,t⟩ := theory.complement h hc orth
  refine ⟨V,c,s,l,?_⟩
  intro y hy
  rw [t y hy]
  unfold h
  rw [mul_sub,mul_smul_comm,← mul_assoc (X (ν y)) (X (ν y)),cliff_sq fr,
    wall.normal y hy,one_pow,one_smul,one_mul]

variable [OpensMeasurableSpace E] [IsFiniteMeasure μ] [CompleteSpace A]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [Nontrivial A]

/-- The direction of Theorem 3.1(iv) with global harmonicity of the inverse. -/
theorem closed_inverse_rigidity (hd : 2 < d) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (ha : a ∈ Ω) (fr : Frame b X) (P : Pairing X b)
    (wall : Surface Ω μ ν σ d) (theory : BoundaryTheory Ω μ ν σ b X)
    (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    {U : E → A} (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 U x)
    (harm : ∀ x ∈ Ω, lap b U x = 0) (inv : ∀ x ∈ Ω, F x * U x = 1) :
    ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  have comp := companion_of_boundary (by omega : 0 < d) fr ho ha wall theory rep
    (fun x hx => (hf x (frontier_subset_closure hx)).of_le (by norm_num))
  exact inverse_ball hd ho hk ha fr P wall rep comp hf hF hu harm inv

variable {H J : Type*} [TopologicalSpace H] {data : J → H}
  {n : ℕ} {U : E → A}

omit [MeasurableSpace E] [OpensMeasurableSpace E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ A] [Nontrivial A] in
/-- Recover local regularity from the harmonic products and dense data.
The multiplier itself has no initial differentiability hypothesis. -/
theorem multiplier_smooth (T : HardyExtension H Ω b A) (dense : DenseRange data)
    (unit : ∃ h, Set.EqOn (T.ext h) (fun _ => 1) Ω)
    (prod : ∀ j x, x ∈ Ω → ContDiffAt ℝ 2 (fun y => U y * T.ext (data j) y) x)
    (x : E) (hx : x ∈ Ω) : ContDiffAt ℝ 2 U x := by
  obtain ⟨h,hu⟩ := unit
  have he : IsOpen {g | IsUnit (T.ext g x)} :=
    Units.isOpen.preimage (T.evaluation x hx)
  have hm : IsUnit (T.ext h x) := by rw [hu hx]; exact isUnit_one
  obtain ⟨j,hj⟩ := dense.exists_mem_open he ⟨h,hm⟩
  let v := T.ext (data j)
  have hv : IsUnit (v x) := hj
  have hs : ContDiffAt ℝ 2 v x := T.smooth _ _ hx
  have hi : ContDiffAt ℝ 2 Ring.inverse (v x) := by
    simpa only [hv.unit_spec] using (contDiffAt_ringInverse ℝ (n := 2) hv.unit)
  have hn : ∀ᶠ y in 𝓝 x, IsUnit (v y) :=
    hs.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hv)
  apply ((prod j x hx).mul (hi.comp x hs)).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  change U y = U y * v y * Ring.inverse (v y)
  rw [mul_assoc, Ring.mul_inverse_cancel _ hy, mul_one]

/-- First-multiplier rigidity under the specified Hardy realization. -/
theorem first_term_ball (hn : 1 < n) (ho : IsOpen Ω)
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
    (kernel : ∃ h, Set.EqOn (T.ext h) F Ω)
    (test : ∀ j x, x ∈ Ω → ContDiffAt ℝ 2 (fun y => U y * T.ext (data j) y) x ∧
      lap e (fun y => U y * T.ext (data j) y) x = 0)
    (trace : UnitTrace Ω μ U F) :
    ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  have comp := companion_of_boundary (by omega : 0 < n+1) frame ho ha wall theory rep
    (fun x hx => (hf x (frontier_subset_closure hx)).of_le (by norm_num))
  have h := dense_first_term_constant hn ho hc hk ha e.toBasis frame P wall.support rep
    hf hF T dense unit linear kernel
    (multiplier_smooth T dense unit (fun j x hx => (test j x hx).1))
    (fun j x hx => (test j x hx).2) trace
  exact constant_column_ball (by omega) ho hk ha frame P wall rep comp one_ne_zero
    fun y hy => by rw [h.1 y hy]

/-- No regularity assumption on the inverse is needed in the closed case. -/
theorem harmonic_inverse_ball (hd : 2 < d) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (ha : a ∈ Ω) (fr : Frame b X) (P : Pairing X b)
    (wall : Surface Ω μ ν σ d) (theory : BoundaryTheory Ω μ ν σ b X)
    (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    (hi : ∀ x ∈ closure Ω, IsUnit (F x))
    (harm : ∀ x ∈ Ω, lap b (Ring.inverse ∘ F) x = 0) :
    ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  have reg (x) (hx : x ∈ closure Ω) : ContDiffAt ℝ 2 (Ring.inverse ∘ F) x := by
    have he := contDiffAt_ringInverse ℝ (n := 2) (hi x hx).unit
    rw [(hi x hx).unit_spec] at he
    exact he.comp x (hf x hx)
  exact closed_inverse_rigidity hd ho hk ha fr P wall theory rep hf hF reg harm
    fun x hx => Ring.mul_inverse_cancel _ (hi x (subset_closure hx))

end Szego.Geometry
