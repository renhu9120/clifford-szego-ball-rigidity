import Szego.Rigidity
import Szego.Multiplier
import Szego.Maximum

/-! §4, from the reduced tests to the constant kernel. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace Szego

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {Ω : Set E} {a : E} {b : Fin d → E} {X : E →L[ℝ] A} {F U : E → A}

/-- Positive Dirac squared equals the coordinate Laplacian on C² fields. -/
theorem dirac_squared (frame : Frame b X) {x : E} (hf : ContDiffAt ℝ 2 F x) :
    leftD b (X ∘ b) (leftD b (X ∘ b) F) x = lap b F x := by
  let H := fun i j => pd (b i) (pd (b j) F) x
  have deriv (i : Fin d) : pd (b i) (leftD b (X ∘ b) F) x =
      ∑ j, X (b j) * H i j := by
    have hh (j) : DifferentiableAt ℝ (fun y => X (b j) * pd (b j) F y) x :=
      (pd_differentiable hf (b j)).const_mul _
    refine (pd_sum hh (b i)).trans ?_
    refine sum_congr rfl fun j _ => ?_
    exact congrArg (fun L : E →L[ℝ] A => L (b i))
      ((pd_differentiable hf (b j)).hasFDerivAt.const_mul (X (b j))).fderiv
  let D := leftD b (X ∘ b) (leftD b (X ∘ b) F) x
  have hD : D = ∑ i, ∑ j, X (b i) * X (b j) * H i j := by
    unfold D
    change ∑ i, X (b i) * pd (b i) (leftD b (X ∘ b) F) x = _
    simp_rw [deriv, mul_sum, ← mul_assoc]
  have hsym (i j) : H i j = H j i := pd_comm hf _ _
  have hsum : D + D = lap b F x + lap b F x := by
    rw [hD]
    conv_lhs => rhs; rw [sum_comm]
    unfold lap
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, sum_eq_single i]
    · simp [frame.sq, H]
    · intro j _ ji
      rw [hsym i j, frame.anti j i ji]
      simp
    · simp
  apply (smul_right_inj (M := A) (show (2 : ℝ) ≠ 0 by norm_num)).mp
  simpa only [two_smul] using hsum

lemma lap_congr {x : E} (h : U =ᶠ[𝓝 x] F) : lap b U x = lap b F x := by
  refine sum_congr rfl fun i _ => ?_
  have e : pd (b i) U =ᶠ[𝓝 x] pd (b i) F :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ he => congrArg (fun L : E →L[ℝ] A => L (b i)) he
  exact congrArg (fun L : E →L[ℝ] A => L (b i)) e.fderiv_eq

lemma harmonic_of_left (ho : IsOpen Ω) (frame : Frame b X)
    (hF : ∀ y ∈ Ω, leftD b (X ∘ b) F y = 0)
    {x : E} (hx : x ∈ Ω) (hf : ContDiffAt ℝ 2 F x) :
    lap b F x = 0 := by
  rw [← dirac_squared frame hf]
  have he : leftD b (X ∘ b) F =ᶠ[𝓝 x] fun _ => 0 :=
    Filter.eventually_of_mem (ho.mem_nhds hx) hF
  have hz := he.fderiv_eq (𝕜 := ℝ)
  rw [(hasFDerivAt_const (0 : A) x).fderiv] at hz
  change ∑ i, X (b i) * fderiv ℝ (leftD b (X ∘ b) F) x (b i) = 0
  simp [hz]

variable [FiniteDimensional ℝ A]

lemma reverse_inverse {u v : A} (h : u * v = 1) : v * u = 1 := by
  have hin : Function.Injective (LinearMap.mulLeft ℝ v) := by
    intro x y he
    change v * x = v * y at he
    simpa only [← mul_assoc, h, one_mul] using congrArg (fun z => u * z) he
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hin 1
  change v * w = 1 at hw
  have eh : u = w := by rw [← one_mul w, ← h, mul_assoc, hw, mul_one]
  rwa [eh]

variable [MeasurableSpace E] {μ : Measure E}

/-- Full support along the boundary, expressed using dense full-measure sets. -/
def WallSupport (Ω : Set E) (μ : Measure E) : Prop :=
  (∀ᵐ x ∂μ, x ∈ frontier Ω) ∧
  ∀ s : Set E, (∀ᵐ x ∂μ, x ∈ s) → frontier Ω ⊆ closure (s ∩ frontier Ω)

/-- The filter can e.g. be the filter of nontangential approach at y. -/
def UnitTrace (Ω : Set E) (μ : Measure E) (U F : E → A) : Prop :=
  ∀ᵐ y ∂μ, ∃ l : Filter E, l.NeBot ∧ l ≤ 𝓝[Ω] y ∧
    Tendsto (fun x => U x * F x) l (𝓝 1)

omit [NormedSpace ℝ E] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] in
lemma extend_trace {V : E → A} (supp : WallSupport Ω μ)
    (hc : ContinuousOn V (closure Ω)) (ht : UnitTrace Ω μ U F)
    (eqn : ∀ y ∈ Ω, V y = U y * F y) :
    ∀ x ∈ frontier Ω, V x = 1 := by
  let s := {y | ∃ l : Filter E, l.NeBot ∧ l ≤ 𝓝[Ω] y ∧
    Tendsto (fun x => U x * F x) l (𝓝 1)}
  have hs : Set.EqOn V (fun _ => 1) (s ∩ frontier Ω) := by
    rintro y ⟨⟨l,hl,hly,hty⟩,hy⟩
    haveI := hl
    have he : (fun x => U x * F x) =ᶠ[l] V :=
      (Filter.eventually_of_mem (hly self_mem_nhdsWithin) (fun _ hx => (eqn _ hx).symm))
    exact tendsto_nhds_unique
      ((hc y (frontier_subset_closure hy)).mono_left
        (hly.trans (nhdsWithin_mono y subset_closure))) (hty.congr' he)
  exact fun _ hx => hs.of_subset_closure (hc.mono frontier_subset_closure)
    continuousOn_const Set.inter_subset_right (supp.2 s ht) hx


variable [CompleteSpace A] [IsFiniteMeasure μ] [FiniteDimensional ℝ E]

/-- The analytic part of (iv) ⇒ (i), up to the geometric constant-kernel lemma. -/
theorem closed_constant (hd : 2 < d) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (ha : a ∈ Ω) (e : Module.Basis (Fin d) ℝ E)
    (frame : Frame e X) (P : Pairing X e)
    (supp : WallSupport Ω μ) (rep : Reproduces Ω μ a e X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD e (X ∘ e) F x = 0)
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 U x)
    (harm : ∀ x ∈ Ω, lap e U x = 0) (inv : ∀ x ∈ Ω, F x * U x = 1) :
    (∀ x ∈ closure Ω, F x = F a) ∧ μ.real Set.univ • F a = 1 := by
  obtain ⟨hb, hv⟩ := inverse_constant P hd ho ha frame
    (supp.1.mono fun _ hx => frontier_subset_closure hx) rep
    (fun x hx => (hf x hx).of_le (by norm_num)) hF hu harm inv
  have hc : ContinuousOn F (closure Ω) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hy : Set.EqOn F (fun _ => F a) ({x | F x = F a} ∩ frontier Ω) :=
    fun _ hx => hx.1
  have heq := hy.of_subset_closure (hc.mono frontier_subset_closure)
    continuousOn_const Set.inter_subset_right (supp.2 {x | F x = F a} hb)
  let i : Fin d := ⟨0, by omega⟩
  have hi : (e.coord i).toContinuousLinearMap (e i) = 1 := by
    simp [Module.Basis.coord_apply]
  exact ⟨fun _ hx => dirichlet_constant ho hk _ i hi hc
    (fun x h => hf x (subset_closure h))
    (fun x h => harmonic_of_left ho frame (fun y hy => hF y (subset_closure hy)) h
      (hf x (subset_closure h))) (fun _ h => heq h) hx, hv⟩

variable {n : ℕ}

/-- The paravector map induced by the positive Clifford representation. -/
def para (e : Module.Basis (Fin (n+1)) ℝ E) (X : E →L[ℝ] A) : E →L[ℝ] A :=
  (ContinuousLinearMap.mul ℝ A (X (e 0))).comp X

/-- §4. Inputs are the reduced tests supplied by the Hardy density step,
including the original datum 1. No inverse in the interior is assumed. -/
theorem first_term_constant (hn : 1 < n) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (e : Module.Basis (Fin (n+1)) ℝ E) (frame : Frame e X) (P : Pairing X e)
    (supp : WallSupport Ω μ) (rep : Reproduces Ω μ a e X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD e (X ∘ e) F x = 0)
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 U x)
    (h0 : ∀ x ∈ Ω, lap e U x = 0)
    (ht : ∀ x ∈ Ω, ∀ j, lap e (fun y => U y * linearTest e (para e X) j y) x = 0)
    (hone : ∀ x ∈ Ω, lap e (fun y => U y * F y) x = 0)
    (trace : UnitTrace Ω μ U F) :
    (∀ x ∈ closure Ω, F x = F a) ∧ μ.real Set.univ • F a = 1 := by
  have he : para e X (e 0) = 1 := frame.sq 0
  have sq (j : Fin n) : para e X (e j.succ) * para e X (e j.succ) = -1 := by
    change X (e 0) * X (e j.succ) * (X (e 0) * X (e j.succ)) = _
    rw [← mul_assoc, mul_assoc _ (X (e j.succ)) (X (e 0)),
      frame.anti _ _ (Fin.succ_ne_zero j), mul_neg, neg_mul, ← mul_assoc, frame.sq, one_mul,
      frame.sq]
  obtain ⟨u,c,huc⟩ := multiplier_affine e (para e X) hn ho hc a ha he sq hu h0 ht
  let V := fun y => u + c * para e X y
  have hv : ContDiff ℝ 2 V := contDiff_const.add (contDiff_const.mul (para e X).contDiff)
  have eqv (x) (hx : x ∈ Ω) : V =ᶠ[𝓝 x] U :=
    eventually_of_mem (ho.mem_nhds hx) fun y hy => (huc y hy).symm
  have hw (x) (hx : x ∈ closure Ω) : ContDiffAt ℝ 2 (fun y => V y * F y) x :=
    hv.contDiffAt.mul (hf x hx)
  have hbd := extend_trace (V := fun y => V y * F y) supp
    (fun x hx => (hw x hx).continuousAt.continuousWithinAt) trace
    (fun y hy => congrArg (fun r => r * F y) (huc y hy).symm)
  have hi : (e.coord 0).toContinuousLinearMap (e 0) = 1 := by
    simp [Module.Basis.coord_apply]
  have hprod (x) (hx : x ∈ Ω) : V x * F x = 1 := by
    apply dirichlet_constant (f := fun y => V y * F y) ho hk _ 0 hi
      (fun y hy => (hw y hy).continuousAt.continuousWithinAt)
      (fun y hy => hw y (subset_closure hy)) _ hbd (subset_closure hx)
    intro y hy
    exact (lap_congr (b := ⇑e) (F := fun z => U z * F z)
      ((eqv y hy).mono fun z h => congrArg (fun r => r * F z) h)).trans (hone y hy)
  exact closed_constant (by omega) ho hk ha e frame P supp rep hf hF
    (fun _ _ => hv.contDiffAt) (fun y hy => (lap_congr (eqv y hy)).trans (h0 y hy))
    (fun y hy => reverse_inverse (hprod y hy))

end Szego
