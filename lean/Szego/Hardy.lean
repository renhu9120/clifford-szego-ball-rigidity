import Szego.Bridge

/-! Transfer from dense boundary data to test fields, §4.1.
No unknown inverse is an admissible datum in this argument. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace Szego

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {x : E} {b : Fin d → E} {f g : E → A}

lemma lap_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    lap b (fun y => f y * g y) x = lap b f x * g x + f x * lap b g x +
      (2 : ℝ) • ∑ i, pd (b i) f x * pd (b i) g x := by
  unfold lap
  rw [sum_mul, mul_sum, smul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : pd (b i) (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => pd (b i) f y * g y + f y * pd (b i) g y := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hy hz
    exact pd_mul (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)) _
  have dp := (pd_differentiable hf (b i)).hasFDerivAt
  have dq := (pd_differentiable hg (b i)).hasFDerivAt
  have df := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have dg := (hg.differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℝ (pd (b i) (fun y => f y * g y)) x (b i) = _
  rw [he.fderiv_eq, ((dp.fun_mul' dg).fun_add (df.fun_mul' dq)).fderiv]
  simp [pd, two_smul, add_assoc, add_comm, add_left_comm]

/-- A trace space with the extension estimates used here. For the manuscript
this is the left Hardy space, with ordinary point and derivative evaluations. -/
structure HardyExtension (H : Type*) [TopologicalSpace H] (Ω : Set E)
    (b : Fin d → E) (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] where
  ext : H → E → A
  smooth : ∀ h x, x ∈ Ω → ContDiffAt ℝ 2 (ext h) x
  harmonic : ∀ h x, x ∈ Ω → lap b (ext h) x = 0
  evaluation : ∀ x ∈ Ω, Continuous (fun h => ext h x)
  gradient : ∀ x ∈ Ω, ∀ i, Continuous (fun h => pd (b i) (ext h) x)

variable {H J : Type*} [TopologicalSpace H] {Ω : Set E}
  (T : HardyExtension H Ω b A) {data : J → H} {U : E → A}

omit [NormedAlgebra ℝ A] in
lemma continuous_total {f : Fin d → H → A} (hs : ∀ i, Continuous (f i)) :
    Continuous (fun h => ∑ i, f i h) := by
  first
  | exact continuous_finset_sum _ fun i _ => hs i
  | exact continuous_finsetSum _ fun i _ => hs i

lemma dense_products (dense : DenseRange data)
    (hu : ContDiffAt ℝ 2 U x) (hx : x ∈ Ω)
    (test : ∀ j, lap b (fun y => U y * T.ext (data j) y) x = 0) (h : H) :
    lap b (fun y => U y * T.ext h y) x = 0 := by
  let L := fun z => lap b U x * T.ext z x +
    (2 : ℝ) • ∑ i, pd (b i) U x * pd (b i) (T.ext z) x
  have eq (z) : lap b (fun y => U y * T.ext z y) x = L z := by
    rw [lap_mul hu (T.smooth z x hx), T.harmonic z x hx, mul_zero, add_zero]
  have hc : Continuous L :=
    (continuous_const.mul (T.evaluation x hx)).add
      (continuous_const.smul (continuous_total (f := fun i h => pd (b i) U x * pd (b i) (T.ext h) x) fun i =>
        continuous_const.mul (T.gradient x hx i)))
  rw [eq]
  exact dense.induction_on (p := fun z => L z = 0) h
    (isClosed_eq hc continuous_const) fun j => (eq _).symm.trans (test j)

omit [NormedAlgebra ℝ A] in
lemma split_products {K : Type*} [TopologicalSpace K] {pairs : J → H × K}
    (dense : DenseRange pairs) {P : H → A} {Q : K → A} (hp : Continuous P)
    (hq : Continuous Q) (h : H) (k : K) (hp0 : P h = 0) (hq0 : Q k = 0)
    (hs : ∀ j, P (pairs j).1 + Q (pairs j).2 = 0) :
    (∀ u, P u = 0) ∧ ∀ v, Q v = 0 := by
  have hz (z : H × K) : P z.1 + Q z.2 = 0 :=
    dense.induction_on (p := fun z => P z.1 + Q z.2 = 0) z
      (isClosed_eq ((hp.comp continuous_fst).add (hq.comp continuous_snd)) continuous_const) hs
  exact ⟨fun u => by simpa only [hq0, add_zero] using hz (u,k),
         fun v => by simpa only [hp0, zero_add] using hz (h,v)⟩


variable [MeasurableSpace E] [FiniteDimensional ℝ E]
  [CompleteSpace A] [FiniteDimensional ℝ A]
  {n : ℕ} {μ : Measure E} [IsFiniteMeasure μ] {a : E}
  {X : E →L[ℝ] A} {F : E → A}

/-- First-term rigidity up to the final geometric step. The range and
regularity hypotheses are explicit so that a future realization can supply
them from a concrete Hardy projection. -/
theorem dense_first_term_constant (hn : 1 < n) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (e : Module.Basis (Fin (n+1)) ℝ E) (frame : Frame e X) (P : Pairing X e)
    (supp : WallSupport Ω μ) (rep : Reproduces Ω μ a e X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD e (X ∘ e) F x = 0)
    (T : HardyExtension H Ω e A) (dense : DenseRange data)
    (unit : ∃ h, Set.EqOn (T.ext h) (fun _ => 1) Ω)
    (linear : ∀ j : Fin n, ∃ h, Set.EqOn (T.ext h) (linearTest e (para e X) j) Ω)
    (kernel : ∃ h, Set.EqOn (T.ext h) F Ω)
    (hu : ∀ x ∈ Ω, ContDiffAt ℝ 2 U x)
    (test : ∀ j x, x ∈ Ω → lap e (fun y => U y * T.ext (data j) y) x = 0)
    (trace : UnitTrace Ω μ U F) :
    (∀ x ∈ closure Ω, F x = F a) ∧ μ.real Set.univ • F a = 1 := by
  have pass (p : E → A) (hp : ∃ h, Set.EqOn (T.ext h) p Ω) (x) (hx : x ∈ Ω) :
      lap e (fun y => U y * p y) x = 0 := by
    obtain ⟨h, he⟩ := hp
    have heq : (fun y => U y * p y) =ᶠ[𝓝 x] fun y => U y * T.ext h y :=
      eventually_of_mem (ho.mem_nhds hx) fun y hy =>
        congrArg (fun z => U y * z) (he hy).symm
    exact (lap_congr heq).trans (dense_products T dense (hu x hx) hx (fun j => test j x hx) h)
  refine first_term_constant hn ho hc hk ha e frame P supp rep hf hF hu ?_
    (fun x hx j => pass _ (linear j) x hx) (pass _ kernel) trace
  simpa only [mul_one] using pass (fun _ => 1) unit

end Szego
