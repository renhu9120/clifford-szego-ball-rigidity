import Szego.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-! §4. The harmonic multiplier is affine when tested on
the constant and the coordinate monogenic polynomials. -/
noncomputable section
open Finset Filter
open scoped Topology
namespace Szego

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {b : Fin d → E} {x : E} {U : E → A}

lemma lap_mul_linear (h : ContDiffAt ℝ 2 U x) (p : E →L[ℝ] A) :
    lap b (fun y => U y * p y) x =
      lap b U x * p x + (2 : ℝ) • ∑ i, pd (b i) U x * p (b i) := by
  have hh := h.differentiableAt (by norm_num)
  unfold lap
  rw [sum_mul, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : pd (b i) (fun y => U y * p y) =ᶠ[𝓝 x]
      fun y => pd (b i) U y * p y + U y * p (b i) := by
    filter_upwards [h.eventually (by norm_num)] with y hy
    rw [pd_mul (hy.differentiableAt (by norm_num)) p.differentiableAt]
    simp [pd]
  have d1 := pd_differentiable h (b i)
  have ha := (d1.hasFDerivAt.fun_mul' p.hasFDerivAt).fun_add
    (hh.hasFDerivAt.mul_const' (p (b i)))
  change fderiv ℝ (pd (b i) (fun y => U y * p y)) x (b i) = _
  rw [he.fderiv_eq, ha.fderiv]
  simp [pd, two_smul, add_assoc, add_comm]

variable {n : ℕ} [FiniteDimensional ℝ E]
  (e : Module.Basis (Fin (n+1)) ℝ E) (X : E →L[ℝ] A)

/-- The linear test x_j - x_0 e_j in the paravector convention. -/
def linearTest (j : Fin n) : E →L[ℝ] A :=
  (e.coord j.succ).toContinuousLinearMap.smulRight 1 -
  (e.coord 0).toContinuousLinearMap.smulRight (X (e j.succ))

lemma linearTest_axis (j : Fin n) (i : Fin (n+1)) :
    linearTest e X j (e i) = (if i = j.succ then 1 else 0) -
      (if i = 0 then X (e j.succ) else 0) := by
  simp [linearTest, Module.Basis.coord_apply, Finsupp.single_apply, ite_smul]

theorem linearTest_left (hx : X (e 0) = 1) (j : Fin n) (x : E) :
    leftD e (X ∘ e) (linearTest e X j) x = 0 := by
  simp [leftD, pd, linearTest_axis, mul_sub, mul_ite, sum_sub_distrib, hx]

theorem multiplier_equation (hu : ContDiffAt ℝ 2 U x) (h0 : lap e U x = 0)
    (ht : ∀ j, lap e (fun y => U y * linearTest e X j y) x = 0) (j : Fin n) :
    pd (e j.succ) U x = pd (e 0) U x * X (e j.succ) := by
  have h := ht j
  rw [lap_mul_linear hu, h0, zero_mul, zero_add] at h
  have t := (smul_eq_zero.mp h).resolve_left (by norm_num)
  simpa [linearTest_axis, mul_sub, mul_ite, sum_sub_distrib, sub_eq_zero] using t


variable {Ω : Set E}

omit [FiniteDimensional ℝ E] in
lemma basis_zero {L : E →L[ℝ] A} (h : ∀ i, L (e i) = 0) : L = 0 := by
  ext z
  change L z = 0
  rw [← e.sum_repr z, map_sum]
  exact sum_eq_zero fun i _ => by rw [map_smul, h i, smul_zero]

lemma multiplier_flat (hn : 1 < n) (ho : IsOpen Ω)
    (sq : ∀ j : Fin n, X (e j.succ) * X (e j.succ) = -1)
    (hu : ∀ y ∈ Ω, ContDiffAt ℝ 2 U y)
    (h0 : ∀ y ∈ Ω, lap e U y = 0)
    (ht : ∀ y ∈ Ω, ∀ j, lap e (fun z => U z * linearTest e X j z) y = 0)
    (hx : x ∈ Ω) :
    fderiv ℝ (pd (e 0) U) x = 0 := by
  have hh := hu x hx
  have he (j : Fin n) (i : Fin (n+1)) :
      pd (e i) (pd (e j.succ) U) x = pd (e i) (pd (e 0) U) x * X (e j.succ) := by
    have hnbr : pd (e j.succ) U =ᶠ[𝓝 x] fun y => pd (e 0) U y * X (e j.succ) :=
      Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy =>
        multiplier_equation e X (hu y hy) (h0 y hy) (ht y hy) j
    have hd := ((pd_differentiable hh (e 0)).hasFDerivAt.mul_const' (X (e j.succ)))
    exact congrArg (fun L : E →L[ℝ] A => L (e i)) (hnbr.fderiv_eq.trans hd.fderiv)
  let T := pd (e 0) (pd (e 0) U) x
  have mix (j : Fin n) : pd (e j.succ) (pd (e 0) U) x = T * X (e j.succ) := by
    rw [pd_comm hh]; exact he j 0
  have diag (j : Fin n) : pd (e j.succ) (pd (e j.succ) U) x = -T := by
    rw [he j, mix, mul_assoc, sq, mul_neg_one]
  have hz := h0 x hx
  unfold lap at hz
  rw [Fin.sum_univ_succ] at hz
  simp only [diag, sum_const, card_univ, Fintype.card_fin] at hz
  have hT : T = 0 := by
    have eq : (1 - (n : ℝ)) • T = 0 := by
      rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul, sub_eq_add_neg]
      simpa only [smul_neg, T] using hz
    have hh' : (1 : ℝ) < n := by exact_mod_cast hn
    exact (smul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hh'.ne)
  apply basis_zero e
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hT
  · change pd (e j.succ) (pd (e 0) U) x = 0
    rw [mix, hT, zero_mul]


/-- Affineness of the left multiplier, from exactly the tests of Proposition 4.3. -/
theorem multiplier_affine (hn : 1 < n) (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (a : E) (ha : a ∈ Ω) (hx0 : X (e 0) = 1)
    (sq : ∀ j : Fin n, X (e j.succ) * X (e j.succ) = -1)
    (hu : ∀ y ∈ Ω, ContDiffAt ℝ 2 U y)
    (h0 : ∀ y ∈ Ω, lap e U y = 0)
    (ht : ∀ y ∈ Ω, ∀ j, lap e (fun z => U z * linearTest e X j z) y = 0) :
    ∃ b c : A, ∀ y ∈ Ω, U y = b + c * X y := by
  let c := pd (e 0) U a
  have hp : ∀ y ∈ Ω, pd (e 0) U y = c := fun y hy =>
    ho.is_const_of_fderiv_eq_zero hc
      (fun x hx => (pd_differentiable (hu x hx) (e 0)).differentiableWithinAt)
      (fun _ hx => multiplier_flat e X hn ho sq hu h0 ht hx) hy ha
  let V := fun y => U y - c * X y
  have deriv (y) (hy : y ∈ Ω) : HasFDerivAt V (fderiv ℝ U y - c • X) y :=
    ((hu y hy).differentiableAt (by norm_num)).hasFDerivAt.fun_sub
      (X.hasFDerivAt.const_mul c)
  have hzero : Set.EqOn (fderiv ℝ V) 0 Ω := by
    intro y hy
    rw [(deriv y hy).fderiv]
    apply basis_zero e
    intro i
    change pd (e i) U y - c * X (e i) = 0
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hp y hy, hx0, mul_one, sub_self]
    · rw [multiplier_equation e X (hu y hy) (h0 y hy) (ht y hy), hp y hy, sub_self]
  exact ⟨V a, c, fun y hy => sub_eq_iff_eq_add.mp
    (ho.is_const_of_fderiv_eq_zero hc
      (fun x hx => (deriv x hx).differentiableAt.differentiableWithinAt) hzero hy ha)⟩

end Szego
