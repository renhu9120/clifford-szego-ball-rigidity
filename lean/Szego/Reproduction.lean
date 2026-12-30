import Szego.Calculus

/-! §3. The reproducing property is an explicit input.
All integrals below are Bochner integrals. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace Szego

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {b : Fin d → E} {X : E →L[ℝ] A} {a x : E} {U F : E → A}

lemma linear_pd (l : A →L[ℝ] ℝ) (h : DifferentiableAt ℝ U x) (v : E) :
    pd v (fun y => l (U y)) x = l (pd v U x) := by
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) (l.hasFDerivAt.comp x h.hasFDerivAt).fderiv

lemma linear_lap (l : A →L[ℝ] ℝ) (h : ContDiffAt ℝ 2 U x) :
    lap b (fun y => l (U y)) x = l (lap b U x) := by
  have hs : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ U y :=
    (h.eventually (by norm_num)).mono
      fun _ hy => hy.differentiableAt (by norm_num)
  unfold lap
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : pd (b i) (fun y => l (U y)) =ᶠ[𝓝 x] fun y => l (pd (b i) U y) :=
    hs.mono fun _ hy => linear_pd l hy _
  exact (congrArg (fun L : E →L[ℝ] ℝ => L (b i)) he.fderiv_eq).trans
    (linear_pd l (pd_differentiable h _) _)

/-- The integrand on the right of the first-order identity. -/
def integrand (b : Fin d → E) (X : E →L[ℝ] A) (a : E) (F U : E → A) (x : E) :=
  ((d : ℝ) - 2) • (F x * U x) + X (x-a) * leftD b (X ∘ b) (fun y => F y * U y) x

lemma dirac_prod (hf : DifferentiableAt ℝ F x) (hu : DifferentiableAt ℝ U x)
    (hF : leftD b (X ∘ b) F x = 0) :
    leftD b (X ∘ b) (fun y => F y * U y) x =
      ∑ i, X (b i) * (F x * pd (b i) U x) := by
  unfold leftD at *
  simp only [pd_mul hf hu, Function.comp_apply, mul_add, sum_add_distrib] at *
  apply (show ∀ a b : A, a = 0 → a + b = b from fun a b h => by rw [h, zero_add])
  simpa only [sum_mul, mul_assoc, zero_mul] using congrArg (fun z => z * U x) hF

lemma probe_sum {ι : Type*} [Fintype ι] (e : ι → A) (l : ι → A →L[ℝ] ℝ)
    (hr : ∀ z, ∑ k, l k z • e k = z) (hf : DifferentiableAt ℝ F x)
    (hu : DifferentiableAt ℝ U x) (hF : leftD b (X ∘ b) F x = 0) (a : E) :
    ∑ k, probe b X a (fun y => l k (U y)) x * F x * e k = integrand b X a F U x := by
  unfold integrand probe
  rw [dirac_prod hf hu hF]
  simp only [linear_pd _ hu, add_mul, sum_mul, smul_mul_assoc, one_mul, sum_add_distrib]
  congr 1
  · simpa only [mul_sum, mul_smul_comm, smul_sum] using
      congrArg (fun z => ((d : ℝ) - 2) • (F x * z)) (hr (U x))
  · rw [sum_comm]
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simpa only [mul_sum, mul_smul_comm, mul_assoc] using
      congrArg (fun z => X (x-a) * (X (b i) * (F x * z))) (hr (pd (b i) U x))

variable [MeasurableSpace E]

/-- Right-adjoint reproduction against C¹ monogenic tests, for a measure on the boundary.
No conclusion about inverse kernels occurs in this definition. -/
def Reproduces (Ω : Set E) (μ : Measure E) (a : E) (b : Fin d → E)
    (X : E →L[ℝ] A) (F : E → A) : Prop :=
  ∀ g : E → A, (∀ x ∈ closure Ω, ContDiffAt ℝ 1 g x) →
    (∀ x ∈ Ω, rightD b (X ∘ b) g x = 0) →
    Integrable (fun x => g x * F x) μ ∧ (∫ x, g x * F x ∂μ) = g a

variable [FiniteDimensional ℝ A] [CompleteSpace A] {Ω : Set E} {μ : Measure E}

/-- Theorem 3.2 for fields with a C² extension at each point of the closure. -/
theorem first_order (frame : Frame b X) (wall : ∀ᵐ x ∂μ, x ∈ closure Ω)
    (rep : Reproduces Ω μ a b X F)
    (hf : ∀ x ∈ closure Ω, DifferentiableAt ℝ F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 U x)
    (harm : ∀ x ∈ Ω, lap b U x = 0) :
    (∫ x, integrand b X a F U x ∂μ) = ((d : ℝ) - 2) • U a := by
  let e := Module.finBasis ℝ A
  let l := fun k => (e.coord k).toContinuousLinearMap
  have hr (z : A) : ∑ k, l k z • e k = z := e.sum_repr z
  let g := fun k => probe b X a (fun y => l k (U y))
  have H (k) : Integrable (fun x => g k x * F x) μ ∧
      (∫ x, g k x * F x ∂μ) = g k a := by
    apply rep
    · intro x hx
      exact probeDiff ((l k).contDiff.contDiffAt.comp x (hu x hx)) a b X
    · intro x hx
      have h := hu x (subset_closure hx)
      apply probe_monogenic frame ((l k).contDiff.contDiffAt.comp x h)
      change lap b (fun y => l k (U y)) x = 0
      rw [linear_lap (l k) h, harm x hx, map_zero]
  have step (k) : (∫ x, g k x * F x * e k ∂μ) = g k a * e k :=
    ((ContinuousLinearMap.mul ℝ A).flip (e k) |>.integral_comp_comm (H k).1).trans
      (congrArg (fun z => z * e k) (H k).2)
  calc
    _ = ∫ x, ∑ k, g k x * F x * e k ∂μ := integral_congr_ae
      (wall.mono fun x hx => (probe_sum e l hr (hf x hx)
        ((hu x hx).differentiableAt (by norm_num)) (hF x hx) a).symm)
    _ = ∑ k, g k a * e k := by
      first
      | rw [integral_finset_sum _ (fun k _ => (H k).1.mul_const (e k))]
      | rw [integral_finsetSum _ (fun k _ => (H k).1.mul_const (e k))]
      exact sum_congr rfl fun k _ => step k
    _ = _ := by simp only [g, probe_at, smul_mul_assoc, one_mul, ← smul_sum, hr]

end Szego
