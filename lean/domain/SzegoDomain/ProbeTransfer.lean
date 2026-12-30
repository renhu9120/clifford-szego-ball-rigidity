import SzegoDomain.InnerReproduction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

section
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]
  {b : Fin d → E} {X : E →L[ℝ] A} {a x : E} {U : E → A}

def testValue (b : Fin d → E) (X : E →L[ℝ] A) (a : E) (U : E → A) (x : E) (z : A) :=
  ((d:ℝ)-2) • (z * U x) + X (x-a) * ∑ i, X (b i) * (z * pd (b i) U x)

lemma test_expand {ι : Type*} [Fintype ι] (e : ι → A) (l : ι → A →L[ℝ] ℝ)
    (hr : ∀ z, ∑ k, l k z • e k = z) (hu : DifferentiableAt ℝ U x) (z : A) :
    testValue b X a U x z = ∑ k, probe b X a (fun y => l k (U y)) x * z * e k := by
  have h := differentiableAt_const (𝕜 := ℝ) (x := x) z
  have h0 : leftD b (X ∘ b) (fun _ => z) x = 0 := by simp [leftD,pd]
  have he := probe_sum e l hr h hu h0 a
  rw [integrand,dirac_prod h hu h0] at he
  exact he.symm

lemma test_inverse {Ω : Set E} (ho : IsOpen Ω) {F : E → A} (hx : x ∈ Ω)
    (hf : DifferentiableAt ℝ F x) (hl : leftD b (X ∘ b) F x = 0)
    (hu : DifferentiableAt ℝ U x) (hi : ∀ y ∈ Ω, F y * U y = 1) :
    testValue b X a U x (F x) = ((d:ℝ)-2) • (1 : A) := by
  have he : (fun y => F y * U y) =ᶠ[𝓝 x] fun _ => 1 :=
    eventually_of_mem (ho.mem_nhds hx) hi
  have hz : leftD b (X ∘ b) (fun y => F y * U y) x = 0 := by
    unfold leftD pd
    rw [he.fderiv_eq]
    simp
  rw [testValue,← dirac_prod hf hu hl,hi x hx,hz,mul_zero,add_zero]

lemma test_sub (b : Fin d → E) (X : E →L[ℝ] A) (a : E) (U : E → A) (x : E) (u v : A) :
    testValue b X a U x u - testValue b X a U x v = testValue b X a U x (u-v) := by
  simp only [testValue,sub_mul,mul_sub,smul_sub,Finset.sum_sub_distrib]
  abel

variable [MeasurableSpace E] [CompleteSpace A] [FiniteDimensional ℝ A]

theorem integrate_test {μ : Measure E} {Ω : Set E} {W : E → A} (fr : Szego.Frame b X)
    (wall : ∀ᵐ x ∂μ, x ∈ closure Ω) (rep : Reproduces Ω μ a b X W) (hs : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 U x)
    (hh : ∀ x ∈ Ω, lap b U x = 0) :
    Integrable (fun x => testValue b X a U x (W x)) μ ∧
    (∫ x, testValue b X a U x (W x) ∂μ) = ((d:ℝ)-2) • U a := by
  let e := Module.finBasis ℝ A
  let l := fun j => (e.coord j).toContinuousLinearMap
  have hr (z : A) : ∑ j, l j z • e j = z := e.sum_repr z
  let g := fun j => probe b X a (fun y => l j (U y))
  have H (j) : Integrable (fun x => g j x * W x) μ ∧
      (∫ x, g j x * W x ∂μ) = g j a := by
    refine rep _ (fun x hx => probeDiff ((l j).contDiff.contDiffAt.comp x (hs x hx)) a b X) ?_
    intro x hx
    have h := hs x (subset_closure hx)
    apply probe_monogenic fr ((l j).contDiff.contDiffAt.comp x h)
    change lap b (fun y => l j (U y)) x = 0
    rw [linear_lap (l j) h,hh x hx,map_zero]
  have step (j) : (∫ x, g j x * W x * e j ∂μ) = g j a * e j :=
    ((ContinuousLinearMap.mul ℝ A).flip (e j) |>.integral_comp_comm (H j).1).trans
      (congrArg (fun z => z * e j) (H j).2)
  have he : (fun x => testValue b X a U x (W x)) =ᶠ[ae μ]
      fun x => ∑ j, g j x * W x * e j := by
    filter_upwards [wall] with x hx
    exact test_expand e l hr ((hs x hx).differentiableAt (by norm_num)) (W x)
  refine ⟨(integrable_finsetSum _ (fun j _ => (H j).1.mul_const (e j))).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun j _ => (H j).1.mul_const (e j))]
  simp only [step,g,probe_at,smul_mul_assoc,one_mul,← Finset.smul_sum,hr]

end

end KS
end Szego.Geometry
