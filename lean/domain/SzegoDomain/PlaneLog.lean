import SzegoDomain.PlaneLogAlgebra

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Plane
open KS NT Covariance Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : SmoothDomain 2} {x : Space 2}
variable {f g : Space 2 → Cl 1} {side : Side}


lemma product_rule (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    leftD (axes 2) (gen 1) (fun y => f y * g y) x =
      leftD (axes 2) (gen 1) f x * g x + f x * leftD (axes 2) (gen 1) g x := by
  simp only [leftD,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_mul hf hg,mul_add,← mul_assoc,← mul_assoc (gen _ i) (f x),comm _ (f x),mul_assoc (f x)]

lemma mono_product (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : equation .left f x) (hh : equation .left g x) :
    equation .left (fun y => f y * g y) x := by
  change leftD (axes 2) (gen 1) f x = 0 at he
  change leftD (axes 2) (gen 1) g x = 0 at hh
  change leftD (axes 2) (gen 1) _ x = 0
  rw [product_rule hf hg,he,hh,zero_mul,mul_zero,add_zero]

lemma plane_inverse_smooth (hf : ContDiffAt ℝ 2 f x) (hu : IsUnit (f x)) :
    ContDiffAt ℝ 2 (Ring.inverse ∘ f) x := by
  have : CompleteSpace (Cl 1) := FiniteDimensional.completeSpace ℝ (Cl 1)
  have hs := contDiffAt_ringInverse ℝ (n := 2) hu.unit
  rw [hu.unit_spec] at hs
  exact hs.comp x hf

lemma mono_inverse (hf : ContDiffAt ℝ 2 f x) (he : equation .left f x)
    (hu : IsUnit (f x)) : equation .left (Ring.inverse ∘ f) x := by
  have : CompleteSpace (Cl 1) := FiniteDimensional.completeSpace ℝ (Cl 1)
  have hh : ∀ᶠ y in 𝓝 x, IsUnit (f y) := hf.continuousAt.eventually (Units.isOpen.mem_nhds hu)
  let U := Ring.inverse ∘ f
  have hp : (fun y => U y * f y) =ᶠ[𝓝 x] (fun _ => 1) :=
    hh.mono fun y hy => Ring.inverse_mul_cancel _ hy
  have hz : leftD (axes 2) (gen 1) (fun y => U y * f y) x = 0 := by
    unfold leftD pd
    rw [hp.fderiv_eq]
    simp
  change leftD (axes 2) (gen 1) f x = 0 at he
  have hi : DifferentiableAt ℝ U x :=
    (plane_inverse_smooth hf hu).differentiableAt (by norm_num)
  rw [product_rule hi (hf.differentiableAt (by norm_num)),he,mul_zero,add_zero] at hz
  exact hu.mul_left_inj.mp (hz.trans (zero_mul _).symm)

theorem log_modulus (hf : ∀ y ∈ Ω.inner, ContDiffAt ℝ 1 f y)
    (he : ∀ y ∈ Ω.inner, equation side f y) (hx : x ∈ Ω.inner)
    (hn : (modulus ∘ f) x ≠ 0) : solvesLaplace (Real.log ∘ (modulus ∘ f)) x := by
  have : CompleteSpace (Cl 1) := FiniteDimensional.completeSpace ℝ (Cl 1)
  have hu : IsUnit (f x) := unit_of_ne fun h => hn ((modulus_zero _).mpr h)
  have hv (y) (hy : y ∈ Ω.inner) : ContDiffAt ℝ 2 f y :=
    (Affine.local_smooth (by decide) hf he hy).of_le (by simp)
  have hh : ∀ᶠ y in 𝓝 x, IsUnit (f y) :=
    (hf _ hx).continuousAt.eventually (Units.isOpen.mem_nhds hu)
  have h1 : solvesLaplace f x := equation_harmonic side (hv x hx)
    (eventually_of_mem (Ω.isOpen_inner.mem_nhds hx) he)
  have h2 : solvesLaplace (Ring.inverse ∘ f) x := by
    refine equation_harmonic .left (plane_inverse_smooth (hv x hx) hu) ?_
    filter_upwards [hh,Ω.isOpen_inner.mem_nhds hx] with y hy hz
    exact mono_inverse (hv y hz) (to_left (he y hz)) hy
  have hlg : Real.log ∘ (modulus ∘ f) = logDet (encode 1 ∘ f) := by
    funext y
    exact Real.log_abs _
  rw [hlg]
  apply logDet_harmonic (solves_map (encode 1) h1) (solves_map (encode 1) h2)
  filter_upwards [hh] with y hy
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,← encode_mul,
    Ring.inverse_mul_cancel _ hy]
  exact map_one (represent 1)


end Szego.Geometry.Para.Plane
