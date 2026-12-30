import SzegoDomain.ReflectedChain

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

variable {r : ℝ} (h : flipTime n '' D.inner = P.inner)

def gradeEquiv (n : ℕ) : Cl n ≃L[ℝ] Cl n :=
  ContinuousLinearEquiv.equivOfInverse (grade n) (grade n) grade_twice grade_twice

include h

lemma flip_normal (hx : x ∈ D.boundary) :
    normalCl P (flipTime n x) = -grade n (normalCl D x) := by
  have he : flipTime n (D.normal x) = P.normal (flipTime n x) := (flipChart h).normal hx
  rw [normalCl,← he,flip_para]; rfl

lemma flip_flux (hf : ContDiff ℝ 1 f) :
    (∫ y, normalCl D y * reflected f y ∂D.surfaceMeasure) =
      -grade n (∫ y, normalCl P y * f y ∂P.surfaceMeasure) := by
  have ht : ContDiff ℝ 1 (reflected f) := (grade n).contDiff.comp
    (hf.comp (flipTime n).toContinuousLinearEquiv.contDiff)
  have H (Q : SmoothDomain (n+1)) {g : W → Cl n} (hg : ContDiff ℝ 1 g) :=
    boundary_flux Q (g := fun _ => 1) (fun _ _ => contDiffAt_const)
      (f := g) (fun _ _ => hg.contDiffAt) (fun _ _ => by simp [equation,rightD,pd])
  simp only [one_mul] at H
  rw [H D ht,H P hf]
  let C := flipChart h
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume D.isOpen_inner.measurableSet
    (f := C.T) (f' := fderiv ℝ C.T)
    (fun y hy => ((C.reg y (subset_closure hy)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt) C.bij.injOn (DL f)
  rw [C.bij.image_eq] at he
  rw [he]
  change _ = -(gradeEquiv n) (∫ y in D.inner, |(fderiv ℝ C.T y).det| • DL f (C.T y))
  rw [← ContinuousLinearEquiv.integral_comp_comm,← integral_neg]
  apply setIntegral_congr_fun D.isOpen_inner.measurableSet
  intro y hy
  dsimp only
  rw [C.jac (subset_closure hy),show C.scale y = 1 from rfl,one_pow,one_smul]
  exact (flip_chain h hy (hf.differentiable one_ne_zero _)).1

theorem flip_change {g : W → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ y, g (flipTime n y) ∂D.surfaceMeasure) = ∫ y, g y ∂P.surfaceMeasure := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  obtain ⟨a,ha⟩ := normal_factor P
  let f := fun y => g y • barMap n (regPara n (smoothNormal P a y))
  have hf : ContDiff ℝ 1 f := hg.smul ((barMap n).contDiff.comp
    ((regPara n).contDiff.comp (ha.smooth.of_le (by simp))))
  have he (y) (hy : y ∈ P.boundary) : normalCl P y * f y = g y • (1:Cl n) := by
    unfold f
    rw [ha.onWall hy,mul_smul_comm,← normalCl,normalCl_unit hy]
  have H := flip_flux h hf
  have ht : (∫ y, normalCl D y * reflected f y ∂D.surfaceMeasure) =
      ∫ y, g (flipTime n y) • (-1:Cl n) ∂D.surfaceMeasure := by
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    have hw := congrArg (grade n) (he _ ((flipChart h).wall hy))
    change grade n (normalCl P (flipTime n y) * f (flipTime n y)) =
      grade n (g (flipTime n y) • (1:Cl n)) at hw
    rw [flip_normal h hy,grade_mul,map_neg,grade_twice,neg_mul,map_smul _ _ (1:Cl n),grade_one] at hw
    rw [smul_neg,← hw,neg_neg]; rfl
  rw [ht,integral_congr_ae (P.ae_mem_boundary.mono he),integral_smul_const,
    integral_smul_const,map_smul,grade_one,smul_neg,neg_inj] at H
  exact (smul_left_injective ℝ (one_ne_zero : (1:Cl n) ≠ 0)) H

theorem flip_measure : MeasurePreserving (flipTime n) D.surfaceMeasure P.surfaceMeasure := by
  have hm := (flipTime n).continuous.measurable
  refine ⟨hm,?_⟩
  have he (g : W → ℝ) (hg : ContDiff ℝ 1 g) :
      (∫ y, g y ∂Measure.map (flipTime n) D.surfaceMeasure) = ∫ y, g y ∂P.surfaceMeasure := by
    rw [integral_map hm.aemeasurable hg.continuous.aestronglyMeasurable,flip_change h hg]
  ext s hs
  exact le_antisymm (compare_measure _ _ he hs)
    (compare_measure _ _ (fun g hg => (he g hg).symm) hs)


end Covariance
end Para
end Szego.Geometry
