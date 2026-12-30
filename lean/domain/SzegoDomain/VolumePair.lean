import SzegoDomain.InteriorCollar

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}

lemma green_right {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (X : V →L[ℝ] A) {g f : V → A} {y : V}
    (hg : ContDiffAt ℝ 1 g y) (hf : ContDiffAt ℝ 1 f y)
    (hr : rightD (axes d) (X ∘ axes d) g y = 0)
 :
    ballDiv (greenForm X g f) y = g y * leftD (axes d) (X ∘ axes d) f y := by
  have h (v : V) : fderiv ℝ (greenForm X g f) y v v =
      pd v g y * X v * f y + g y * (X v * pd v f y) := by
    have hv := (ContinuousLinearMap.apply ℝ A v).hasFDerivAt.comp y
      ((green_smooth X hg hf).differentiableAt (by simp)).hasFDerivAt
    have he : fderiv ℝ (greenForm X g f) y v v =
        pd v (fun t => g t * X v * f t) y :=
      (DFunLike.congr_fun hv.fderiv v).symm
    have h1 := hg.differentiableAt (by simp)
    rw [he,pd_mul (h1.mul_const _) (hf.differentiableAt (by simp)),
      pd_mul h1 (differentiableAt_const _),mul_assoc (g y) (X v) _]
    simp [pd]
  have he : ballDiv (greenForm X g f) y =
      rightD (axes d) (X ∘ axes d) g y * f y + g y * leftD (axes d) (X ∘ axes d) f y := by
    simp only [ballDiv,rightD,leftD,axes,EuclideanSpace.basisFun_apply,Function.comp_apply,
      h,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [he,hr,zero_mul,zero_add]

def wallDirac (D : SmoothDomain d) (B : V → Ops d) (z : V) :=
  ∑ i, coords d (axes d i) * fderivWithin ℝ B (closure D.inner) z (axes d i)

lemma SmoothTest.reg (h : SmoothTest D B) (hx : x ∈ D.inner) : ContDiffAt ℝ ∞ B x :=
  ContDiffOn.contDiffAt h (mem_of_superset (D.isOpen_inner.mem_nhds hx) subset_closure)

lemma wallDirac_eq (D : SmoothDomain d) (B : V → Ops d) (hx : x ∈ D.inner) :
    wallDirac D B x = leftD (axes d) (coords d ∘ axes d) B x := by
  unfold wallDirac
  rw [fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen_inner.mem_nhds hx) subset_closure)]
  rfl

lemma SmoothTest.dirac (h : SmoothTest D B) : SmoothTest D (wallDirac D B) := by
  have hs := ContDiffOn.fderivWithin h (unique_closure D)
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  unfold SmoothTest wallDirac
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_const.mul (hs.clm_apply contDiffOn_const)

def volumePair (P : SmoothDomain d) (g B : V → Ops d) (k : ℕ) :=
  ∫ y in P.inner, (P.ρ y)^k • (g y * B y)

def fluxPair (P : SmoothDomain d) (g B : V → Ops d) :=
  ∫ y, g y * (normalMatrix P y * B y) ∂P.surfaceMeasure

lemma volume_integrable (l : Level D P t) (hg : RightTest D g) (hb : SmoothTest D B) (k : ℕ) :
    IntegrableOn (fun y => P.ρ y ^ k • (g y * B y)) P.inner := by
  have h : ContinuousOn g (closure P.inner) := fun y hy =>
    (hg _ (l.inside hy)).1.continuousAt.continuousWithinAt
  have h' : ContinuousOn B (closure P.inner) := (ContDiffOn.continuousOn hb).mono
    (l.inside.trans subset_closure)
  have hc : ContinuousOn (fun y => P.ρ y ^ k • (g y * B y)) (closure P.inner) :=
    (P.continuous.pow k).continuousOn.smul (h.mul h')
  exact (hc.integrableOn_compact P.isCompact_closure_inner).mono_set subset_closure

lemma flux_integrable (l : Level D P t) (hg : RightTest D g) (hf : SmoothTest D F) :
    Integrable (fun y => g y * (normalMatrix P y * F y)) P.surfaceMeasure := by
  have hn : ContinuousOn (normalMatrix P) P.boundary :=
    (coords d).continuous.comp_continuousOn
      (P.continuousOn_normal.mono fun _ hy => P.gradient_ne_zero _ hy)
  have hs (y) (hy : y ∈ P.boundary) := l.inside (wall_closure P hy)
  have hc : ContinuousOn g P.boundary := fun y hy =>
    (hg _ (hs y hy)).1.continuousAt.continuousWithinAt
  exact P.integrable_of_continuousOn (hc.mul (hn.mul ((ContDiffOn.continuousOn hf).mono
    (fun _ hy => subset_closure (hs _ hy)))))

theorem flux_volume (l : Level D P t) (hg : RightTest D g) (hf : SmoothTest D F) :
    fluxPair P g F = volumePair P g (wallDirac D F) 0 := by
  let J := greenForm (coords d) g F
  let U := {y | ContDiffAt ℝ 1 J y}
  have hopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 1 J y from hy).eventually (by simp)
  have hs : ContDiffOn ℝ 1 J U := fun _ hy =>
    (show ContDiffAt ℝ 1 J _ from hy).contDiffWithinAt
  have hsub : {y | P.ρ y ≤ 0} ⊆ U := by
    rw [← P.closure_inner]
    exact fun y hy => green_smooth _ (hg y (l.inside hy)).1 ((hf.reg (l.inside hy)).of_le (by simp))
  unfold fluxPair
  simp_rw [← mul_assoc]
  change (∫ y, J y (P.normal y) ∂P.surfaceMeasure) = _
  rw [← integral_inner_ballDiv P hopen hsub hs]
  apply setIntegral_congr_fun P.isOpen_inner.measurableSet
  intro y hy
  have h := l.inside (subset_closure hy)
  simp only [pow_zero,one_smul,wallDirac_eq D F h]
  exact green_right _ (hg _ h).1 ((hf.reg h).of_le (by simp)) (hg _ h).2

end KS
end Szego.Geometry
