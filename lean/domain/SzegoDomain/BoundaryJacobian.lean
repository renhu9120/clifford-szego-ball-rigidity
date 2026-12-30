import SzegoDomain.SpinChain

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

def normalCl (D : SmoothDomain (n+1)) (y : W) := regPara n (D.normal y)

lemma normalCl_unit (hx : x ∈ D.boundary) :
    normalCl D x * barMap n (normalCl D x) = 1 := by
  rw [normalCl,regPara_eq,barMap_eq]
  apply represent_injective n
  rw [map_mul,represent_conjugate,represent_para,map_one,paravector,
    transpose_mul,transpose_gamma,transpose_coord,mul_assoc,← mul_assoc (coords _ _),
    cliff_sq (axes_frame _),D.norm_normal_of_mem_boundary hx,one_pow,one_smul,one_mul,gamma_sq]

lemma boundary_flux (D : SmoothDomain (n+1)) {g : W → Cl n}
    (hg : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 g x)
    (hf : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 f x)
    (hr : ∀ x ∈ D.inner, equation .right g x) :
    (∫ x, g x * normalCl D x * f x ∂D.surfaceMeasure) =
      ∫ x in D.inner, g x * DL f x := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  let J := greenForm (regPara n) g f
  let U := {y | ContDiffAt ℝ 1 J y}
  have hopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 1 J y from hy).eventually (by simp)
  have hs : ContDiffOn ℝ 1 J U := fun _ hy =>
    (show ContDiffAt ℝ 1 J _ from hy).contDiffWithinAt
  have hsub : {y | D.ρ y ≤ 0} ⊆ U := by
    rw [← D.closure_inner]
    exact fun y hy => green_smooth _ (hg _ hy) (hf _ hy)
  change (∫ x, J x (D.normal x) ∂D.surfaceMeasure) = _
  rw [← integral_inner_ballDiv D hopen hsub hs]
  apply setIntegral_congr_fun D.isOpen_inner.measurableSet
  intro y hy
  have h : regPara n ∘ axes (n+1) = gen n := funext para_axis
  have hi : rightD (axes (n+1)) (regPara n ∘ axes (n+1)) g y = 0 := by rw [h];exact hr y hy
  unfold J
  rw [green_right _ (hg y (subset_closure hy)) (hf y (subset_closure hy)) hi,h]
  rfl

theorem normal_change (q : Weights C) (hf : ∀ x ∈ closure P.inner, ContDiffAt ℝ 1 f x) :
    (∫ y, (C.scale y)^n • (normalCl P (C.T y) * f (C.T y)) ∂D.surfaceMeasure) =
      ∫ x, normalCl P x * f x ∂P.surfaceMeasure := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hl (x) (hx : x ∈ closure D.inner) : ContDiffAt ℝ 1 (leftPull q f) x :=
    (q.regB _ hx).mul ((hf _ (C.onClosed hx)).comp _ (C.reg x hx))
  have he := boundary_flux D q.regA hl q.monoA
  have h1 := boundary_flux P (g := fun _ => 1) (fun _ _ => contDiffAt_const) hf
    (fun _ _ => by simp [equation,rightD,pd])
  simp only [one_mul] at h1
  rw [h1]
  refine Eq.trans (integral_congr_ae ?_) (he.trans ?_)
  · filter_upwards [D.ae_mem_boundary] with y hy
    rw [leftPull,← mul_assoc,normalCl,normalCl,q.spin _ (wall_closure D hy),C.normal hy,
      smul_mul_assoc]
  · have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume D.isOpen_inner.measurableSet
      (f := C.T) (f' := fderiv ℝ C.T)
      (fun x hx => ((C.reg x (subset_closure hx)).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt) C.bij.injOn (DL f)
    rw [C.bij.image_eq] at h2
    rw [h2]
    apply setIntegral_congr_fun D.isOpen_inner.measurableSet
    intro y hy
    have ht := subset_closure (C.bij.mapsTo hy)
    have hu := weight_switch (pow_pos (C.pos y (subset_closure hy)) n).ne'
      (q.normA y (subset_closure hy))
    dsimp only
    rw [left_chain q hy ((hf _ ht).differentiableAt one_ne_zero),mul_smul_comm,← mul_assoc,
      hu,smul_mul_assoc,one_mul,smul_smul,C.jac (subset_closure hy),pow_succ']

theorem boundary_change (q : Weights C) {g : W → ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ y, (C.scale y)^n * g (C.T y) ∂D.surfaceMeasure) =
      ∫ x, g x ∂P.surfaceMeasure := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  obtain ⟨a,ha⟩ := normal_factor P
  let f := fun x => g x • barMap n (regPara n (smoothNormal P a x))
  have hf : ContDiff ℝ 1 f := hg.smul ((barMap n).contDiff.comp
    ((regPara n).contDiff.comp (ha.smooth.of_le (by simp))))
  have h (x) (hx : x ∈ P.boundary) : normalCl P x * f x = g x • (1:Cl n) := by
    unfold f
    rw [ha.onWall hx,mul_smul_comm,← normalCl,normalCl_unit hx]
  have he : (∫ y, ((C.scale y)^n * g (C.T y)) • (1:Cl n) ∂D.surfaceMeasure) =
      ∫ x, g x • (1:Cl n) ∂P.surfaceMeasure := by
    refine Eq.trans (integral_congr_ae ?_)
      ((normal_change q (f := f) (fun _ _ => hf.contDiffAt)).trans
      (integral_congr_ae (P.ae_mem_boundary.mono h)))
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [h _ (C.wall hy),smul_smul]
  rw [integral_smul_const,integral_smul_const] at he
  exact (smul_left_injective ℝ (one_ne_zero : (1:Cl n) ≠ 0)) he

end Covariance
end Para
end Szego.Geometry
