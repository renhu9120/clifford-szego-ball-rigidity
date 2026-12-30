import SzegoDomain.VolumePair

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

def gradAction (D : SmoothDomain d) (B : V → Ops d) (y : V) :=
  coords d (gradient D.ρ y) * B y

lemma SmoothTest.gradAction (hf : SmoothTest D F) : SmoothTest D (KS.gradAction D F) :=
  ((coords d).contDiff.comp D.contDiff_gradient).contDiffOn.mul hf

lemma scaled_dirac (l : Level D P t) (hf : SmoothTest D F) (k : ℕ) (hx : x ∈ D.inner) :
    wallDirac D (fun y => P.ρ y ^ (k+1) • F y) x =
      ((k:ℝ)+1) • (P.ρ x ^ k • gradAction D F x) +
        P.ρ x ^ (k+1) • wallDirac D F x := by
  have hp (v : V) : pd v (fun y => P.ρ y ^ (k+1)) x =
      ((k:ℝ)+1) * P.ρ x ^ k * ⟪gradient D.ρ x,v⟫ := by
    rw [pd,((P.differentiable x).hasFDerivAt.pow (k+1)).fderiv,smul_apply,
      Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,← inner_gradient_left,l.grad]
    push_cast
    rfl
  have he := expand_frame (axes d) (coords d) (gradient D.ρ x)
  have hs (i : Fin d) :
      coords d (axes d i) * pd (axes d i) (fun y => P.ρ y ^ (k+1) • F y) x =
      ((k:ℝ)+1) • (P.ρ x ^ k • ((⟪gradient D.ρ x,axes d i⟫ • coords d (axes d i)) * F x)) +
      P.ρ x ^ (k+1) • (coords d (axes d i) * pd (axes d i) F x) := by
    rw [pd_smul (show DifferentiableAt ℝ (fun y => P.ρ y^(k+1)) x from (P.differentiable x).pow _) ((hf.reg hx).differentiableAt (by simp)),hp,
      mul_add,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_smul,smul_smul,mul_assoc]
  rw [wallDirac_eq D _ hx,wallDirac_eq D _ hx,gradAction,← he]
  simp only [leftD,Function.comp_apply,hs,Finset.sum_add_distrib,Finset.sum_mul,Finset.smul_sum]

theorem weighted_stokes (l : Level D P t) (hg : RightTest D g)
    (hf : SmoothTest D F) (k : ℕ) :
    ((k:ℝ)+1) • volumePair P g (gradAction D F) k =
      -volumePair P g (wallDirac D F) (k+1) := by
  let A := fun y => P.ρ y ^ (k+1) • F y
  have hs : SmoothTest D A := (P.contDiff.pow (k+1)).contDiffOn.smul hf
  have hz : fluxPair P g A = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [P.ae_mem_boundary] with y hy
    simp [A,show P.ρ y = 0 from hy]
  rw [flux_volume l hg hs] at hz
  rw [eq_neg_iff_add_eq_zero,← hz]
  unfold volumePair
  have hI : Integrable (fun y => ((k:ℝ)+1) • P.ρ y ^ k • (g y * gradAction D F y))
      (volume.restrict P.inner) := (volume_integrable l hg hf.gradAction k).integrable.smul ((k:ℝ)+1)
  rw [← integral_smul,← integral_add hI (volume_integrable l hg hf.dirac _)]
  apply setIntegral_congr_fun P.isOpen_inner.measurableSet
  intro y hy
  simp only [A,pow_zero,one_smul,scaled_dirac l hf k (l.inside (subset_closure hy)),mul_add,mul_smul_comm]

end KS
end Szego.Geometry
