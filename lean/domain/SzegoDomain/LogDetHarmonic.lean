import SzegoDomain.DetDifferential

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

def logDet (F : V → Ops d) (x : V) := Real.log (F x).det

lemma logDet_smooth {F : V → Ops d} {x : V} {w : Ops d} (hw : w * F x = 1)
    (hf : ContDiffAt ℝ 2 F x) : ContDiffAt ℝ 2 (logDet F) x := by
  have he : w.det * (F x).det = 1 := by
    rw [← det_multiply,hw]
    exact map_one (LinearMap.det (A := ℝ) (M := Spin d))
  exact (((smooth_det d).contDiffAt.of_le (by simp)).comp x hf).log
    (right_ne_zero_of_mul_eq_one he)

lemma logDet_pd {F : V → Ops d} {x : V} {w : Ops d} (hw : w * F x = 1)
    (hf : ContDiffAt ℝ 2 F x) (v : V) :
    pd v (logDet F) x = matrixTrace d (w * pd v F x) := by
  let γ : ℝ → V := fun t => x + t • v
  have hg : HasDerivAt γ v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have he : γ 0 = x := by simp [γ]
  have hd := (hf.differentiableAt (by norm_num)).hasFDerivAt
  have hl := ((logDet_smooth hw hf).differentiableAt (by norm_num)).hasFDerivAt
  rw [← he] at hd hl hw
  have hi := log_det_deriv (hd.comp_hasDerivAt 0 hg) hw
  have h := (hl.comp_hasDerivAt 0 hg).unique hi
  simpa only [he,pd] using h

lemma mixed_zero {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {F U : V → A} {x : V}
    (hf : solvesLaplace F x) (hu : solvesLaplace U x)
    (he : ∀ᶠ y in 𝓝 x, U y * F y = 1) :
    (∑ i, pd (axes d i) U x * pd (axes d i) F x) = 0 := by
  have hi : (fun y => U y * F y) =ᶠ[𝓝 x] (fun _ => 1) := he
  have hl : lap (axes d) (fun y => U y * F y) x = 0 := by
    rw [lap_congr hi]
    unfold lap pd
    simp
  rw [lap_mul hu.1 hf.1,hu.2,hf.2,zero_mul,mul_zero,zero_add,zero_add] at hl
  exact (smul_eq_zero.mp hl).resolve_left (by norm_num)

theorem logDet_harmonic {F U : V → Ops d} {x : V}
    (hf : solvesLaplace F x) (hu : solvesLaplace U x)
    (he : ∀ᶠ y in 𝓝 x, U y * F y = 1) :
    solvesLaplace (logDet F) x := by
  refine ⟨logDet_smooth he.self_of_nhds hf.1,?_⟩
  have hi (v : V) : pd v (pd v (logDet F)) x =
      matrixTrace d (pd v U x * pd v F x + U x * pd v (pd v F) x) := by
    have hp : pd v (logDet F) =ᶠ[𝓝 x] matrixTrace d ∘ (fun y => U y * pd v F y) := by
      filter_upwards [hf.1.eventually (by simp),he] with y hy h
      exact logDet_pd h hy v
    have h1 := hu.1.differentiableAt (by norm_num)
    have h2 := pd_differentiable hf.1 v
    rw [← pd_mul h1 h2]
    rw [pd,hp.fderiv_eq]
    exact DFunLike.congr_fun ((matrixTrace d).hasFDerivAt.comp x
      (h1.mul h2).hasFDerivAt).fderiv v
  unfold lap
  simp_rw [hi]
  rw [← map_sum,Finset.sum_add_distrib,mixed_zero hf hu he,← Finset.mul_sum]
  change matrixTrace d (0 + U x * lap (axes d) F x) = 0
  rw [hf.2,mul_zero,add_zero,map_zero]

end KS
namespace Para
open KS
variable {n : ℕ}

theorem interior_log_harmonic (D : SmoothDomain (n+1)) {a : Space (n+1)} {ha : a ∈ D.inner}
    (hi : InteriorInverse D ha) {x : Space (n+1)} (hx : x ∈ D.inner) :
    solvesLaplace (logDet (szegoKernel D ha)) x := by
  have hunit (y) (hy : y ∈ D.inner) : IsUnit (szegoKernel D ha y) := by
    rw [← encode_kernel D ha hy]
    exact (encode_unit_iff _).mpr (hi.2.1 y hy)
  have hf : ContDiffAt ℝ 2 (szegoKernel D ha) x :=
    (szego_interior D (by omega) ha hx).1.of_le (by simp)
  have hl := harmonic_of_left D.isOpen_inner (axes_frame (n+1))
    (F := szegoKernel D ha) (fun _ hy => (szego_interior D (by omega) ha hy).2) hx hf
  have hu := lap_inverse_transfer D ha hi.2.1 hx (hi.2.2.1 x hx).2
  exact logDet_harmonic (U := Ring.inverse ∘ szegoKernel D ha) ⟨hf,hl⟩
    ⟨inverse_smooth D ha hx (hunit x hx),hu⟩
    (eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => Ring.inverse_mul_cancel _ (hunit y hy))

end Para
end Szego.Geometry
