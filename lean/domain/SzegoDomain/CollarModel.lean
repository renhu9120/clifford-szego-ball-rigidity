import SzegoDomain.ScaledEvaluation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}
variable {p y : Space d} {r t : ℝ}

def normalize (D : SmoothDomain d) (p : V) :=
  (-sphereArea d) • (ContinuousLinearMap.mul ℝ (Ops d)).flip (normalMatrix D p)

lemma normal_sq (D : SmoothDomain d) (hp : p ∈ D.boundary) :
    normalMatrix D p * normalMatrix D p = 1 := by
  rw [normalMatrix,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hp,one_pow,one_smul]

lemma normalize_mirror (D : SmoothDomain d) (hd : 0 < d) (hp : p ∈ D.boundary) (t : ℝ) :
    normalize D p ∘ mirror D p t = cauchy (coords d) d (offset D t p) := by
  funext y
  change (-sphereArea d) • (mirror D p t y * normalMatrix D p) = _
  rw [mirror,smul_mul_assoc,mul_assoc,normal_sq D hp,mul_one,smul_smul,neg_mul_neg,
    mul_inv_cancel₀ (sphereArea_pos hd).ne',one_smul]

lemma normalize_error (D : SmoothDomain d) (hp : p ∈ D.boundary)
    (u v : Ops d) (t : ℝ) :
    ‖t • normalize D p u - t • normalize D p v‖ ≤
      ‖t • sphereArea d • (u-v)‖ * ‖coords d‖ := by
  have he (w z : Ops d) : t • w - t • z = t • (w-z) := by ext b i; simp [mul_sub]
  rw [he,← map_sub]
  change ‖t • (-sphereArea d) • ((u-v)*normalMatrix D p)‖ ≤ _
  have hn : ‖normalMatrix D p‖ ≤ ‖coords d‖ := by
    have h := (coords d).le_opNorm (D.normal p)
    rwa [D.norm_normal_of_mem_boundary hp,mul_one] at h
  rw [norm_smul,norm_smul,norm_neg,norm_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
    (norm_nonneg (sphereArea d))) (norm_nonneg t)).trans_eq ?_
  ring

lemma reflected_length (s : Rolling D.inner D.normal r) (h : Near D a p) :
    ‖a-offset D ‖a-p‖ p‖ = 2*‖a-p‖ := by
  have he : a-offset D ‖a-p‖ p = (2:ℝ) • (a-p) := by
    unfold offset
    rw [← sub_sub,two_smul,show ‖a-p‖ • D.normal p = -(a-p) from (neg_eq_iff_eq_neg.mpr (near_direction s h)).symm]
    abel
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num)]

lemma jet_error (hd : 2 ≤ d) (ha : a ∈ D.inner) (h : Near D a p)
    (s : Rolling D.inner D.normal r) (hr : ‖a-p‖ < r)
    (u : traceSpace D (coords d))
    (he : EqOn (hardyField D (coords d) u)
      (fun y => szegoKernel D ha y - mirror D p ‖a-p‖ y) D.inner)
    (i : Fin d) :
    jet (hardyField D (coords d) u) a i =
      jet (szegoKernel D ha) a i - jet (mirror D p ‖a-p‖) a i := by
  have hn : a ≠ offset D ‖a-p‖ p := fun e =>
    offset_outside s h.pos hr h.2.1 (e ▸ subset_closure ha)
  have hF := (szego_interior D (by omega) ha ha).1.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (mirror D p ‖a-p‖) a :=
    (((cauchy_deriv (by omega : 0 < d) hn (coords d)).1.mul_const
      (normalMatrix D p)).const_smul (- (sphereArea d)⁻¹))
  have hh : hardyField D (coords d) u =ᶠ[𝓝 a] fun y =>
      szegoKernel D ha y - mirror D p ‖a-p‖ y :=
    eventually_of_mem (D.isOpen_inner.mem_nhds ha) fun _ hy => he hy
  exact DFunLike.congr_fun (hh.fderiv_eq.trans
    (hF.hasFDerivAt.fun_sub hG.hasFDerivAt).fderiv) (axes d i)

end Szego.Geometry.Pole
