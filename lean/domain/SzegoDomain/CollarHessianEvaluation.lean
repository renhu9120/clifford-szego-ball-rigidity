import SzegoDomain.CollarHessianBound

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

lemma second_eval (D : SmoothDomain d) (hd : 0 < d) (u : traceSpace D (coords d))
    (ha : a ∈ D.inner) (v w : V) :
    sphereArea d • pd w (pd v (hardyField D (coords d) u)) a =
      ∫ y, secondKernel v w (a,y) * (normalMatrix D y * u.val y) ∂D.surfaceMeasure := by
  classical
  let f (y : V) := normalWeight D (coords d) y * u.val y
  let g := D.boundary.indicator f
  let W : Set (V × V) := {p | p.1 ≠ p.2}
  have ho : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  have hk : ContDiffOn ℝ ∞ (firstKernel v) W :=
    fun _ h => (firstKernel_reg _ h).contDiffWithinAt
  have hs := D.isCompact_boundary
  have hf : Integrable f D.surfaceMeasure := layer_weight_integrable D (coords d) u.val
  have hw : Integrable g D.surfaceMeasure := hf.indicator hs.measurableSet
  have hn : ∀ y ∉ D.boundary, g y = 0 := fun _ hy => indicator_of_notMem hy _
  have hu (x) (hx : x ∈ D.inner) (y) (hy : y ∈ D.boundary) : (x,y) ∈ W := by
    intro e
    have h : x = y := e
    exact (show D.ρ x < 0 from hx).ne (h.symm ▸ (show D.ρ y = 0 from hy))
  let B := ContinuousLinearMap.mul ℝ (Ops d)
  have he : pd v (hardyField D (coords d) u) =ᶠ[𝓝 a]
      fun x => ∫ y, B (firstKernel v (x,y)) (g y) ∂D.surfaceMeasure := by
    filter_upwards [D.isOpen_inner.mem_nhds ha] with x hx
    rw [hardyField,cauchyExtension,layer_pd D _ hf hx]
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [show g y = f y from indicator_of_mem hy f]
    rfl
  rw [pd,he.fderiv_eq,fderiv_integral_clm_apply_apply ho hk hs hw hn B D.isOpen_inner hu ha w,
    ← integral_smul]
  apply integral_congr_ae
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [show g y = f y from indicator_of_mem hy f]
  change sphereArea d • (secondKernel v w (a,y) * (normalWeight D (coords d) y * u.val y)) = _
  rw [normalWeight,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ (sphereArea_pos hd).ne']
  rfl

lemma hessian_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X}
    (hf : ContDiffAt ℝ 2 f x) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ v w : X, ‖v‖ = 1 → ‖w‖ = 1 → ‖pd w (pd v f) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ M := by
  have hh : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hm
    intro w hw
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hm
    intro v hv
    let L := ContinuousLinearMap.apply ℝ Y v
    have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)).differentiableAt one_ne_zero
    have hu : pd w (pd v f) x = fderiv ℝ (fderiv ℝ f) x w v :=
      DFunLike.congr_fun (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv w
    rw [← hu];exact he v w hv hw
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map,
    norm_iteratedFDeriv_one]
  exact hh


end Szego.Geometry.Pole
