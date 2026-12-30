import SzegoDomain.Boundary
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

abbrev WallLp (D : SmoothDomain d) (A : Type*) [NormedAddCommGroup A] :=
  Lp A 2 D.surfaceMeasure

omit [NormedAlgebra ℝ A] in
lemma wall_l2 (D : SmoothDomain d) {f : V → A} (hf : ContinuousOn f D.boundary) :
    MemLp f 2 D.surfaceMeasure := by
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (SmoothDomain.aestronglyMeasurable_of_continuousOn hf) C
    (D.ae_mem_boundary.mono fun y hy => hC y hy)

def normalWeight (D : SmoothDomain d) (X : V →L[ℝ] A) (y : V) :=
  (sphereArea d)⁻¹ • X (D.normal y)

lemma weight_cont (D : SmoothDomain d) (X : V →L[ℝ] A) :
    ContinuousOn (normalWeight D X) D.boundary :=
  continuousOn_const.smul (X.continuous.comp_continuousOn
    (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx))

variable [CompleteSpace A]

lemma continuous_pair (D : SmoothDomain d) {g : V → A} (hg : ContinuousOn g D.boundary) :
    Continuous (fun h : WallLp D A => ∫ y, g y * h y ∂D.surfaceMeasure) := by
  let k := (wall_l2 D hg).toLp g
  let T := (ContinuousLinearMap.mul ℝ A).lpPairing D.surfaceMeasure 2 2 k
  have eq (h : WallLp D A) : T h = ∫ y, g y * h y ∂D.surfaceMeasure := by
    unfold T
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(wall_l2 D hg).coeFn_toLp] with y hy
    rw [show k y = g y from hy]
    rfl
  exact T.continuous.congr eq

omit [CompleteSpace A] in
lemma layer_pd (D : SmoothDomain d) (X : V →L[ℝ] A)
    {F : V → A} (hf : Integrable F D.surfaceMeasure) {z : V} (hz : z ∈ D.inner) (v : V) :
    pd v (layer D X F) z =
      ∫ y, fderiv ℝ (kernelPair X) (z,y) (v,0) * F y ∂D.surfaceMeasure := by
  classical
  let w := D.boundary.indicator F
  let W : Set (V × V) := {p | p.1 ≠ p.2}
  have ho : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  have hk : ContDiffOn ℝ ∞ (kernelPair X) W :=
    fun _ h => (kernelPair_smooth X h).contDiffWithinAt
  have hs := D.isCompact_boundary
  have hw : Integrable w D.surfaceMeasure := hf.indicator hs.measurableSet
  have hn : ∀ y ∉ D.boundary, w y = 0 := fun _ hy => indicator_of_notMem hy _
  have hu (x) (hx : x ∈ D.inner) (y) (hy : y ∈ D.boundary) : (x,y) ∈ W := by
    intro e
    have h : x = y := e
    exact (show D.ρ x < 0 from hx).ne (h.symm ▸ (show D.ρ y = 0 from hy))
  let B := ContinuousLinearMap.mul ℝ A
  have eq : layer D X F = fun x => ∫ y, B (kernelPair X (x,y)) (w y) ∂D.surfaceMeasure := by
    funext x
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [show w y = F y from indicator_of_mem hy F]
    rfl
  rw [eq,pd,fderiv_integral_clm_apply_apply ho hk hs hw hn B D.isOpen_inner hu hz v]
  apply integral_congr_ae
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [show w y = F y from indicator_of_mem hy F]
  rfl

def cauchyExtension (D : SmoothDomain d) (X : V →L[ℝ] A) (h : WallLp D A) :=
  layer D X (fun y => normalWeight D X y * h y)

omit [CompleteSpace A] in
lemma layer_weight_integrable (D : SmoothDomain d) (X : V →L[ℝ] A) (h : WallLp D A) :
    Integrable (fun y => normalWeight D X y * h y) D.surfaceMeasure :=
  (wall_l2 D (weight_cont D X)).integrable_mul (Lp.memLp h)

lemma extension_regular (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X)
    (h : WallLp D A) {z : V} (hz : z ∈ D.inner) :
    ContDiffAt ℝ ∞ (cauchyExtension D X h) z ∧
    leftD (axes d) (X ∘ axes d) (cauchyExtension D X h) z = 0 :=
  layer_inner D hd fr (layer_weight_integrable D X h) hz

theorem extension_jet (D : SmoothDomain d) (X : V →L[ℝ] A) {z : V} (hz : z ∈ D.inner) (v : V) :
    Continuous (fun h : WallLp D A => cauchyExtension D X h z) ∧
    Continuous (fun h : WallLp D A => pd v (cauchyExtension D X h) z) := by
  have hn (y : V) (hy : y ∈ D.boundary) : z ≠ y :=
    fun h => (show D.ρ z < 0 from hz).ne (h.symm ▸ hy)
  have hk : ContinuousOn (cauchy X d z) D.boundary :=
    fun y hy => (cauchy_smooth X (hn y hy).symm).continuousAt.continuousWithinAt
  have hg : ContinuousOn (fun y => fderiv ℝ (kernelPair X) (z,y) (v,0)) D.boundary := by
    intro y hy
    have hs := (kernelPair_smooth X (p := (z,y)) (hn y hy)).continuousAt_fderiv (by simp)
    exact ((hs.comp (continuousAt_const.prodMk_nhds continuousAt_id)).clm_apply
      continuousAt_const).continuousWithinAt
  constructor
  · simp only [cauchyExtension,layer,← mul_assoc]
    exact continuous_pair D (g := fun y => cauchy X d z y * normalWeight D X y)
      (hk.mul (weight_cont D X))
  · have e (h : WallLp D A) := layer_pd D X (layer_weight_integrable D X h) hz v
    simp only [cauchyExtension,e,← mul_assoc]
    exact continuous_pair D (g := fun y => fderiv ℝ (kernelPair X) (z,y) (v,0) *
      normalWeight D X y) (hg.mul (weight_cont D X))

end Szego.Geometry
