import SzegoDomain.SzegoProjection

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def cauchyDatum (D : SmoothDomain d) (a y : V) :=
  normalWeight D (coords d) y * cauchy (coords d) d a y

lemma datum_l2 (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    MemLp (cauchyDatum D a) 2 D.surfaceMeasure := by
  have hc : ContinuousOn (cauchy (coords d) d a) D.boundary := by
    intro y hy
    have hn : y ≠ a := fun h => (show D.ρ a < 0 from ha).ne (h ▸ hy)
    exact (cauchy_smooth _ hn).continuousAt.continuousWithinAt
  exact wall_l2 D ((weight_cont D _).mul hc)

def datumLp (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) : OperatorWall D :=
  (datum_l2 D ha).toLp _

def szegoTrace (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) : traceSpace D (coords d) :=
  ⟨szegoProjection D (datumLp D ha),szego_mem D _⟩

def szegoKernel (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :=
  hardyField D (coords d) (szegoTrace D ha)

theorem szego_interior (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    {x : V} (hx : x ∈ D.inner) :
    ContDiffAt ℝ ∞ (szegoKernel D ha) x ∧
      leftD (axes d) (coords d ∘ axes d) (szegoKernel D ha) x = 0 :=
  extension_regular D hd (axes_frame d) (szegoTrace D ha).val hx

/-- The projected boundary class reproduces without any boundary
regularity or invertibility hypothesis on the kernel. -/
theorem szego_reproduces (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner) :
    Reproduces D.inner D.surfaceMeasure a (axes d) (coords d) (szegoTrace D ha).val := by
  intro g hg hr
  let f := datumLp D ha
  let k := szegoProjection D f
  have hs : D.boundary ⊆ closure D.inner := by
    rw [← D.frontier_inner];exact frontier_subset_closure
  have hm := wall_l2 D (f := g) (fun x hx => (hg x (hs hx)).continuousAt.continuousWithinAt)
  have hi (u : OperatorWall D) : Integrable (fun y => g y * u y) D.surfaceMeasure :=
    hm.integrable_mul (Lp.memLp u)
  refine ⟨hi k,?_⟩
  have eq : (fun y => g y * (f-k : OperatorWall D) y) =ᶠ[ae D.surfaceMeasure]
      fun y => g y * f y - g y * k y := by
    filter_upwards [Lp.coeFn_sub f k] with y hy
    rw [hy,Pi.sub_apply,mul_sub]
  have zero := szego_moment D f hg hr
  rw [integral_congr_ae eq,integral_sub (hi f) (hi k)] at zero
  refine (sub_eq_zero.mp zero).symm.trans ?_
  have hw : (fun y => g y * f y) =ᶠ[ae D.surfaceMeasure]
      fun y => (sphereArea d)⁻¹ •
        (g y * (coords d (D.normal y) * cauchy (coords d) d a y)) := by
    filter_upwards [(datum_l2 D ha).coeFn_toLp] with y hy
    rw [show f y = cauchyDatum D a y from hy,cauchyDatum,normalWeight,
        smul_mul_assoc,mul_smul_comm]
  rw [integral_congr_ae hw,integral_smul,cauchy_extends_right D hd (axes_frame d) ha hg hr,
    smul_smul,inv_mul_cancel₀ (sphereArea_pos hd).ne',one_smul]

/-- A regular representative must agree with the actual projection almost
everywhere on the wall. Its interior values are forced by its trace. -/
structure KernelRepresentative (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    (F : V → Ops d) : Prop where
  trace : ((szegoTrace D ha).val : V → Ops d) =ᶠ[ae D.surfaceMeasure] F
  smooth : ∀ x ∈ closure D.inner, ContDiffAt ℝ 2 F x
  mono : ∀ x ∈ D.inner, leftD (axes d) (coords d ∘ axes d) F x = 0

namespace KernelRepresentative
variable {D : SmoothDomain d} {a : Space d} {ha : a ∈ D.inner} {F : Space d → Ops d}
    (h : KernelRepresentative D ha F)
include h

theorem reproduces (hd : 0 < d) :
    Reproduces D.inner D.surfaceMeasure a (axes d) (coords d) F := by
  intro g hg hr
  obtain ⟨hi,he⟩ := szego_reproduces D hd ha g hg hr
  have e := (EventuallyEq.rfl (f := g)).mul h.trace
  exact ⟨hi.congr e,(integral_congr_ae e.symm).trans he⟩

theorem interior (hd : 0 < d) : EqOn (szegoKernel D ha) F D.inner :=
  extend_trace_field D hd (axes_frame d) (fun x hx => (h.smooth x hx).of_le (by norm_num))
    h.mono h.trace

theorem mono_closed : ∀ x ∈ closure D.inner, leftD (axes d) (coords d ∘ axes d) F x = 0 := by
  have hc : ContinuousOn (leftD (axes d) (coords d ∘ axes d) F) (closure D.inner) := by
    let T : (V →L[ℝ] Ops d) →L[ℝ] Ops d :=
      ∑ i, (ContinuousLinearMap.mul ℝ (Ops d) (coords d (axes d i))).comp
        (ContinuousLinearMap.apply ℝ (Ops d) (axes d i))
    have e : leftD (axes d) (coords d ∘ axes d) F = T ∘ fderiv ℝ F := by
      funext x
      simp only [Function.comp_apply, T, sum_apply]
      rfl
    rw [e]
    exact fun x hx => (T.continuous.continuousAt.comp
      ((h.smooth x hx).continuousAt_fderiv (by norm_num))).continuousWithinAt
  have e : EqOn (leftD (axes d) (coords d ∘ axes d) F) (fun _ => 0) D.inner :=
    fun _ hx => h.mono _ hx
  exact fun _ hx => e.of_subset_closure hc continuousOn_const subset_closure (Subset.refl _) hx
end KernelRepresentative

end Szego.Geometry
