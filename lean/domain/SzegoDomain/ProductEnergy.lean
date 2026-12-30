import SzegoDomain.CollarLimit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def deviation (D : SmoothDomain d) (U : V → Ops d) (l : Ops d →L[ℝ] ℝ)
    (h : OperatorWall D) (x : V) := l (U x * cauchyExtension D (coords d) h x - 1)

theorem regular_product_energy (D : SmoothDomain d) (hd : 0 < d)
    {a : V} {ha : a ∈ D.inner} {U : V → Ops d} (red : Reduced D ha U)
    (l : Ops d →L[ℝ] ℝ) (δ C : ℝ) (hb : ∀ y ∈ D.boundary, ‖wallSlope D δ y‖ ≤ C)
    (h : OperatorWall D) (hh : h ∈ regularTraces D (coords d)) :
    (∫ x in D.inner, min (deviation D U l h x ^ 2 * ballDiv (barrierForm D δ) x) 1) ≤
      C * ‖errorMap D red.smooth.continuous l (h-(szegoTrace D ha).val)‖^2 := by
  have hm : h ∈ traceSpace D (coords d) :=
    (Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure (Submodule.subset_span hh)
  obtain ⟨f,hf,hl,he⟩ := hh
  let v := fun y => l (U y * f y - 1)
  have hc (x) (hx : x ∈ closure D.inner) : ContDiffAt ℝ 1 v x :=
    l.contDiff.contDiffAt.comp x ((((red.smooth.contDiffAt.of_le (by norm_num :
      (1 : ℕ∞ω) ≤ 2)).mul (hf x hx))).sub contDiffAt_const)
  have heq := extend_trace_field D hd (axes_frame d) hf hl he
  have hv (x) (hx : x ∈ D.inner) :
      ContDiffAt ℝ 2 v x ∧ lap (axes d) v x = 0 := by
    let w := fun y => U y * cauchyExtension D (coords d) h y
    have hw : ContDiffAt ℝ 2 w x := red.smooth.contDiffAt.mul
      ((extension_regular D hd (axes_frame d) h hx).1.of_le (by simp))
    have hw' : ContDiffAt ℝ 2 (fun y => w y - 1) x := hw.sub contDiffAt_const
    have hw0 : lap (axes d) w x = 0 := red.products ⟨h,hm⟩ x hx
    have ee : v =ᶠ[𝓝 x] fun y => l (w y - 1) := by
      filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
      unfold v w
      rw [heq hy]
    refine ⟨(l.contDiff.contDiffAt.comp x hw').congr_of_eventuallyEq ee,?_⟩
    rw [lap_congr ee,linear_lap l hw']
    have hs : ContDiffAt ℝ 2 (fun _ : V => (-1 : Ops d)) x := contDiffAt_const
    simp only [sub_eq_add_neg,lap_add_algebra hw hs,hw0]
    simp [lap,pd_const_zero]
  have e : (errorMap D red.smooth.continuous l (h-(szegoTrace D ha).val) : V → ℝ)
      =ᶠ[ae D.surfaceMeasure] v := by
    filter_upwards [errorMap_ae D red.smooth.continuous l h (szegoTrace D ha).val,he,red.wall]
      with y hy hy' hwall
    rw [hy,mul_sub,hwall,hy']
  refine le_trans (le_of_eq ?_) (harmonic_estimate D δ C hb hc
    (fun x hx => (hv x hx).1) (fun x hx => (hv x hx).2) e)
  apply setIntegral_congr_fun D.isOpen_inner.measurableSet
  intro x hx
  simp only [deviation,v,heq hx]

theorem collar_product (D : SmoothDomain d) (hd : 0 < d)
    {a : V} {ha : a ∈ D.inner} {U : V → Ops d} (red : Reduced D ha U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D.inner, -δ < D.ρ x → U x * szegoKernel D ha x = 1 := by
  obtain ⟨δ,hδ,hp⟩ := positive_barrier D
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (slope_cont D δ)
  let k := (szegoTrace D ha).val
  have he (l : Ops d →L[ℝ] ℝ) : ∀ x ∈ D.inner, -δ < D.ρ x → deviation D U l k x = 0 := by
    let L := errorMap D red.smooth.continuous l
    refine collar_limit D hp (deviation D U l) ?_ ?_ (fun h => C * ‖L (h-k)‖^2)
      (by fun_prop) (regular_product_energy D hd red l δ C hC) (szegoTrace D ha).property
      (by simp)
    · intro h x hx
      have ht := (extension_regular D hd (axes_frame d) h hx).1.continuousAt
      exact (l.continuous.continuousAt.comp
        ((red.smooth.continuous.continuousAt.mul ht).sub continuousAt_const)).continuousWithinAt
    · intro x hx
      have ht := (extension_jet D (coords d) hx 0).1
      exact l.continuous.comp ((continuous_const.mul ht).sub continuous_const)
  refine ⟨δ,hδ,fun x hx h => ?_⟩
  let e := Module.finBasis ℝ (Ops d)
  apply sub_eq_zero.mp
  apply e.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun j => he (e.coord j).toContinuousLinearMap x hx h

end Szego.Geometry
