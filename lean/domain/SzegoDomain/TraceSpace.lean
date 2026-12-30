import SzegoDomain.SurfaceLp

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

/-- The closure in the surface L² norm of regular monogenic traces. -/
def regularTraces (D : SmoothDomain d) (X : V →L[ℝ] A) : Set (WallLp D A) :=
  {h | ∃ f : V → A, (∀ x ∈ closure D.inner, ContDiffAt ℝ 1 f x) ∧
    (∀ x ∈ D.inner, leftD (axes d) (X ∘ axes d) f x = 0) ∧
    (h : V → A) =ᶠ[ae D.surfaceMeasure] f}

def traceSpace (D : SmoothDomain d) (X : V →L[ℝ] A) : Submodule ℝ (WallLp D A) :=
  (Submodule.span ℝ (regularTraces D X)).topologicalClosure

lemma closed_traceSpace (D : SmoothDomain d) (X : V →L[ℝ] A) :
    IsClosed (traceSpace D X : Set (WallLp D A)) :=
  Submodule.isClosed_topologicalClosure _

variable [CompleteSpace A]

def hardyField (D : SmoothDomain d) (X : V →L[ℝ] A) (h : traceSpace D X) :=
  cauchyExtension D X h.val

theorem hardy_monogenic (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X)
    (h : traceSpace D X) (x : V) (hx : x ∈ D.inner) :
    leftD (axes d) (X ∘ axes d) (hardyField D X h) x = 0 :=
  (extension_regular D hd fr h.val hx).2

def hardyExtension (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X) :
    HardyExtension (traceSpace D X) D.inner (axes d) A where
  ext := hardyField D X
  smooth h _ hx := (extension_regular D hd fr h.val hx).1.of_le (by simp)
  harmonic h _ hx := harmonic_of_left D.isOpen_inner fr (hardy_monogenic D hd fr h)
    hx ((extension_regular D hd fr h.val hx).1.of_le (by simp))
  evaluation x hx := (extension_jet D X hx 0).1.comp continuous_subtype_val
  gradient x hx i := (extension_jet D X hx (axes d i)).2.comp continuous_subtype_val

theorem extend_trace_field (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X)
    {f : V → A} (hf : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 f x)
    (hl : ∀ x ∈ D.inner, leftD (axes d) (X ∘ axes d) f x = 0)
    {h : WallLp D A} (he : (h : V → A) =ᶠ[ae D.surfaceMeasure] f) :
    EqOn (cauchyExtension D X h) f D.inner := by
  intro a ha
  have hσ := sphereArea_pos hd
  have e : cauchyExtension D X h a =
      (sphereArea d)⁻¹ • ∫ y, cauchy X d a y * X (D.normal y) * f y ∂D.surfaceMeasure := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy,normalWeight,smul_mul_assoc,mul_smul_comm,mul_assoc]
  rw [e,cauchy_extends_left D hd fr ha hf hl,smul_smul,inv_mul_cancel₀ hσ.ne',one_smul]

theorem hardy_range (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X)
    {f : V → A} (hf : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 f x)
    (hl : ∀ x ∈ D.inner, leftD (axes d) (X ∘ axes d) f x = 0) :
    ∃ h : traceSpace D X, EqOn (hardyField D X h) f D.inner := by
  have hs : D.boundary ⊆ closure D.inner := by
    rw [← D.frontier_inner];exact frontier_subset_closure
  have hm := wall_l2 D (f := f) (fun y hy => (hf y (hs hy)).continuousAt.continuousWithinAt)
  have ht : hm.toLp f ∈ regularTraces D X := ⟨f,hf,hl,hm.coeFn_toLp⟩
  have hp : hm.toLp f ∈ traceSpace D X :=
    (Submodule.span ℝ (regularTraces D X)).le_topologicalClosure (Submodule.subset_span ht)
  exact ⟨⟨_,hp⟩,extend_trace_field D hd fr hf hl hm.coeFn_toLp⟩

theorem hardy_unit (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X) :
    ∃ h : traceSpace D X, EqOn (hardyField D X h) (fun _ => 1) D.inner :=
  hardy_range D hd fr (fun _ _ => contDiffAt_const) (fun _ _ => by simp [leftD,pd])

omit [CompleteSpace A] in
theorem hardy_zero (D : SmoothDomain d) (X : V →L[ℝ] A) :
    ∃ h : traceSpace D X, hardyField D X h = fun _ => 0 := by
  refine ⟨0,funext fun x => ?_⟩
  change (∫ y, cauchy X d x y * (normalWeight D X y * (0 : WallLp D A) y)
    ∂D.surfaceMeasure) = 0
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero A 2 D.surfaceMeasure] with y hy
  rw [show (0 : WallLp D A) y = 0 from hy, mul_zero,mul_zero,Pi.zero_apply]

theorem hardy_linear {n : ℕ} (D : SmoothDomain (n+1)) {Y : Space (n+1) →L[ℝ] A}
    (fr : Szego.Frame (axes (n+1)) Y) (j : Fin n) :
    ∃ h : traceSpace D Y, EqOn (hardyField D Y h)
      (linearTest (axes (n+1)).toBasis (para (axes (n+1)).toBasis Y) j) D.inner := by
  let e := (axes (n+1)).toBasis
  let p := linearTest e (para e Y) j
  refine hardy_range D (Nat.succ_pos _) fr (f := p) (fun _ _ => p.contDiff.contDiffAt) ?_
  intro x _
  have h := linearTest_left e (para e Y) (fr.sq 0) j x
  have he : Y (e 0) * leftD e (Y ∘ e) p x = 0 := by
    rw [leftD,Finset.mul_sum]
    simp only [Function.comp_apply,← mul_assoc]
    exact h
  have he' := congrArg (Y (e 0) * ·) he
  rw [← mul_assoc,show Y (e 0) * Y (e 0) = 1 from fr.sq 0,one_mul,mul_zero] at he'
  exact he'

end Szego.Geometry
