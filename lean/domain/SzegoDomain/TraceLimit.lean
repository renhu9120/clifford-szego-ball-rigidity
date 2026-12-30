import SzegoDomain.Energy

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- The regular data already form a vector space. -/
lemma span_regular (D : SmoothDomain d) {h : OperatorWall D}
    (hh : h ∈ Submodule.span ℝ (regularTraces D (coords d))) :
    h ∈ regularTraces D (coords d) := by
  refine Submodule.span_induction (p := fun u _ => u ∈ regularTraces D (coords d))
    (fun _ h => h) ?_ ?_ ?_ hh
  · exact ⟨fun _ => 0,fun _ _ => contDiffAt_const,fun _ _ => by simp [leftD,pd],
      Lp.coeFn_zero (Ops d) 2 D.surfaceMeasure⟩
  · rintro u v _ _ ⟨f,hf,hl,he⟩ ⟨g,hg,hr,he'⟩
    refine ⟨fun y => f y + g y,fun x hx => (hf x hx).add (hg x hx),?_,?_⟩
    · intro x hx
      have ha := ((hf x (subset_closure hx)).differentiableAt (by simp)).hasFDerivAt
      have hb := ((hg x (subset_closure hx)).differentiableAt (by simp)).hasFDerivAt
      have e := congrArg₂ (· + ·) (hl x hx) (hr x hx)
      simp only [leftD,pd,(ha.fun_add hb).fderiv,add_apply,mul_add,Finset.sum_add_distrib]
      exact e.trans (add_zero _)
    · exact (Lp.coeFn_add u v).trans (he.add he')
  · rintro r u _ ⟨f,hf,hl,he⟩
    refine ⟨fun y => r • f y,fun x hx => (contDiffAt_const (c := r)).smul (hf x hx),?_,?_⟩
    · intro x hx
      have ha := ((hf x (subset_closure hx)).differentiableAt (by simp)).hasFDerivAt
      have heq (v : V) : pd v (fun y => r • f y) x = r • pd v f x :=
        DFunLike.congr_fun (ha.const_smul r).fderiv v
      simp only [leftD,heq,mul_smul_comm,← Finset.smul_sum]
      exact (congrArg (r • ·) (hl x hx)).trans (smul_zero _)
    · filter_upwards [Lp.coeFn_smul r u,he] with x hx hx'
      rw [hx,Pi.smul_apply,hx']

lemma regular_dense (D : SmoothDomain d) {h : OperatorWall D}
    (hh : h ∈ traceSpace D (coords d)) : h ∈ closure (regularTraces D (coords d)) :=
  closure_mono (show (Submodule.span ℝ (regularTraces D (coords d)) : Set (OperatorWall D)) ⊆
    regularTraces D (coords d) from fun _ => span_regular D) hh

lemma bounded_multiplier (D : SmoothDomain d) {U : V → Ops d} (hu : Continuous U) :
    MemLp U ⊤ D.surfaceMeasure := by
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable C (D.ae_mem_boundary.mono fun y hy => hC y hy)

def errorMap (D : SmoothDomain d) {U : V → Ops d} (hu : Continuous U) (l : Ops d →L[ℝ] ℝ) :
    OperatorWall D →L[ℝ] WallLp D ℝ :=
  (l.compLpL 2 D.surfaceMeasure).comp ((ContinuousLinearMap.mul ℝ (Ops d)).holderL
    D.surfaceMeasure ⊤ 2 2 ((bounded_multiplier D hu).toLp _))

lemma errorMap_ae (D : SmoothDomain d) {U : V → Ops d} (hu : Continuous U)
    (l : Ops d →L[ℝ] ℝ) (u v : OperatorWall D) :
    (errorMap D hu l (u-v) : V → ℝ) =ᶠ[ae D.surfaceMeasure]
      fun y => l (U y * (u y - v y)) := by
  let w := (bounded_multiplier D hu).toLp _
  let M := ContinuousLinearMap.mul ℝ (Ops d)
  have h := M.coeFn_holder (r := 2) w (u-v)
  filter_upwards [l.coeFn_compLpL (M.holder 2 w (u-v)),h,(bounded_multiplier D hu).coeFn_toLp,
    Lp.coeFn_sub u v] with y h1 h2 h3 h4
  refine h1.trans (congrArg l (h2.trans ?_))
  rw [show w y = U y from h3,h4]
  rfl

end Szego.Geometry
