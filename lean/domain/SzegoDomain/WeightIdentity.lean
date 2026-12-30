import SzegoDomain.DualPair

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def weightedNormal (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (y : V) :=
  (szegoTrace D ha).val y * Model.trans d ((szegoTrace D ha).val y) * normalMatrix D y

def MonoTest (D : SmoothDomain d) (f : V → Ops d) : Prop :=
  (∀ x ∈ closure D.inner, ContDiffAt ℝ 1 f x) ∧
  ∀ x ∈ D.inner, leftD (axes d) (coords d ∘ axes d) f x = 0

def WeightMoments (D : SmoothDomain d) (B : V → Ops d) : Prop :=
  ∀ h k : V → Ops d, MonoTest D h → (∀ y, h y ∈ evenAlg d) → MonoTest D k →
    Integrable (fun y => Model.trans d (h y) * B y * k y) D.surfaceMeasure ∧
    (∫ y, Model.trans d (h y) * B y * k y ∂D.surfaceMeasure) = 0

lemma mono_wall {D : SmoothDomain d} {f : V → Ops d} (hm : MonoTest D f) :
    ∃ u : OperatorWall D, u ∈ traceSpace D (coords d) ∧
      ((u : V → Ops d) =ᶠ[ae D.surfaceMeasure] f) ∧
      MemLp (u : V → Ops d) ⊤ D.surfaceMeasure := by
  have he : ContinuousOn f D.boundary :=
    fun y hy => (hm.1 y (wall_closure D hy)).continuousAt.continuousWithinAt
  have hi := wall_l2 D he
  have ht : hi.toLp f ∈ regularTraces D (coords d) := ⟨f,hm.1,hm.2,hi.coeFn_toLp⟩
  refine ⟨_,(Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure
    (Submodule.subset_span ht),hi.coeFn_toLp,?_⟩
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn he
  exact MemLp.ae_eq hi.coeFn_toLp.symm
    (MemLp.of_bound hi.aestronglyMeasurable C (D.ae_mem_boundary.mono fun _ hy => hC _ hy))

theorem weight_identity (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} {ha : a ∈ D.inner} (ho : Unweighted D ha) :
    WeightMoments D (weightedNormal D ha) := by
  intro f g hf he hg
  obtain ⟨h,hh,eh,bh⟩ := mono_wall hf
  obtain ⟨k,hk,ek,bk⟩ := mono_wall hg
  have hev : ∀ᵐ y ∂D.surfaceMeasure, h y ∈ evenAlg (n+1) :=
    eh.mono fun y hy => hy.symm ▸ he y
  let F := (szegoTrace D ha).val
  have hF := (Model.trans (n+1)).comp_memLp F
  have bn : MemLp (normalAction D k : W → Ops (n+1)) ⊤ D.surfaceMeasure :=
    MemLp.ae_eq (normal_ae D k).symm ((normal_bounded D).mul bk)
  have h1 : MemLp (fun y => Model.trans (n+1) (F y) * h y) 2 D.surfaceMeasure := hF.mul bh
  have h2 : MemLp (fun y => Model.trans (n+1) (F y) * normalAction D k y) 2 D.surfaceMeasure :=
    hF.mul bn
  have hz := matrix_cross D hd ho h k hh hev hk (v := h1.toLp _) (w := h2.toLp _)
    h1.coeFn_toLp h2.coeFn_toLp
  have eq : (fun y => Model.trans (n+1) (h1.toLp _ y) * h2.toLp _ y) =ᶠ[ae D.surfaceMeasure]
      fun y => Model.trans (n+1) (f y) * weightedNormal D ha y * g y := by
    filter_upwards [eh,ek,h1.coeFn_toLp,h2.coeFn_toLp,normal_ae D k] with y hy hy' hv hw hn
    rw [hv,hw,hn,hy,hy',transpose_mul,transpose_twice]
    simp only [weightedNormal,F,mul_assoc]
  exact ⟨(inner_integrable D (h1.toLp _) (h2.toLp _)).congr eq,
    (integral_congr_ae eq.symm).trans hz⟩

lemma WeightMoments.base {D : SmoothDomain d} {B : V → Ops d} (h : WeightMoments D B) :
    Integrable B D.surfaceMeasure ∧ (∫ y, B y ∂D.surfaceMeasure) = 0 := by
  have h1 : MonoTest D (fun _ => 1) :=
    ⟨fun _ _ => contDiffAt_const,fun _ _ => by simp [leftD,pd]⟩
  simpa only [transpose_one,one_mul,mul_one] using
    h _ _ h1 (fun _ => (evenAlg d).one_mem) h1

end Para
end Szego.Geometry
