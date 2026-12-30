import SzegoDomain.TangentResolution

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

variable {a : Space d → ℝ}

variable {N R : Space d → Space d} {x : Space d}

abbrev DerivSp (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

def dualProduct (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    DerivSp (DerivSp E ℝ) (DerivSp F (DerivSp E F)) :=
  ContinuousLinearMap.smulRightL ℝ E F

lemma pullCoeff_reg (hn : ContDiff ℝ ∞ N) {k : ℕ} (hr : ContDiffAt ℝ ((k:ℕ∞ω)+1) R x)
    (i j : Fin d) : ContDiffAt ℝ k (pullCoeff N R i j) x := by
  have hi : ContDiffAt ℝ k (fun y => ⟪N (R y),axes d i⟫) x :=
    ((hn.of_le (show (k:ℕ∞ω) ≤ ∞ by simp)).contDiffAt.comp x (hr.of_le (by simp))).inner ℝ contDiffAt_const
  exact hi.smul ((contDiffAt_const (c := innerSL ℝ (axes d j))).clm_comp
    (hr.fderiv_right le_rfl))

lemma pull_reg (hn : ContDiff ℝ ∞ N) (hr : ContDiffAt ℝ ∞ R x)
    {u : ArrayWall D} (k : ℕ) (hu : ∀ i j, ContDiffAt ℝ k (zeroOff D (u i j) ∘ R) x) :
    ContDiffAt ℝ k (pullDeriv N R u) x := by
  unfold pullDeriv
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  have hc := pullCoeff_reg hn (k := k) (hr.of_le (by simp)) i j
  exact ((dualProduct V (Ops d)).contDiff.contDiffAt.comp x hc).clm_apply
    (hu i j)

lemma continuous_to_uniform {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [UniformSpace G] {u : ℕ → E} {v : E} {s : Set F} (hs : IsCompact s)
    (hu : Tendsto u atTop (𝓝 v)) {H : E → F → G}
    (hc : Continuous (fun p : E × s => H p.1 p.2)) :
    TendstoUniformlyOn (fun n => H (u n)) (H v) atTop s := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let L : E → C(s,G) := fun e => ⟨fun y => H e y,
    hc.comp (show Continuous (fun y : s => (e,y)) from continuous_const.prodMk continuous_id)⟩
  have hl : Continuous L := ContinuousMap.continuous_of_continuous_uncurry L hc
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (ContinuousMap.tendsto_iff_tendstoUniformly.mp ((hl.tendsto v).comp hu))

lemma pull_uniform (hn : ContDiff ℝ ∞ N) {s : Set V} (hs : IsCompact s)
    (hr : ∀ y ∈ s, ContDiffAt ℝ 1 R y) (hw : MapsTo R s D.boundary)
    {U : ℕ → ArrayWall D} {u : ArrayWall D} (hu : Tendsto U atTop (𝓝 u)) :
    TendstoUniformlyOn (fun n => pullDeriv N R (U n)) (pullDeriv N R u) atTop s := by
  apply continuous_to_uniform (G := DerivSp V (Ops d)) hs hu (H := pullDeriv N R)
  have hr' : Continuous (fun z : ArrayWall D × s => (⟨R z.2,hw z.2.property⟩ : D.boundary)) := by
    have hh : ContinuousOn R s := fun y hy => (hr y hy).continuousAt.continuousWithinAt
    exact ((continuousOn_iff_continuous_domRestrict.mp hh).comp continuous_snd).subtype_mk _
  unfold pullDeriv
  apply continuous_finsetSum (M := DerivSp V (Ops d))
  intro i _
  apply continuous_finsetSum (M := DerivSp V (Ops d))
  intro j _
  have he : Continuous (fun z : ArrayWall D × s => zeroOff D (z.1 i j) (R z.2)) := by
    simp only [zeroOff_on _ (hw (show _ ∈ s from Subtype.property _))]
    exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).eval hr'
  have hc : ContinuousOn (pullCoeff N R i j) s := by
    intro y hy
    have hr1 : ContDiffAt ℝ ((0:ℕ∞ω)+1) R y := by simpa using hr y hy
    exact (pullCoeff_reg hn (k := 0) hr1 i j).continuousAt.continuousWithinAt
  exact ((dualProduct V (Ops d)).continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_snd)).clm_apply he

end KS
end Szego.Geometry
