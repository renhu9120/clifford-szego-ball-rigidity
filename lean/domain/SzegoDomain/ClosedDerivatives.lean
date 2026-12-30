import SzegoDomain.ClosedDifferential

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

variable {h : NormalFactor D a} {F : Space d → Ops d}

lemma RegularLayer.smooth_on (hf : RegularLayer h F) (hd : 2 ≤ d)
    {G : V → Ops d} (hg : ContinuousOn G (closure D.inner)) (he : EqOn G F D.inner) :
    ContDiffOn ℝ ∞ G (closure D.inner) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F G with
  | zero => simpa using hg
  | succ n ih =>
    have hp (i : Fin d) := hf.pd (by omega) i
    have ex (i : Fin d) : ∃ P : V → Ops d, ContDiffOn ℝ n P (closure D.inner) ∧
        EqOn P (Szego.pd (axes d i) F) D.inner := by
      obtain ⟨P,hP,he',_⟩ := (hp i).extension hd
      exact ⟨P,ih (hp i) hP he',he'⟩
    choose P hP hpd using ex
    let A := fun x => ∑ i, (innerSL ℝ (axes d i)).smulRight (P i x)
    have ha : ContDiffOn ℝ n A (closure D.inner) := by
      apply ContDiffOn.sum
      intro i _
      exact (contDiffOn_const (c := innerSL ℝ (axes d i))).smulRight (hP i)
    have hi (x : V) (hx : x ∈ D.inner) : HasFDerivAt G (A x) x := by
      have heq : A x = fderiv ℝ F x := by
        ext v : 1
        have hv := congrArg (fderiv ℝ F x) ((axes d).sum_repr v)
        simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] at hv
        simp only [A,sum_apply,ContinuousLinearMap.smulRight_apply,fun i => hpd i hx]
        exact hv
      rw [heq]
      exact ((hf.reg hx).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
        (eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => he hy)
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro p hp
    refine ⟨closure D.inner,?_,by simp,A,fun _ hx => closed_differential D hg ha.continuousOn hi hx,ha⟩
    rw [insert_eq_of_mem hp]
    exact self_mem_nhdsWithin

theorem kernel_smooth_on (D : SmoothDomain d) (hd : 2 ≤ d) {z : V} (hz : z ∈ D.inner) :
    ContDiffOn ℝ ∞ (closedKernel D hz) (closure D.inner) := by
  obtain ⟨_,h⟩ := normal_factor D
  exact (regular_kernel h hd hz).smooth_on hd (closed_continuous D hd hz) (closed_inner D hz)

def mixed (w : List (Fin d)) (f : V → Ops d) :=
  w.foldl (fun g i => pd (axes d i) g) f

lemma RegularLayer.mixed_reg (hf : RegularLayer h F) (hd : 0 < d) (w : List (Fin d)) :
    RegularLayer h (mixed w F) := by
  induction w generalizing F with
  | nil => exact hf
  | cons i w ih => exact ih (hf.pd hd i)

theorem kernel_mixed (D : SmoothDomain d) (hd : 2 ≤ d) {z : V} (hz : z ∈ D.inner)
    (w : List (Fin d)) :
    ∃ G : V → Ops d, ContDiffOn ℝ ∞ G (closure D.inner) ∧
      EqOn G (mixed w (szegoKernel D hz)) D.inner ∧
      ∃ g : traceSpace D (coords d), EqOn G (hardyField D (coords d) g) D.inner ∧
        G =ᶠ[ae D.surfaceMeasure] g.val := by
  obtain ⟨_,h⟩ := normal_factor D
  have hf := (regular_kernel h hd hz).mixed_reg (by omega) w
  obtain ⟨G,hg,he,hg'⟩ := hf.extension hd
  exact ⟨G,hf.smooth_on hd hg he,he,hg'⟩

end KS
end Szego.Geometry
