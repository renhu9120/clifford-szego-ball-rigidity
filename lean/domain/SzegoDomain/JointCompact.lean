import SzegoDomain.JointLimits

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Joint
open KS Szego.Model NT Variation
variable {n d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

section Banach

variable {X E Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω : Set E} {x : E}

lemma jet_linear (ho : IsOpen Ω) (F : X → E → Y)
    (hd : ∀ u y, y ∈ Ω → ContDiffAt ℝ ∞ (F u) y)
    (he : ∀ y ∈ Ω, ∃ A : X →L[ℝ] Y, ∀ u, A u = F u y) (k : ℕ) (hx : x ∈ Ω) :
    ∃ A : X →L[ℝ] (E [×k]→L[ℝ] Y), ∀ u, A u = iteratedFDeriv ℝ k (F u) x := by
  induction k generalizing x with
  | zero =>
    obtain ⟨A,hA⟩ := he x hx
    let L := (continuousMultilinearCurryFin0 ℝ E Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨L.comp A,fun u => ?_⟩
    rw [ContinuousLinearMap.comp_apply,hA,iteratedFDeriv_zero_eq_comp]; rfl
  | succ k ih =>
    have hs (u : X) : DifferentiableAt ℝ (iteratedFDeriv ℝ k (F u)) x :=
      ((hd u x hx).of_le (show ((k+1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self k)
    obtain ⟨A,hA⟩ := derivative_linear ho hx _ hs (fun _ hy => ih hy)
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E)
      Y).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨L.comp A,fun u => ?_⟩
    rw [ContinuousLinearMap.comp_apply,hA,iteratedFDeriv_succ_eq_comp_left]; rfl

/-- A single approximating sequence controls all compact sets and all orders. -/
theorem compact_jets (ho : IsOpen Ω) (F : X → E → Y)
    (hd : ∀ u y, y ∈ Ω → ContDiffAt ℝ ∞ (F u) y)
    (he : ∀ y ∈ Ω, ∃ A : X →L[ℝ] Y, ∀ u, A u = F u y)
    {v : ℕ → X} {u : X} (hv : Tendsto v atTop (𝓝 u))
    (k : ℕ) {K : Set E} (hc : IsCompact K) (hs : K ⊆ Ω) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (F (v i)))
      (iteratedFDeriv ℝ k (F u)) atTop K := by
  choose A hA using fun y : K => jet_linear ho F hd he k (hs y.property)
  obtain ⟨B,hB⟩ := banach_steinhaus (g := A) (by
    intro w
    have hh : ContinuousOn (iteratedFDeriv ℝ k (F w)) K := fun y hy =>
      ((hd w y (hs hy)).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hh
    exact ⟨C,fun y => (congrArg norm (hA y w)).trans_le (hC _ y.property)⟩)
  have ht := (tendsto_const_nhds (x := u)).sub hv |>.norm |>.const_mul B
  rw [sub_self,norm_zero,mul_zero] at ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  intro x hx
  let y : K := ⟨x,hx⟩
  change dist (iteratedFDeriv ℝ k (F u) y) (iteratedFDeriv ℝ k (F (v i)) y) < _
  rw [dist_eq_norm,← hA y,← hA y,← map_sub]
  exact (((A y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _))).trans_lt hi


end Banach

end Szego.Geometry.Para.Joint
