import SzegoDomain.ClosedDerivatives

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

lemma smooth_prod {ι : Type} (s : Finset ι) (f : ι → Ops d → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp;exact contDiff_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i).mul ih

lemma det_expand (u : Ops d) :
    u.det = ∑ σ : Equiv.Perm (Blade d), (↑(Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i, entry i (σ i) u := by
  change LinearMap.det u.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Blade d)),Matrix.det_apply']
  simp only [LinearMap.toMatrix_apply,Pi.basisFun_apply,Pi.basisFun_repr]
  rfl

theorem smooth_det (d : ℕ) : ContDiff ℝ ∞ (fun u : Ops d => u.det) := by
  simp_rw [det_expand]
  apply ContDiff.sum
  intro σ _
  exact contDiff_const.mul (smooth_prod _ (fun i => entry i (σ i)) (fun i => (entry i (σ i)).contDiff))

theorem closed_det (D : SmoothDomain d) (hd : 2 ≤ d) {z : V} (hz : z ∈ D.inner) :
    ContDiffOn ℝ ∞ (fun x => (closedKernel D hz x).det) (closure D.inner) :=
  (smooth_det d).comp_contDiffOn (kernel_smooth_on D hd hz)

theorem det_extension (D : SmoothDomain d) (hd : 2 ≤ d) {z p : V}
    (hz : z ∈ D.inner) (hp : p ∈ D.boundary) :
    ∃ g : V → ℝ, ContDiffAt ℝ ∞ g p ∧ EqOn g (fun y => (closedKernel D hz y).det) D.boundary := by
  classical
  obtain ⟨G,hg,he⟩ := trace_extension D hd hz hp
  let g := fun y => if y ∈ D.boundary then (closedKernel D hz y).det else (G y).det
  refine ⟨g,((smooth_det d).contDiffAt.comp p hg).congr_of_eventuallyEq ?_,fun y hy => ite_eq_left hy⟩
  filter_upwards [he] with y hy
  by_cases hw : y ∈ D.boundary
  · simp [g,hw,hy hw,closed_wall D hz hw]
  · exact ite_eq_right hw

end KS
namespace Para
open KS

theorem finite_wall_order {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    {z p : Space (n+1)} {hz : z ∈ D.inner} (hi : InteriorInverse D hz) (hp : p ∈ D.boundary) :
    ∃ g : Space (n+1) → ℝ, ContDiffAt ℝ ∞ g p ∧
      EqOn g (fun y => (closedKernel D hz y).det) D.boundary ∧
      ∃ j ≤ detOrder (n+1), iteratedFDeriv ℝ j g p ≠ 0 := by
  obtain ⟨g,hg,he⟩ := det_extension D (by omega) hz hp
  exact ⟨g,hg,he,not_flat D hn hi hp he (hg.of_le (by simp))⟩

end Para
end Szego.Geometry
