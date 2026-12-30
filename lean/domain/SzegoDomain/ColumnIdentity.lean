import SzegoDomain.FirstOrder

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Variation

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


def columnExpression (D : SmoothDomain d) (ha : a ∈ D.inner) (U : V → Spin d) (x : V) :=
  ((d:ℝ)-2) • (closedKernel D ha x (U x)) + coords d (x-a)
    (∑ i, coords d (axes d i)
      (fderivWithin ℝ (fun y => closedKernel D ha y (U y)) (closure D.inner) x (axes d i)))

lemma column_mul (H : Ops d) (q : Spin d) : H * singleColumn d q = singleColumn d (H q) := by
  ext z : 1
  exact H.map_smul (z (fun _ => false)) q

lemma column_apply (q : Spin d) : singleColumn d q (fun _ => 1) = q := one_smul ℝ q

theorem first_order_column (hd : 2 ≤ d) (ha : a ∈ D.inner) {U : V → Spin d}
    (hs : ContDiffOn ℝ 2 U (closure D.inner)) (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0) :
    (∫ y, columnExpression D ha U y ∂D.surfaceMeasure) = ((d:ℝ)-2) • U a := by
  let L := singleColumn d
  let M := ContinuousLinearMap.apply ℝ (Spin d) (fun _ : Blade d => (1:ℝ))
  have hs' : ContDiffOn ℝ 2 (L ∘ U) (closure D.inner) := L.contDiff.comp_contDiffOn hs
  have hh' (x) (hx : x ∈ D.inner) : lap (axes d) (L ∘ U) x = 0 := by
    rw [Para.lap_map L (hs.contDiffAt (mem_of_superset (D.isOpen_inner.mem_nhds hx)
      subset_closure)),hh x hx,map_zero]
  have hi := D.integrable_of_continuousOn
    ((wall_continuous hd ha hs').mono (wall_closure D))
  have he := congrArg M (first_order_closed hd ha hs' hh')
  rw [← M.integral_comp_comm hi,map_smul,Function.comp_apply,show M (L (U a)) = U a
    from column_apply _] at he
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [D.ae_mem_boundary] with x hx
  have hx' := wall_closure D hx
  let G (y : V) := closedKernel D ha y (U y)
  have hG : DifferentiableWithinAt ℝ G (closure D.inner) x :=
    ((kernel_smooth_on D hd ha).differentiableOn (by simp) _ hx').clm_apply
      (hs.differentiableOn (by simp) _ hx')
  have hv : (fun y => closedKernel D ha y * (L ∘ U) y) = L ∘ G :=
    funext fun _ => column_mul _ _
  have hd' := (L.hasFDerivAt.comp_hasFDerivWithinAt x hG.hasFDerivWithinAt).fderivWithin
    (unique_closure D _ hx')
  rw [wallExpression,hv,hd']
  simp only [L,Function.comp_apply,ContinuousLinearMap.comp_apply,column_mul,
    ← map_sum (singleColumn d),← map_smul (singleColumn d),← map_add (singleColumn d)]
  exact (column_apply (columnExpression D ha U x)).symm

theorem constant_column (hd : 2 ≤ d) (ha : a ∈ D.inner)
    {q : Spin d} (hq : q ≠ 0) {c : Spin d} (he : ∀ x ∈ D.inner, szegoKernel D ha x q = c) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have hn : singleColumn d q ≠ 0 := by
    intro h
    exact hq (by rw [← column_apply q,h];rfl)
  have hc : ContinuousOn (fun y => closedKernel D ha y q) (closure D.inner) :=
    (closed_continuous D hd ha).clm_apply continuousOn_const
  have hi : EqOn (fun y => closedKernel D ha y q) (fun _ => c) D.inner :=
    fun y hy => (congrArg (fun z : Ops d => z q) (closed_inner D ha hy)).trans (he y hy)
  have hh := hi.of_subset_closure hc continuousOn_const subset_closure (Subset.refl _)
  refine trace_column_ball_ge_two D hd ha hn (c := singleColumn d c) ?_
  filter_upwards [closed_ae D hd ha,D.ae_mem_boundary] with y hy hz
  rw [← hy,column_mul,show closedKernel D ha y q = c from hh (wall_closure D hz)]


end Szego.Geometry.Variation
