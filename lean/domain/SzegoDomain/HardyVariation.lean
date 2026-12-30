import SzegoDomain.KernelRegularity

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

def testAt (D : SmoothDomain d) {x : V} (hx : x ∈ D.inner) : OperatorWall D →L[ℝ] Ops d :=
  (ContinuousLinearMap.mul ℝ (Ops d)).lpPairing D.surfaceMeasure 2 2
    ((Model.trans d).compLpL 2 D.surfaceMeasure (szegoTrace D hx).val)

lemma testAt_apply (hx : x ∈ D.inner) (u : OperatorWall D) :
    testAt D hx u = ∫ y, Model.trans d ((szegoTrace D hx).val y)*u y ∂D.surfaceMeasure := by
  unfold testAt
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(Model.trans d).coeFn_compLpL (szegoTrace D hx).val] with y hy
  rw [hy]
  rfl

lemma test_value (hx : x ∈ D.inner) (hu : u ∈ traceSpace D (coords d)) :
    testAt D hx u = cauchyExtension D (coords d) u x :=
  (testAt_apply hx _).trans (hardy_reproducing D hx ⟨u,hu⟩)

lemma test_project (hx : x ∈ D.inner) (u : OperatorWall D) :
    testAt D hx (szegoProjection D u) = hardyField D (coords d) (projected D u) x :=
  test_value hx (szego_mem D _)

lemma test_action (hx : x ∈ D.inner) (c : Ops d) (u : OperatorWall D) :
    testAt D hx (rightAction D c u) = testAt D hx u * c := by
  rw [testAt_apply,testAt_apply,← mul_int (inner_integrable D _ _)]
  apply integral_congr_ae
  filter_upwards [action_ae D c u] with y hy
  rw [hy,mul_assoc]

def H (D : SmoothDomain d) : Submodule ℝ (OperatorWall D) :=
  traceSpace D (coords d) ⊓ LinearMap.ker ((evenWall D).toLinearMap - LinearMap.id)

lemma mem_H (D : SmoothDomain d) (u : OperatorWall D) :
    u ∈ H D ↔ u ∈ traceSpace D (coords d) ∧ ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg d := by
  rw [← evenWall_fixed]
  change _ ∧ evenWall D u - u = 0 ↔ _
  rw [sub_eq_zero];rfl

lemma H_closed (D : SmoothDomain d) (hd : 0 < d) : IsClosed (H D : Set (OperatorWall D)) := by
  have he : (H D : Set (OperatorWall D)) = closure (evenRegular D) := by
    ext u
    exact (mem_H D u).trans (even_trace_iff D hd u).symm
  rw [he]
  exact isClosed_closure

lemma H_action (hu : u ∈ H D) {c : Ops d} (hc : c ∈ evenAlg d) : rightAction D c u ∈ H D := by
  obtain ⟨ht,he⟩ := (mem_H D u).mp hu
  refine (mem_H D _).mpr ⟨right_invariant D c ht,?_⟩
  filter_upwards [he,action_ae D c u] with y hy hz
  rw [hz]
  exact (evenAlg d).mul_mem hy hc

lemma H_proj (hd : 0 < d) (hu : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg d) :
    szegoProjection D u ∈ H D := (mem_H D _).mpr ⟨szego_mem D _,projected_even D hd hu⟩

def cost (D : SmoothDomain d) (u : OperatorWall D) : ℝ := ‖toHilbert D u‖^2 / 2^d

lemma minimum {s : Set (OperatorWall D)} (hs : IsClosed s) (hv : Convex ℝ s)
    (h0 : s.Nonempty) (z : OperatorWall D) :
    ∃ v ∈ s, ∀ u ∈ s, cost D (v+z) ≤ cost D (u+z) := by
  let S := (fromHilbert D) ⁻¹' s
  have hS : S.Nonempty := by
    obtain ⟨w,hw⟩ := h0
    exact ⟨toHilbert D w,show fromHilbert D (toHilbert D w) ∈ s by rwa [hilbert_left]⟩
  have hc : Convex ℝ S := by
    intro a ha b hb t r ht hr he
    change fromHilbert D _ ∈ s
    rw [map_add,map_smul,map_smul]
    exact hv ha hb ht hr he
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex hS
    (hs.preimage (fromHilbert D).continuous).isComplete hc (-toHilbert D z)
  refine ⟨fromHilbert D v,hv,fun u hu => ?_⟩
  have hi : toHilbert D u ∈ S := show fromHilbert D (toHilbert D u) ∈ s by rwa [hilbert_left]
  have hle := he.trans_le (ciInf_le ⟨0,by rintro _ ⟨w,rfl⟩;exact norm_nonneg _⟩
    (⟨_,hi⟩ : S))
  have h1 (w : HilbertWall D) : ‖-toHilbert D z - w‖ = ‖w + toHilbert D z‖ := by
    rw [← norm_neg,neg_sub];congr 1;abel
  rw [h1,h1] at hle
  rw [cost,cost,map_add,map_add,hilbert_right]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)

end Szego.Geometry.Variation
