import SzegoDomain.DiagonalIdentity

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


def quadratic (q : Spin d) : Ops d →L[ℝ] ℝ :=
  ∑ i, q i • ((ContinuousLinearMap.proj i : Spin d →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (Spin d) q))

lemma quadratic_apply (q : Spin d) (H : Ops d) :
    quadratic q H = ∑ i, q i * H q i := by
  unfold quadratic
  rw [sum_apply]
  rfl

lemma quadratic_sq (q : Spin d) (H : Ops d) :
    quadratic q (Model.trans d H * H) = ∑ i, (H q i)^2 := by
  rw [quadratic_apply]
  have hh (i) : (Model.trans d H * H) q i = ∑ j, H (Model.basis i) j * H q j := by
    rw [ContinuousLinearMap.mul_apply,Model.expand (Model.trans d H)]
    simp only [trans_entry]
  simp only [hh,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [sq];arg 1;rw [Model.expand H]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem diagonal_lower (hd : 0 < d) (ha : a ∈ D.inner) (q : Spin d) :
    (D.surfaceMeasure.real univ)⁻¹ * (∑ i, (q i)^2) ≤
      ∑ i, q i * szegoKernel D ha a q i := by
  obtain ⟨hi,he⟩ := diagonal_identity hd ha
  have hh := integral_nonneg (μ := D.surfaceMeasure) (fun y =>
    show 0 ≤ quadratic q (Model.trans d (deviation D ha y) * deviation D ha y) by
      rw [quadratic_sq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [(quadratic q).integral_comp_comm hi,he,map_sub,map_smul,quadratic_apply,
    quadratic_apply,smul_eq_mul,sub_nonneg] at hh
  simpa only [ContinuousLinearMap.one_apply,sq] using hh

theorem diagonal_pos (hd : 0 < d) (ha : a ∈ D.inner) {q : Spin d} (hq : q ≠ 0) :
    0 < ∑ i, q i * szegoKernel D ha a q i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  refine lt_of_lt_of_le (mul_pos (inv_pos.mpr (area_pos D hd ha)) ?_) (diagonal_lower hd ha q)
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩


end Szego.Geometry.Variation
