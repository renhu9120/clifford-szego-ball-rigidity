import SzegoDomain.HardyVariation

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

lemma cost_strict (h : ⟪toHilbert D v,toHilbert D (u-v)⟫ = 0) :
    cost D v ≤ cost D u ∧ (cost D v = cost D u → u = v) := by
  have he := norm_add_sq_real (toHilbert D v) (toHilbert D (u-v))
  rw [← map_add,add_sub_cancel,h,mul_zero,add_zero] at he
  unfold cost
  rw [he]
  refine ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity),?_⟩
  intro h1
  have h2 := (div_left_inj₀ (by positivity : (2:ℝ)^d ≠ 0)).mp h1
  have h3 : toHilbert D (u-v) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  apply sub_eq_zero.mp
  rw [← hilbert_left D (u-v),h3,map_zero]

lemma representer_pair (ha : a ∈ D.inner) (b : Ops d) (u : OperatorWall D) :
    ⟪toHilbert D (rightAction D b (szegoTrace D ha).val),toHilbert D u⟫ =
      Model.tr d (Model.trans d b * testAt D ha u) := by
  let k := (szegoTrace D ha).val
  have hi := inner_integrable D k u
  rw [surface_inner,testAt_apply,← int_mul hi,← (Model.tr d).integral_comp_comm
    (hi.const_mul (Model.trans d b))]
  apply integral_congr_ae
  filter_upwards [action_ae D b k] with y hy
  change Model.tr d (Model.trans d (rightAction D b k y) * u y) = _
  rw [hy,transpose_mul,mul_assoc]

lemma diag_unit (D : SmoothDomain d) (hd : 0 < d) (ha : a ∈ D.inner) :
    IsUnit (szegoKernel D ha a) := by
  let A := szegoKernel D ha a
  let k := (szegoTrace D ha).val
  have h0 (b : Ops d) (hb : A*b = 0) : b = 0 := by
    let u := rightAction D b k
    have ht : testAt D ha u = 0 := by
      rw [show u = rightAction D b k from rfl,test_action,test_value ha (szegoTrace D ha).property]
      exact hb
    have he := representer_pair ha b u
    rw [ht,mul_zero,map_zero] at he
    have hn : toHilbert D u = 0 := inner_self_eq_zero.mp he
    have hu : u = 0 := (hilbert_left D u).symm.trans
      ((congrArg (fromHilbert D) hn).trans (map_zero _))
    obtain ⟨hi,hm⟩ := trace_mass D hd ha
    have hv : (∫ y, k y * b ∂D.surfaceMeasure) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [action_ae D b k,Lp.coeFn_zero (Ops d) 2 D.surfaceMeasure] with y hy hz
      rw [← hy,show rightAction D b k = 0 from hu,hz]
    unfold k at hv
    rwa [mul_int hi,hm,one_mul] at hv
  have hinj : Function.Injective (LinearMap.mulLeft ℝ A) := by
    intro u v h
    change A*u = A*v at h
    exact sub_eq_zero.mp (h0 _ (by rw [mul_sub,h,sub_self]))
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hinj 1
  exact (inverse_pair (show A*v = 1 from hv)).1

lemma slice_closed (D : SmoothDomain d) (hd : 0 < d) (ha : a ∈ D.inner) (c : Ops d) :
    IsClosed {u ∈ H D | testAt D ha u = c} ∧ Convex ℝ {u ∈ H D | testAt D ha u = c} := by
  refine ⟨(H_closed D hd).inter (isClosed_eq (testAt D ha).continuous continuous_const),?_⟩
  intro u hu v hv t s ht hs he
  refine ⟨(H D).convex hu.1 hv.1 ht hs he,?_⟩
  rw [map_add,map_smul,map_smul,show testAt D ha u = c from hu.2,
    show testAt D ha v = c from hv.2,← add_smul,he,one_smul]

lemma left_minimum (D : SmoothDomain d) (hd : 0 < d) (ha : a ∈ D.inner)
    (b : Ops d) (hb : b ∈ evenAlg d) :
    let v := rightAction D b (szegoTrace D ha).val
    v ∈ H D ∧ testAt D ha v = szegoKernel D ha a * b ∧
      ∀ u : OperatorWall D, testAt D ha u = szegoKernel D ha a * b →
        cost D v ≤ cost D u ∧ (cost D v = cost D u → u = v) := by
  intro v
  have he : testAt D ha v = szegoKernel D ha a * b := by
    unfold v
    rw [test_action,test_value ha (szegoTrace D ha).property]
    rfl
  refine ⟨H_action ((mem_H D _).mpr ⟨(szegoTrace D ha).property,trace_even D hd ha⟩) hb,
    he,fun u hu => cost_strict ?_⟩
  unfold v at *
  rw [representer_pair,map_sub,hu,he,sub_self,mul_zero,map_zero]

end Szego.Geometry.Variation
