import SzegoDomain.UniformTrace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Perturb

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {e : ℝ} {y : Space d}

lemma hardy_bound (D : SmoothDomain d) (hd : 0 < d)
    (k : traceSpace D (coords d)) (c : Ops d) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ᵐ y ∂D.surfaceMeasure, ‖sphereArea d • k.val y - c‖ ≤ B)
    (hx : x ∈ D.inner) : ‖sphereArea d • hardyField D (coords d) k x - c‖ ≤ B := by
  let z := sphereArea d • hardyField D (coords d) k x - c
  by_cases hz : ‖z‖ = 0
  · exact hz.trans_le hB
  obtain ⟨L,hL,hz'⟩ := exists_dual_vector ℝ z hz
  have h₁ : L z = ‖z‖ := hz'
  have hp : ∀ᵐ y ∂D.surfaceMeasure, (sphereArea d • L) (k.val y) ≤ B + L c := by
    filter_upwards [hb] with y hy
    have hh := (le_abs_self _).trans ((L.le_opNorm (sphereArea d • k.val y - c)).trans
      (by rw [hL,one_mul]))
    have he := hh.trans hy
    rw [map_sub,map_smul,smul_eq_mul] at he
    exact sub_le_iff_le_add.mp he
  have hh := hardy_maximum D hd _ _ k hp x hx
  unfold z at h₁
  rw [← h₁,map_sub,map_smul,sub_le_iff_le_add]
  exact hh

def regularCost (j : Fin d) := ‖rotate j‖ * (‖coords d‖ * ‖gamma j‖)

lemma regular_bound (hd : 2 ≤ d) (j : Fin d) (ha : (0:V) ∈ D.inner) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ y ∈ D.boundary,
      ‖sphereArea d • (cauchyDatum D 0 y - continuousTrace D ha y)‖ ≤ B)
    (hx : x ∈ D.inner) :
    ‖sphereArea d • rightField D j (regularRightTrace D j ha) x‖ ≤ regularCost j * B := by
  let u := datumLp D ha - szegoProjection D (datumLp D ha)
  let v := turn D j (regularRightTrace D j ha)
  have hm : v ∈ traceSpace D (coords d) := by
    unfold v regularRightTrace rightProjection
    rw [turn_twice]
    exact szego_mem _ _
  have he : v = rightAction D (gamma j) (normalAction D u) := by
    unfold v regularRightTrace fundamentalLp
    rw [boundary_intertwining D hd,boundaryTurn,turn_twice]
  let A := ‖coords d‖*‖gamma j‖*B
  have hw : ∀ᵐ y ∂D.surfaceMeasure, ‖sphereArea d • v y - 0‖ ≤ A := by
    rw [he]
    filter_upwards [D.ae_mem_boundary,action_ae D (gamma j) (normalAction D u),normal_ae D u,
      Lp.coeFn_sub (datumLp D ha) (szegoProjection D (datumLp D ha)),(datum_l2 D ha).coeFn_toLp,
      trace_ae D hd ha] with y hy h₁ h₂ h₃ h₄ h₅
    have hu : u y = cauchyDatum D 0 y - continuousTrace D ha y := by
      rw [show u y = _ from h₃,Pi.sub_apply]
      exact congrArg₂ (· - ·) h₄ h₅.symm
    have hn : ‖normalMatrix D y‖ ≤ ‖coords d‖ := by
      simpa only [normalMatrix,D.norm_normal_of_mem_boundary hy,mul_one] using (coords d).le_opNorm (D.normal y)
    rw [h₁,h₂,hu,sub_zero,← smul_mul_assoc,← mul_smul_comm]
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul hn (hb _ hy) (norm_nonneg _) (norm_nonneg (coords d))))
      (norm_nonneg _)).trans_eq ?_)
    unfold A;ring
  have ht := hardy_bound D (by omega) ⟨v,hm⟩ 0 A (by unfold A;positivity) hw hx
  rw [sub_zero] at ht
  rw [rightField,← map_smul]
  refine ((rotate j).le_opNorm _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg (rotate j))).trans_eq ?_)
  unfold regularCost A;ring


end Szego.Geometry.Perturb
