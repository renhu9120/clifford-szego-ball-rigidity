import SzegoDomain.OpenConsequences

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


def squareDistance (a x : V) := 1 - 2*⟪x,a⟫ + ‖x‖^2*‖a‖^2
def ballNumerator (a x : V) := (1:Ops d) - coords d x * coords d a

lemma numerator_square (a x : V) :
    ballNumerator a x * Model.trans d (ballNumerator a x) =
    squareDistance a x • (1:Ops d) := by
  unfold ballNumerator
  rw [map_sub,transpose_one,transpose_mul,transpose_coord,transpose_coord,sub_mul,
    one_mul,mul_sub,mul_one,mul_assoc (coords d x),← mul_assoc (coords d a) (coords d a),
    cliff_sq (axes_frame d),smul_mul_assoc,one_mul,mul_smul_comm,cliff_sq (axes_frame d)]
  have he := cliff_anti (axes_frame d) x a
  rw [squareDistance,add_smul,sub_smul (1:ℝ) _ (1:Ops d),one_smul,← he,
    smul_smul,mul_comm (‖a‖^2)]
  abel

lemma reflected_scale (ha : a ≠ 0) (x : V) :
    squareDistance a x = (‖a‖*‖x-reflectedPole 0 a 1‖)^2 := by
  have hp := norm_pos_iff.mpr ha
  rw [squareDistance,reflectedPole,sub_zero,zero_add,mul_pow,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp
  ring

lemma kelvin_formula (hd : 0 < d) (ha : a ≠ 0) (x : V) :
    kelvinKernel 0 a 1 x =
    (sphereArea d * Real.sqrt (squareDistance a x)^d)⁻¹ • ballNumerator a x := by
  have hp := norm_pos_iff.mpr ha
  have hs := sphereArea_pos hd
  have hn : coords d (x-reflectedPole 0 a 1) * coords d a = -ballNumerator a x := by
    rw [reflectedPole,sub_zero,zero_add,map_sub,map_smul,sub_mul,smul_mul_assoc,
      cliff_sq (axes_frame d),smul_smul,div_mul_cancel₀ _ (by positivity),one_pow,one_smul,ballNumerator,neg_sub]
  rw [kelvinKernel,kelvinFactor,sub_zero,mul_one,cauchy,smul_mul_assoc,mul_smul_comm,
    hn,smul_smul,smul_neg,← neg_smul,reflected_scale ha,Real.sqrt_sq (by positivity)]
  congr 1
  rw [mul_pow,mul_inv_rev,mul_inv_rev,one_div,inv_pow,div_eq_mul_inv]
  ring

theorem ball_formula (hd : 2 ≤ d) (ha : a ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ closure D.inner) :
    0 < squareDistance a x ∧ closedKernel D ha x =
    (sphereArea d * Real.sqrt (squareDistance a x)^d)⁻¹ • ballNumerator a x := by
  have hp : 0 < d := by omega
  by_cases hn : a = 0
  · subst a
    have hh := projected_centre D hd ha one_pos he
    have hv := (closed_inner D ha).trans (hh.interior hp)
    have hu := hv.of_subset_closure (closed_continuous D hd ha) continuousOn_const
      subset_closure (Subset.refl _) hx
    simpa [squareDistance,ballNumerator] using (And.intro one_pos hu : 0 < (1:ℝ) ∧ _)
  have ht := reflected_representative D hd ha one_pos he hn
  have hi := (closed_inner D ha).trans (ht.interior hp)
  have hcl : ContinuousOn (kelvinKernel 0 a 1) (closure D.inner) :=
    fun _ hy => (ht.smooth _ hy).continuousAt.continuousWithinAt
  have hv := hi.of_subset_closure (closed_continuous D hd ha) hcl subset_closure
    (Subset.refl _) hx
  refine ⟨?_,hv.trans (kelvin_formula hp hn x)⟩
  have hu : x ≠ reflectedPole 0 a 1 := fun e =>
    reflected_outside one_pos (he ▸ ha) hn (e ▸ he ▸ hx)
  rw [reflected_scale hn]
  exact pow_pos (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr (sub_ne_zero.mpr hu))) _


end Szego.Geometry.Variation
