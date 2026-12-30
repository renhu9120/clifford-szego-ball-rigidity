import SzegoDomain.ComplexPlaneAlgebra

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

lemma linear_split (z : ℂ) : z = z.re • (1:ℂ) + z.im • Complex.I := by
  rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]

lemma plane_gen : gen 1 1 = J := gen_succ (0:Fin 1)

lemma para_point (z : ℂ) : regPara 1 (point z) = fromC z := by
  have h : point z = z.re • (axes 2 0) + z.im • (axes 2 1) := by
    conv_lhs => rw [linear_split z,map_add,map_smul,map_smul,point_basis_real,point_basis_imag]
  rw [h,map_add,map_smul,map_smul,Covariance.para_axis,Covariance.para_axis,
    plane_gen,gen_zero,fromC_apply]

lemma cr_iff {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z) :
    DifferentiableAt ℂ u z ↔
      fderiv ℝ u z Complex.I = Complex.I * fderiv ℝ u z 1 := by
  rw [differentiableAt_iff_restrictScalars ℝ hu]
  constructor
  · rintro ⟨L,hL⟩
    rw [← hL]
    change L Complex.I = Complex.I * L 1
    simpa only [smul_eq_mul,mul_one] using L.map_smul Complex.I (1:ℂ)
  · intro he
    let L := fderiv ℝ u z
    refine ⟨ContinuousLinearMap.mul ℂ ℂ (L 1),?_⟩
    ext w : 1
    change L 1 * w = L w
    change L Complex.I = Complex.I * L 1 at he
    conv_rhs => rw [linear_split w,map_add,map_smul,map_smul,he]
    conv_lhs => arg 2; rw [linear_split w]
    simp only [Complex.real_smul]
    ring

def value (f : E → Cl 1) : ℂ → ℂ := numberL ∘ f ∘ point

lemma value_point (f : E → Cl 1) (x : E) : value f (point.symm x) = number (f x) := by
  rw [value,Function.comp_apply,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma equation_demix (s : Side) (f : E → Cl 1) (x : E) :
    equation s f x ↔ pd (axes 2 1) f x = J * pd (axes 2 0) f x := by
  have he (u v : Cl 1) : u + J * v = 0 ↔ v = J*u := by
    constructor
    · intro h
      have hh := congrArg (J * ·) h
      rw [mul_add,← mul_assoc,J_square,neg_one_mul,mul_zero,← sub_eq_add_neg,sub_eq_zero] at hh
      exact hh.symm
    · intro h
      rw [h,← mul_assoc,J_square,neg_one_mul,add_neg_cancel]
  cases s with
  | left =>
    change (∑ i : Fin 2, gen 1 i * pd (axes 2 i) f x) = 0 ↔ _
    rw [Fin.sum_univ_two,gen_zero,plane_gen,one_mul,he]
  | right =>
    change (∑ i : Fin 2, pd (axes 2 i) f x * gen 1 i) = 0 ↔ _
    rw [Fin.sum_univ_two,gen_zero,plane_gen,mul_one,number_comm _ J,he]

theorem differentiable_value_iff (s : Side) {f : E → Cl 1} {z : ℂ}
    (hf : DifferentiableAt ℝ f (point z)) :
    DifferentiableAt ℂ (value f) z ↔ equation s f (point z) := by
  let L := point.toContinuousLinearEquiv
  have hh := numberL.hasFDerivAt.comp z (hf.hasFDerivAt.comp z L.hasFDerivAt)
  have hu : DifferentiableAt ℝ (value f) z := hh.differentiableAt
  have he (v) : fderiv ℝ (value f) z v = number (pd (point v) f (point z)) :=
    DFunLike.congr_fun hh.fderiv v
  rw [cr_iff hu,he,he,point_basis_real,point_basis_imag,← number_J,← map_mul,
    number.injective.eq_iff,equation_demix]


end Szego.Geometry.Para.Plane
