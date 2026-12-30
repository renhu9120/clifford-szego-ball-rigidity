import SzegoDomain.UnequalAxes

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

def point : ℂ ≃ₗᵢ[ℝ] E := Complex.orthonormalBasisOneI.repr

lemma point_zero (z : ℂ) : point z 0 = z.re := by
  change (Complex.orthonormalBasisOneI.repr z).ofLp 0 = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl

lemma point_one (z : ℂ) : point z 1 = z.im := by
  change (Complex.orthonormalBasisOneI.repr z).ofLp 1 = _
  rw [Complex.orthonormalBasisOneI_repr_apply]
  rfl

lemma point_basis_real : point 1 = axes 2 0 := by
  ext i
  fin_cases i <;> simp [point_zero,point_one,axes]

lemma point_basis_imag : point Complex.I = axes 2 1 := by
  ext i
  fin_cases i <;> simp [point_zero,point_one,axes]

def J := generator (0 : Fin 1)

lemma J_square : J * J = -1 := by
  apply represent_injective 1
  rw [J,gen_pair,gamma_sq,map_neg,map_one]

def fromC : ℂ →ₐ[ℝ] Cl 1 := Complex.lift ⟨J,J_square⟩

lemma fromC_apply (z : ℂ) : fromC z = z.re • (1:Cl 1) + z.im • J := by
  rw [fromC,Complex.lift_apply,Complex.liftAux_apply,Algebra.algebraMap_eq_smul_one]

lemma fromC_I : fromC Complex.I = J := by simp [fromC_apply]

lemma fromC_bijective : Function.Bijective fromC := by
  have hi : Function.Injective fromC := fromC.toRingHom.injective
  have he : Module.finrank ℝ ℂ = Module.finrank ℝ (Cl 1) := by
    rw [Complex.finrank_real_complex,Module.finrank_eq_card_basis (bladeBasis 1)]
    simp
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := fromC.toLinearMap) he).mp hi⟩

def number : Cl 1 ≃ₐ[ℝ] ℂ := (AlgEquiv.ofBijective fromC fromC_bijective).symm
def numberL : Cl 1 ≃L[ℝ] ℂ := number.toLinearEquiv.toContinuousLinearEquiv

lemma number_fromC (z : ℂ) : number (fromC z) = z :=
  (AlgEquiv.ofBijective fromC fromC_bijective).symm_apply_apply z

lemma fromC_number (u : Cl 1) : fromC (number u) = u :=
  (AlgEquiv.ofBijective fromC fromC_bijective).apply_symm_apply u

lemma number_J : number J = Complex.I := by rw [← fromC_I,number_fromC]

lemma number_comm (u v : Cl 1) : u*v = v*u := by
  apply number.injective
  rw [map_mul,map_mul,mul_comm]

lemma unit_iff (u : Cl 1) : IsUnit u ↔ u ≠ 0 := by
  refine ⟨fun h => h.ne_zero,fun h => ?_⟩
  have h' : IsUnit (number u) := isUnit_iff_ne_zero.mpr ((map_ne_zero_iff number number.injective).mpr h)
  exact (fromC_number u) ▸ h'.map fromC

lemma number_bar (u : Cl 1) : number (barMap 1 u) = conj (number u) := by
  obtain ⟨z,rfl⟩ := fromC_bijective.2 u
  have hb : barMap 1 1 = 1 := by
    rw [barMap_eq]
    apply represent_injective 1
    rw [represent_conjugate,map_one,transpose_one]
  rw [number_fromC,← number_fromC (conj z)]
  apply congrArg number
  rw [fromC_apply,map_add,map_smul,map_smul,hb,J,bar_generator,fromC_apply,
    Complex.conj_re,Complex.conj_im,neg_smul,smul_neg]
  rfl


end Szego.Geometry.Para.Plane
