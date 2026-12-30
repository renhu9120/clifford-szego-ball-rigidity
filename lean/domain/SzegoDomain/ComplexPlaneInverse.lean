import SzegoDomain.PlaneLog
import SzegoDomain.ComplexPlaneBoundary

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

def ZeroFree (hp : p ∈ Ω.inner) : Prop :=
  (∀ x ∈ closure Ω.inner, closed Ω hp x ≠ 0) ∧
  ∀ x ∈ Ω.inner, x ≠ p → rightKernel Ω hp x ≠ 0

def delta (p x : E) := regPara 1 (x-p)

def divisor (hp : p ∈ Ω.inner) (x : E) :=
  ((2*Real.pi)⁻¹:ℝ) • (1:Cl 1) - delta p x * regularPart hp x

def leftInv (hp : p ∈ Ω.inner) := Ring.inverse ∘ closed Ω hp

def rightInv (hp : p ∈ Ω.inner) (x : E) :=
  delta p x * Ring.inverse (divisor hp x)

lemma delta_number (x p : E) : number (delta p x) = point.symm x - point.symm p := by
  rw [delta,number_para,map_sub]

lemma divisor_number (hp : p ∈ Ω.inner) (x : E) :
    number (divisor hp x) = den hp (point.symm x) := by
  rw [divisor,map_sub,map_smul,map_mul,delta_number,map_one,Complex.real_smul,mul_one,
    den,R,value_point]
  rfl

lemma divisor_eq (hp : p ∈ Ω.inner) (hx : x ≠ p) :
    divisor hp x = delta p x * wallL hp x := by
  apply number.injective
  rw [divisor_number,map_mul,delta_number,wallL_number,
    den_eq hp (point.symm.injective.ne hx)]

lemma wallL_inner (hp : p ∈ Ω.inner) (hx : x ∈ Ω.inner) :
    wallL hp x = rightKernel Ω hp x := by
  apply number.injective
  rw [wallL_number,garabedian_inner hp (by
    rwa [domain,mem_preimage,LinearIsometryEquiv.apply_symm_apply]),value_point]

lemma ZeroFree.wallL_ne (h : ZeroFree hp) (hx : x ∈ closure Ω.inner) (hn : x ≠ p) :
    wallL hp x ≠ 0 := by
  by_cases hi : x ∈ Ω.inner
  · rw [wallL_inner hp hi];exact h.2 _ hi hn
  have hw : x ∈ Ω.boundary := by
    rw [← Ω.frontier_inner,Ω.isOpen_inner.frontier_eq]
    exact ⟨hx,hi⟩
  have hf : S hp (point.symm x) ≠ 0 := by
    rw [S,value_point];exact (map_ne_zero_iff number number.injective).mpr (h.1 x hx)
  intro hz
  have he := boundary_differential hp hw
  rw [← wallL_number,hz,map_zero,mul_zero,zero_mul] at he
  exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hf))) he.symm

lemma ZeroFree.divisor_ne (h : ZeroFree hp) (hx : x ∈ closure Ω.inner) :
    divisor hp x ≠ 0 := by
  apply (map_ne_zero_iff number number.injective).mp
  by_cases hn : x = p
  · rw [hn,divisor_number,den_at];exact residue_ne
  rw [divisor_eq hp hn,map_mul,delta_number]
  exact mul_ne_zero (sub_ne_zero.mpr (point.symm.injective.ne hn))
    ((map_ne_zero_iff number number.injective).mpr (h.wallL_ne hx hn))

lemma direct_left (hp : p ∈ Ω.inner) (hx : x ∈ Ω.inner) :
    leftInv hp x = Ring.inverse (kernel Ω hp x) := by
  rw [leftInv,Function.comp_apply,closed_eq Ω hp hx]

lemma rightInv_zero (hp : p ∈ Ω.inner) : rightInv hp p = 0 := by
  rw [rightInv,delta,sub_self,map_zero,zero_mul]

lemma rightInv_eq (hp : p ∈ Ω.inner) (hn : x ≠ p) :
    rightInv hp x = Ring.inverse (wallL hp x) := by
  apply number.injective
  rw [rightInv,map_mul,number_inv,divisor_eq hp hn,map_mul,mul_inv,
    ← mul_assoc,mul_inv_cancel₀ (show number (delta p x) ≠ 0 from by
      rw [delta_number];exact sub_ne_zero.mpr (point.symm.injective.ne hn)),one_mul,number_inv]

lemma direct_right (hp : p ∈ Ω.inner) (hx : x ∈ Ω.inner) (hn : x ≠ p) :
    rightInv hp x = Ring.inverse (rightKernel Ω hp x) := by
  rw [rightInv_eq hp hn,wallL_inner hp hx]


end Szego.Geometry.Para.Plane
