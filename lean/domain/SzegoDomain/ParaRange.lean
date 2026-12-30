import SzegoDomain.ParaAlgebra

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}

def paraElement (x : Space (n+1)) : Cl n :=
  algebraMap ℝ (Cl n) (x 0) + CliffordAlgebra.ι (negForm n) (fun i => x i.succ)

lemma decompose_space (x : Space (n+1)) :
    x = x 0 • axes (n+1) 0 + spatial n (fun i => x i.succ) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [axes,spatial,Fin.succ_ne_zero]

lemma represent_para (x : Space (n+1)) : represent n (paraElement x) = paravector 0 x := by
  rw [paraElement,map_add,AlgHom.commutes,represent_vector,paravector]
  conv_rhs => arg 2; arg 2; rw [decompose_space x]
  rw [map_add,map_smul,coords_axis,mul_add,mul_smul_comm,gamma_sq,Algebra.algebraMap_eq_smul_one]

def generator (i : Fin n) : Cl n := CliffordAlgebra.ι (negForm n) (Pi.single i 1)

lemma represent_generator (i : Fin n) :
    represent n (generator i) = gamma 0 * gamma i.succ := by
  have he : spatial n (Pi.single i 1) = axes (n+1) i.succ := by
    ext j
    refine Fin.cases ?_ (fun k => ?_) j <;>
      simp [spatial,axes,Pi.single_apply,eq_comm]
  rw [generator,represent_vector,he,coords_axis]

lemma represent_range (n : ℕ) : (represent n).range = evenAlg (n+1) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact represent_even x
  apply Algebra.adjoin_le
  rintro _ ⟨u,v,rfl⟩
  refine ⟨conjugate (paraElement u) * paraElement v,?_⟩
  change represent n (conjugate (paraElement u) * paraElement v) = _
  rw [map_mul,represent_conjugate,represent_para,represent_para,paravector,paravector,
    transpose_mul,transpose_coord,transpose_gamma,mul_assoc,← mul_assoc (gamma 0) (gamma 0),
    gamma_sq,one_mul]

def clBasis (n : ℕ) : Module.Basis (Finset (Fin n)) ℝ (Cl n) :=
  (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra.map (CliffordAlgebra.equivExterior (negForm n)).symm

lemma dimension (n : ℕ) : Module.finrank ℝ (Cl n) = Module.finrank ℝ (Spin n) := by
  rw [Module.finrank_eq_card_basis (clBasis n),Fintype.card_finset,
    Module.finrank_fintype_fun_eq_card,Fintype.card_fun,Fintype.card_bool]

lemma gamma_basis (i : Fin d) (s : Blade d) :
    gamma i (Model.basis s) = Model.sign i s • Model.basis (toggle i s) := by
  funext t
  rw [gamma_apply,Pi.smul_apply,smul_eq_mul]
  by_cases h : t = toggle i s
  · subst t
    simp [Model.sign_toggle,Model.basis]
  · have he : toggle i t ≠ s := fun e => h (by rw [← e,toggle_self])
    simp [Model.basis,h,he]

end Para
end Szego.Geometry
