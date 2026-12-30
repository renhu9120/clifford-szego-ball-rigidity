import SzegoDomain.OffCentre
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}

def negForm (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ => (-1 : ℝ))

abbrev Cl (n : ℕ) := CliffordAlgebra (negForm n)

def spatial (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Space (n+1) where
  toFun v := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 v)
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' r v := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma spatial_norm (v : Fin n → ℝ) : negForm n v = -‖spatial n v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ]
  simp [negForm,spatial,sq]

lemma spatial_anti (v : Fin n → ℝ) :
    coords (n+1) (spatial n v) * gamma 0 =
      -(gamma 0 * coords (n+1) (spatial n v)) := by
  have h := cliff_anti (axes_frame (n+1)) (spatial n v) (axes (n+1) 0)
  rw [coords_axis] at h
  apply eq_neg_of_add_eq_zero_left
  simpa [axes,EuclideanSpace.inner_single_right,spatial] using h

def spatialAction (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Ops (n+1) :=
  (LinearMap.mulLeft ℝ (gamma (d := n+1) 0)).comp
    ((coords (n+1)).toLinearMap.comp (spatial n))

lemma spatial_apply (v : Fin n → ℝ) :
    spatialAction n v = gamma 0 * coords (n+1) (spatial n v) := rfl

lemma sandwich_sq {B : Type*} [Ring B] {g w : B} (he : g*g=1) (ha : w*g = -(g*w)) :
    g*w*(g*w) = -(w*w) := by
  rw [← mul_assoc,mul_assoc g w g,ha,mul_neg,neg_mul,← mul_assoc,he,one_mul]

lemma spatial_sq (v : Fin n → ℝ) : spatialAction n v * spatialAction n v =
    algebraMap ℝ (Ops (n+1)) (negForm n v) := by
  let w := coords (n+1) (spatial n v)
  let g : Ops (n+1) := gamma 0
  have h : w * g = -(g*w) := spatial_anti v
  have e : g*g = 1 := gamma_sq _
  have f := sandwich_sq e h
  rw [spatial_apply,f,spatial_norm,Algebra.algebraMap_eq_smul_one]
  unfold w
  rw [cliff_sq (axes_frame _)]
  exact (neg_smul _ _).symm

def represent (n : ℕ) : Cl n →ₐ[ℝ] Ops (n+1) :=
  CliffordAlgebra.lift (negForm n) ⟨spatialAction n,spatial_sq⟩

lemma represent_vector (v : Fin n → ℝ) :
    represent n (CliffordAlgebra.ι (negForm n) v) = gamma 0 * coords (n+1) (spatial n v) :=
  CliffordAlgebra.lift_ι_apply (spatialAction n) spatial_sq v

def conjugate (x : Cl n) := CliffordAlgebra.reverse (CliffordAlgebra.involute x)

theorem represent_conjugate (x : Cl n) :
    represent n (conjugate x) = Model.trans (n+1) (represent n x) := by
  unfold conjugate
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes,CliffordAlgebra.reverse.commutes,AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one,map_smul,transpose_one]
  | ι v =>
    rw [CliffordAlgebra.involute_ι,map_neg,CliffordAlgebra.reverse_ι,map_neg,
      represent_vector,transpose_mul,transpose_gamma,transpose_coord,spatial_anti]
  | mul x y hx hy =>
    rw [map_mul,CliffordAlgebra.reverse.map_mul,map_mul,hx,hy,map_mul,transpose_mul]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add,map_add]

lemma represent_even (x : Cl n) : represent n x ∈ evenAlg (n+1) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes];exact (evenAlg _).algebraMap_mem r
  | ι v => rw [represent_vector,← coords_axis];exact even_product _ _
  | mul x y hx hy => rw [map_mul];exact (evenAlg _).mul_mem hx hy
  | add x y hx hy => rw [map_add];exact (evenAlg _).add_mem hx hy

end Para
end Szego.Geometry
