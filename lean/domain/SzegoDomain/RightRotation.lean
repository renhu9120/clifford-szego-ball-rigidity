import SzegoDomain.EvenTrace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma trace_cycle (u v : Ops d) : Model.tr d (u*v) = Model.tr d (v*u) := by
  unfold Model.tr
  rw [sum_apply,sum_apply]
  change (∑ i, u (v (Model.basis i)) i) = ∑ i, v (u (Model.basis i)) i
  conv_lhs => arg 2; ext i; rw [Model.expand u]
  conv_rhs => arg 2; ext i; rw [Model.expand v]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma trace_transpose (u : Ops d) : Model.tr d (Model.trans d u) = Model.tr d u := by
  unfold Model.tr
  rw [sum_apply,sum_apply]
  exact Finset.sum_congr rfl fun i _ => trans_entry u i i

def axisReflection (j : Fin d) : Ops d →L[ℝ] Ops d :=
  ((ContinuousLinearMap.mul ℝ (Ops d)).flip (gamma j)).comp
    (ContinuousLinearMap.mul ℝ (Ops d) (gamma j))

lemma gamma_sq (j : Fin d) : gamma j * gamma j = 1 := by
  simpa only [coords_axis] using (axes_frame d).sq j

lemma reflection_mul (j : Fin d) (u v : Ops d) :
    axisReflection j (u*v) = axisReflection j u * axisReflection j v := by
  change gamma j * (u*v) * gamma j = gamma j * u * gamma j * (gamma j * v * gamma j)
  simp only [mul_assoc]
  rw [← mul_assoc (gamma j) (gamma j),gamma_sq,one_mul]

lemma reflection_even (j : Fin d) {u : Ops d} (hu : u ∈ evenAlg d) :
    axisReflection j u ∈ evenAlg d := by
  refine Algebra.adjoin_induction (p := fun w _ => axisReflection j w ∈ evenAlg d)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x,y,rfl⟩
    change gamma j * (coords d x * coords d y) * gamma j ∈ _
    rw [← mul_assoc,mul_assoc (gamma j * _),← coords_axis j]
    exact (evenAlg d).mul_mem (even_product _ _) (even_product _ _)
  · intro r
    rw [Algebra.algebraMap_eq_smul_one,map_smul]
    have e : axisReflection j 1 = 1 := by
      change gamma j * 1 * gamma j = _
      rw [mul_one,gamma_sq]
    rw [e]
    exact (evenAlg d).smul_mem (evenAlg d).one_mem _
  · intro u v _ _ h k
    rw [map_add]
    exact (evenAlg d).add_mem h k
  · intro u v _ _ h k
    rw [reflection_mul]
    exact (evenAlg d).mul_mem h k

def rotate (j : Fin d) := (axisReflection j).comp (Model.trans d)

lemma rotate_apply (j : Fin d) (u : Ops d) :
    rotate j u = gamma j * Model.trans d u * gamma j := rfl

lemma rotate_even (j : Fin d) {u : Ops d} (hu : u ∈ evenAlg d) :
    rotate j u ∈ evenAlg d := reflection_even j (even_transpose hu)

lemma rotate_twice (j : Fin d) (u : Ops d) : rotate j (rotate j u) = u := by
  rw [rotate_apply,rotate_apply,transpose_mul,transpose_mul,transpose_gamma,transpose_twice,
    ← mul_assoc (gamma j) (gamma j),gamma_sq,one_mul,mul_assoc,gamma_sq,mul_one]

lemma rotate_isometry (j : Fin d) (u v : Ops d) :
    Model.tr d (Model.trans d (rotate j u) * rotate j v) =
      Model.tr d (Model.trans d u * v) := by
  rw [rotate_apply,rotate_apply,transpose_mul,transpose_mul,transpose_gamma,transpose_twice]
  have e : gamma j * (u * gamma j) * (gamma j * Model.trans d v * gamma j) =
      gamma j * (u * Model.trans d v) * gamma j := by
    simp only [mul_assoc]
    rw [← mul_assoc (gamma j) (gamma j),gamma_sq,one_mul]
  rw [e,trace_cycle,← mul_assoc (gamma j) (gamma j),gamma_sq,one_mul,← trace_transpose,
    transpose_mul,transpose_twice,trace_cycle]

def paraGenerator (j i : Fin d) : Ops d := gamma j * gamma i

lemma rotate_dirac (j : Fin d) {f : V → Ops d} {x : V} (hf : DifferentiableAt ℝ f x) :
    leftD (axes d) (coords d ∘ axes d) (rotate j ∘ f) x =
      Model.trans d (rightD (axes d) (paraGenerator j) f x) * gamma j := by
  have he (v : V) : pd v (rotate j ∘ f) x = rotate j (pd v f x) :=
    DFunLike.congr_fun ((rotate j).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v
  simp only [leftD,rightD,Function.comp_apply,coords_axis,he,rotate_apply,map_sum,
    Finset.sum_mul,paraGenerator,transpose_mul,transpose_gamma,mul_assoc]

theorem rotate_dirac_iff (j : Fin d) {f : V → Ops d} {x : V} (hf : DifferentiableAt ℝ f x) :
    leftD (axes d) (coords d ∘ axes d) (rotate j ∘ f) x = 0 ↔
      rightD (axes d) (paraGenerator j) f x = 0 := by
  rw [rotate_dirac j hf]
  constructor
  · intro h
    have he := congrArg (· * gamma j) h
    rw [mul_assoc,gamma_sq,mul_one,zero_mul] at he
    exact (transpose_twice _).symm.trans ((congrArg (Model.trans d) he).trans (map_zero _))
  · intro h
    rw [h,map_zero,zero_mul]

end Szego.Geometry
