import SzegoDomain.Kernel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- A continuous square root with an invertible value is locally analytic
when its square is analytic. This works in the real algebra C(S,ℝ). -/
lemma analytic_of_square {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedCommRing B] [NormedAlgebra ℝ B] [CompleteSpace B] {g : E → B} {x : E}
    (hc : ContinuousAt g x) (hu : IsUnit (g x))
    (ha : AnalyticAt ℝ (fun t => g t * g t) x) : AnalyticAt ℝ g x := by
  let f := fun t : B => t * t
  let b := g x + g x
  have hb : IsUnit b := by
    rw [show b = algebraMap ℝ B 2 * g x by rw [← one_add_one_eq_two,map_add,map_one,add_mul,one_mul]]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)).map (algebraMap ℝ B)).mul hu
  let i : B ≃L[ℝ] B :=
    { toFun := fun y => b*y
      invFun := fun y => Ring.inverse b*y
      map_add' := fun u v => mul_add _ _ _
      map_smul' := fun r y => mul_smul_comm r _ _
      left_inv := fun y => by dsimp;rw [← mul_assoc,Ring.inverse_mul_cancel b hb,one_mul]
      right_inv := fun y => by dsimp;rw [← mul_assoc,Ring.mul_inverse_cancel b hb,one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hf : AnalyticAt ℝ f (g x) := analyticAt_id.fun_mul analyticAt_id
  obtain ⟨p,hp⟩ := hf
  have he : HasFDerivAt f i.toContinuousLinearMap (g x) := by
    have hid := hasFDerivAt_id (𝕜 := ℝ) (g x)
    have e : i.toContinuousLinearMap = g x • ContinuousLinearMap.id ℝ B +
        g x • ContinuousLinearMap.id ℝ B := by
      ext y
      change (g x + g x) * y = g x * y + g x * y
      rw [add_mul]
    rw [e]
    exact hid.fun_mul hid
  have hfd : HasStrictFDerivAt f i.toContinuousLinearMap (g x) := by
    rw [← he.fderiv]
    exact hp.analyticAt.hasStrictFDerivAt
  let R := hfd.toOpenPartialHomeomorph f
  have hm : g x ∈ R.source := hfd.mem_toOpenPartialHomeomorph_source
  have heq : p 1 = (continuousMultilinearCurryFin1 ℝ B B).symm i.toContinuousLinearMap :=
    (continuousMultilinearCurryFin1 ℝ B B).eq_symm_apply.mpr (hp.hasFDerivAt.unique he)
  have hi : AnalyticAt ℝ R.symm ((f ∘ g) x) := (R.hasFPowerSeriesAt_symm hm hp heq).analyticAt
  apply (hi.comp (show AnalyticAt ℝ (f ∘ g) x from ha)).congr
  filter_upwards [hc.preimage_mem_nhds (R.open_source.mem_nhds hm)] with t ht
  exact R.left_inv ht


def distanceFn (S : Set V) : C(V,C(S,ℝ)) :=
  (⟨fun p : V × S => ‖(p.2 : V) - p.1‖,by fun_prop⟩ : C(V × S,ℝ)).curry

lemma distance_unit (S : Set V) {x : V} (hx : x ∉ S) : IsUnit (distanceFn S x) := by
  rw [ContinuousMap.isUnit_iff_forall_isUnit]
  intro y
  exact isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (show (y : V) ≠ x from fun e => hx (e ▸ y.property))))

theorem distance_analytic (S : Set V) [CompactSpace S] {x : V} (hx : x ∉ S) :
    AnalyticAt ℝ (distanceFn S) x := by
  refine analytic_of_square (distanceFn S).continuous.continuousAt (distance_unit S hx) ?_
  let c := fun i : Fin d => (⟨fun y : S => (y : V) i,by fun_prop⟩ : C(S,ℝ))
  let u := fun i (z : V) => c i - (z i) • (1 : C(S,ℝ))
  have he : (fun z => distanceFn S z * distanceFn S z) =
      fun z => ∑ i, u i z * u i z := by
    funext z
    ext y
    change ‖(y : V)-z‖ * ‖(y : V)-z‖ = _
    rw [← sq, EuclideanSpace.real_norm_sq_eq]
    simp [ContinuousMap.sum_apply,u,c,sq]
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro i _
  have hu : AnalyticAt ℝ (u i) x :=
    analyticAt_const.sub (((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt x).smul analyticAt_const)
  exact hu.fun_mul hu

def inversePower (S : Set V) (x : V) := Ring.inverse ((distanceFn S x)^d)

lemma invpow_apply (S : Set V) {x : V} (hx : x ∉ S) (y : S) :
    inversePower S x y = (‖(y : V)-x‖^d)⁻¹ := by
  have h := congrArg (fun g : C(S,ℝ) => g y)
    (Ring.inverse_mul_cancel _ ((distance_unit S hx).pow d))
  change inversePower S x y * (distanceFn S x ^ d) y = 1 at h
  rw [ContinuousMap.pow_apply] at h
  exact eq_inv_of_mul_eq_one_left h

theorem invpow_analytic (S : Set V) [CompactSpace S] {x : V} (hx : x ∉ S) :
    AnalyticAt ℝ (inversePower S) x := by
  have hu := (distance_unit S hx).pow d
  have hi := analyticAt_inverse (𝕜 := ℝ) hu.unit
  rw [hu.unit_spec] at hi
  change AnalyticAt ℝ Ring.inverse ((fun z => distanceFn S z ^ d) x) at hi
  exact hi.comp (f := fun z => distanceFn S z ^ d) (x := x) ((distance_analytic S hx).pow d)

end Szego.Geometry
