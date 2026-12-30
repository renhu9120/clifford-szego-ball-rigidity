import SzegoDomain.PlanePowers

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def antiAction (J : Ops d) : Ops d →L[ℝ] Ops d :=
  ContinuousLinearMap.mul ℝ (Ops d) J + (ContinuousLinearMap.mul ℝ (Ops d)).flip J

lemma anti_apply (J A : Ops d) : antiAction J A = J*A + A*J := rfl

lemma anti_commutes {u v : V} (hp : ⟪u,v⟫ = 0) (A : Ops d) :
    Commute (antiAction (planeUnit u v) A) (planeUnit u v) := by
  rw [anti_apply]
  show (_ + _) * _ = _ * (_ + _)
  rw [add_mul,mul_add,mul_assoc A,← mul_assoc _ _ A,plane_square hp,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,mul_assoc,add_comm]

lemma transpose_power (A : Ops d) (m : ℕ) :
    Model.trans d (A^m) = (Model.trans d A)^m := by
  induction m with
  | zero => simp [transpose_one]
  | succ m ih => rw [pow_succ,transpose_mul,ih,pow_succ']

lemma plane_real {u v : V} (hp : ⟪u,v⟫ = 0) (y : V) :
    Model.trans d (plane u v y) + plane u v y = (2 * ⟪u,y⟫) • (1 : Ops d) := by
  rw [plane_value,map_add,map_smul,map_smul,map_smul,plane_transpose hp,transpose_one,
    smul_neg,smul_neg,mul_smul,two_smul]
  abel

lemma commutes_plane_bar {u v : V} (hp : ⟪u,v⟫ = 0) {A : Ops d}
    (ha : Commute A (planeUnit u v)) (y : V) : Commute A (Model.trans d (plane u v y)) := by
  rw [show Model.trans d (plane u v y) = _ from eq_sub_of_add_eq (plane_real hp y)]
  exact ((Commute.one_right A).smul_right _).sub_right (commutes_plane ha y)

lemma anti_power {u v : V} (hp : ⟪u,v⟫ = 0) (y : V) (A : Ops d) (m q : ℕ) :
    antiAction (planeUnit u v) (Model.trans d (plane u v y ^ m) * A * plane u v y ^ q) =
      antiAction (planeUnit u v) A * ((Model.trans d (plane u v y))^m * plane u v y ^ q) := by
  let J := planeUnit u v
  let z := plane u v y
  have hm := (commutes_plane_bar hp (Commute.refl J) y).pow_right m
  have hq := (commutes_plane (Commute.refl J) y).pow_right q
  have hc := (commutes_plane_bar hp (anti_commutes hp A) y).pow_right m
  rw [transpose_power,← mul_assoc (antiAction _ A),hc.eq,anti_apply,anti_apply]
  change J * (Model.trans d z ^ m * A * z ^ q) + Model.trans d z ^ m * A * z ^ q * J =
    Model.trans d z ^ m * (J*A+A*J) * z^q
  rw [← mul_assoc J,← mul_assoc J,hm.eq,mul_assoc _ (z^q) J,← hq.eq]
  simp only [z,mul_add,add_mul,mul_assoc]

lemma summed_anti {u v : V} (hp : ⟪u,v⟫ = 0) (y : V) (A : Ops d) (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), antiAction (planeUnit u v)
      (Model.trans d (plane u v y ^ j) * A * plane u v y ^ (m-j)) * ↑(m.choose j)) =
    (2 * ⟪u,y⟫)^m • antiAction (planeUnit u v) A := by
  have hc := (commutes_plane_bar hp ((commutes_plane (Commute.refl (planeUnit u v)) y).symm) y).symm
  simp_rw [anti_power hp,mul_assoc (antiAction _ A) _ (↑(Nat.choose _ _) : Ops d)]
  rw [← Finset.mul_sum,← hc.add_pow,plane_real hp,smul_pow,one_pow,mul_smul_comm,mul_one]

theorem plane_moment {D : SmoothDomain d} {B : V → Ops d} (h : WeightMoments D B)
    {u v : V} (hp : ⟪u,v⟫ = 0) (hv : v ≠ 0) (m : ℕ) :
    (∫ y, ⟪u,y⟫^m • antiAction (planeUnit u v) (B y) ∂D.surfaceMeasure) = 0 := by
  let L := antiAction (planeUnit u v)
  let f := fun j y => Model.trans d (plane u v y ^ j) * B y * plane u v y ^ (m-j)
  have ht (j : ℕ) : Integrable (f j) D.surfaceMeasure ∧ (∫ y, f j y ∂D.surfaceMeasure) = 0 :=
    h _ _ (plane_test D hp hv j) (fun y => (evenAlg d).pow_mem (plane_even u v y) _)
      (plane_test D hp hv (m-j))
  have e (y) : (2:ℝ)^m • (⟪u,y⟫^m • L (B y)) =
      ∑ j ∈ Finset.range (m+1), L (f j y) * ↑(m.choose j) := by
    rw [smul_smul,← mul_pow]
    exact (summed_anti hp y (B y) m).symm
  apply (smul_right_inj (M := Ops d) (by positivity : (2:ℝ)^m ≠ 0)).mp
  rw [smul_zero,← integral_smul]
  change (∫ y, (2:ℝ)^m • (⟪u,y⟫^m • L (B y)) ∂D.surfaceMeasure) = 0
  simp_rw [e]
  rw [integral_finsetSum _ (fun j _ => (L.integrable_comp (ht j).1).mul_const (↑(m.choose j)))]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mul_int (L.integrable_comp (ht j).1),L.integral_comp_comm (ht j).1,(ht j).2,map_zero,zero_mul]

end Para
end Szego.Geometry
