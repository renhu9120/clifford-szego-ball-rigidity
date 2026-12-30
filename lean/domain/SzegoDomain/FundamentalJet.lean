import SzegoDomain.InverseObstruction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}

def shape (v : V) (i : Fin d) :=
  coords d (axes d i) - ((d:ℝ) * ⟪v,axes d i⟫) • coords d v

lemma sandwich {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {u v : A} {p : ℝ}
    (hu : u*u = 1) (hv : v*v = 1) (ha : u*v+v*u = (2*p) • (1:A)) (b : ℝ) :
    (u - (b*p) • v) * v * (u - (b*p) • v) =
      ((2-2*b)*p) • u - v + (b^2*p^2) • v := by
  have he : u*v*u = (2*p) • u - v := by
    have h := congrArg (· * u) ha
    rw [add_mul,mul_assoc v u u,hu,mul_one,smul_mul_assoc,one_mul] at h
    exact eq_sub_of_add_eq h
  rw [sub_mul,smul_mul_assoc,hv,mul_sub,sub_mul,he,smul_mul_assoc,one_mul,mul_smul_comm,
    sub_mul,mul_assoc,hv,mul_one,smul_mul_assoc,one_mul]
  module

theorem shape_defect {v : V} (hv : ‖v‖ = 1) :
    defect (coords d v) (shape v) = (((d:ℝ)-1)*(d-2:ℝ)) • coords d v := by
  have hs : coords d v * coords d v = 1 := by
    rw [cliff_sq (axes_frame d),hv,one_pow,one_smul]
  have hi := (inverse_pair hs).2
  have hp (i : Fin d) : shape v i * Ring.inverse (coords d v) * shape v i =
      ((2-2*(d:ℝ))*⟪v,axes d i⟫) • coords d (axes d i) - coords d v +
        ((d:ℝ)^2*⟪v,axes d i⟫^2) • coords d v := by
    rw [hi]
    refine sandwich ((axes_frame d).sq i) hs ?_ _
    rw [cliff_anti (axes_frame d),real_inner_comm]
  have hh : (∑ i, ⟪v,axes d i⟫^2) = 1 := by
    have h := (axes d).sum_inner_mul_inner v v
    simp_rw [real_inner_comm v,← sq] at h
    rwa [real_inner_self_eq_norm_sq,hv,one_pow] at h
  unfold defect
  simp_rw [hp,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_smul]
  rw [← Finset.smul_sum,expand_frame,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum,← Finset.sum_smul,hh,one_smul]
  module

theorem shape_obstruction (hd : 2 < d) {v : V} (hv : ‖v‖ = 1) :
    Obstructed (coords d v) (shape v) := by
  have hi := unit_vector (show v ≠ 0 from norm_pos_iff.mp (hv.symm ▸ one_pos))
  have hd' : (2:ℝ) < d := by exact_mod_cast hd
  refine ⟨hi,?_⟩
  rw [shape_defect hv]
  intro h
  exact hi.ne_zero ((smul_eq_zero.mp h).resolve_left (mul_ne_zero (by linarith) (by linarith)))

lemma shape_cont (i : Fin d) : Continuous (fun v => shape v i) := by unfold shape;fun_prop

end Szego.Geometry.Pole
