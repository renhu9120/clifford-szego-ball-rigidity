import SzegoDomain.JumpPairHalf

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

def J (D : SmoothDomain d) (j : Fin d) (f : V → Ops d) (p : V) :=
  Model.trans d (f p) * conjugateNormal D j p

def Jinv (D : SmoothDomain d) (j : Fin d) (f : V → Ops d) (p : V) :=
  normalMatrix D p * gamma j * Model.trans d (f p)

lemma J_ae (D : SmoothDomain d) (j : Fin d) (h : OperatorWall D) :
    (boundaryTurn D j h : V → Ops d) =ᶠ[ae D.surfaceMeasure] J D j h :=
  boundaryTurn_ae D j h

lemma normal_square (hp : p ∈ D.boundary) :
    normalMatrix D p * normalMatrix D p = 1 := by
  rw [normalMatrix,cliff_sq (axes_frame _),D.norm_normal_of_mem_boundary hp,one_pow,one_smul]

lemma J_rotate (D : SmoothDomain d) (j : Fin d) (f : V → Ops d) (p : V) :
    rotate j (J D j f p) = normalMatrix D p * f p * gamma j := by
  rw [rotate_apply,J,normal_parity,transpose_mul,transpose_mul,transpose_twice,transpose_gamma,
    normalMatrix,transpose_coord,← mul_assoc,← mul_assoc,gamma_sq,one_mul]

lemma Jinv_rotate (D : SmoothDomain d) (j : Fin d) (f : V → Ops d) (p : V) :
    Jinv D j f p = normalMatrix D p * rotate j (f p) * gamma j := by
  rw [Jinv,rotate_apply,mul_assoc (normalMatrix _ _) _ (gamma j),
    mul_assoc (gamma j * _),gamma_sq,mul_one,mul_assoc]

lemma Jinv_J (j : Fin d) (f : V → Ops d) (hp : p ∈ D.boundary) :
    Jinv D j (J D j f) p = f p := by
  rw [Jinv_rotate,J_rotate,mul_assoc (normalMatrix _ _) _ (gamma j),
    mul_assoc _ (gamma j) (gamma j),gamma_sq,mul_one,← mul_assoc,normal_square hp,one_mul]

lemma J_Jinv (j : Fin d) (f : V → Ops d) (hp : p ∈ D.boundary) :
    J D j (Jinv D j f) p = f p := by
  rw [J,Jinv,normal_parity,transpose_mul,transpose_mul,transpose_twice,transpose_gamma,
    normalMatrix,transpose_coord,mul_assoc,mul_assoc (gamma j),
    ← mul_assoc (coords d _),cliff_sq (axes_frame _),D.norm_normal_of_mem_boundary hp,
    one_pow,one_smul,one_mul,gamma_sq,mul_one]

lemma cutRight_congr (D : SmoothDomain d) (j : Fin d) (r : ℝ)
    (he : f =ᶠ[ae D.surfaceMeasure] g) : cutRight D j r f = cutRight D j r g := by
  funext p
  rw [cutRight,cutRight,cutLeft_congr D r (he.fun_comp (rotate j))]

lemma cut_turn (j : Fin d) (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    Jinv D j (cutRight D j r (J D j f)) p = -cutAdj D r f p := by
  have hu : rotate j ∘ J D j f = fun y => normalMatrix D y * f y * gamma j :=
    funext (J_rotate D j f)
  have hN := normal_int hf
  have hh : (fun y => normalMatrix D y * (normalMatrix D y * f y)) =ᶠ[ae D.surfaceMeasure] f := by
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [← mul_assoc,normal_square hy,one_mul]
  have he : cutAdj D r f p = -(normalMatrix D p * cutLeft D r
      (fun y => normalMatrix D y * f y) p) := by
    have hv := adj_normal hr hN p
    have hz : cutAdj D r (fun y => normalMatrix D y * (normalMatrix D y * f y)) =
        cutAdj D r f := by
      funext x
      unfold cutAdj
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hh] with y hy
      exact congrArg (_ * ·) hy
    rwa [hz] at hv
  rw [Jinv_rotate,cutRight,rotate_twice,hu,cutLeft_right hr hN,
    mul_assoc (normalMatrix D p) _ (gamma j),mul_assoc _ (gamma j) (gamma j),
    gamma_sq,mul_one,he,neg_neg]


end Szego.Geometry.Jump
