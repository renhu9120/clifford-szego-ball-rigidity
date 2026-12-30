import SzegoDomain.NormalControl

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Perturb

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {e : ℝ} {y : Space d}

variable {A : Space d →L[ℝ] Space d}

def quad (A : V →L[ℝ] V) (x : V) := ‖x‖^2 + ⟪A x,x⟫ - 1
def ellNormal (A : V →L[ℝ] V) (x : V) := x + A x

structure Form (A : V →L[ℝ] V) : Prop where
  sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫
  pos : ∀ x, 0 ≤ ⟪A x,x⟫

lemma quad_reg (A : V →L[ℝ] V) : ContDiff ℝ ∞ (quad A) :=
  ((contDiff_id.norm_sq ℝ).add (A.contDiff.inner ℝ contDiff_id)).sub contDiff_const

lemma Form.gradient (h : Form A) (x : V) :
    gradient (quad A) x = (2:ℝ) • ellNormal A x := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  have hd := ((hi.norm_sq).add (A.hasFDerivAt.inner ℝ hi)).sub_const (1:ℝ)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,real_inner_smul_left,ellNormal,inner_add_left]
  simp only [id_eq,Pi.add_apply] at hd
  unfold quad
  rw [hd.fderiv]
  simp only [add_apply,innerSL_apply_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,two_smul,two_mul]
  simp only [fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply]
  rw [h.sym v x,real_inner_comm (A x) v]
  ring

lemma Form.normal_ne (h : Form A) (hx : quad A x = 0) : ellNormal A x ≠ 0 := by
  intro hz
  have he : ⟪ellNormal A x,x⟫ = 1 := by
    rw [ellNormal,inner_add_left,real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp hx
  rw [hz,inner_zero_left] at he
  exact zero_ne_one he

def ellipsoid (A : V →L[ℝ] V) (h : Form A) : SmoothDomain d where
  ρ := quad A
  contDiff := quad_reg A
  isCompact_le_one := by
    have hc : IsClosed {x | quad A x ≤ 1} := isClosed_le (quad_reg A).continuous continuous_const
    apply (isCompact_closedBall (0:V) 2).of_isClosed_subset hc
    intro x hx
    change ‖x‖^2 + ⟪A x,x⟫ - 1 ≤ 1 at hx
    rw [mem_closedBall_zero_iff]
    nlinarith [h.pos x]
  gradient_ne_zero x hx := by
    rw [h.gradient];exact smul_ne_zero (by norm_num) (h.normal_ne hx)
  exists_neg := ⟨0,by simp [quad]⟩

lemma ell_zero (h : Form A) : 0 ∈ (ellipsoid A h).inner := by
  change quad A 0 < 0
  simp [quad]

lemma ell_connected (h : Form A) : IsPreconnected (ellipsoid A h).inner := by
  suffices hs : StarConvex ℝ 0 (ellipsoid A h).inner from
    (hs.isPathConnected (ell_zero h)).isConnected.isPreconnected
  intro y hy a b ha hb he
  rw [smul_zero,zero_add]
  change quad A (b • y) < 0
  change quad A y < 0 at hy
  have hv : ‖y‖^2 + ⟪A y,y⟫ < 1 := sub_neg.mp hy
  have ht : b^2 ≤ 1 := by nlinarith
  rw [quad,norm_smul,Real.norm_of_nonneg hb,map_smul,real_inner_smul_left,real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_right ht (add_nonneg (sq_nonneg ‖y‖) (h.pos y))]

lemma ell_unit_normal (h : Form A) (hx : x ∈ (ellipsoid A h).boundary) :
    ellNormal A x = ‖ellNormal A x‖ • (ellipsoid A h).normal x := by
  have hg : gradient (ellipsoid A h).ρ x = (2:ℝ) • ellNormal A x := h.gradient _
  have hn := norm_pos_iff.mpr (h.normal_ne hx)
  rw [SmoothDomain.normal,hg,norm_smul,Real.norm_of_nonneg (by norm_num),smul_smul,smul_smul]
  conv_lhs => rw [← one_smul ℝ (ellNormal A x)]
  congr 1
  field_simp


end Szego.Geometry.Perturb
