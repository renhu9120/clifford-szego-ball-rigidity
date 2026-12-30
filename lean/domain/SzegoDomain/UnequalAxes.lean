import SzegoDomain.EllipsoidError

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

def squeeze (v : V) (t : ℝ) := t • (innerSL ℝ v).smulRight v

lemma squeeze_val (v x : V) (t : ℝ) : squeeze v t x = (t*⟪v,x⟫) • v := by
  rw [squeeze,smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_smul]

lemma squeeze_form (v : V) {t : ℝ} (ht : 0 ≤ t) : Form (squeeze v t) := by
  constructor
  · intro x y
    rw [squeeze_val,squeeze_val,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm x v];ring
  · intro x
    rw [squeeze_val,real_inner_smul_left,mul_assoc,← sq]
    positivity

lemma squeeze_norm {v : V} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖squeeze v t‖ ≤ t := by
  apply ContinuousLinearMap.opNorm_le_bound _ ht
  intro x
  rw [squeeze_val,norm_smul,hv,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq (by rw [hv,one_mul])) ht

lemma not_ball {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫ = 0)
    {t : ℝ} (ht : 0 < t) :
    ¬ ∃ a : V, ∃ R : ℝ, 0 < R ∧
      (ellipsoid _ (squeeze_form v ht.le)).inner = ball a R := by
  let D := ellipsoid _ (squeeze_form v ht.le)
  have eq (y : V) : D.ρ y = ‖y‖^2+t*⟪v,y⟫^2-1 := by
    change quad (squeeze v t) y = _
    rw [quad,squeeze_val,real_inner_smul_left];ring
  rintro ⟨a,R,hr,he⟩
  have h (y : V) : D.ρ y = 0 ↔ ‖y-a‖ = R := by
    change y ∈ D.boundary ↔ _
    rw [← D.frontier_inner]
    change y ∈ frontier (ellipsoid _ (squeeze_form v ht.le)).inner ↔ _
    rw [he,frontier_ball _ hr.ne',mem_sphere,dist_eq_norm]
  have hp (y : V) (hy : D.ρ y = 0) : ⟪y,a⟫ = 0 ∧ ‖y‖^2+‖a‖^2 = R^2 := by
    have hn : D.ρ (-y) = 0 := by rw [eq,norm_neg,inner_neg_right,neg_sq,← eq];exact hy
    have h1 := congrArg (· ^ 2) ((h _).mp hy)
    have h2 := congrArg (· ^ 2) ((h _).mp hn)
    rw [norm_sub_sq_real] at h1 h2
    rw [norm_neg,inner_neg_left] at h2
    constructor <;> linarith
  have hw' := (hp w (by rw [eq,hw,ho];ring)).2
  let c := (Real.sqrt (1+t))⁻¹
  have hc : c^2*(1+t) = 1 := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  have hm : D.ρ (c • v) = 0 := by
    rw [eq,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one]
    linarith
  have hl := (hp _ hm).2
  rw [norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs] at hl
  rw [hw] at hw'
  have h1 : c^2 = 1 := by linarith
  rw [h1] at hc
  linarith

theorem example_units (n : ℕ) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    ∃ (D : SmoothDomain (n+1)) (ha : (0:Space (n+1)) ∈ D.inner),
      D.inner = {x | ‖x‖^2 + t * (x 0)^2 < 1} ∧
      IsPreconnected D.inner ∧ BothUnits D ha ∧
      ¬ ∃ a, ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  obtain ⟨ε,hε,H⟩ := ellipsoid_units n hn
  let b := axes (n+1)
  let i : Fin (n+1) := ⟨1,by omega⟩
  refine ⟨ε,hε,fun t ht he => ?_⟩
  let h := squeeze_form (b 0) ht.le
  have hj : (ellipsoid _ h).inner = {x | ‖x‖^2 + t * (x 0)^2 < 1} := by
    ext y
    change quad (squeeze (b 0) t) y < 0 ↔ _
    simp only [quad,squeeze_val,real_inner_smul_left,sub_neg,Set.mem_ofPred_eq]
    rw [show ⟪b 0,y⟫ = y 0 from Para.Covariance.Half.north_inner y,mul_assoc,← sq]
  exact ⟨_,ell_zero h,hj,ell_connected h,
    H _ h ((squeeze_norm (b.orthonormal.1 0) ht.le).trans_lt he),
    not_ball (b.orthonormal.1 0) (b.orthonormal.1 i)
      (b.inner_eq_zero (show (0 : Fin (n+1)) ≠ i by simp [i])) ht⟩


end Szego.Geometry.Perturb
