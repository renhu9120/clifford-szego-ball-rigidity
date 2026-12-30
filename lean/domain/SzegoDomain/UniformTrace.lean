import SzegoDomain.UniformOperator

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

theorem trace_estimate (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : SmoothDomain d) (ha : (0:Space d) ∈ D.inner) (e : ℝ),
      Round D e → 2*sizeK d*e ≤ 1/2 → ∀ x ∈ D.boundary,
        ‖sphereArea d • continuousTrace D ha x - 1‖ ≤ C*e ∧
        ‖sphereArea d • (cauchyDatum D 0 x - continuousTrace D ha x)‖ ≤ C*e := by
  have hp : 0 < d := by omega
  obtain ⟨A,hA,hq⟩ := source_bound d hp
  let B := 2*(A+‖(1:Ops d)‖)
  have hb : 0 ≤ B := by unfold B;positivity
  have hk := sizeK_nonneg d
  refine ⟨A+2*sizeK d*B,by positivity,fun D ha e h hs => ?_⟩
  let f := continuousTrace D ha
  let σ := sphereArea d
  have hσ : 0 < σ := sphereArea_pos hp
  obtain ⟨p,hp',hm⟩ := D.isCompact_boundary.exists_isMaxOn
    (D.boundary_nonempty hp) (trace_continuous D hd ha).norm
  have hh (x) (hx : x ∈ D.boundary) :
      ‖σ • (cauchyDatum D 0 x - f x)‖ ≤ 2*sizeK d*e*(σ*‖f p‖) := by
    have he : integralOp D 0 f x + σ • f x = σ • cauchyDatum D 0 x := equation_everywhere D hd ha x
    rw [smul_sub,← he,add_sub_cancel_right]
    exact (h.operator_bound hd hx (f := f) (B := ‖f p‖) (fun _ hy => hm hy)).trans_eq
      (by unfold σ;ring)
  have hmax : σ*‖f p‖ ≤ B := by
    have hu := norm_sub_le_norm_sub_add_norm_sub (σ • f p) (σ • cauchyDatum D 0 p) 0
    rw [sub_zero,sub_zero,norm_sub_rev,← smul_sub σ (cauchyDatum D 0 p) (f p),norm_smul,Real.norm_of_nonneg hσ.le] at hu
    have hv := norm_sub_le_norm_sub_add_norm_sub (σ • cauchyDatum D 0 p) 1 0
    rw [sub_zero,sub_zero] at hv
    have hw : ‖σ • cauchyDatum D 0 p - 1‖ ≤ A * e := hq D e h p hp'
    unfold B
    linarith [hh p hp',mul_le_mul_of_nonneg_right hs
      (mul_nonneg hσ.le (norm_nonneg (f p))),mul_le_mul_of_nonneg_left h.small hA.le,
      norm_nonneg (1:Ops d)]
  intro x hx
  have he := h.nonneg
  have hv := (hh x hx).trans (mul_le_mul_of_nonneg_left hmax (by positivity))
  have hw := norm_sub_le_norm_sub_add_norm_sub (σ • f x) (σ • cauchyDatum D 0 x) 1
  rw [norm_sub_rev (σ • f x) (σ • cauchyDatum D 0 x),← smul_sub σ (cauchyDatum D 0 x) (f x)] at hw
  have hu : ‖σ • cauchyDatum D 0 x - 1‖ ≤ A*e := hq D e h x hx
  change ‖σ • f x - 1‖ ≤ _ ∧ ‖σ • (cauchyDatum D 0 x - f x)‖ ≤ _
  constructor <;> linarith [mul_nonneg hA.le he]


end Szego.Geometry.Perturb
