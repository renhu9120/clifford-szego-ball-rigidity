import SzegoDomain.RadialChart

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

variable {η : Space d → ℝ}
open Para.Covariance

namespace Radial

lemma radial_close (h : Radial D η e) (hx : x ∈ D.boundary) :
    ‖radialNormal η x - x‖ ≤ 2*e := by
  rw [radialNormal,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,← (h.wall hx).1,
    Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul (by linarith [(h.wall hx).2.2]) (h.wall_data hx).2.2
    (norm_nonneg _) (by norm_num)

lemma normal_pos (h : Radial D η e) (hx : x ∈ D.boundary) : 0 < ‖radialNormal η x‖ := by
  have hh := (abs_norm_sub_norm_le _ _).trans (h.radial_close hx)
  linarith [(abs_le.mp hh).1,(h.wall hx).2.1,h.small]

lemma same_side (h : Radial D η e) (ha : (0:V) ∈ D.inner) (hx : x ∈ D.boundary)
    {v : V} (hn : ⟪radialNormal η x,v⟫ < 0) : ⟪v,D.normal x⟫ ≤ 0 := by
  by_contra! hh
  have hf := (h.wall_data hx).1
  have hd : DifferentiableAt ℝ (radialLevel η) x :=
    (differentiableAt_id.norm_sq ℝ).sub ((hf.const_add _).pow 2)
  have hl : pd v (radialLevel η) x < 0 := by rw [radial_deriv hf];linarith
  have hg : 0 < pd v D.ρ x := by
    rw [normal_diff D hx]
    exact mul_pos (norm_pos_iff.mpr (D.gradient_ne_zero _ hx)) hh
  have he : 0 < 1 + η x := by rw [← (h.wall hx).1];linarith [(h.wall hx).2.1]
  have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).smul
      (tendsto_const_nhds (x := v)))
  obtain ⟨t,ht₁,ht₂,ht₃⟩ := ((descend hd hl).and ((rises (D.differentiable _) hg).and
    (ht.eventually ((hf.continuousAt.const_add 1).eventually (lt_mem_nhds he))))).exists
  have hw : ‖x+t • v‖ < 1 + η (x+t • v) := by
    rw [radialLevel,radialLevel,(h.wall hx).1,sub_self,sub_neg] at ht₁
    exact (sq_lt_sq₀ (norm_nonneg _) (le_of_lt ht₃)).mp ht₁
  exact (show D.ρ (x+t • v) < 0 from h.inside ha hw).not_ge
    (((show D.ρ x = 0 from hx).symm.trans_lt ht₂).le)

theorem normal (h : Radial D η e) (ha : (0:V) ∈ D.inner) (hx : x ∈ D.boundary) :
    radialNormal η x = ‖radialNormal η x‖ • D.normal x := by
  let u := ‖radialNormal η x‖⁻¹ • radialNormal η x
  have hp := h.normal_pos hx
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have he : radialNormal η x = ‖radialNormal η x‖ • u := (smul_inv_smul₀ hp.ne' _).symm
  suffices u = D.normal x from he.trans (congrArg (‖radialNormal η x‖ • ·) this)
  by_contra hn
  have hi : ⟪u,D.normal x⟫ < 1 := by
    have hv := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))
    rw [norm_sub_sq_real,hu,D.norm_normal_of_mem_boundary hx] at hv
    linarith
  have h₁ : ⟪radialNormal η x,D.normal x-u⟫ < 0 := by
    rw [he,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,hu]
    exact mul_neg_of_pos_of_neg hp (by linarith)
  have h₂ := h.same_side ha hx h₁
  rw [inner_sub_left,real_inner_self_eq_norm_sq,D.norm_normal_of_mem_boundary hx] at h₂
  linarith


end Radial
end Szego.Geometry.Perturb
