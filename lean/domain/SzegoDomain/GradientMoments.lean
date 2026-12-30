import SzegoDomain.PowerSpan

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

def wedgeMap (v : V) : V →L[ℝ] Ops d :=
  ((ContinuousLinearMap.mul ℝ (Ops d)).flip (coords d v)).comp (coords d) -
    (innerSL ℝ v).smulRight 1

lemma wedge_apply (u v : V) :
    wedgeMap v u = coords d u * coords d v - ⟪v,u⟫ • (1 : Ops d) := rfl

def bracket (v : V) (A : Ops d) : V →L[ℝ] Ops d :=
  (antiAction A).comp (wedgeMap v)

lemma bracket_apply (v : V) (A : Ops d) (u : V) :
    bracket v A u = antiAction (wedgeMap v u) A := add_comm _ _

lemma wedge_perp {u : V} (hu : u ≠ 0) (v : V) :
    ∃ w : V, ⟪u,w⟫ = 0 ∧ wedgeMap v u = planeUnit u w := by
  let r := ⟪v,u⟫ / ‖u‖^2
  have hp := norm_pos_iff.mpr hu
  have he : r*‖u‖^2 = ⟪v,u⟫ := div_mul_cancel₀ _ (by positivity)
  refine ⟨v-r • u,?_,?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,real_inner_comm]
    exact sub_self _
  · rw [wedge_apply,planeUnit,map_sub,map_smul,mul_sub,mul_smul_comm,
      cliff_sq (axes_frame d),smul_smul,he]

variable {D : SmoothDomain d} {B : Space d → Ops d}

lemma WeightMoments.direction (h : WeightMoments D B) (u v : V) (m : ℕ) :
    (∫ y, ⟪u,y⟫^m • bracket v (B y) u ∂D.surfaceMeasure) = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  obtain ⟨w,hp,he⟩ := wedge_perp hu v
  simp_rw [bracket_apply,he]
  by_cases hw : w = 0
  · simp [hw,planeUnit,anti_apply]
  exact plane_moment h hp hw m

lemma bracket_integrable (h : WeightMoments D B) (v : V) {g : V → V} (hg : Continuous g) :
    Integrable (fun y => bracket v (B y) (g y)) D.surfaceMeasure := by
  have hc := ((wedgeMap v).continuous.comp hg)
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc.continuousOn
  have hbound : ∀ᵐ y ∂D.surfaceMeasure, ‖wedgeMap v (g y)‖ ≤ C :=
    D.ae_mem_boundary.mono fun y hy => hC y hy
  let L := ContinuousLinearMap.mul ℝ (Ops d)
  exact (L.integrable_of_bilin_of_bdd_right C h.base.1 hc.aestronglyMeasurable hbound).add
    (L.integrable_of_bilin_of_bdd_left C hc.aestronglyMeasurable hbound h.base.1)

lemma grad_cont {f : V → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) :=
  (toDual ℝ V).symm.continuous.comp (hf.continuous_fderiv (by simp))

lemma grad_linear_power (u x : V) (m : ℕ) :
    gradient (coordFn u ^ m) x = ((m : ℝ) * ⟪u,x⟫^(m-1)) • u := by
  have hh := (hasDerivAt_pow m ⟪u,x⟫).comp_hasFDerivAt x (innerSL ℝ u).hasFDerivAt
  have he : HasGradientAt (coordFn u ^ m) (((m : ℝ) * ⟪u,x⟫^(m-1)) • u) x := by
    change HasFDerivAt _ (toDual ℝ V _) _
    rw [map_smul]
    exact hh
  exact he.gradient

theorem WeightMoments.gradient_zero (h : WeightMoments D B) {f : V → ℝ}
    (hf : f ∈ powerSpace d) (v : V) :
    ContDiff ℝ 1 f ∧ (∫ y, bracket v (B y) (gradient f y) ∂D.surfaceMeasure) = 0 := by
  refine Submodule.span_induction (p := fun g _ => ContDiff ℝ 1 g ∧
    (∫ y, bracket v (B y) (gradient g y) ∂D.surfaceMeasure) = 0) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨u,m,rfl⟩
    refine ⟨(innerSL ℝ u).contDiff.pow m,?_⟩
    simp_rw [grad_linear_power,map_smul,mul_smul]
    rw [integral_smul,h.direction,smul_zero]
  · exact ⟨contDiff_const,by simp [gradient]⟩
  · rintro g k _ _ ⟨hg,hg'⟩ ⟨hk,hk'⟩
    have he (x) : gradient (g+k) x = gradient g x + gradient k x := by
      unfold gradient
      rw [((hg.differentiable (by simp) x).hasFDerivAt.add
        (hk.differentiable (by simp) x).hasFDerivAt).fderiv,map_add]
    refine ⟨hg.add hk,?_⟩
    simp_rw [he,map_add]
    rw [integral_add (bracket_integrable h v (grad_cont hg))
      (bracket_integrable h v (grad_cont hk)),hg',hk',add_zero]
  · rintro c g _ ⟨hg,hg'⟩
    have he (x) : gradient (c • g) x = c • gradient g x := by
      unfold gradient
      rw [((hg.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv,map_smul]
    refine ⟨hg.const_smul c,?_⟩
    simp_rw [he,map_smul]
    rw [integral_smul,hg',smul_zero]


lemma grad_radius (z x : V) (m : ℕ) :
    gradient (fun y => (‖y-z‖^2)^(m+1)) x =
      (2 * ((m:ℝ)+1)) • ((‖x-z‖^2)^m • (x-z)) := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq
  have hh := (hasDerivAt_pow (m+1) (‖x-z‖^2)).comp_hasFDerivAt x hd
  simp only [id_eq,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,ContinuousLinearMap.comp_id] at hh
  have he : HasGradientAt (fun y => (‖y-z‖^2)^(m+1))
      ((2 * ((m:ℝ)+1)) • ((‖x-z‖^2)^m • (x-z))) x := by
    change HasFDerivAt _ (toDual ℝ V _) _
    rw [map_smul,map_smul]
    have ht : (toDual ℝ V) (x-z) = innerSL ℝ (x-z) := rfl
    rw [ht,smul_smul,show 2 * ((m:ℝ)+1) * (‖x-z‖^2)^m =
      (((m:ℝ)+1) * (‖x-z‖^2)^m) * 2 by ring,mul_smul,two_smul]
    rw [two_smul] at hh
    exact hh
  exact he.gradient

lemma WeightMoments.radius_power (h : WeightMoments D B) (v z : V) (m : ℕ) :
    (∫ y, (‖y-z‖^2)^m • bracket v (B y) (y-z) ∂D.surfaceMeasure) = 0 := by
  have he := (h.gradient_zero (radial_mem z (m+1)) v).2
  simp_rw [grad_radius,map_smul] at he
  rw [integral_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (by positivity)

end Para
end Szego.Geometry
