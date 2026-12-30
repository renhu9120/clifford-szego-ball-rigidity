import SzegoDomain.TruncatedSchur

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump
open Szego.Model KS NT
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p x y : Space d} {r t s R : ℝ}
variable {f g : Space d → Ops d}

open KS.Weak
variable {u v : OperatorWall D} {A B : ℝ} {h k : Space d → ℝ}

lemma skew_control (hs : Schur D (kernelSum D 0) A) (u : OperatorWall D) :
    ∃ g : V → ℝ, Control D g (‖(sphereArea d)⁻¹‖^2*(A^2*‖u‖^2)) ∧
      ∀ᵐ x ∂D.surfaceMeasure, ∀ t : ℝ, ‖cutSkew D t u x‖ ≤ g x := by
  refine ⟨_,(positiveK_control hs u).scale (norm_nonneg (sphereArea d)⁻¹),?_⟩
  filter_upwards [(hs.mass ((Lp.memLp u).integrable (by norm_num)).norm).prod_right_ae] with x hx
  intro t
  rw [cutSkew,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi : Integrable (fun y => ‖kernelSum D 0 x y‖ * ‖u y‖) D.surfaceMeasure := hx
  refine (norm_integral_le_of_norm_le (hi.integrableOn (s := away x t))
    (Eventually.of_forall fun _ => norm_mul_le _ _)).trans ?_
  exact setIntegral_le_integral hi (Eventually.of_forall fun _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma Control.on_map (hc : Control D h (A * ‖v‖^2)) (ha : 0 ≤ A)
    (L : OperatorWall D →L[ℝ] OperatorWall D) (he : v = L u) :
    Control D h (A * ‖L‖^2 * ‖u‖^2) := by
  apply hc.grow
  rw [he,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _) ha

lemma hardy_control (D : SmoothDomain d) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : OperatorWall D, u ∈ traceSpace D (coords d) →
      ∃ g : V → ℝ, Control D g (C * ‖u‖^2) ∧
        ∀ᵐ p ∂D.surfaceMeasure, ∀ t : ℝ, 0 < t → ‖cutLeft D t u p‖ ≤ g p := by
  obtain ⟨C,hC,H⟩ := truncated_hardy D hd
  refine ⟨C,hC,fun u hu => ?_⟩
  obtain ⟨g,hg,hp,he,hb⟩ := H ⟨u,hu⟩
  exact ⟨g,⟨hg,hp,by rw [← NT.wall_energy D u];exact he⟩,hb⟩

lemma complement_control (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : OperatorWall D, szegoProjection D u = 0 →
      ∃ g : V → ℝ, Control D g (C * ‖u‖^2) ∧
        ∀ᵐ p ∂D.surfaceMeasure, ∀ t : ℝ, 0 < t → ‖cutLeft D t u p‖ ≤ g p := by
  obtain ⟨B,hB,H⟩ := hardy_control D (by omega)
  obtain ⟨A,hA⟩ := schur_bound D hd
  let C := 2*(‖coords d‖^2*(B*‖normalAction D‖^2) + ‖(sphereArea d)⁻¹‖^2*A^2)
  refine ⟨C,by unfold C;positivity,fun u hu => ?_⟩
  let w := normalAction D u
  obtain ⟨g,hg,hg'⟩ := H w ((orthogonal_complement D hd u).mp hu)
  obtain ⟨k,hk,hk'⟩ := skew_control hA u
  have hs := ((hg.on_map hB (normalAction D) rfl).scale (norm_nonneg (coords d))).sum hk
  refine ⟨_,hs.grow (by unfold C;apply le_of_eq;ring),?_⟩
  have he : (u : V → Ops d) =ᶠ[ae D.surfaceMeasure] fun y => normalMatrix D y * w y := by
    have hh := normal_ae D (normalAction D u)
    rw [normal_twice] at hh
    exact hh
  filter_upwards [D.ae_mem_boundary,hg',hk'] with p hp hv hz
  intro t ht
  have hk₁ : cutSkew D t (fun y => normalMatrix D y * w y) p = cutSkew D t u p := by
    unfold cutSkew
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with y hy
    exact congrArg (_ * ·) hy.symm
  have h₁ := cut_normal ht ((Lp.memLp w).integrable (by norm_num)) p
  rw [hk₁,← cutLeft_congr D t he] at h₁
  rw [eq_sub_of_add_eq h₁]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hz t))
  rw [norm_neg]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (normal_bound hp) (hv t ht) (norm_nonneg _) (norm_nonneg (coords d)))


end Szego.Geometry.Jump
