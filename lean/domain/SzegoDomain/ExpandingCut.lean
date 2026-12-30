import SzegoDomain.HalfHardy

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

variable {g : (Fin n → ℝ) → Cl n}

variable {z : Fin n → ℝ} {r : ℝ}

structure Cut (n : ℕ) where
  χ : Space (n+1) → ℝ
  C : ℝ
  pos : 0 < C
  smooth : ContDiff ℝ 1 χ
  range : ∀ x, χ x ∈ Icc (0:ℝ) 1
  bound : ∀ x, ‖fderiv ℝ χ x‖ ≤ C
  near : ∀ x, ‖x‖ < 1 → χ x = 1
  far : ∀ x, 2 < ‖x‖ → χ x = 0

lemma has_cut (n : ℕ) : Nonempty (Cut n) := by
  obtain ⟨χ,hχ,hu,he,hz⟩ := compact_cut (isCompact_closedBall (0:Space (n+1)) 1)
    isOpen_ball (closedBall_subset_ball (by norm_num : (1:ℝ) < 2))
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0:Space (n+1)) 2).exists_bound_of_continuousOn
    (hχ.continuous_fderiv one_ne_zero).continuousOn
  have hh (y : Space (n+1)) (hy : 2 < ‖y‖) : χ y = 0 :=
    hz y (by rw [mem_ball_zero_iff,not_lt]; exact hy.le)
  refine ⟨χ,|K|+1,by positivity,hχ,hu,?_,fun y hy =>
    he y (mem_closedBall_zero_iff.mpr hy.le),hh⟩
  intro y
  by_cases hy : ‖y‖ ≤ 2
  · exact (hK _ (mem_closedBall_zero_iff.mpr hy)).trans (by linarith [le_abs_self K])
  have heq : χ =ᶠ[𝓝 y] (fun _ => 0) :=
    (continuousAt_id.norm.eventually (lt_mem_nhds (lt_of_not_ge hy))).mono hh
  rw [heq.fderiv_eq]
  simp; positivity

namespace Cut

variable (c : Cut n)

def atScale (c : Cut n) (s : ℝ) (x : W) := c.χ (s • x)

lemma reg (s : ℝ) : ContDiff ℝ 1 (c.atScale s) :=
  c.smooth.comp ((contDiff_const (c := s)).smul (contDiff_id (E := W)))

lemma scaled_near (ht : 0 < t) (hx : t*‖x‖ < 1) : c.atScale t x = 1 :=
  c.near _ (by rwa [norm_smul,Real.norm_of_nonneg ht.le])

lemma scaled_far (ht : 0 < t) (hx : 2 < t*‖x‖) : c.atScale t x = 0 :=
  c.far _ (by rwa [norm_smul,Real.norm_of_nonneg ht.le])

lemma scaled_limit (x : W) : Tendsto (fun j => c.atScale (scaleTime j) x) atTop (𝓝 1) := by
  have he := (tendsto_nhdsWithin_iff.mp scale_limit).1.mul_const ‖x‖
  rw [zero_mul] at he
  exact tendsto_const_nhds.congr' ((he.eventually (gt_mem_nhds one_pos)).mono
    fun j hj => (c.scaled_near (scale_pos j) hj).symm)

lemma grad_bound (ht : 0 < t) (x : W) (v : W) (hv : ‖v‖ = 1) :
    ‖pd v (c.atScale t) x‖ ≤ t*c.C := by
  have he := ((c.smooth.differentiable one_ne_zero _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t))
  have hh : pd v (c.atScale t) x = fderiv ℝ c.χ (t • x) (t • v) :=
    DFunLike.congr_fun he.fderiv v
  rw [hh]
  refine ((fderiv ℝ c.χ (t • x)).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg ht.le,hv,mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_left (c.bound _) ht.le

lemma grad_zero (ht : 0 < t) (hx : t*‖x‖ < 1 ∨ 2 < t*‖x‖) (v : W) :
    pd v (c.atScale t) x = 0 := by
  have hu : ContinuousAt (fun y : W => t*‖y‖) x := continuousAt_const.mul continuousAt_id.norm
  rcases hx with h|h
  · have he : c.atScale t =ᶠ[𝓝 x] (fun _ => 1) :=
      (hu.eventually (gt_mem_nhds h)).mono fun _ hh => c.scaled_near ht hh
    simp [pd,he.fderiv_eq]
  · have he : c.atScale t =ᶠ[𝓝 x] (fun _ => 0) :=
      (hu.eventually (lt_mem_nhds h)).mono fun _ hh => c.scaled_far ht hh
    simp [pd,he.fderiv_eq]

end Cut

end Half
end Covariance
end Para
end Szego.Geometry
