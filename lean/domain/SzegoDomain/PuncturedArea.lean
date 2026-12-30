import SzegoDomain.CayleyDensity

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

theorem punctured_change {g : W → ℝ} (hg : ContDiff ℝ 1 g) {ε : ℝ}
    (hε : 0 < ε) (hz : ∀ x, ‖x‖ < ε → g x = 0) :
    (∫ z, g (chart z) ∂weightedPlane n) = ∫ y, g y ∂(target n).surfaceMeasure := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  obtain ⟨a,ha⟩ := normal_factor (target n)
  let f := fun y => g y • barMap n (regPara n (smoothNormal (target n) a y))
  have hf : ContDiff ℝ 1 f := hg.smul ((barMap n).contDiff.comp
    ((regPara n).contDiff.comp (ha.smooth.of_le (by simp))))
  have he (y) (hy : y ∈ (target n).boundary) : normalCl (target n) y * f y = g y • (1:Cl n) := by
    unfold f
    rw [ha.onWall hy,mul_smul_comm,← normalCl,normalCl_unit hy]
  have hh := cayley_flux hf hε (fun x hx => by simp [f,hz x hx])
  rw [← plane_integral (fun z => normalCl (target n) (chart z) * f (chart z)),
    integral_congr_ae ((target n).ae_mem_boundary.mono he)] at hh
  simp only [he _ (chart_wall _),integral_smul_const] at hh
  exact (smul_left_injective ℝ (one_ne_zero : (1:Cl n) ≠ 0)) hh

lemma avoid_point (g : V → ℝ) (hg : ContDiff ℝ 1 g) :
    ∃ u : ℕ → V → ℝ, (∀ j, ContDiff ℝ 1 (u j)) ∧
      (∀ j y, ‖y‖ < scaleTime j → u j y = 0) ∧
      (∀ j y, ‖u j y‖ ≤ ‖g y‖) ∧
      (∀ y ≠ 0, Tendsto (fun j => u j y) atTop (𝓝 (g y))) := by
  have he (j : ℕ) := compact_cut (isCompact_closedBall (0:V) (scaleTime j))
    (isOpen_ball (x := (0:V)) (ε := 2*scaleTime j))
    (closedBall_subset_ball (by linarith [scale_pos j]))
  choose χ hc hu hp hz using he
  refine ⟨fun j y => (1-χ j y)*g y,fun j => (contDiff_const.sub (hc j)).mul hg,?_,?_,?_⟩
  · intro j y hy
    dsimp only
    rw [hp j y (mem_closedBall_zero_iff.mpr hy.le),sub_self,zero_mul]
  · intro j y
    rw [norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (hu j y).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hu j y).1)
  · intro y hy
    have hh := (tendsto_nhdsWithin_iff.mp scale_limit).1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hh.eventually (gt_mem_nhds (half_pos (norm_pos_iff.mpr hy)))] with j hj
    have he : y ∉ ball 0 (2*scaleTime j) := by
      rw [mem_ball_zero_iff];linarith [show scaleTime j < ‖y‖/2 from hj]
    rw [hz j y he,sub_zero,one_mul]


end Half
end Covariance
end Para
end Szego.Geometry
