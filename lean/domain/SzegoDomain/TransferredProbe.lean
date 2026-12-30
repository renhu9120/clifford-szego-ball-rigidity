import SzegoDomain.HalfAnnihilator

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

lemma cayley_closed (hx : x ∈ closedUpper n) : cayley x ∈ closure (target n).inner := by
  rw [(target n).closure_inner]
  change (target n).ρ (cayley x) ≤ 0
  rw [cayley_height hx]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (weight_pos hx).le) hx

lemma pull_probe {K : W → Cl n}
    (hk : ∀ y ∈ closure (target n).inner, ContDiffAt ℝ 1 K y)
    (he : ∀ y ∈ (target n).inner, equation .right K y) :
    ∃ B, Probe (pullR K) B := by
  obtain ⟨A,hA⟩ := (target n).isCompact_closure_inner.exists_bound_of_continuousOn
    (f := K) (fun y hy => (hk y hy).continuousAt.continuousWithinAt)
  have hb : 0 ≤ factorCost n := norm_nonneg _
  refine ⟨factorCost n * |A|,mul_nonneg hb (abs_nonneg _),fun x hx => ?_,fun x hx =>
    field_eq .right (upper_sub hx) (hk _ (cayley_closed (upper_sub hx))) (he _ (cayley_into hx))⟩
  refine ⟨field_reg .right hx (hk _ (cayley_closed hx)),(field_bound .right hx K).trans ?_⟩
  rw [mul_assoc,mul_comm |A|]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((hA _ (cayley_closed hx)).trans (le_abs_self _)) (pow_nonneg (size_pos hx).le _)) hb

lemma chart_product (K φ : W → Cl n) (z : Z) :
    pullR K (plane z) * transport .left φ z =
      -(areaWeight z • (K (chart z) * normalCl (target n) (chart z) * φ (chart z))) := by
  have he : -( -mult z * mult z) = areaWeight z • normalCl (target n) (chart z) := chart_spin z
  change (K (chart z) * -mult z) * (mult z * φ (chart z)) = _
  rw [← mul_assoc,mul_assoc (K _) (-mult z),show -mult z * mult z = -(areaWeight z • normalCl (target n) (chart z)) by rw [← he,neg_neg],mul_neg,neg_mul,
    mul_smul_comm,smul_mul_assoc]

theorem ball_vanish (hn : 0 < n) (hr : 1 < r) {φ K : W → Cl n}
    (h : Trace .left r f (transport .left φ))
    (hk : ∀ y ∈ closure (target n).inner, ContDiffAt ℝ 1 K y)
    (he : ∀ y ∈ (target n).inner, equation .right K y) :
    (∫ y, K y * normalCl (target n) y * φ y ∂(target n).surfaceMeasure) = 0 := by
  obtain ⟨B,hB⟩ := pull_probe hk he
  have hh := annihilate hn hr h hB
  simp only [chart_product,integral_neg,neg_eq_zero] at hh
  rw [← (cayley_measure hn).map_eq,chart_embedding.integral_map,plane_integral]
  exact hh

def outsideKernel (a y : W) := invFactor (y-a)

lemma outside_reg (ha : a ∉ closure D.inner) (hx : x ∈ closure D.inner) :
    ContDiffAt ℝ 1 (outsideKernel a) x :=
  ((invFactor_reg (sub_ne_zero.mpr (show x ≠ a from fun e => ha (e ▸ hx)))).of_le
    (by simp)).comp x (contDiffAt_id.sub contDiffAt_const)

lemma outside_mono (ha : a ∉ closure D.inner) (hx : x ∈ D.inner) :
    equation .right (outsideKernel a) x := by
  have hh := sub_ne_zero.mpr (show x ≠ a from fun e => ha (e ▸ subset_closure hx))
  have hd : HasFDerivAt (fun y => y-a) (ContinuousLinearMap.id ℝ W) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const a
  have hw : fderiv ℝ (outsideKernel a) x = fderiv ℝ invFactor (x-a) := by
    have he := (((invFactor_reg hh).differentiableAt (by simp)).hasFDerivAt.comp x hd).fderiv
    rw [ContinuousLinearMap.comp_id] at he
    exact he
  change DR _ _ = 0
  simp only [DR,rightD,pd,hw]
  exact invFactor_eq .right hh


end Half
end Covariance
end Para
end Szego.Geometry
