import SzegoDomain.TruncatedWeak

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

theorem cut_control (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : OperatorWall D,
      ∃ g : V → ℝ, Control D g (C * ‖u‖^2) ∧
        ∀ᵐ p ∂D.surfaceMeasure, ∀ t : ℝ, 0 < t → ‖cutLeft D t u p‖ ≤ g p := by
  obtain ⟨A,hA,H⟩ := hardy_control D (by omega)
  obtain ⟨B,hB,K⟩ := complement_control D hd
  let P := szegoProjection D
  let Q := ContinuousLinearMap.id ℝ (OperatorWall D) - P
  let C := 2*(A*‖P‖^2 + B*‖Q‖^2)
  refine ⟨C,by unfold C;positivity,fun u => ?_⟩
  let v := szegoProjection D u
  let w := u-v
  have hw : szegoProjection D w = 0 := by
    unfold w v
    rw [map_sub,szego_fixed D (szego_mem D u),sub_self]
  obtain ⟨g,hg,hg'⟩ := H v (szego_mem _ _)
  obtain ⟨k,hk,hk'⟩ := K w hw
  have hs := (hg.on_map (u := u) hA P rfl).sum (hk.on_map (u := u) hB Q rfl)
  refine ⟨_,hs.grow (by unfold C;apply le_of_eq;ring),?_⟩
  filter_upwards [hg',hk'] with p hp hz
  intro t ht
  have he : cutLeft D t w = cutLeft D t ((u : V → Ops d) - (v : V → Ops d)) :=
    cutLeft_congr D t (Lp.coeFn_sub u v)
  have hh := cutLeft_sub (D := D) ht ((Lp.memLp u).integrable (by norm_num))
    ((Lp.memLp v).integrable (by norm_num)) p
  rw [← he] at hh
  have h₁ : cutLeft D t u p = cutLeft D t v p + cutLeft D t w p := by
    rw [hh,add_sub_cancel]
  rw [h₁]
  exact (norm_add_le _ _).trans (add_le_add (hp t ht) (hz t ht))

theorem truncated_all (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : OperatorWall D, ∃ g : V → ℝ, MemLp g 2 D.surfaceMeasure ∧
      (∀ p, 0 ≤ g p) ∧ (∫ p, g p^2 ∂D.surfaceMeasure) ≤ C * ‖u‖^2 ∧
      ∀ᵐ p ∂D.surfaceMeasure, ∀ t : ℝ, 0 < t →
        ‖jumpLeft D t u p‖ ≤ g p ∧ ‖jumpAdj D t u p‖ ≤ g p ∧ ‖cutLeft D t u p‖ ≤ g p := by
  obtain ⟨A,hA,H⟩ := cut_control D hd
  obtain ⟨B,hB⟩ := schur_bound D hd
  let C := 2 * (2 * ((1/2:ℝ)^2 + A) + ‖(sphereArea d)⁻¹‖^2*B^2)
  refine ⟨C,by unfold C;positivity,fun u => ?_⟩
  obtain ⟨v,hv,hv'⟩ := H u
  obtain ⟨w,hw,hw'⟩ := skew_control hB u
  have hu : Control D (fun p => ‖u p‖) (‖u‖^2) :=
    ⟨(Lp.memLp u).norm,fun _ => norm_nonneg _,(NT.wall_energy D u).le⟩
  have hk := ((hu.scale (by norm_num : (0:ℝ) ≤ 1/2)).sum hv).sum hw
  refine ⟨_,hk.lp,hk.nn,hk.estimate.trans_eq (by unfold C;ring),?_⟩
  filter_upwards [hv',hw'] with p hp hz
  intro t ht
  have hs : ‖(1/2:ℝ) • u p‖ = 1/2 * ‖u p‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  have he : ‖jumpLeft D t u p‖ ≤ 1/2 * ‖u p‖ + v p :=
    (norm_add_le _ _).trans (add_le_add hs.le (hp t ht))
  have hh : jumpAdj D t u p = jumpLeft D t u p + cutSkew D t u p := by
    rw [jumpLeft,jumpAdj,← cut_difference ht ((Lp.memLp u).integrable (by norm_num)) p,
      add_assoc,add_sub_cancel]
  rw [hh]
  exact ⟨le_add_of_le_of_nonneg he (hw.nn p),
    (norm_add_le _ _).trans (add_le_add he (hz _)),
    le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) (hp t ht)) (hw.nn p)⟩


end Szego.Geometry.Jump
