import SzegoDomain.RadialError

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

lemma Radial.raw (h : Radial D η e) (ha : (0:V) ∈ D.inner) (he : 208*e ≤ 1/4) :
    Raw D (208*e) (radialNormal η) := by
  have hp := h.nn
  refine ⟨by positivity,he,?_,fun _ hx => h.normal ha hx,
    fun _ hx => (h.radial_close hx).trans (by linarith),
    fun _ hx _ hy => (h.error_lip hx hy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),fun _ hx _ hy => h.chord hx hy⟩
  intro x hx
  rw [(h.wall hx).1,add_sub_cancel_left]
  exact (h.wall_data hx).2.1.trans (by linarith)

lemma Radial.round (h : Radial D η e) (ha : (0:V) ∈ D.inner) (he : e ≤ 1/9152) :
    Round D (4576*e) := by
  rw [show 4576*e = 22*(208*e) by ring]
  exact (h.raw ha (by linarith)).round (by linarith)

theorem radial_bounds (hd : 2 ≤ d) (j : Fin d) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ (D : SmoothDomain d) (ha : (0:V) ∈ D.inner) (η : V → ℝ) (e : ℝ),
      Radial D η e → e < δ →
      (∀ x ∈ closure D.inner, ‖sphereArea d • closedKernel D ha x - 1‖ ≤ C*e) ∧
      (∀ x ∈ D.inner, ‖sphereArea d • rightField D j (regularRightTrace D j ha) x‖ ≤ C*e) ∧
      (∀ x ∈ D.inner, ‖poleScale j x *
        (sphereArea d • rightField D j (regularRightTrace D j ha) x)‖ ≤ C*e) := by
  obtain ⟨C,hC,H⟩ := estimates hd j
  have hk := sizeK_nonneg d
  refine ⟨C*4576,min (1/9152) (1/(18304*sizeK d+1)),by positivity,by positivity,
    fun D ha η e h he => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  have hs : 2*sizeK d*(4576*e) ≤ 1/2 := by
    linarith [(lt_div_iff₀' (by positivity : 0 < 18304*sizeK d+1)).mp h₂,h.nn]
  simpa only [mul_assoc C] using H D ha _ (h.round ha h₁.le) hs

theorem radial_units (n : ℕ) (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : SmoothDomain (n+1)) (ha : (0:Space (n+1)) ∈ D.inner)
      (η : Space (n+1) → ℝ) (e : ℝ), Radial D η e → e < δ → BothUnits D ha := by
  obtain ⟨δ,hδ,H⟩ := both_units n hn
  refine ⟨min (1/9152) (δ/4576),by positivity,fun D ha η e h he => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  exact H D ha _ (h.round ha h₁.le) (by linarith)


end Szego.Geometry.Perturb
