import SzegoDomain.PlanarIndexSlope

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

variable {f g : Space 2 → ℝ}

lemma adjusted_log (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary) (hn : closed Ω hp x ≠ 0) :
    logFlux Ω (adjustedS hp) x + logFlux Ω (adjustedL hp) x = 2 * bellSlope Ω p x := by
  have h₁ := energy_ne (adjusted_nonzero hp hx hn).1
  have he : energy (adjustedL hp) x = energy (adjustedS hp) x :=
    congrArg (· ^ 2) (adjusted_equal hp hx).symm
  have hh := adjusted_slope hp hx
  rw [he] at hh
  unfold logFlux
  rw [out_log (wall_closure _ hx) (energy_reg (adjustedS_smooth hp)) h₁,
    out_log (wall_closure _ hx) (energy_reg (adjustedL_smooth hp)) (he.trans_ne h₁),
    he,← mul_add,hh]
  field_simp
  ring

lemma adjusted_change (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary)
    (hn : closed Ω hp x ≠ 0) :
    logFlux Ω (adjustedS hp) x = logFlux Ω (szegoC hp) x + indexFlux Ω p x := by
  have hr : Counting.radial p x ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (not_pole hp hx)))
  have hs := energy_ne ((szegoC_ne hp).mpr hn)
  have hc := energy_reg (szegoC_smooth hp)
  have hh := wall_closure _ hx
  unfold logFlux
  rw [out_log hh (energy_reg (adjustedS_smooth hp)) (energy_ne (adjusted_nonzero hp hx hn).1),
    out_log hh hc hs,adjusted_energy,out_mul hh (radial_reg p).contDiffOn hc,
    radial_slope hx,Pi.mul_apply]
  field_simp


theorem szego_log_flux (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary) (hn : closed Ω hp x ≠ 0) :
    logFlux Ω (szegoC hp) x + logFlux Ω (adjustedL hp) x =
      -2 * curvature Ω x - 2 * flux Ω.normal p x 2 := by
  have he := adjusted_log hp hx hn
  rw [adjusted_change hp hx hn,bellSlope,indexFlux] at he
  linarith

lemma den_ne (hp : p ∈ Ω.inner)
    (hs : ∀ y ∈ Ω.boundary, closed Ω hp y ≠ 0)
    (hl : ∀ y ∈ Ω.inner, y ≠ p → rightKernel Ω hp y ≠ 0) :
    ∀ y ∈ closure Ω.inner, adjustedL hp y ≠ 0 := by
  intro y hy
  by_cases hi : y ∈ Ω.inner
  · change number (divisor hp y) ≠ 0
    by_cases he : y = p
    · rw [he,divisor_number,den_at];exact residue_ne
    rw [divisor_eq hp he,map_mul,wallL_inner hp hi]
    exact mul_ne_zero (delta_ne he) ((map_ne_zero_iff number number.injective).mpr (hl _ hi he))
  · have hw : y ∈ Ω.boundary := by
      rw [← Ω.frontier_inner,Ω.isOpen_inner.frontier_eq]
      exact ⟨hy,hi⟩
    exact (adjusted_nonzero hp hw (hs _ hw)).2

theorem den_zero_flux (hp : p ∈ Ω.inner)
    (hs : ∀ y ∈ Ω.boundary, closed Ω hp y ≠ 0)
    (hl : ∀ y ∈ Ω.inner, y ≠ p → rightKernel Ω hp y ≠ 0) :
    (∫ y, logFlux Ω (adjustedL hp) y ∂Ω.surfaceMeasure) = 0 :=
  logFlux_zero (adjustedL_smooth hp) (fun _ hz => adjustedL_hol hp hz) (den_ne hp hs hl)


theorem szego_total (hp : p ∈ Ω.inner)
    (hs : ∀ y ∈ Ω.boundary, closed Ω hp y ≠ 0)
    (hl : ∀ y ∈ Ω.inner, y ≠ p → rightKernel Ω hp y ≠ 0) :
    (∫ y, logFlux Ω (szegoC hp) y ∂Ω.surfaceMeasure) =
      2 * (∫ y, bellSlope Ω p y ∂Ω.surfaceMeasure) - 2 * sphereArea 2 := by
  have hi := index_total (D := Ω) (p := p) (subset_closure hp)
  have hh := Ω.integrable_of_continuousOn (bellSlope_cont hp)
  have hS := logFlux_int (szegoC_smooth hp) (fun y hy => (szegoC_ne hp).mpr (hs y hy))
  have hL := logFlux_int (adjustedL_smooth hp) (fun y hy => (adjusted_nonzero hp hy (hs _ hy)).2)
  have he : (∫ y, logFlux Ω (szegoC hp) y + logFlux Ω (adjustedL hp) y ∂Ω.surfaceMeasure) =
      ∫ y, 2 * bellSlope Ω p y - indexFlux Ω p y ∂Ω.surfaceMeasure := by
    apply integral_congr_ae
    filter_upwards [Ω.ae_mem_boundary] with y hy
    have hw := adjusted_log hp hy (hs _ hy)
    rw [adjusted_change hp hy (hs _ hy)] at hw
    linarith
  rw [integral_add hS hL,den_zero_flux hp hs hl,add_zero,integral_sub (hh.const_mul _) hi.1,
    integral_const_mul,hi.2.1,mass,ite_eq_left hp] at he
  exact he


end Szego.Geometry.Para.Plane
