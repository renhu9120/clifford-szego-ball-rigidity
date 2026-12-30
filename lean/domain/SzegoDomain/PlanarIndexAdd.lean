import SzegoDomain.PlanarIndexFactor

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

variable {G : Space 2 → ℂ}

lemma logFlux_mul (hx : x ∈ Ω.boundary)
    (hs : ContDiffOn ℝ ∞ H (closure Ω.inner)) (ht : ContDiffOn ℝ ∞ G (closure Ω.inner))
    (hu : H x ≠ 0) (hv : G x ≠ 0) :
    logFlux Ω (H*G) x = logFlux Ω H x + logFlux Ω G x := by
  have hw := wall_closure _ hx
  have hh : energy (H*G) = energy H * energy G := by
    funext y; simp only [energy,Pi.mul_apply,norm_mul,mul_pow]
  have hp := energy_reg hs
  have hq := energy_reg ht
  have hm : Regular Ω (energy H * energy G) := hp.mul hq
  have h₁ := energy_ne hu
  have h₂ := energy_ne hv
  unfold logFlux
  rw [hh,out_log hw hm (mul_ne_zero h₁ h₂),out_mul hw hp hq,Pi.mul_apply,
    out_log hw hp h₁,out_log hw hq h₂]
  field_simp
  ring

lemma logFlux_power (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary) (m : ℕ) :
    logFlux Ω (powerFactor p m) x = (m:ℝ) * indexFlux Ω p x := by
  have he : Real.log ∘ energy (powerFactor p m) =
      (fun y => (m:ℝ) * Real.log (Counting.radial p y)) := by
    funext y
    rw [Function.comp_apply,energy,powerFactor,← map_sub,norm_pow,
      LinearIsometryEquiv.norm_map,← pow_mul,mul_comm m,pow_mul,Real.log_pow]
    rfl
  have hn : Counting.radial p x ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (not_pole hp hx)))
  have hw := wall_closure _ hx
  have hd := ((radial_reg p).differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
    (s := closure Ω.inner)
  rw [logFlux,he,outward,Counting.diff,
    ((hd.log hn).const_mul (m:ℝ)).fderivWithin (unique_closure Ω _ hw),smul_apply,smul_eq_mul,
    smul_apply,smul_eq_mul,← hd.fderivWithin (unique_closure Ω _ hw)]
  change (m:ℝ) * ((Counting.radial p x)⁻¹ * outward Ω (Counting.radial p) x) = _
  rw [radial_slope hx,mul_comm (indexFlux Ω p x),inv_mul_cancel_left₀ hn]

lemma peel_integral (hp : p ∈ Ω.inner) (hg : Counted Ω G) {m : ℕ}
    (he : H = powerFactor p m * G) :
    (∫ y, logFlux Ω H y ∂Ω.surfaceMeasure) =
      (m:ℝ)*(2 * sphereArea 2) + ∫ y, logFlux Ω G y ∂Ω.surfaceMeasure := by
  have hi := index_total (D := Ω) (p := p) (subset_closure hp)
  have hs : ContDiffOn ℝ ∞ (powerFactor p m) (closure Ω.inner) :=
    ((point.symm.toContinuousLinearEquiv.contDiff.sub contDiff_const).pow m).contDiffOn
  have hu : logFlux Ω H =ᶠ[ae Ω.surfaceMeasure] fun y =>
      (m:ℝ) * indexFlux Ω p y + logFlux Ω G y := by
    filter_upwards [Ω.ae_mem_boundary] with y hy
    rw [he,logFlux_mul hy hs hg.regular (powerFactor_ne (not_pole hp hy) _) (hg.boundary _ hy),
      logFlux_power hp hy]
  rw [integral_congr_ae hu,integral_add (hi.1.const_mul _) (logFlux_int hg.regular hg.boundary),
    integral_const_mul,hi.2.1,mass,ite_eq_left hp]


end Szego.Geometry.Para.Plane
