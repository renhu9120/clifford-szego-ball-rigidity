import SzegoDomain.PlanarIndexTools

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

def szegoC (hp : p ∈ Ω.inner) := numberL ∘ closed Ω hp

lemma szegoC_smooth (hp : p ∈ Ω.inner) : ContDiffOn ℝ ∞ (szegoC hp) (closure Ω.inner) :=
  numberL.contDiff.comp_contDiffOn (kernel_regularity (by decide) hp)

lemma szegoC_hol (hp : p ∈ Ω.inner) {z : ℂ} (hz : z ∈ domain Ω) :
    DifferentiableAt ℂ (szegoC hp ∘ point) z := szego_hol hp hz

lemma szegoC_ne (hp : p ∈ Ω.inner) :
    szegoC hp x ≠ 0 ↔ closed Ω hp x ≠ 0 := map_ne_zero_iff number number.injective

lemma adjustedL_hol (hp : p ∈ Ω.inner) {z : ℂ} (hz : z ∈ domain Ω) :
    DifferentiableAt ℂ (adjustedL hp ∘ point) z := by
  have he : adjustedL hp ∘ point = den hp := by
    funext w
    change number (divisor hp (point w)) = _
    rw [divisor_number,LinearIsometryEquiv.symm_apply_apply]
  rw [he]
  exact den_hol hp hz

lemma adjusted_energy (hp : p ∈ Ω.inner) :
    energy (adjustedS hp) = Counting.radial p * energy (szegoC hp) := by
  funext y
  rw [energy,adjustedS,← map_sub,norm_mul,LinearIsometryEquiv.norm_map,mul_pow,Pi.mul_apply]
  rfl

lemma adjusted_nonzero (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary)
    (hn : closed Ω hp x ≠ 0) : adjustedS hp x ≠ 0 ∧ adjustedL hp x ≠ 0 := by
  have h1 : adjustedS hp x ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (point.symm.injective.ne (not_pole hp hx))) ((szegoC_ne hp).mpr hn)
  exact ⟨h1,norm_ne_zero_iff.mp ((adjusted_equal hp hx).symm.trans_ne (norm_ne_zero_iff.mpr h1))⟩

theorem adjusted_slope (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary) :
    outward Ω (energy (adjustedS hp)) x + outward Ω (energy (adjustedL hp)) x =
      bellSlope Ω p x * (energy (adjustedS hp) x + energy (adjustedL hp) x) := by
  let F := energy (adjustedS hp)
  let G := energy (adjustedL hp)
  let U := energy (poleBell hp (-1))
  let V := energy (poleBell hp 1)
  have he : U + V = (fun y => 2 * (F+G) y) := by
    funext y
    change ‖adjustedS hp y - (-1:ℂ)*adjustedL hp y‖^2 +
      ‖adjustedS hp y - (1:ℂ)*adjustedL hp y‖^2 = _
    rw [neg_one_mul,sub_neg_eq_add,one_mul]
    exact parallelogram_law_with_norm ℝ _ _
  have hu : outward Ω U x = bellSlope Ω p x * U x :=
    poleBell_flux hp (by simp : ‖(-1:ℂ)‖ = 1) hx
  have hv : outward Ω V x = bellSlope Ω p x * V x := poleBell_flux hp norm_one hx
  have hF : Regular Ω F := energy_reg (adjustedS_smooth hp)
  have hG : Regular Ω G := energy_reg (adjustedL_smooth hp)
  have hw := wall_closure _ hx
  have h := congrArg (fun k => outward Ω k x) he
  have hU : Regular Ω U := energy_reg (poleBell_smooth hp _)
  have hV : Regular Ω V := energy_reg (poleBell_smooth hp _)
  rw [out_add hw hU hV,
    out_const_mul hw (show Regular Ω (F+G) from hF.add hG),out_add hw hF hG,hu,hv,← mul_add,
    ← Pi.add_apply,he] at h
  simp only [Pi.add_apply] at h
  change outward Ω F x + outward Ω G x = bellSlope Ω p x * (F x + G x)
  linarith


end Szego.Geometry.Para.Plane
