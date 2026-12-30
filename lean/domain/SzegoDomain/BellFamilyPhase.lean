import SzegoDomain.BellFamilyCR

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Complex

lemma phase_identity {u v N Q c : ℂ} (hn : ‖N‖ = 1) (h : N*u = -c*conj u)
    (hd : Q*u+N*(I*v) = -c*conj (I*v)) :
    2*(v*conj u).re = -(Q*conj N).im * ‖u‖^2 := by
  have h1 : Q*conj N*(‖u‖:ℂ)^2 + I*((v*conj u)+conj (v*conj u)) = 0 := by
    have he := congrArg (fun z => z * (conj u * conj N)) hd
    rw [map_mul,conj_I] at he
    calc
      _ = (Q*u+N*(I*v))*(conj u*conj N) +
          I*u*conj v - I*v*conj u*(N*conj N-1) := by
        rw [← Complex.mul_conj' u,map_mul,starRingEnd_self_apply]
        ring
      _ = -(c*conj u)*(-I)*conj v*conj N + I*u*conj v := by
        rw [he,unimodular hn];ring
      _ = N*u*(-I)*conj v*conj N + I*u*conj v := by rw [h];ring
      _ = -(N*conj N)*I*u*conj v + I*u*conj v := by ring
      _ = 0 := by rw [unimodular hn];ring
  rw [Complex.add_conj,← Complex.ofReal_pow] at h1
  have h2 := congrArg Complex.im h1
  rw [Complex.add_im,Complex.mul_im,Complex.I_mul_im,Complex.ofReal_im,Complex.ofReal_re,
    Complex.ofReal_re,Complex.zero_im] at h2
  linarith

lemma quotient_identity {u v N Q c d : ℂ} (hn : ‖N‖ = 1) (hd : d ≠ 0)
    (h : N*(u/d) = -c*conj (u/d))
    (ht : Q*(u/d)+N*((I*v*d-u*(I*N))/d^2) = -c*conj ((I*v*d-u*(I*N))/d^2)) :
    2*(v*conj u).re = (-(Q*conj N).im + 2*(N/d).re)*‖u‖^2 := by
  have he : (I*v*d-u*(I*N))/d^2 = I*((v-(N/d)*u)/d) := by
    field_simp
  rw [he] at ht
  have hp := phase_identity hn h ht
  have h1 : ((v-(N/d)*u)/d)*conj (u/d) * (↑‖d‖:ℂ)^2 =
      v*conj u - (N/d)*(↑‖u‖:ℂ)^2 := by
    rw [← Complex.mul_conj' d,← Complex.mul_conj' u,map_div₀]
    have hdc : conj d ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hd
    field_simp
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.mul_re,Complex.sub_re,Complex.mul_re (N/d),Complex.ofReal_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.ofReal_im] at h2
  have hn' : ‖u/d‖^2*‖d‖^2 = ‖u‖^2 := by rw [← mul_pow,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  have hz := congrArg (· * ‖d‖^2) hp
  rw [mul_assoc (-(Q*conj N).im),hn'] at hz
  linarith


end Szego.Geometry.Para.Plane
