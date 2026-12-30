import SzegoDomain.VerticalTrace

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

variable {K : Space (n+1) → Cl n} {B : ℝ}

def Probe (K : W → Cl n) (B : ℝ) :=
  0 ≤ B ∧ (∀ x ∈ closedUpper n, ContDiffAt ℝ 1 K x ∧ ‖K x‖ ≤ B*size x^n) ∧
  ∀ x ∈ upper n, equation .right K x

lemma raised_green (hn : 0 < n) (hr : 1 < r) (h : Trace .left r f g) (hk : Probe K B)
    (ht : 0 < t) : (∫ z : Fin n → ℝ, K (plane z) * f (raiseBy t (plane z))) = 0 := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  obtain ⟨u,hu,hp,hb⟩ := raised_bound hr h
  let J := greenForm (regPara n) K (f ∘ raiseBy t)
  have hj (x) (hx : x ∈ closedUpper n) : ContDiffAt ℝ 1 J x :=
    green_smooth _ (hk.2.1 _ hx).1 (raised_left ht h hx).1
  have hd (x) (hx : x ∈ upper n) : ballDiv J x = 0 := by
    have he : regPara n ∘ axes (n+1) = gen n := funext para_axis
    refine green_div _ (hk.2.1 _ (upper_sub hx)).1 (raised_left ht h (upper_sub hx)).1 ?_ ?_
    · rw [he];exact hk.2.2 _ hx
    · rw [he];exact (raised_left ht h (upper_sub hx)).2
  let M (z : Z) := (B*‖regPara n‖)*u z
  have hm (z) : 0 ≤ M z := mul_nonneg (mul_nonneg hk.1 (norm_nonneg _)) (hp z)
  have hi : Integrable (fun z => size (plane z)^n * M z) :=
    (size_square hn).integrable_mul (hu.const_mul _)
  have he : ∀ᵐ z, ∀ s : ℝ, 0 ≤ s → ∀ i, ‖J (lineAt 0 z s) (axes (n+1) i)‖ ≤
      size (lineAt 0 z s)^n * M z := by
    filter_upwards [hb] with z hz
    intro s hs i
    let x := lineAt 0 z s
    let v := axes (n+1) i
    have hx := line_closed hs z
    have hw : ‖regPara n v‖ ≤ ‖regPara n‖ := by
      simpa only [v,(axes (n+1)).orthonormal.1 i,mul_one] using (regPara n).le_opNorm v
    change ‖K x * regPara n v * f (raiseBy t x)‖ ≤ _
    refine (norm_mul_le _ _).trans ((mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul (hk.2.1 _ hx).2 hw (norm_nonneg _)
        (mul_nonneg hk.1 (pow_nonneg (size_pos hx).le _)))) (hz _ ht _ hs)
        (norm_nonneg _) (by have := hk.1;have := size_pos hx;positivity)).trans_eq ?_)
    unfold M;ring
  have hh := unbounded_flux hn hj hd hm hi he
  have he' (z : Z) : J (plane z) (north n) = K (plane z) * f (raiseBy t (plane z)) := by
    change K _ * regPara n (axes (n+1) 0) * _ = _
    rw [para_axis,gen_zero,mul_one];rfl
  simpa only [he'] using hh

theorem annihilate (hn : 0 < n) (hr : 1 < r) (h : Trace .left r f g) (hk : Probe K B) :
    (∫ z : Fin n → ℝ, K (plane z) * g z) = 0 := by
  obtain ⟨u,hu,hp,hb⟩ := raised_bound hr h
  have hi : Integrable (fun z => B*size (plane z)^n * u z) :=
    ((size_square hn).const_mul B).integrable_mul hu
  have hc (j : ℕ) : Continuous (fun z : Fin n → ℝ =>
      K (plane z) * f (raiseBy (scaleTime j) (plane z))) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact ((hk.2.1 _ (plane_mem z)).1.continuousAt.comp plane_cont.continuousAt).mul
      ((raised_left (scale_pos j) h (plane_mem z)).1.continuousAt.comp plane_cont.continuousAt)
  have he := tendsto_integral_of_dominated_convergence
    (F := fun j z => K (plane z) * f (raiseBy (scaleTime j) (plane z)))
    (f := fun z => K (plane z) * g z) _ (fun j => (hc j).aestronglyMeasurable) hi (by
      intro j
      filter_upwards [hb] with z hz
      have hw := hz _ (scale_pos j) 0 le_rfl
      rw [line_base] at hw
      exact (norm_mul_le _ _).trans (mul_le_mul (hk.2.1 _ (plane_mem z)).2 hw (norm_nonneg _)
        (mul_nonneg hk.1 (pow_nonneg (size_pos (plane_mem z)).le _)))) (by
      filter_upwards [h.2.2] with z hz
      exact tendsto_const_nhds.mul (hz.comp (vertical_approach hr z)))
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr' (Eventually.of_forall fun j =>
    (raised_green hn hr h hk (scale_pos j)).symm))


end Half
end Covariance
end Para
end Szego.Geometry
