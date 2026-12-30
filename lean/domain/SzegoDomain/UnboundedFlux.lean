import SzegoDomain.VerticalError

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {J : Space (n+1) → Space (n+1) →L[ℝ] E} {s : ℝ}

omit [CompleteSpace E] in
lemma div_cut (c : Cut n) (s : ℝ) (hj : ContDiffAt ℝ 1 J x) (hd : ballDiv J x = 0) :
    ballDiv (fun y => c.atScale s y • J y) x =
      ∑ i, errorTerm c s (axes (n+1) i) J x := by
  have he (v : W) :
      fderiv ℝ (fun y => c.atScale s y • J y) x v v =
        errorTerm c s v J x + c.atScale s x • (fderiv ℝ J x v v) := by
    have ht := pd_smul ((c.reg s).differentiable one_ne_zero x)
      (hj.differentiableAt one_ne_zero) v
    exact congrArg (fun L : W →L[ℝ] E => L v) ht
  simp only [ballDiv,he,axes,EuclideanSpace.basisFun_apply,Finset.sum_add_distrib,
    ← Finset.smul_sum] at hd ⊢
  rw [hd,smul_zero,add_zero]

lemma truncated_flux (c : Cut n) (hs : 0 < s)
    (hj : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 J x)
    (hd : ∀ x ∈ upper n, ballDiv J x = 0) :
    (∑ i, ∫ x in upper n, errorTerm c s (axes (n+1) i) J x) =
      -(∫ z : Fin n → ℝ, c.atScale s (plane z) • J (plane z) (north n)) := by
  have h (x) (hx : x ∈ closedUpper n) :
      ContDiffAt ℝ 1 (fun y => c.atScale s y • J y) x :=
    (c.reg s).contDiffAt.smul (hj x hx)
  have hu (x) (_ : x ∈ closedUpper n) (hh : 2/s < ‖x‖) :
      c.atScale s x • J x = 0 := by rw [c.scaled_far hs ((div_lt_iff₀' hs).mp hh),zero_smul]
  have he := half_flux h hu
  have hw (y) (hy : y ∈ upper n) := div_cut c s (hj y (upper_sub hy)) (hd y hy)
  rw [setIntegral_congr_fun upper_open.measurableSet hw,
    integral_finsetSum _ (fun i _ => error_int c hs _ hj)] at he
  exact he

theorem unbounded_flux (hn : 0 < n) (hj : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 J x)
    (hd : ∀ x ∈ upper n, ballDiv J x = 0)
    {M : (Fin n → ℝ) → ℝ} (hm : ∀ z, 0 ≤ M z)
    (hi : Integrable (fun z => size (plane z)^n * M z))
    (hb : ∀ᵐ z, ∀ t : ℝ, 0 ≤ t → ∀ i, ‖J (lineAt 0 z t) (axes (n+1) i)‖ ≤
      size (lineAt 0 z t)^n * M z) :
    (∫ z : Fin n → ℝ, J (plane z) (north n)) = 0 := by
  obtain ⟨c⟩ := has_cut n
  have hu := tendsto_finsetSum (a := fun _ => (0:E)) Finset.univ (fun (i : Fin (n+1)) _ =>
    error_vanish hn c ((axes (n+1)).orthonormal.1 i) hj hm hi
      (hb.mono fun z hz t ht => hz t ht.le i))
  rw [Finset.sum_const_zero] at hu
  have ht := hu.congr' (Eventually.of_forall fun j => truncated_flux c (scale_pos j) hj hd)
  have hc : Continuous (fun z : Fin n → ℝ => J (plane z) (north n)) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact ((hj _ (plane_mem z)).continuousAt.comp plane_cont.continuousAt).clm_apply
      continuousAt_const
  have hh := tendsto_integral_of_dominated_convergence (F := fun j z =>
    c.atScale (scaleTime j) (plane z) • J (plane z) (north n))
    (f := fun z => J (plane z) (north n)) _ (fun j =>
      (((c.reg _).continuous.comp plane_cont).smul hc).aestronglyMeasurable) hi (by
        intro j
        filter_upwards [hb] with z hz
        have hu := hz 0 le_rfl 0
        rw [line_base] at hu
        have hr := c.range (scaleTime j • plane z)
        rw [norm_smul,Cut.atScale,Real.norm_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hu)
      (Eventually.of_forall fun z => by
        simpa only [one_smul] using (c.scaled_limit (plane z)).smul
          (tendsto_const_nhds (x := J (plane z) (north n)) (f := atTop)))
  exact neg_eq_zero.mp (tendsto_nhds_unique hh.neg ht)


end Half
end Covariance
end Para
end Szego.Geometry
