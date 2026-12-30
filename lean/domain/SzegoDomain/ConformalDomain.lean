import SzegoDomain.PlanarOrthogonality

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

structure Chart (D P : SmoothDomain (n+1)) where
  T : Space (n+1) → Space (n+1)
  scale : Space (n+1) → ℝ
  orth : Space (n+1) → Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)
  pos : ∀ x ∈ closure D.inner, 0 < scale x
  reg : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 T x
  diff : ∀ x ∈ closure D.inner,
    HasFDerivAt T (scale x • (orth x).toContinuousLinearEquiv.toContinuousLinearMap) x
  bij : BijOn T D.inner P.inner
  wall : MapsTo T D.boundary P.boundary

lemma normal_diff (D : SmoothDomain d) {y : V} (hy : y ∈ D.boundary)
    (v : V) : pd v D.ρ y = ‖gradient D.ρ y‖ * ⟪v,D.normal y⟫ := by
  rw [pd,← inner_gradient_left,real_inner_comm,D.inner_gradient_eq]

lemma descend {f : V → ℝ} {y v : V} (hf : DifferentiableAt ℝ f y) (hp : pd v f y < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f (y+t • v) < f y := by
  have h : 0 < pd v (fun z => -f z) y := by
    rw [pd,hf.hasFDerivAt.fun_neg.fderiv,neg_apply];exact neg_pos.mpr hp
  exact (rises hf.neg h).mono fun _ ht => neg_lt_neg_iff.mp ht

lemma Chart.normal (C : Chart D P) (hx : x ∈ D.boundary) :
    C.orth x (D.normal x) = P.normal (C.T x) := by
  let R := C.orth x
  let u := D.normal x
  let w := P.normal (C.T x)
  let v := R.symm w - u
  have hn := C.wall hx
  have h₁ : ‖u‖ = 1 := D.norm_normal_of_mem_boundary hx
  have h₂ : ‖w‖ = 1 := P.norm_normal_of_mem_boundary hn
  by_contra he
  have h3 : ⟪R u,w⟫ < 1 := by
    have hh := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (show R u ≠ w from he)))
    rw [norm_sub_sq_real,R.norm_map,h₁,h₂] at hh
    linarith
  have h4 : ⟪v,u⟫ < 0 := by
    unfold v
    rw [inner_sub_left,real_inner_self_eq_norm_sq,h₁,real_inner_comm,← R.inner_map_eq_flip]
    linarith
  have h5 : 0 < ⟪R v,w⟫ := by
    unfold v
    rw [map_sub,R.apply_symm_apply,inner_sub_left,real_inner_self_eq_norm_sq,h₂]
    linarith
  have ha : pd v D.ρ x < 0 := by
    rw [normal_diff D hx]
    exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr (D.gradient_ne_zero _ hx)) h4
  have hi := (P.differentiable (C.T x)).hasFDerivAt.comp x (C.diff x (wall_closure D hx))
  have hb : 0 < pd v (P.ρ ∘ C.T) x := by
    rw [pd,hi.fderiv,ContinuousLinearMap.comp_apply,smul_apply,map_smul]
    change 0 < C.scale x * pd (R v) P.ρ (C.T x)
    rw [normal_diff P hn]
    exact mul_pos (C.pos _ (wall_closure D hx))
      (mul_pos (norm_pos_iff.mpr (P.gradient_ne_zero _ hn)) h5)
  obtain ⟨t,ht,ht'⟩ := ((descend (D.differentiable x) ha).and
    (rises hi.differentiableAt hb)).exists
  have hc : x + t • v ∈ D.inner := ht.trans_eq hx
  exact not_lt.mpr (le_of_lt (show P.ρ _ < 0 from C.bij.mapsTo hc))
    ((show P.ρ (C.T x) = 0 from hn).symm.trans_lt ht')

lemma orth_det (R : V ≃ₗᵢ[ℝ] V) : |LinearMap.det R.toLinearEquiv.toLinearMap| = 1 := by
  let S := ball (0:V) 1
  have hp : volume S ≠ 0 := (measure_ball_pos volume (0:V) one_pos).ne'
  have hf : volume S ≠ ⊤ := measure_ball_lt_top.ne
  have he : R.toLinearEquiv.toLinearMap '' S = S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change R x ∈ ball (0:V) 1
      simpa [mem_ball,S] using hx
    · intro hy
      exact ⟨R.symm y,by simpa [S] using hy,R.apply_symm_apply y⟩
  have h := Measure.addHaar_image_linearMap volume R.toLinearEquiv.toLinearMap S
  rw [he] at h
  have h₁ := (ENNReal.mul_left_inj hp hf).mp (h.symm.trans (one_mul _).symm)
  have hh := congrArg ENNReal.toReal h₁
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_one] using hh

end Covariance
end Para
end Szego.Geometry
