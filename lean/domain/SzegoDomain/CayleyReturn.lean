import SzegoDomain.TransferredProbe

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

lemma outside_encode (D : SmoothDomain (n+1)) (a y : W) (v : Cl n) :
    encode n (outsideKernel a y * normalCl D y * v) =
      cauchy (coords (n+1)) (n+1) a y * (normalMatrix D y * encode n v) := by
  simp only [encode_apply,outsideKernel,invFactor,map_mul,map_smul,normalCl,regPara_eq,barMap_eq,
    represent_conjugate,represent_para,paravector,transpose_mul,transpose_coord,
    transpose_gamma,cauchy,normalMatrix,smul_mul_assoc,mul_assoc]
  rw [← mul_assoc (gamma 0) (gamma 0),gamma_sq,one_mul]

lemma outside_int {φ : W → Cl n} (ha : a ∉ closure D.inner)
    (hm : MemLp φ 2 D.surfaceMeasure) :
    Integrable (fun y => outsideKernel a y * normalCl D y * φ y) D.surfaceMeasure := by
  have hc : ContinuousOn (fun y => outsideKernel a y * normalCl D y) D.boundary :=
    (show ContinuousOn (outsideKernel a) D.boundary from fun _ hy =>
      (outside_reg ha (wall_closure _ hy)).continuousAt.continuousWithinAt).mul
    ((regPara n).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun _ hy => D.gradient_ne_zero _ hy))
  exact (wall_l2 D hc).integrable_mul hm

theorem from_half_left (hn : 0 < n) (hr : 1 < r) {φ : W → Cl n}
    (hm : MemLp φ 2 (target n).surfaceMeasure)
    (h : Trace .left r f (transport .left φ)) {u : OperatorWall (target n)}
    (hu : (u : W → Ops (n+1)) =ᶠ[MeasureTheory.ae (target n).surfaceMeasure] encode n ∘ φ) :
    u ∈ traceSpace (target n) (coords (n+1)) := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  let D := target n
  have hd : 2 ≤ n+1 := by omega
  have hv : VanishesOutside D (normalAction D u) := by
    intro a ha
    have he := ball_vanish hn hr h (K := outsideKernel a)
      (fun _ hy => outside_reg ha hy) (fun _ hy => outside_mono ha hy)
    have hi := (encode n).integral_comp_comm (outside_int ha hm)
    rw [he,map_zero] at hi
    refine Eq.trans (integral_congr_ae ?_) hi
    filter_upwards [hu,normal_ae D u] with y hy hz
    rw [hz,hy,outside_encode,Function.comp_apply]
  have hh := (orthogonal_complement D hd _).mp ((exterior_iff D hd _).mp hv)
  rwa [normal_twice] at hh

def turnCl (s : Side) (n : ℕ) := (decode n).comp (toLeft s n)

lemma turn_encode (s : Side) (u : Cl n) :
    encode n (turnCl s n u) = toLeft s n u := encode_of_mem (to_even _ _)

lemma turn_right (u : Cl n) : turnCl .right n u = grade n (barMap n u) := by
  apply represent_injective n
  rw [← encode_apply,turn_encode,grade_rep,barMap_eq,represent_conjugate]
  rfl

lemma turn_mult (z : Z) (u : Cl n) :
    turnCl .right n (u * -mult z) = -(mult z * turnCl .right n u) := by
  have ht : grade n (barMap n (mult z)) = mult z := by
    unfold mult factor invFactor
    rw [map_smul,RightLow.invol,map_smul,grade_para]
  rw [turn_right,bar_mul,map_neg,grade_mul,map_neg,ht,neg_mul,turn_right]


end Half
end Covariance
end Para
end Szego.Geometry
