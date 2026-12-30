import SzegoDomain.TimeReflection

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

variable {r : ℝ} (h : flipTime n '' D.inner = P.inner)

def flipChart (h : flipTime n '' D.inner = P.inner) : Chart D P where
  T := flipTime n
  scale _ := 1
  orth _ := flipTime n
  pos _ _ := one_pos
  reg _ _ := (flipTime n).toContinuousLinearEquiv.contDiff.contDiffAt
  diff _ _ := by
    rw [one_smul]
    exact (flipTime n).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  bij := by rw [← h]; exact (flipTime n).injective.injOn.bijOn_image
  wall := by
    rw [← D.frontier_inner,← P.frontier_inner,← h]
    have he : flipTime n '' frontier D.inner = frontier (flipTime n '' D.inner) :=
      (flipTime n).toHomeomorph.image_frontier _
    rw [← he]
    exact mapsTo_image _ _

include h in
lemma flip_reverse : flipTime n '' P.inner = D.inner := by
  rw [← h,image_image];simp only [flip_twice,image_id']

lemma flip_recip : Reciprocal (flipChart h) (flipChart (flip_reverse h)) :=
  ⟨fun _ _ => flip_twice _,fun _ _ => flip_twice _⟩

def reflected (f : W → Cl n) := grade n ∘ (f ∘ flipTime n)

lemma flip_sum (j : Fin (n+1)) :
    (∑ i, ⟪axes (n+1) j,flipTime n (axes (n+1) i)⟫ • gen n i) = -grade n (gen n j) := by
  have hs (v : W) : (flipTime n).symm v = flipTime n v :=
    (flipTime n).injective (by rw [LinearIsometryEquiv.apply_symm_apply,flip_twice])
  rw [axis_sum,hs,flip_para,para_axis]

include h in
lemma flip_pd (hx : x ∈ D.inner) (hf : DifferentiableAt ℝ f (flipTime n x)) (i : Fin (n+1)) :
    pd (axes (n+1) i) (reflected f) x = ∑ j,
      ⟪axes (n+1) j,flipTime n (axes (n+1) i)⟫ • grade n (pd (axes (n+1) j) f (flipTime n x)) := by
  have hh := hf.comp x (flipTime n).toContinuousLinearEquiv.differentiable.differentiableAt
  change DifferentiableAt ℝ (f ∘ flipTime n) x at hh
  rw [reflected,pd_map _ hh]
  have he := chart_pd (flipChart h) hx (f := f) hf (axes (n+1) i)
  simp only [flipChart,one_smul] at he
  rw [he,map_sum]
  simp only [map_smul]

include h in
theorem flip_chain (hx : x ∈ D.inner) (hf : DifferentiableAt ℝ f (flipTime n x)) :
    DL (reflected f) x = -grade n (DL f (flipTime n x)) ∧
    DR (reflected f) x = -grade n (DR f (flipTime n x)) := by
  unfold DL DR leftD rightD
  simp only [flip_pd h hx hf,map_sum,grade_mul,← Finset.sum_neg_distrib]
  constructor
  · simp_rw [Finset.mul_sum,mul_smul_comm]
    rw [Finset.sum_comm]
    simp_rw [← smul_mul_assoc,← Finset.sum_mul,flip_sum,neg_mul]
  · simp_rw [Finset.sum_mul,smul_mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← mul_smul_comm,← Finset.mul_sum,flip_sum,mul_neg]


end Covariance
end Para
end Szego.Geometry
