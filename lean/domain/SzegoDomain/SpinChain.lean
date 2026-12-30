import SzegoDomain.SpinLifts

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

def leftPull (q : Weights C) (f : W → Cl n) (x : W) := q.B x * f (C.T x)
def rightPull (q : Weights C) (f : W → Cl n) (x : W) := f (C.T x) * q.A x
def outputPull (q : Weights C) (f : W → Cl n) (x : W) := barMap n (q.A x) * f (C.T x)

def DL (f : W → Cl n) := leftD (axes (n+1)) (gen n) f
def DR (f : W → Cl n) := rightD (axes (n+1)) (gen n) f

lemma apply_expand (L : W →L[ℝ] Cl n) (v : W) :
    L v = ∑ j, ⟪axes (n+1) j,v⟫ • L (axes (n+1) j) := by
  simpa only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] using
    (congrArg L ((axes (n+1)).sum_repr v)).symm

lemma chart_pd (C : Chart D P) (hx : x ∈ D.inner)
    (hf : DifferentiableAt ℝ f (C.T x)) (v : W) :
    pd v (f ∘ C.T) x =
      C.scale x • (∑ j, ⟪axes (n+1) j,C.orth x v⟫ • pd (axes (n+1) j) f (C.T x)) := by
  rw [pd,(hf.hasFDerivAt.comp x (C.diff x (subset_closure hx))).fderiv,
    ContinuousLinearMap.comp_apply,smul_apply,map_smul,apply_expand]
  rfl

lemma left_chain (q : Weights C) (hx : x ∈ D.inner) (hf : DifferentiableAt ℝ f (C.T x)) :
    DL (leftPull q f) x = C.scale x • (barMap n (q.A x) * DL f (C.T x)) := by
  have hu := (q.regB x (subset_closure hx)).differentiableAt one_ne_zero
  have hv := hf.comp x (C.diff x (subset_closure hx)).differentiableAt
  have hm : (∑ i, gen n i * pd (axes (n+1) i) q.B x) = 0 := q.monoB _ hx
  have he (i) : gen n i * pd (axes (n+1) i) (leftPull q f) x =
      (gen n i * pd (axes (n+1) i) q.B x) * f (C.T x) +
      C.scale x • ∑ j, (⟪axes (n+1) j,C.orth x (axes (n+1) i)⟫ • gen n i) *
        q.B x * pd (axes (n+1) j) f (C.T x) := by
    change _ * pd _ (fun z => q.B z * (f ∘ C.T) z) x = _
    rw [pd_mul hu hv,chart_pd C hx hf]
    simp only [Function.comp_apply,mul_add,mul_smul_comm,Finset.mul_sum,smul_mul_assoc,mul_assoc]
  unfold DL leftD
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hm,zero_mul,zero_add,← Finset.smul_sum,
    Finset.sum_comm,Finset.mul_sum]
  simp_rw [← Finset.sum_mul,axis_sum,q.left_axis (subset_closure hx),para_axis,
    mul_assoc]

lemma right_chain (q : Weights C) (hx : x ∈ D.inner) (hf : DifferentiableAt ℝ f (C.T x)) :
    DR (rightPull q f) x = C.scale x • (DR f (C.T x) * barMap n (q.B x)) := by
  have hu := (q.regA x (subset_closure hx)).differentiableAt one_ne_zero
  have hv := hf.comp x (C.diff x (subset_closure hx)).differentiableAt
  have hm : (∑ i, pd (axes (n+1) i) q.A x * gen n i) = 0 := q.monoA _ hx
  have he (i) : pd (axes (n+1) i) (rightPull q f) x * gen n i =
      C.scale x • (∑ j, pd (axes (n+1) j) f (C.T x) * (q.A x *
        (⟪axes (n+1) j,C.orth x (axes (n+1) i)⟫ • gen n i))) +
      f (C.T x) * (pd (axes (n+1) i) q.A x * gen n i) := by
    change pd _ (fun z => (f ∘ C.T) z * q.A z) x * _ = _
    rw [pd_mul hv hu,chart_pd C hx hf]
    simp only [Function.comp_apply,add_mul,smul_mul_assoc,Finset.sum_mul,mul_smul_comm,mul_assoc]
  unfold DR rightD
  simp_rw [he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,hm,mul_zero,add_zero,← Finset.smul_sum,
    Finset.sum_comm,Finset.sum_mul]
  simp_rw [← Finset.mul_sum,axis_sum,q.right_axis (subset_closure hx),para_axis,
    mul_assoc]

end Covariance
end Para
end Szego.Geometry
