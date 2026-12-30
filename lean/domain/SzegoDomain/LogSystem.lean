import SzegoDomain.Collinear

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

open Low NT

namespace RightLow
variable {u v w : Cl n}

variable {Z : Fin (n+1) → Cl n}

variable {F G : Space (n+1) → Cl n} {x : Space (n+1)} {U : Set (Space (n+1))}

structure LocalPair (U : Set W) (F G : W → Cl n) : Prop where
  op : IsOpen U
  reg : ∀ x ∈ U, solvesLaplace F x
  inv : ∀ x ∈ U, solvesLaplace G x
  fg : ∀ x ∈ U, F x * G x = 1
  gf : ∀ x ∈ U, G x * F x = 1
  left : ∀ x ∈ U, equation .left F x
  right : ∀ x ∈ U, equation .right G x

abbrev axis (i : Fin (n+1)) := axes (n+1) i

def logRow (F G : W → Cl n) (i : Fin (n+1)) (x : W) := pd (axis i) F x * G x

def rows (F G : W → Cl n) (x : W) (i : Fin (n+1)) := logRow F G i x

def vertical (F G : W → Cl n) (x : W) := j (rows F G x) 0

namespace LocalPair

variable (h : LocalPair U F G) (hx : x ∈ U)
include h hx

lemma f_diff : DifferentiableAt ℝ F x := (h.reg _ hx).1.differentiableAt (by norm_num)
lemma g_diff : DifferentiableAt ℝ G x := (h.inv _ hx).1.differentiableAt (by norm_num)
lemma row_diff (i) : DifferentiableAt ℝ (logRow F G i) x :=
  (pd_differentiable (h.reg _ hx).1 _).mul (h.g_diff hx)

lemma inv_pd (i) : pd (axis i) G x = -(G x * logRow F G i x) := by
  have he : (fun y => G y * F y) =ᶠ[𝓝 x] fun _ => 1 := eventually_of_mem (h.op.mem_nhds hx) h.gf
  have hp : pd (axis i) (fun y => G y * F y) x = 0 := by rw [pd,he.fderiv_eq];simp
  rw [pd_mul (h.g_diff hx) (h.f_diff hx)] at hp
  have hh := congrArg (· * G x) (eq_neg_of_add_eq_zero_left hp)
  rwa [mul_assoc,h.fg _ hx,mul_one,neg_mul,mul_assoc] at hh

lemma recover_pd (i) : pd (axis i) F x = rows F G x i * F x := by
  rw [rows,logRow,mul_assoc,h.gf _ hx,mul_one]

lemma conditions : System (rows F G x) := by
  constructor
  · have he : (∑ i, gen n i * pd (axis i) F x) = 0 := h.left _ hx
    simp only [rows,logRow,← mul_assoc,← Finset.sum_mul,he,zero_mul]
  · have hr : (∑ i, pd (axis i) G x * gen n i) = 0 := h.right _ hx
    have he := congrArg (F x * ·) hr
    simp only [h.inv_pd hx,Finset.mul_sum,neg_mul,mul_neg,← mul_assoc,h.fg _ hx,one_mul,
      Finset.sum_neg_distrib,mul_zero,neg_eq_zero] at he
    exact he
  · have hh := mixed_zero (h.reg _ hx) (h.inv _ hx) (eventually_of_mem (h.op.mem_nhds hx) h.gf)
    have he := congrArg (fun z => F x * z * G x) hh
    have ht (i) : F x * (pd (axis i) G x * pd (axis i) F x) * G x =
        -(logRow F G i x * logRow F G i x) := by
      rw [h.inv_pd hx,neg_mul,mul_neg,neg_mul,← mul_assoc,← mul_assoc,h.fg _ hx,one_mul,mul_assoc]
      rfl
    change F x * (∑ i, pd (axis i) G x * pd (axis i) F x) * G x = _ at he
    simp only [Finset.mul_sum,Finset.sum_mul,ht,Finset.sum_neg_distrib,mul_zero,zero_mul,neg_eq_zero] at he
    exact he

lemma partial_row (i k) : pd (axis i) (logRow F G k) x =
    pd (axis i) (pd (axis k) F) x * G x - rows F G x k * rows F G x i := by
  unfold logRow
  rw [pd_mul (pd_differentiable (h.reg _ hx).1 _) (h.g_diff hx),h.inv_pd hx,
    mul_neg,← mul_assoc,← sub_eq_add_neg]
  rfl

lemma maurer (i k) :
    pd (axis i) (logRow F G k) x - pd (axis k) (logRow F G i) x =
      rows F G x i * rows F G x k - rows F G x k * rows F G x i := by
  rw [h.partial_row hx,h.partial_row hx,pd_comm (h.reg _ hx).1]
  abel

lemma divergence : (∑ i, pd (axis i) (logRow F G i) x) = 0 := by
  simp_rw [h.partial_row hx]
  have hl : (∑ i, pd (axis i) (pd (axis i) F) x) = 0 := (h.reg _ hx).2
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hl,(h.conditions hx).null,zero_mul,sub_self]

end LocalPair
end RightLow
end Para
end Szego.Geometry
