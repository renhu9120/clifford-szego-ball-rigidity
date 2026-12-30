import SzegoDomain.LowAlgebra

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

lemma low_central (hn : n ≤ 3) (x : Cl n) (i : Fin (n+1)) :
    Commute (gen n i) (x + barMap n x) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [gen_zero];exact Commute.one_left _
  rw [gen_succ]
  let b := bladeBasis n
  let c := b.repr x
  have hx : ∑ s, c s • word s = x := by
    simpa only [bladeBasis_apply] using (bladeBasis n).sum_repr x
  rw [← hx,map_sum,← Finset.sum_add_distrib]
  apply Commute.sum_right
  intro s _
  rw [map_smul,← smul_add]
  exact (word_central hn j s).smul_right _

lemma low_norm_central (hn : n ≤ 3) (x : Cl n) (i : Fin (n+1)) :
    Commute (gen n i) (barMap n x * x) := by
  let y := barMap n x * x
  have he : barMap n y = y := by
    unfold y
    rw [bar_mul,barMap_eq,conjugate_double]
  have h := low_central hn y i
  rw [he,← two_smul ℝ] at h
  have hh := h.smul_right (2:ℝ)⁻¹
  rwa [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hh

lemma low_product {F G : W → Cl n} {x : W} (hn : n ≤ 3)
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (hi : ∀ᶠ y in 𝓝 x, G y * F y = 1)
    (h1 : equation .left F x) (h2 : equation .left G x) :
    equation .left (fun y => F y * F y) x := by
  let X := axes (n+1)
  have ht : (fun y => G y * F y) =ᶠ[𝓝 x] fun _ => 1 := hi
  have hd (i : Fin (n+1)) : G x * pd (X i) F x = -(pd (X i) G x * F x) := by
    have hz : pd (X i) (fun y => G y * F y) x = 0 := by rw [pd,ht.fderiv_eq];simp
    rw [pd_mul hg hf] at hz
    exact eq_neg_of_add_eq_zero_right hz
  let S := F x + barMap n (F x)
  let T := barMap n (F x) * F x
  have hj : F x * G x = 1 := reverse_inverse hi.self_of_nhds
  have he : F x = S-T*G x := by unfold S T; rw [mul_assoc,hj,mul_one,add_sub_cancel_right]
  have hm (i) : gen n i * (F x * pd (X i) F x) =
      S * (gen n i * pd (X i) F x) + T * ((gen n i * pd (X i) G x) * F x) := by
    conv_lhs => rw [he]
    rw [sub_mul,mul_sub,← mul_assoc,(low_central hn (F x) i).eq,
      mul_assoc T (G x),hd,mul_neg,mul_neg,sub_neg_eq_add,
      ← mul_assoc (gen n i) T,(low_norm_central hn (F x) i).eq]
    simp only [mul_assoc,S,T]
  change (∑ i, gen n i * pd (X i) F x) = 0 at h1
  change (∑ i, gen n i * pd (X i) G x) = 0 at h2
  change (∑ i, gen n i * pd (X i) (fun y => F y * F y) x) = 0
  simp_rw [pd_mul hf hf,mul_add,← mul_assoc (gen n _) (pd _ F x),hm]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,h1,zero_mul,zero_add,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,h1,h2,zero_mul,mul_zero,mul_zero,add_zero]

lemma kernel_monogenic (ha : a ∈ D.inner) {x : W} (hx : x ∈ D.inner) :
    equation .left (kernel D ha) x := by
  have hs : ContDiffAt ℝ 2 (kernel D ha) x :=
    (decode n).contDiff.contDiffAt.comp x (szego_analytic D ha x hx).contDiffAt
  apply (equation_iff .left (hs.differentiableAt (by norm_num))).mpr
  have he : toLeft .left n ∘ kernel D ha =ᶠ[𝓝 x] szegoKernel D ha :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => encode_kernel D ha hy
  unfold leftD pd
  rw [he.fderiv_eq]
  exact (szego_interior D (Nat.succ_pos _) ha hx).2

end Para
end Szego.Geometry
