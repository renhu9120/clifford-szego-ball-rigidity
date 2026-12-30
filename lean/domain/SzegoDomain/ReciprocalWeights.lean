import SzegoDomain.ProjectionCovariance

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
variable {S : Chart P D} {r : ℝ}

lemma Reciprocal.orth (h : Reciprocal C S) (hx : x ∈ closure P.inner) :
    C.scale (S.T x)*S.scale x = 1 ∧
      ∀ v, C.orth (S.T x) (S.orth x v) = v := by
  have hd := (C.diff _ (S.onClosed hx)).comp x (S.diff _ hx)
  have he : EqOn (C.T ∘ S.T) id (closure P.inner) := fun _ hy => h.target _ hy
  have h1 := hd.hasFDerivWithinAt.fderivWithin (unique_closure P _ hx)
  have h2 := ((hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt.congr he (he hx)).fderivWithin
    (unique_closure P _ hx)
  have hv (v : W) :
      (C.scale (S.T x)*S.scale x) • C.orth (S.T x) (S.orth x v) = v := by
    have hh := DFunLike.congr_fun (h1.symm.trans h2) v
    rw [ContinuousLinearMap.comp_apply,smul_apply,smul_apply,map_smul,smul_smul] at hh
    exact hh
  have hu := congrArg norm (hv (axes (n+1) 0))
  rw [norm_smul,Real.norm_of_nonneg (mul_pos (C.pos _ (S.onClosed hx)) (S.pos _ hx)).le,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    (axes (n+1)).orthonormal.1 0,mul_one] at hu
  exact ⟨hu,fun v => by simpa only [hu,one_smul] using hv v⟩

lemma unit_pair {u v : Cl n} {s : ℝ} (hs : 0 < s) (he : u*v = s • (1:Cl n)) :
    IsUnit u ∧ IsUnit v := by
  have h : u * (s⁻¹ • v) = 1 := by rw [mul_smul_comm,he,inv_smul_smul₀ hs.ne']
  have h' : (s⁻¹ • u) * v = 1 := by rw [smul_mul_assoc,he,inv_smul_smul₀ hs.ne']
  exact ⟨(inverse_pair h).1,(inverse_pair (reverse_inverse h')).1⟩

lemma Weights.units (q : Weights C) (hx : x ∈ closure D.inner) :
    (IsUnit (barMap n (q.A x)) ∧ IsUnit (q.A x)) ∧
    (IsUnit (q.B x) ∧ IsUnit (barMap n (q.B x))) :=
  ⟨unit_pair (pow_pos (C.pos _ hx) n) (q.normA _ hx),
    unit_pair (pow_pos (C.pos _ hx) n) (q.normB _ hx)⟩

lemma bar_inv {u : Cl n} (hu : IsUnit u) :
    barMap n (Ring.inverse u) = Ring.inverse (barMap n u) := by
  have he := congrArg (barMap n) (Ring.mul_inverse_cancel _ hu)
  have h1 : barMap n 1 = 1 := by rw [barMap_eq];apply represent_injective n;rw [represent_conjugate,map_one,transpose_one]
  rw [bar_mul,h1] at he
  exact (inverse_pair (reverse_inverse he)).2.symm

lemma inv_mul_weight {u v : Cl n} {s t : ℝ} (hu : IsUnit u) (hv : IsUnit v)
    (he : u*v = s • (1:Cl n)) (ht : s*t = 1) :
    Ring.inverse v * Ring.inverse u = t • (1:Cl n) := by
  apply (hu.mul hv).mul_right_inj.mp
  rw [mul_assoc u v,← mul_assoc v,Ring.mul_inverse_cancel _ hv,one_mul,
    Ring.mul_inverse_cancel _ hu,he,smul_mul_assoc,mul_smul_comm,smul_smul,ht,one_smul,one_mul]

def back (S : Chart P D) (F : W → Cl n) := Ring.inverse ∘ F ∘ S.T

lemma Weights.back_reg (q : Weights C) (S : Chart P D) (hx : x ∈ closure P.inner) :
    ContDiffAt ℝ 1 (back S q.A) x ∧ ContDiffAt ℝ 1 (back S q.B) x := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have he (F : W → Cl n) (h : ContDiffAt ℝ 1 F (S.T x)) (hu : IsUnit (F (S.T x))) :
      ContDiffAt ℝ 1 (back S F) x := by
    have hv := contDiffAt_ringInverse ℝ (n := 1) hu.unit
    rw [hu.unit_spec] at hv
    exact hv.comp x (h.comp x (S.reg x hx))
  have hy := S.onClosed hx
  exact ⟨he _ (q.regA _ hy) (q.units hy).1.2,he _ (q.regB _ hy) (q.units hy).2.1⟩

lemma Weights.back_mono (q : Weights C) (h : Reciprocal C S) (hx : x ∈ P.inner) :
    equation .right (back S q.A) x ∧ equation .left (back S q.B) x := by
  have hy := S.bij.mapsTo hx
  have hh := h.target x (subset_closure hx)
  obtain ⟨ha,hb⟩ := q.back_reg S (subset_closure hx)
  have he : rightPull q (back S q.A) =ᶠ[𝓝 (S.T x)] fun _ => 1 := by
    filter_upwards [D.isOpen_inner.mem_nhds hy] with y h1
    rw [rightPull,back,Function.comp_apply,Function.comp_apply,h.source y (subset_closure h1),
      Ring.inverse_mul_cancel _ (q.units (subset_closure h1)).1.2]
  have hf : leftPull q (back S q.B) =ᶠ[𝓝 (S.T x)] fun _ => 1 := by
    filter_upwards [D.isOpen_inner.mem_nhds hy] with y h1
    rw [leftPull,back,Function.comp_apply,Function.comp_apply,h.source y (subset_closure h1),
      Ring.mul_inverse_cancel _ (q.units (subset_closure h1)).2.1]
  have hr : DR (rightPull q (back S q.A)) (S.T x) = 0 := by
    unfold DR rightD pd
    rw [he.fderiv_eq];simp
  have hl : DL (leftPull q (back S q.B)) (S.T x) = 0 := by
    unfold DL leftD pd
    rw [hf.fderiv_eq];simp
  rw [right_chain q hy (f := back S q.A) (by rw [hh];exact ha.differentiableAt one_ne_zero),hh] at hr
  rw [left_chain q hy (f := back S q.B) (by rw [hh];exact hb.differentiableAt one_ne_zero),hh] at hl
  have hp := (C.pos _ (subset_closure hy)).ne'
  have hu := q.units (subset_closure hy)
  exact ⟨hu.2.2.mul_left_inj.mp (((smul_eq_zero.mp hr).resolve_left hp).trans (zero_mul _).symm),
    hu.1.1.mul_right_inj.mp (((smul_eq_zero.mp hl).resolve_left hp).trans (mul_zero _).symm)⟩

end Covariance
end Para
end Szego.Geometry
