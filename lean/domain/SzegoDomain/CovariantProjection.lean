import SzegoDomain.ReciprocalWeights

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

def Weights.inverse (q : Weights C) (h : Reciprocal C S) : Weights S where
  A := back S q.A
  B := back S q.B
  regA _ hx := (q.back_reg S hx).1
  regB _ hx := (q.back_reg S hx).2
  monoA _ hx := (q.back_mono h hx).1
  monoB _ hx := (q.back_mono h hx).2
  normA y hy := by
    have hx := S.onClosed hy
    have he : C.scale (S.T y)^n * S.scale y^n = 1 := by
      rw [← mul_pow,(h.orth hy).1,one_pow]
    have hu := (q.units hx).1
    simp only [back,Function.comp_apply,bar_inv hu.2]
    exact inv_mul_weight hu.2 hu.1 (weight_switch (pow_pos (C.pos _ hx) n).ne' (q.normA _ hx)) he
  normB y hy := by
    have hx := S.onClosed hy
    have he : C.scale (S.T y)^n * S.scale y^n = 1 := by
      rw [← mul_pow,(h.orth hy).1,one_pow]
    have hu := (q.units hx).2
    simp only [back,Function.comp_apply,bar_inv hu.1]
    exact inv_mul_weight hu.2 hu.1 (weight_switch (pow_pos (C.pos _ hx) n).ne' (q.normB _ hx)) he
  spin y hy v := by
    have hx := S.onClosed hy
    obtain ⟨ha,hb⟩ := q.units hx
    have hm := q.spin _ hx (S.orth y v)
    rw [(h.orth hy).2] at hm
    simp only [back,Function.comp_apply]
    apply hb.1.mul_left_inj.mp
    apply ha.2.mul_right_inj.mp
    rw [mul_assoc _ (Ring.inverse _),Ring.inverse_mul_cancel _ hb.1,mul_one,← mul_assoc,
      Ring.mul_inverse_cancel _ ha.2,one_mul,smul_mul_assoc,mul_smul_comm,
      ← mul_assoc,hm,smul_smul,← mul_pow,mul_comm (S.scale y),(h.orth hy).1,one_pow,one_smul]

lemma Weights.paired (q : Weights C) (h : Reciprocal C S) :
    InverseWeights q (q.inverse h) := by
  refine ⟨h,fun y hy => ?_,fun y hy => ?_⟩
  · change Ring.inverse (q.A (S.T (C.T y))) * q.A y = 1
    rw [h.source _ hy,Ring.inverse_mul_cancel _ (q.units hy).1.2]
  · change q.B y * Ring.inverse (q.B (S.T (C.T y))) = 1
    rw [h.source _ hy,Ring.mul_inverse_cancel _ (q.units hy).2.1]

theorem Weights.projection (q : Weights C) (h : Reciprocal C S) (hd : 2 ≤ n+1)
    (hr : 1 < r) {side : Side} {φ ψ : W → Cl n} (hp : HardyProjection side P r φ ψ f) :
    HardyProjection side D r (pull q side φ) (pull q side ψ) (pull q side f) :=
  (q.paired h).projection hd hr hp

theorem Weights.onto (q : Weights C) (h : Reciprocal C S) (side : Side)
    (hf : MemLp f 2 D.surfaceMeasure) :
    ∃ g : W → Cl n, MemLp g 2 P.surfaceMeasure ∧ pull q side g =ᶠ[MeasureTheory.ae D.surfaceMeasure] f :=
  ⟨_,(q.inverse h).square side hf,D.ae_mem_boundary.mono fun _ hy =>
    (q.paired h).undo side f (wall_closure D hy)⟩

end Covariance
end Para
end Szego.Geometry
