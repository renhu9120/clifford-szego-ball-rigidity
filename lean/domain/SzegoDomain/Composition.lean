import SzegoDomain.Similarities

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

variable {Q : SmoothDomain (n+1)} {E : Chart P Q}

def Chart.follow (C : Chart D P) (E : Chart P Q) : Chart D Q where
  T := E.T ∘ C.T
  scale y := E.scale (C.T y) * C.scale y
  orth y := (C.orth y).trans (E.orth (C.T y))
  pos y hy := mul_pos (E.pos _ (C.onClosed hy)) (C.pos y hy)
  reg y hy := (E.reg _ (C.onClosed hy)).comp y (C.reg _ hy)
  diff y hy := by
    convert (E.diff _ (C.onClosed hy)).comp y (C.diff _ hy) using 1
    ext v : 1
    rw [ContinuousLinearMap.comp_apply,smul_apply,smul_apply,smul_apply,map_smul,smul_smul]
    rfl
  bij := E.bij.comp C.bij
  wall := E.wall.comp C.wall

def Weights.follow (q : Weights C) (w : Weights E) : Weights (C.follow E) where
  A := rightPull q w.A
  B := leftPull q w.B
  regA y hy := ((w.regA _ (C.onClosed hy)).comp y (C.reg _ hy)).mul (q.regA _ hy)
  regB y hy := (q.regB _ hy).mul ((w.regB _ (C.onClosed hy)).comp y (C.reg _ hy))
  monoA y hy := by
    change DR _ _ = 0
    have h : DR w.A (C.T y) = 0 := w.monoA _ (C.bij.mapsTo hy)
    rw [right_chain q hy ((w.regA _ (C.onClosed (subset_closure hy))).differentiableAt
      one_ne_zero),h,zero_mul,smul_zero]
  monoB y hy := by
    change DL _ _ = 0
    have h : DL w.B (C.T y) = 0 := w.monoB _ (C.bij.mapsTo hy)
    rw [left_chain q hy ((w.regB _ (C.onClosed (subset_closure hy))).differentiableAt
      one_ne_zero),h,mul_zero,smul_zero]
  normA y hy := by
    unfold rightPull
    rw [bar_mul,mul_assoc,← mul_assoc _ (w.A _),w.normA _ (C.onClosed hy),
      smul_mul_assoc,one_mul,mul_smul_comm,q.normA _ hy,smul_smul,← mul_pow]
    rfl
  normB y hy := by
    unfold leftPull
    rw [bar_mul,mul_assoc,← mul_assoc (w.B _),w.normB _ (C.onClosed hy),
      smul_mul_assoc,one_mul,mul_smul_comm,q.normB _ hy,smul_smul,← mul_pow]
    rfl
  spin y hy v := by
    unfold rightPull leftPull
    rw [mul_assoc, mul_assoc,← mul_assoc (q.A _),← mul_assoc (q.A _ * _),q.spin _ hy,smul_mul_assoc,
      mul_smul_comm,← mul_assoc,w.spin _ (C.onClosed hy),smul_smul,mul_comm (C.scale y ^ n),← mul_pow]
    rfl

theorem pull_follow (q : Weights C) (w : Weights E) (side : Side) (f : W → Cl n) :
    pull (q.follow w) side f = pull q side (pull w side f) := by
  cases side <;> funext y <;> simp only [pull,Weights.follow,Chart.follow,Function.comp_apply,
    rightPull,leftPull,mul_assoc]

theorem output_follow (q : Weights C) (w : Weights E) (f : W → Cl n) :
    outputPull (q.follow w) f = outputPull q (outputPull w f) := by
  funext y
  simp only [outputPull,Weights.follow,Chart.follow,Function.comp_apply,rightPull,
    bar_mul,mul_assoc]

lemma Reciprocal.follow {S : Chart P D} {F : Chart Q P} (h : Reciprocal C S)
    (k : Reciprocal E F) : Reciprocal (C.follow E) (F.follow S) := by
  constructor
  · intro y hy
    simp only [Chart.follow,Function.comp_apply,k.source _ (C.onClosed hy),h.source _ hy]
  · intro y hy
    simp only [Chart.follow,Function.comp_apply,h.target _ (F.onClosed hy),k.target _ hy]


end Covariance
end Para
end Szego.Geometry
