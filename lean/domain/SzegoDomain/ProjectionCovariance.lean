import SzegoDomain.PullbackCones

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

structure InverseWeights (q : Weights C) (w : Weights S) : Prop where
  chart : Reciprocal C S
  A : ∀ y ∈ closure D.inner, w.A (C.T y) * q.A y = 1
  B : ∀ y ∈ closure D.inner, q.B y * w.B (C.T y) = 1

variable {q : Weights C} {w : Weights S}

lemma InverseWeights.symm (hi : InverseWeights q w) : InverseWeights w q := by
  refine ⟨⟨hi.chart.target,hi.chart.source⟩,?_,?_⟩
  · intro y hy
    have h := hi.A _ (S.onClosed hy)
    rw [hi.chart.target _ hy] at h
    exact reverse_inverse h
  · intro y hy
    have h := hi.B _ (S.onClosed hy)
    rw [hi.chart.target _ hy] at h
    exact reverse_inverse h

lemma InverseWeights.undo (hi : InverseWeights q w) (side : Side) (g : W → Cl n)
    (hx : x ∈ closure D.inner) : pull q side (pull w side g) x = g x := by
  cases side with
  | left => rw [pull,pull,leftPull,leftPull,hi.chart.source _ hx,← mul_assoc,hi.B _ hx,one_mul]
  | right => rw [pull,pull,rightPull,rightPull,hi.chart.source _ hx,mul_assoc,hi.A _ hx,mul_one]

lemma pull_sub (q : Weights C) (side : Side) (f g : W → Cl n) (y) :
    pull q side (fun z => f z-g z) y = pull q side f y - pull q side g y := by
  cases side <;> simp only [pull,leftPull,rightPull,sub_mul,mul_sub]

theorem InverseWeights.projection (hi : InverseWeights q w) (hd : 2 ≤ n+1)
    (hr : 1 < r) {side : Side} {φ ψ : W → Cl n} (hp : HardyProjection side P r φ ψ f) :
    HardyProjection side D r (pull q side φ) (pull q side ψ) (pull q side f) := by
  refine ⟨q.square side hp.1,q.square side hp.2.1,
    q.hardy hi.chart hd hp.2.1 (hp.2.2.1.to_pair hr) hr,?_⟩
  intro g G hg ht
  have hh := hp.2.2.2 _ _ (w.square side hg) (w.hardy hi.symm.chart hd hg (ht.to_pair hr) hr)
  have he := q.isometry side (w.square side hg) (show MemLp (fun y => φ y-ψ y) 2 P.surfaceMeasure
    from hp.1.sub hp.2.1)
  refine Eq.trans (integral_congr_ae ?_) (he.trans hh)
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [hi.undo side g (wall_closure _ hy),pull_sub]

def timesNormal (D : SmoothDomain (n+1)) (g : W → Cl n) (x : W) := normalCl D x * g x
def switchSide (D : SmoothDomain (n+1)) (g : W → Cl n) (x : W) :=
  barMap n (g x) * barMap n (normalCl D x)

lemma normal_pull (q : Weights C) (hx : x ∈ D.boundary) :
    normalCl D x * q.B x = barMap n (q.A x) * normalCl P (C.T x) := by
  have h := q.left_axis (wall_closure D hx) (P.normal (C.T x))
  rw [← C.normal hx,LinearIsometryEquiv.symm_apply_apply] at h
  unfold normalCl
  rw [← C.normal hx]
  exact h

theorem timesNormal_intertwines (q : Weights C) (f : W → Cl n) :
    EqOn (timesNormal D (leftPull q f)) (outputPull q (timesNormal P f)) D.boundary := by
  intro y hy
  unfold timesNormal leftPull outputPull
  rw [← mul_assoc,normal_pull q hy,mul_assoc]

theorem switch_intertwines (q : Weights C) (f : W → Cl n) :
    EqOn (switchSide D (leftPull q f)) (rightPull q (switchSide P f)) D.boundary := by
  intro y hy
  have he := congrArg (barMap n) (normal_pull q hy)
  rw [bar_mul,bar_mul,RightLow.invol] at he
  unfold switchSide leftPull rightPull
  rw [bar_mul,mul_assoc,he,mul_assoc]

end Covariance
end Para
end Szego.Geometry
