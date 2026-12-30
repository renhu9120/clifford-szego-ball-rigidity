import SzegoDomain.SquareMoment

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Low
open KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

variable {ha : a ∈ D.inner} {q : Ops d}

structure Block (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (q : Ops d) : Prop where
  nonzero : q ≠ 0
  symmetric : Model.trans d q = q
  square : q*q = q
  commute : ∀ y ∈ closure D.inner, q * closedKernel D ha y = closedKernel D ha y * q

def ProductEquation (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (q : Ops d) (x : V) :=
  leftD (axes d) (coords d ∘ axes d)
    (fun y => szegoKernel D ha y * (szegoKernel D ha y * q)) x = 0

lemma skew_energy (v : Ops d) :
    Model.tr d (Model.trans d (v - Model.trans d v) * (v - Model.trans d v)) =
    2 * (Model.tr d (Model.trans d v * v) - Model.tr d (v*v)) := by
  have h : Model.tr d (Model.trans d v * Model.trans d v) = Model.tr d (v*v) := by
    rw [← transpose_mul,trace_transpose]
  rw [map_sub,transpose_twice,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,h,
    trace_cycle v (Model.trans d v)]
  ring

lemma Block.square_eq (h : Block D ha q) {x : V} (hx : x ∈ closure D.inner) :
    closedKernel D ha x * q * (closedKernel D ha x * q) =
      closedKernel D ha x * (closedKernel D ha x * q) := by
  rw [mul_assoc,← mul_assoc q,h.commute x hx,mul_assoc (closedKernel D ha x) q q,
    h.square]

theorem Block.self_adjoint_wall (h : Block D ha q) (hd : 2 < d)
    (he : ∀ x ∈ D.inner, ProductEquation D ha q x) :
    ∀ᵐ y ∂D.surfaceMeasure, Model.trans d (closedKernel D ha y * q) = closedKernel D ha y * q := by
  let K := closedKernel D ha
  let T := Model.trans d
  let L := Model.tr d
  let N := fun y => K y * q
  have hi : ContinuousOn K D.boundary := (closed_continuous D hd.le ha).mono (wall_closure D)
  have hn : ContinuousOn N D.boundary := hi.mul continuousOn_const
  have hm : Integrable (fun y => T (K y)*K y) D.surfaceMeasure := D.integrable_of_continuousOn ((T.continuous.comp_continuousOn hi).mul hi)
  have h₁ : (∫ y, T (K y)*K y ∂D.surfaceMeasure) = szegoKernel D ha a := by
    refine (integral_congr_ae ?_).trans (szego_diagonal D ha)
    filter_upwards [closed_ae D hd.le ha] with y hy
    unfold T K;rw [hy]
  have h₂ : (∫ y, L (T (N y) * N y) ∂D.surfaceMeasure) = L (szegoKernel D ha a * q) := by
    rw [← h₁,← mul_int hm,← L.integral_comp_comm (hm.mul_const q)]
    apply integral_congr_ae
    filter_upwards with y
    unfold N L T
    rw [transpose_mul,h.symmetric,mul_assoc q,trace_cycle q]
    simp only [mul_assoc,h.square]
  have h₃ : (∫ y, L (N y*N y) ∂D.surfaceMeasure) = L (szegoKernel D ha a * q) := by
    refine (integral_congr_ae ?_).trans (square_moment hd ha q he L)
    filter_upwards [D.ae_mem_boundary] with y hy
    exact congrArg L (h.square_eq (wall_closure D hy))
  let R := fun y => N y - T (N y)
  have hI : Integrable (fun y => L (T (R y) * R y)) D.surfaceMeasure := by
    have hc : ContinuousOn R D.boundary := hn.sub (T.continuous.comp_continuousOn hn)
    exact D.integrable_of_continuousOn (L.continuous.comp_continuousOn
      ((T.continuous.comp_continuousOn hc).mul hc))
  have hz : (∫ y, L (T (R y)*R y) ∂D.surfaceMeasure) = 0 := by
    have hx : Integrable (fun y => L (T (N y)*N y)) D.surfaceMeasure :=
      D.integrable_of_continuousOn (L.continuous.comp_continuousOn
        ((T.continuous.comp_continuousOn hn).mul hn))
    have hy : Integrable (fun y => L (N y*N y)) D.surfaceMeasure :=
      D.integrable_of_continuousOn (L.continuous.comp_continuousOn (hn.mul hn))
    have eq (y) : L (T (R y)*R y) = 2*(L (T (N y)*N y)-L (N y*N y)) := skew_energy _
    simp_rw [eq]
    rw [integral_const_mul,integral_sub hx hy,h₂,h₃,sub_self,mul_zero]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
    (fun y => (axes_pairing d).positive (R y))) hI).mp hz
  filter_upwards [h0] with y hy
  exact (sub_eq_zero.mp ((axes_pairing d).definite (R y) hy)).symm

end Low
end Szego.Geometry
