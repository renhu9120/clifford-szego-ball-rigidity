import SzegoDomain.JumpPairAdjoint
import SzegoDomain.CliffordJump

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump
open Szego.Model KS NT
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p x y : Space d} {r t s R : ℝ}
variable {f g : Space d → Ops d}

open KS.Weak
variable {u v : OperatorWall D} {A B : ℝ} {h k : Space d → ℝ}

structure Control (D : SmoothDomain d) (h : V → ℝ) (A : ℝ) : Prop where
  lp : MemLp h 2 D.surfaceMeasure
  nn : ∀ x, 0 ≤ h x
  estimate : (∫ x, h x ^ 2 ∂D.surfaceMeasure) ≤ A

lemma Control.grow (hh : Control D h A) (hab : A ≤ B) :
    Control D h B := ⟨hh.lp,hh.nn,hh.estimate.trans hab⟩

lemma Control.scale (hh : Control D h A) (ht : 0 ≤ t) :
    Control D (fun x => t*h x) (t^2*A) := by
  refine ⟨hh.lp.const_mul t,fun x => mul_nonneg ht (hh.nn _),?_⟩
  simp_rw [mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hh.estimate (sq_nonneg _)

lemma Control.sum (hh : Control D h A) (hk : Control D k B) :
    Control D (fun x => h x+k x) (2*(A+B)) := by
  have hm : MemLp (fun x => h x + k x) 2 D.surfaceMeasure := hh.lp.add hk.lp
  refine ⟨hm,fun x => add_nonneg (hh.nn _) (hk.nn _),?_⟩
  have hi := (hh.lp.integrable_sq.add hk.lp.integrable_sq).const_mul 2
  refine (integral_mono hm.integrable_sq hi ?_).trans ?_
  · intro x
    change (h x+k x)^2 ≤ 2*(h x^2+k x^2)
    nlinarith [sq_nonneg (h x-k x)]
  · simp only [Pi.add_apply,integral_const_mul,integral_add hh.lp.integrable_sq hk.lp.integrable_sq]
    exact mul_le_mul_of_nonneg_left (add_le_add hh.estimate hk.estimate) (by norm_num)

def positiveK (D : SmoothDomain d) (f : V → Ops d) (p : V) :=
  ∫ y, ‖kernelSum D 0 p y‖ * ‖f y‖ ∂D.surfaceMeasure

lemma positiveK_control (hs : Schur D (kernelSum D 0) A) (u : OperatorWall D) :
    Control D (positiveK D u) (A^2 * ‖u‖^2) := by
  let g := positiveK D u
  have hv := hs.mass (Lp.memLp u).norm.integrable_sq
  have hi := hs.mass ((Lp.memLp u).integrable (by norm_num)).norm
  have hm : AEStronglyMeasurable g D.surfaceMeasure := hi.integral_prod_left.aestronglyMeasurable
  have hpos (x : V) : 0 ≤ g x := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hb : ∀ᵐ x ∂D.surfaceMeasure, g x ^ 2 ≤
      A * (∫ y, ‖kernelSum D 0 x y‖ * ‖u y‖^2 ∂D.surfaceMeasure) := by
    filter_upwards [D.ae_mem_boundary,hi.prod_right_ae,hv.prod_right_ae] with x hx hw ht
    exact weighted_row (f := u) (fun _ => norm_nonneg _) (hs.row _ hx).1 hs.pos
      (hs.row _ hx).2 hw ht
  have hl : MemLp g 2 D.surfaceMeasure := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine (hv.integral_prod_left.const_mul A).mono'
      (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (hpos x)]
    exact hx
  refine ⟨hl,hpos,(integral_mono_ae hl.integrable_sq (hv.integral_prod_left.const_mul A) hb).trans ?_⟩
  rw [integral_const_mul,integral_integral_swap hv,sq A,mul_assoc,← NT.wall_energy D u]
  refine mul_le_mul_of_nonneg_left ?_ hs.pos.le
  rw [← integral_const_mul]
  refine integral_mono_ae hv.integral_prod_right ((Lp.memLp u).norm.integrable_sq.const_mul A) ?_
  filter_upwards [D.ae_mem_boundary] with y hy
  change (∫ x, ‖kernelSum D 0 x y‖ * ‖u y‖^2 ∂D.surfaceMeasure) ≤ A*‖u y‖^2
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hs.col _ hy).2 (sq_nonneg _)


end Szego.Geometry.Jump
