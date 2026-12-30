import SzegoDomain.JetAction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {a : Space d → ℝ}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
variable {b : ℝ}

theorem iteration_jets (h : NormalFactor D a) (hd : 2 ≤ d)
    (w : WeakFamily d K) (c : ℝ) (hb : 0 < b) (hs : ‖c • w.tailOp D hd b 0‖ < 1)
    {k : ℕ} {g f : ℕ → Ambient d} (hg : Jets h k g)
    (he : ∀ n, f (n+1) = g n + w.step D c hb n (f n)) :
    Jets h k f := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨u,hu⟩ := hg
    obtain ⟨x,hx⟩ := affine_fixed hs u
    refine ⟨x,affine_limit (w.iteration_limit D hd c b) hs hu (fun n => ?_) hx⟩
    rw [he,Ambient.wall_add,w.wall_step D hd]
  | succ k ih =>
    rw [Jets] at hg ⊢
    have hf := ih hg.1 he
    refine ⟨hf,fun i j => ?_⟩
    obtain ⟨_,l,hl⟩ := w.step_tan h i j
    refine ih ((hg.2 i j).add (hf.action hd l c hb)) (fun n => ?_)
    rw [he,Ambient.tan_add,hl]
    apply Ambient.ext
    funext x
    exact (add_assoc _ _ _).symm

lemma exists_small_tail_op (D : SmoothDomain d) (hd : 2 ≤ d)
    (w : WeakFamily d K) (c : ℝ) : ∃ b : ℝ, 0 < b ∧ ‖c • w.tailOp D hd b 0‖ < 1 := by
  have ho : w.op D hd 0 le_rfl = w.approxOp D hd 0 := by simp [WeakFamily.approxOp]
  have hl := w.limit D hd
  rw [ho] at hl
  have hh : Tendsto (fun b => c • w.tailOp D hd b 0) (𝓝[>] 0) (𝓝 0) := by
    simpa only [WeakFamily.tailOp,sub_self,smul_zero] using
      (tendsto_const_nhds (x := c)).smul
        (hl.sub (tendsto_const_nhds (x := w.approxOp D hd 0)))
  have he := hh.norm
  rw [norm_zero] at he
  exact ((eventually_mem_nhdsWithin).and (he.eventually (gt_mem_nhds zero_lt_one))).exists

def Approximable (h : NormalFactor D a) (u : WallMap D) : Prop :=
  ∃ f : ℕ → Ambient d, Tendsto (fun n => (f n).wall D) atTop (𝓝 u) ∧ ∀ k, Jets h k f

theorem regular_equation (h : NormalFactor D a) (hd : 2 ≤ d)
    (w : WeakFamily d K) (c : ℝ) (q : Ambient d) (u : WallMap D)
    (hu : c • w.op D hd 0 le_rfl u + u = q.wall D) :
    Approximable h u := by
  obtain ⟨b,hb,hs⟩ := exists_small_tail_op D hd w c
  let G : Ambient d := ⟨fun x => q.val x - c • (w.liftWall D hb u).val x,
    q.reg.sub ((contDiff_const (c := c)).smul (w.liftWall D hb u).reg)⟩
  let f : ℕ → Ambient d := Nat.rec G (fun n v => G + w.step D c hb n v)
  have he (n : ℕ) : f (n+1) = G + w.step D c hb n (f n) := rfl
  refine ⟨f,?_,fun k => iteration_jets h hd w c hb hs (Jets.const h k G) he⟩
  have hh : G.wall D = q.wall D - c • (w.liftWall D hb u).wall D := rfl
  have ho : w.approxOp D hd 0 = w.op D hd 0 le_rfl := by simp [WeakFamily.approxOp]
  refine affine_limit (w.iteration_limit D hd c b) hs
    (tendsto_const_nhds (x := G.wall D)) (fun n => ?_) ?_
  · rw [he,Ambient.wall_add,w.wall_step D hd]
  · rw [hh,← hu,w.liftWall_eq D hd,WeakFamily.tailOp,ho,smul_apply,
      sub_apply,smul_sub]
    abel

end KS
end Szego.Geometry
