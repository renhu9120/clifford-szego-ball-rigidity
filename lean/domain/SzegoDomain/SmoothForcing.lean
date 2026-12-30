import SzegoDomain.LowRight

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

lemma WeakFamily.constant_action (w : WeakFamily d K) (h : NormalFactor D a) (hd : 2 ≤ d)
    (f : Ambient d) : Approximable h (w.op D hd 0 le_rfl (f.wall D)) := by
  let u := f.wall D
  let B := w.liftWall D one_pos u
  let v := fun n => w.step D (-1) (b := 1) one_pos n f
  have h₀ : Approximable h (w.op D hd 0 le_rfl u - w.approxOp D hd 1 u) := by
    refine ⟨v,?_,fun k => (Jets.const h k f).action hd w (-1) one_pos⟩
    have he : ∀ n, (v n).wall D = w.approxOp D hd (scaleTime n) u - w.approxOp D hd 1 u := by
      intro n
      unfold v
      rw [w.wall_step D hd,WeakFamily.tailOp,neg_one_smul,neg_sub,sub_apply]
    simp_rw [he]
    exact (operator_value_limit ((w.limit D hd).comp scale_limit)
      (tendsto_const_nhds (x := u))).sub tendsto_const_nhds
  have h1 := (B.approx h).add h₀
  rw [show B.wall D = w.approxOp D hd 1 u from w.liftWall_eq D hd one_pos u,
    add_sub_cancel] at h1
  exact h1

lemma Approximable.left {h : NormalFactor D a} {u : WallMap D} (hu : Approximable h u)
    (f : Ambient d) : Approximable h (f.wall D * u) := (f.approx h).mul hu

lemma Approximable.scale {h : NormalFactor D a} {u : WallMap D} (hu : Approximable h u)
    (c : ℝ) : Approximable h (c • u) := by
  let f : Ambient d := ⟨fun _ => c • (1:Ops d),contDiff_const⟩
  have he : f.wall D * u = c • u := by
    ext y : 1
    change (c • (1:Ops d)) * u y = c • u y
    rw [smul_mul_assoc,one_mul]
  rw [← he]
  exact hu.left f

set_option synthInstance.maxHeartbeats 120000 in
theorem forcing_regular (h : NormalFactor D a) (hd : 2 ≤ d)
    (w : WeakFamily d K) (c : ℝ) {u : WallMap D}
    (hu : Approximable h (c • w.op D hd 0 le_rfl u + u)) : Approximable h u := by
  obtain ⟨b,hb,hs⟩ := exists_small_tail_op D hd w c
  have hg := hu.add (((w.liftWall D hb u).approx h).scale (-c))
  rw [w.liftWall_eq D hd] at hg
  obtain ⟨G,hG,hj⟩ := hg
  let f : ℕ → Ambient d := Nat.rec (G 0) (fun n v => G n + w.step D c hb n v)
  have he (n : ℕ) : f (n+1) = G n + w.step D c hb n (f n) := rfl
  refine ⟨f,?_,fun k => iteration_jets h hd w c hb hs (hj k) he⟩
  have ho : w.approxOp D hd 0 = w.op D hd 0 le_rfl := by simp [WeakFamily.approxOp]
  refine affine_limit (w.iteration_limit D hd c b) hs hG (fun n => ?_) ?_
  · rw [he,Ambient.wall_add,w.wall_step D hd]
  · rw [WeakFamily.tailOp,ho,smul_apply,sub_apply,smul_sub]
    have hneg (v : WallMap D) : -c • v = -(c • v) := by ext p x i; simp
    rw [hneg]
    abel

end KS
end Szego.Geometry
