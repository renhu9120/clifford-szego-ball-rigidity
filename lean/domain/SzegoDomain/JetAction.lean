import SzegoDomain.UniformJets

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

variable {b : ℝ} {L : Family d}

lemma WeakFamily.lift_tan (w : WeakFamily d K) (h : NormalFactor D a) (i j : Fin d)
    (l : WeakFamily d L) (he : ∀ t : ℝ, 0 < t → ∀ p, joint (tangent (smoothNormal D a) i j)
      (K t) p = L t p) {t : ℝ} (ht : 0 < t) (f : Ambient d) :
    (w.liftWall D ht (f.wall D)).tan h i j =
      l.liftWall D ht (f.wall D) + w.liftWall D ht ((f.tan h i j).wall D) :=
  Ambient.ext (commute D h.smooth h.onWall i j (w.smooth ht) (l.smooth ht) (he t ht) f.reg)

def WeakFamily.step (w : WeakFamily d K) (D : SmoothDomain d) (c : ℝ) (hb : 0 < b)
    (n : ℕ) (f : Ambient d) : Ambient d :=
  (w.liftWall D hb (f.wall D)).diff (w.liftWall D (scale_pos n) (f.wall D)) c

lemma WeakFamily.wall_step (w : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d)
    (c : ℝ) (hb : 0 < b) (n : ℕ) (f : Ambient d) :
    (w.step D c hb n f).wall D = (c • w.tailOp D hd b (scaleTime n)) (f.wall D) := by
  have he (u v : Ambient d) : (u.diff v c).wall D = c • (u.wall D - v.wall D) := rfl
  rw [step,he,w.liftWall_eq D hd,w.liftWall_eq D hd]
  rfl

lemma WeakFamily.step_tan (w : WeakFamily d K) (h : NormalFactor D a) (i j : Fin d) :
    ∃ L : Family d, ∃ l : WeakFamily d L, ∀ (c : ℝ) {b : ℝ} (hb : 0 < b) (n : ℕ)
      (f : Ambient d), (w.step D c hb n f).tan h i j =
        l.step D c hb n f + w.step D c hb n (f.tan h i j) := by
  obtain ⟨J,hj,he⟩ := w.differentiate (tangent_smooth h.smooth i j)
  refine ⟨J,hj,?_⟩
  intro c b hb n f
  rw [step,Ambient.tan_diff,w.lift_tan h i j hj he,w.lift_tan h i j hj he]
  have hsub (u v p q : Ambient d) : (u+v).diff (p+q) c = u.diff p c + v.diff q c := by
    apply Ambient.ext
    funext x
    change c • (u.val x + v.val x - (p.val x + q.val x)) =
      c • (u.val x - p.val x) + c • (v.val x - q.val x)
    rw [← smul_add,show u.val x + v.val x - (p.val x + q.val x) =
      u.val x - p.val x + (v.val x - q.val x) by abel]
  exact hsub _ _ _ _

lemma WeakFamily.iteration_limit (w : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d)
    (c b : ℝ) :
    Tendsto (fun n => c • w.tailOp D hd b (scaleTime n)) atTop
      (𝓝 (c • w.tailOp D hd b 0)) :=
  tendsto_const_nhds.smul ((w.tail_limit D hd b).comp scale_limit)

lemma Jets.action {h : NormalFactor D a} (hd : 2 ≤ d) (w : WeakFamily d K)
    (c : ℝ) (hb : 0 < b) {k : ℕ} {f : ℕ → Ambient d} (hf : Jets h k f) :
    Jets h k (fun n => w.step D c hb n (f n)) := by
  induction k generalizing K f with
  | zero =>
    obtain ⟨u,hu⟩ := hf
    rw [Jets]
    simp_rw [w.wall_step D hd]
    exact ⟨_,operator_value_limit (w.iteration_limit D hd c b) hu⟩
  | succ k ih =>
    rw [Jets] at hf ⊢
    refine ⟨ih w hf.1,fun i j => ?_⟩
    obtain ⟨_,l,he⟩ := w.step_tan h i j
    simp_rw [he]
    exact (ih l hf.1).add (ih w (hf.2 i j))

end KS
end Szego.Geometry
