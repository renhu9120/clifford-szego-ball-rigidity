import SzegoDomain.VaryingContraction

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

@[ext] structure Ambient (d : ℕ) where
  val : Space d → Ops d
  reg : ContDiff ℝ ∞ val

def Ambient.wall (f : Ambient d) (D : SmoothDomain d) : WallMap D :=
  restrictWall D f.reg.continuous.continuousOn

instance : Add (Ambient d) := ⟨fun f g => ⟨_,f.reg.add g.reg⟩⟩

lemma Ambient.wall_add (f g : Ambient d) (D : SmoothDomain d) :
    (f+g).wall D = f.wall D + g.wall D := rfl

def Ambient.tan (f : Ambient d) (h : NormalFactor D a) (i j : Fin d) : Ambient d :=
  ⟨_,along_smooth (tangent_smooth h.smooth i j) f.reg⟩

lemma Ambient.tan_add (f g : Ambient d) (h : NormalFactor D a) (i j : Fin d) :
    (f+g).tan h i j = f.tan h i j + g.tan h i j := by
  apply Ambient.ext
  funext x
  exact DFunLike.congr_fun (((f.reg.differentiable (by simp) x).hasFDerivAt.fun_add
    (g.reg.differentiable (by simp) x).hasFDerivAt).fderiv) _

def Jets (h : NormalFactor D a) : ℕ → (ℕ → Ambient d) → Prop
  | 0, f => ∃ u : WallMap D, Tendsto (fun n => (f n).wall D) atTop (𝓝 u)
  | k+1, f => Jets h k f ∧ ∀ i j, Jets h k (fun n => (f n).tan h i j)

variable {h : NormalFactor D a}

lemma Jets.const (h : NormalFactor D a) (k : ℕ) (f : Ambient d) :
    Jets h k (fun _ => f) := by
  induction k generalizing f with
  | zero => exact ⟨_,tendsto_const_nhds⟩
  | succ k ih => exact ⟨ih _,fun _ _ => ih _⟩

lemma Jets.add {k : ℕ} {f g : ℕ → Ambient d} (hf : Jets h k f) (hg : Jets h k g) :
    Jets h k (fun n => f n + g n) := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x+y,hx.add hy⟩
  | succ k ih =>
    rw [Jets] at hf hg ⊢
    refine ⟨ih hf.1 hg.1,fun i j => ?_⟩
    simp_rw [Ambient.tan_add]
    exact ih (hf.2 i j) (hg.2 i j)

def scaleTime (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

lemma scale_pos (n : ℕ) : 0 < scaleTime n := by unfold scaleTime; positivity

lemma scale_limit : Tendsto scaleTime atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall scale_pos⟩

def WeakFamily.liftWall (w : WeakFamily d K) (D : SmoothDomain d) {t : ℝ} (ht : 0 < t)
    (u : WallMap D) : Ambient d :=
  ⟨_,regular_apply D (w.smooth ht) u⟩

lemma WeakFamily.liftWall_eq (w : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d)
    {t : ℝ} (ht : 0 < t) (u : WallMap D) :
    (w.liftWall D ht u).wall D = w.approxOp D hd t u := by
  unfold approxOp
  simp only [abs_of_pos ht]
  rfl

def Ambient.diff (f g : Ambient d) (c : ℝ) : Ambient d :=
  ⟨fun x => c • (f.val x - g.val x),(contDiff_const (c := c)).smul (f.reg.sub g.reg)⟩

lemma Ambient.tan_diff (f g : Ambient d) (c : ℝ) (h : NormalFactor D a) (i j : Fin d) :
    (f.diff g c).tan h i j = (f.tan h i j).diff (g.tan h i j) c := by
  apply Ambient.ext
  funext x
  exact DFunLike.congr_fun ((((f.reg.differentiable (by simp) x).hasFDerivAt.fun_sub
    (g.reg.differentiable (by simp) x).hasFDerivAt).const_smul c).fderiv) (tangent (smoothNormal D a) i j x)

end KS
end Szego.Geometry
