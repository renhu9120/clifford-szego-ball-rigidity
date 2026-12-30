import SzegoDomain.WallExtension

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

variable {h : NormalFactor D a} {u v : WallMap D}

lemma Approximable.lipschitz (hu : Approximable h u) :
    ∃ K, LipschitzOnWith K (zeroOff D u) D.boundary := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact D.isCompact_boundary
  intro x hx
  obtain ⟨R,hr,hw,he⟩ := local_retraction D hx
  obtain ⟨K,s,hs,hk⟩ := ((hu.pullback hr hw).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  have ht : ∀ᶠ y in 𝓝[D.boundary] x, R y = y :=
    eventually_mem_nhdsWithin.mp (he.filter_mono nhdsWithin_le_nhds)
  refine ⟨K,s ∩ {y | R y = y},inter_mem (mem_nhdsWithin_of_mem_nhds hs) ht,?_⟩
  intro y hy z hz
  have hh := hk hy.1 hz.1
  rwa [Function.comp_apply,Function.comp_apply,show R y = y from hy.2,show R z = z from hz.2] at hh

instance : Mul (Ambient d) := ⟨fun f g => ⟨_,f.reg.mul g.reg⟩⟩

lemma Ambient.tan_mul (f g : Ambient d) (h : NormalFactor D a) (i j : Fin d) :
    (f*g).tan h i j = f.tan h i j * g + f * g.tan h i j := by
  apply Ambient.ext
  funext x
  exact pd_mul (f.reg.differentiable (by simp) x) (g.reg.differentiable (by simp) x)
    (tangent (smoothNormal D a) i j x)

lemma Jets.mul {k : ℕ} {f g : ℕ → Ambient d} (hf : Jets h k f) (hg : Jets h k g) :
    Jets h k (fun n => f n * g n) := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x*y,hx.mul hy⟩
  | succ k ih =>
    rw [Jets] at hf hg ⊢
    refine ⟨ih hf.1 hg.1,fun i j => ?_⟩
    simp_rw [Ambient.tan_mul]
    exact (ih (hf.2 i j) hg.1).add (ih hf.1 (hg.2 i j))

lemma Approximable.mul (hu : Approximable h u) (hv : Approximable h v) :
    Approximable h (u*v) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨g,hg,hi⟩ := hv
  exact ⟨fun n => f n * g n,hf.mul hg,fun k => (he k).mul (hi k)⟩

lemma Approximable.add (hu : Approximable h u) (hv : Approximable h v) :
    Approximable h (u+v) := by
  obtain ⟨f,hf,he⟩ := hu
  obtain ⟨g,hg,hi⟩ := hv
  exact ⟨fun n => f n + g n,hf.add hg,fun k => (he k).add (hi k)⟩

lemma Ambient.approx (h : NormalFactor D a) (f : Ambient d) :
    Approximable h (f.wall D) := ⟨fun _ => f,tendsto_const_nhds,fun k => Jets.const h k f⟩

lemma Approximable.sum {ι : Type*} (s : Finset ι) {w : ι → WallMap D}
    (hw : ∀ i, Approximable h (w i)) : Approximable h (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Ambient.approx h ⟨fun _ => 0,contDiff_const⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw i).add ih

lemma Approximable.tangents (hu : Approximable h u) :
    ∃ f : ℕ → Ambient d, ∃ v : ArrayWall D,
      Tendsto (fun n => (f n).wall D) atTop (𝓝 u) ∧
      (∀ i j, Tendsto (fun n => tanArray h (f n) i j) atTop (𝓝 (v i j))) ∧
      ∀ i j, Approximable h (v i j) := by
  obtain ⟨f,hf,hj⟩ := hu
  have ht (k : ℕ) (i j : Fin d) : Jets h k (fun n => (f n).tan h i j) :=
    (show Jets h k f ∧ _ from hj (k+1)).2 i j
  have ht0 (i j : Fin d) : ∃ v : WallMap D,
      Tendsto (fun n => tanArray h (f n) i j) atTop (𝓝 v) := ht 0 i j
  choose v hv using ht0
  exact ⟨f,v,hf,hv,fun i j => ⟨_,hv i j,fun k => ht k i j⟩⟩

end KS
end Szego.Geometry
