import SzegoDomain.DirichletUniqueness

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

open NT

def DirichletSolution (D : SmoothDomain (n+1)) (r : ℝ) (φ F : W → Cl n) : Prop :=
  (∀ x ∈ D.inner, solvesLaplace F x) ∧ MaximalL2 D r F ∧
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto F (coneFilter D p r) (𝓝 (φ p))

variable {F G φ : Space (n+1) → Cl n} {r : ℝ}

lemma hasCone_add (hF : HasConeBound D r F) (hG : HasConeBound D r G) :
    HasConeBound D r (fun x => F x + G x) := by
  obtain ⟨f,hf,he⟩ := hF
  obtain ⟨g,hg,hi⟩ := hG
  refine ⟨f+g,hf.add hg,?_⟩
  filter_upwards [he,hi] with y h1 h2
  exact fun x hx => (norm_add_le _ _).trans (add_le_add (h1 _ hx) (h2 _ hx))

lemma hasCone_mul (hF : HasConeBound D r F) (hG : HasConeBound D r G)
    {A B : W → Cl n} (hA : Continuous A) (hB : Continuous B) :
    HasConeBound D r (fun x => A x * F x) ∧ HasConeBound D r (fun x => G x * B x) := by
  obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨E,hE⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨f,hf,he⟩ := hF
  obtain ⟨g,hg,hi⟩ := hG
  constructor
  · refine ⟨fun p => |C| * f p,hf.const_mul _,?_⟩
    filter_upwards [he] with y h
    intro x hx
    exact (norm_mul_le _ _).trans (mul_le_mul ((hC x (subset_closure hx.1)).trans
      (le_abs_self _)) (h x hx) (norm_nonneg _) (abs_nonneg _))
  · refine ⟨fun p => |E| * g p,hg.const_mul _,?_⟩
    filter_upwards [hi] with y h
    intro x hx
    rw [mul_comm |E|]
    exact (norm_mul_le _ _).trans (mul_le_mul (h x hx) ((hE x (subset_closure hx.1)).trans
      (le_abs_self _)) (norm_nonneg _) ((norm_nonneg _).trans (h x hx)))

lemma solves_sub {x : W} (hf : solvesLaplace F x) (hg : solvesLaplace G x) :
    solvesLaplace (fun z => F z - G z) x := by
  have hn := solves_map (-ContinuousLinearMap.id ℝ (Cl n)) hg
  have h : solvesLaplace (fun z => -G z) x := hn
  simp_rw [sub_eq_add_neg]
  exact ⟨hf.1.add h.1,by rw [lap_add_algebra hf.1 h.1,hf.2,h.2,add_zero]⟩

set_option maxHeartbeats 750000 in
theorem DirichletSolution.unique (hr : 1 < r)
    (hf : DirichletSolution D r φ F) (hg : DirichletSolution D r φ G) :
    EqOn F G D.inner := by
  let H := fun x => F x - G x
  have hh (y) (hy : y ∈ D.inner) : solvesLaplace H y := solves_sub (hf.1 y hy) (hg.1 y hy)
  have hb : HasConeBound D r H := by
    have hneg := (maximal_iff.mp hg.2.1).map (-ContinuousLinearMap.id ℝ (Cl n))
    unfold H
    simp_rw [sub_eq_add_neg]
    exact hasCone_add (G := fun x => -G x) (maximal_iff.mp hf.2.1) hneg
  have h0 (l : Cl n →L[ℝ] ℝ) : ZeroTrace D (l ∘ H) := by
    refine ⟨r,hr,hb.map l,?_⟩
    filter_upwards [hf.2.2,hg.2.2] with p h1 h2
    have ht := (l.continuous.tendsto _).comp (h1.sub h2)
    rw [sub_self,map_zero] at ht
    exact ht
  intro x hx
  apply sub_eq_zero.mp
  apply (bladeBasis n).repr.injective
  rw [map_zero]
  apply Finsupp.ext
  intro i
  let l := ((bladeBasis n).coord i).toContinuousLinearMap
  have hval := dirichlet_zero D (Nat.succ_pos n) (f := l ∘ H) (fun _ hy => solves_map l (hh _ hy)) (h0 l) hx
  exact hval

def barMap (n : ℕ) : Cl n →L[ℝ] Cl n := (decode n).comp ((Model.trans (n+1)).comp (encode n))

lemma barMap_eq (n : ℕ) : (barMap n : Cl n → Cl n) = conjugate := by
  funext x
  simp only [barMap,ContinuousLinearMap.comp_apply,← encode_bar,decode_encode]

end Para
end Szego.Geometry
