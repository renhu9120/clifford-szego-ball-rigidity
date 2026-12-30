import SzegoDomain.PullbackIsometry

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

structure Reciprocal (C : Chart D P) (S : Chart P D) : Prop where
  source : ∀ x ∈ closure D.inner, S.T (C.T x) = x
  target : ∀ x ∈ closure P.inner, C.T (S.T x) = x

lemma Chart.lip (C : Chart D P) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x ∈ closure D.inner, ∀ y ∈ closure D.inner,
      dist (C.T x) (C.T y) ≤ K * dist x y := by
  have hl : LocallyLipschitzOn (closure D.inner) C.T := by
    intro y hy
    obtain ⟨K,s,hs,hk⟩ := (C.reg y hy).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,hk⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact D.isCompact_closure_inner
  exact ⟨K+1,by simp,fun x hx y hy => (hK.dist_le_mul _ hx _ hy).trans
    (mul_le_mul_of_nonneg_right (lt_add_one _).le dist_nonneg)⟩

lemma Reciprocal.cones (h : Reciprocal C S) (hr : 1 < r) :
    ∃ s : ℝ, 1 < s ∧ ∀ p ∈ D.boundary, ∀ y, InCone D r p y → InCone P s (C.T p) (C.T y) := by
  obtain ⟨A,hA,ha⟩ := C.lip
  obtain ⟨B,hB,hb⟩ := S.lip
  have ha' : 0 < A := by linarith
  have hb' : 0 < B := by linarith
  have hr' : 0 < r := by linarith
  refine ⟨A*r*B,one_lt_mul_of_lt_of_le (one_lt_mul_of_le_of_lt hA hr) hB,?_⟩
  intro p hp y hy
  have hi := C.bij.mapsTo hy.1
  obtain ⟨q,hq⟩ := KS.nearest P (Nat.succ_pos _) hi
  have hm : infDist y D.boundary ≤ B*infDist (C.T y) P.boundary := by
    have hl : ‖C.T y-q‖ ≤ infDist (C.T y) P.boundary := by
      apply (le_infDist ⟨q,hq.2.1⟩).mpr
      intro z hz
      rw [dist_eq_norm];exact hq.2.2 z hz
    have h₁ := hb _ (subset_closure hi) q (wall_closure P hq.2.1)
    rw [h.source y (subset_closure hy.1),dist_eq_norm (C.T y) q] at h₁
    exact (infDist_le_dist_of_mem (S.wall hq.2.1)).trans
      (h₁.trans (mul_le_mul_of_nonneg_left hl hb'.le))
  refine ⟨hi,?_⟩
  refine (ha _ (subset_closure hy.1) _ (wall_closure D hp)).trans_lt ?_
  rw [mul_assoc,mul_assoc]
  exact mul_lt_mul_of_pos_left (hy.2.trans_le (mul_le_mul_of_nonneg_left hm hr'.le)) ha'

lemma cone_map {s : ℝ}
    (hh : ∀ p ∈ D.boundary, ∀ y, InCone D r p y → InCone P s (C.T p) (C.T y))
    (hx : x ∈ D.boundary) : Tendsto C.T (coneFilter D x r) (coneFilter P (C.T x) s) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(C.reg _ (wall_closure D hx)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds,?_⟩
  exact eventually_of_mem self_mem_nhdsWithin fun _ h => hh _ hx _ h

lemma Weights.hardy (q : Weights C) (hi : Reciprocal C S) (hd : 2 ≤ n+1)
    {side : Side} {φ : W → Cl n} (hm : MemLp φ 2 P.surfaceMeasure)
    (h : CliffordPair side P f φ) (hr : 1 < r) :
    HardyTrace side D r (pull q side f) (pull q side φ) := by
  obtain ⟨s,hs,hh⟩ := hi.cones hr
  have h' := hardy_trace_all hd (u := ((encode n).comp_memLp' hm).toLp _)
    ((encode n).comp_memLp' hm).coeFn_toLp.symm h hs
  obtain ⟨g,hg,hb⟩ := maximal_iff.mp h'.2.1
  have h1 : HasConeBound D r (f ∘ C.T) := by
    refine ⟨g ∘ C.T,q.comp_square hg,?_⟩
    filter_upwards [D.ae_mem_boundary,q.ae hb] with y hy hz
    exact fun _ hx => hz _ (hh _ hy _ hx)
  have h2 (W' : W → Cl n) (hW : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 W' x) :
      ∃ K : ℝ, ∀ x ∈ D.inner, ‖W' x‖ ≤ K := by
    obtain ⟨K,hK⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
      (f := W') (fun _ hx => (hW _ hx).continuousAt.continuousWithinAt)
    exact ⟨K,fun _ hx => hK _ (subset_closure hx)⟩
  refine ⟨?_,maximal_iff.mpr ?_,?_⟩
  · intro y hy
    obtain ⟨hf,he⟩ := h.1 _ (C.bij.mapsTo hy)
    have hw := hf.comp y (C.reg _ (subset_closure hy))
    cases side with
    | left =>
      refine ⟨(q.regB _ (subset_closure hy)).mul hw,?_⟩
      change DL _ y = 0
      rw [pull,left_chain q hy (hf.differentiableAt one_ne_zero),
        show DL f (C.T y) = 0 from he,mul_zero,smul_zero]
    | right =>
      refine ⟨hw.mul (q.regA _ (subset_closure hy)),?_⟩
      change DR _ y = 0
      rw [pull,right_chain q hy (hf.differentiableAt one_ne_zero),
        show DR f (C.T y) = 0 from he,zero_mul,smul_zero]
  · obtain ⟨u,hu,he⟩ := h1
    cases side with
    | left =>
      obtain ⟨K,hK⟩ := h2 _ q.regB
      refine ⟨fun y => |K| * u y,hu.const_mul _,he.mono fun y hy x hx => ?_⟩
      exact (norm_mul_le _ _).trans (mul_le_mul ((hK _ hx.1).trans (le_abs_self _)) (hy _ hx)
        (norm_nonneg _) (abs_nonneg _))
    | right =>
      obtain ⟨K,hK⟩ := h2 _ q.regA
      refine ⟨fun y => |K| * u y,hu.const_mul _,he.mono fun y hy x hx => ?_⟩
      dsimp only
      rw [mul_comm |K|]
      exact (norm_mul_le _ _).trans (mul_le_mul (hy _ hx) ((hK _ hx.1).trans (le_abs_self _))
        (norm_nonneg _) ((norm_nonneg _).trans (hy _ hx)))
  · filter_upwards [D.ae_mem_boundary,q.ae h'.2.2] with y hy he
    have ht := he.comp (cone_map hh hy)
    cases side with
    | left => exact ((q.regB _ (wall_closure D hy)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mul ht
    | right => exact ht.mul ((q.regA _ (wall_closure D hy)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)

end Covariance
end Para
end Szego.Geometry
