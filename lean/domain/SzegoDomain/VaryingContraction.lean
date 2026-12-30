import SzegoDomain.RegularIntegral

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma operator_value_limit {A : ℕ → EndSp E} {T : EndSp E}
    {u : ℕ → E} {x : E} (ha : Tendsto A atTop (𝓝 T)) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => A n (u n)) atTop (𝓝 (T x)) := by
  have h : Continuous (fun p : EndSp E × E => p.1 p.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous
  exact (h.tendsto (T,x)).comp (ha.prodMk_nhds hu)

lemma affine_limit {A : ℕ → EndSp E} {T : EndSp E}
    {u w : ℕ → E} {x b : E} (ha : Tendsto A atTop (𝓝 T))
    (ht : ‖T‖ < 1) (hw : Tendsto w atTop (𝓝 b))
    (hu : ∀ n, u (n+1) = w n + A n (u n)) (hx : x = b + T x) :
    Tendsto u atTop (𝓝 x) := by
  obtain ⟨q,hq,hq'⟩ := exists_between ht
  have hq0 := (norm_nonneg T).trans hq.le
  have hb : Tendsto (fun n => w n + A n x) atTop (𝓝 x) := by
    simpa only [← hx] using hw.add (operator_value_limit ha (tendsto_const_nhds (x := x)))
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ha.norm.eventually (gt_mem_nhds hq)).and
    (hb.eventually (ball_mem_nhds x (by positivity : 0 < (1-q)*(ε/2)))))
  have hbound (k : ℕ) : dist (u (N+k)) x ≤ ε/2 + q^k * dist (u N) x := by
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      obtain ⟨hA,hW⟩ := hN (N+k) (by omega)
      rw [← Nat.add_assoc,hu]
      refine (dist_triangle _ (w (N+k) + A (N+k) x) _).trans ?_
      rw [dist_add_left,dist_eq_norm_sub (A _ _) _,← map_sub]
      have ha' := (A (N+k)).le_of_opNorm_le (le_of_lt hA) (u (N+k)-x)
      rw [← dist_eq_norm_sub] at ha'
      refine (add_le_add (ha'.trans (mul_le_mul_of_nonneg_left ih hq0))
        (show dist (w (N+k) + A (N+k) x) x < (1-q)*(ε/2) from hW).le).trans_eq ?_
      rw [pow_succ]
      ring
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq').mul_const (dist (u N) x)
  rw [zero_mul] at hz
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hz.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N+M,fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  exact (hbound k).trans_lt ((add_lt_add_right (hM k (by omega)) (ε/2)).trans_eq (by ring))

lemma affine_fixed [CompleteSpace E] {T : EndSp E} (ht : ‖T‖ < 1) (b : E) :
    ∃ x, x = b + T x := by
  let v : ℕ → E := fun n => T^[n] b
  have he (n : ℕ) : v (n+1) = T (v n) := Function.iterate_succ_apply' _ _ _
  have hs : Summable v := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) ht).mul_right ‖b‖)
    intro n
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [he,pow_succ',mul_assoc]
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  refine ⟨∑' n, v n,?_⟩
  rw [T.map_tsum hs]
  simpa only [he,show v 0 = b from rfl] using hs.tsum_eq_zero_add

end KS
end Szego.Geometry
