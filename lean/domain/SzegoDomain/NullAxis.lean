import SzegoDomain.FixedNull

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

open Low NT

namespace RightLow
variable {u v w : Cl n}

variable {Z : Fin (n+1) → Cl n}

variable {F G : Space (n+1) → Cl n} {x : Space (n+1)} {U : Set (Space (n+1))}

lemma System.null_action (h : System Z) (hn : n ≤ 3) (z : Cl n)
    (he : j Z 0 * j Z 0 * z = 0) (i : Fin n) : s Z i.succ * z = 0 := by
  rw [h.axis_sq hn,neg_mul,neg_eq_zero,Finset.sum_mul] at he
  have hh := congrArg (barMap n z * ·) he
  rw [Finset.mul_sum,mul_zero] at hh
  apply zero_squares (z := fun i : Fin n => s Z i.succ * z) _ i
  simpa only [bar_mul,bs,mul_assoc] using hh

lemma real_commutator (hn : n ≤ 3) (Z : Fin (n+1) → Cl n) (i k) :
    realPart n (Z i*Z k - Z k*Z i) = 0 := by
  have h1 : Z i*Z k - Z k*Z i = j Z i*j Z k - j Z k*j Z i := by
    change bracket (Z i) (Z k) = bracket (j Z i) (j Z k)
    rw [bracket_row hn Z k,bracket,bracket]
    have h := bracket_row hn Z i (j Z k)
    unfold bracket at h
    linear_combination (norm := abel) -h
  rw [h1,real_eq,map_sub,bar_mul,bar_mul,bj,bj,neg_mul_neg,neg_mul_neg,
    show j Z i*j Z k-j Z k*j Z i+(j Z k*j Z i-j Z i*j Z k) = 0 by abel,smul_zero]

def part (F G : W → Cl n) (i : Fin (n+1)) (z : Cl n) (x : W) :=
  s (rows F G x) i * z

lemma LocalPair.part_pd (h : LocalPair U F G) (hx : x ∈ U) (i k) (z : Cl n) :
    pd (axis i) (part F G k z) x = realPart n (pd (axis i) (logRow F G k) x) * z := by
  let L := ((ContinuousLinearMap.mul ℝ (Cl n)).flip z).comp (realPart n)
  exact pd_map L (h.row_diff hx k) (axis i)

lemma LocalPair.zero_part (h : LocalPair U F G) (hn : n ≤ 3)
    {z : Cl n} (hz : ∀ y ∈ U, vertical F G y * vertical F G y * z = 0)
    (i : Fin n) (y) (hy : y ∈ U) : part F G i.succ z y = 0 :=
  (h.conditions hy).null_action hn z (hz _ hy) i

theorem LocalPair.constant_part (h : LocalPair U F G) (hn : n ≤ 3) (hc : IsPreconnected U)
    {z : Cl n} (hz : ∀ y ∈ U, vertical F G y * vertical F G y * z = 0)
    {x y : W} (hx : x ∈ U) (hy : y ∈ U) : part F G 0 z x = part F G 0 z y := by
  apply constant_of_axes h.op hc _ _ hx hy
  · intro v hv
    exact (((realPart n).differentiableAt.comp v (h.row_diff hv 0)).mul_const z)
  · intro v hv i
    have h0 (i : Fin (n+1)) (k : Fin n) : pd (axis i) (part F G k.succ z) v = 0 := by
      have h1 : part F G k.succ z =ᶠ[𝓝 v] fun _ => 0 :=
        eventually_of_mem (h.op.mem_nhds hv) (h.zero_part hn hz k)
      rw [pd,h1.fderiv_eq];simp
    refine Fin.cases ?_ (fun k => ?_) i
    · have he := congrArg (fun w => realPart n w * z) (h.divergence hv)
      simp only [map_sum,Finset.sum_mul,map_zero,zero_mul,← h.part_pd hv] at he
      rw [Fin.sum_univ_succ] at he
      simpa only [h0,Finset.sum_const_zero,add_zero] using he
    · have he := congrArg (realPart n) (h.maurer hv k.succ 0)
      rw [real_commutator hn,map_sub,sub_eq_zero] at he
      rw [h.part_pd hv,he,← h.part_pd hv,h0]

end RightLow
end Para
end Szego.Geometry
