import SzegoDomain.CayleyOnto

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

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

variable {g : (Fin n → ℝ) → Cl n}

variable {z : Fin n → ℝ} {r : ℝ}

def Cone (r : ℝ) (z : Fin n → ℝ) (x : W) := x ∈ upper n ∧ dist x (plane z) < r * x 0
def approach (r : ℝ) (z : Fin n → ℝ) := 𝓝[{u | Cone r z u}] (plane z)
def size (x : W) := ‖move x‖⁻¹

lemma size_pos (hx : x ∈ closedUpper n) : 0 < size x :=
  inv_pos.mpr (norm_pos_iff.mpr (move_ne hx))

lemma size_le (hx : x ∈ closedUpper n) : size x ≤ 1 :=
  inv_le_one_of_one_le₀ (move_lower hx)

lemma size_eq (hx : x ∈ closedUpper n) : ‖cayley x‖ = size x :=
  inversion_length (move_ne hx)

lemma target_depth {u : W} (hu : u ∈ (target n).inner) :
    -(target n).ρ u ≤ infDist u (target n).boundary := by
  have hb : (0 : W) ∈ (target n).boundary := by
    change (target n).ρ 0 = 0; simp [target_def]
  apply (le_infDist ⟨0,hb⟩).mpr
  intro v hv
  change ‖u-centre n‖^2 - (1/2:ℝ)^2 < 0 at hu
  change ‖v-centre n‖^2 - (1/2:ℝ)^2 = 0 at hv
  change -(‖u-centre n‖^2 - (1/2:ℝ)^2) ≤ dist u v
  rw [dist_comm,dist_eq_norm]
  nlinarith [norm_sub_le_norm_sub_add_norm_sub v u (centre n),norm_nonneg (v-centre n),
    sq_nonneg (‖u-centre n‖ - 1/2)]

lemma depth (hx : x ∈ upper n) : x 0 * size x ^ 2 ≤ infDist (cayley x) (target n).boundary := by
  have he := target_depth (cayley_into hx)
  rw [cayley_height (upper_sub hx)] at he
  unfold size
  rw [inv_pow,mul_comm]
  simpa only [neg_mul,neg_neg] using he

lemma cone_dist (h : Cone r z x) :
    dist (cayley x) (chart z) < (r * x 0) * (size x * size (plane z)) := by
  rw [dist_eq_norm,cayley,chart,cayley,inversion_gap (move_ne (upper_sub h.1))
    (move_ne (plane_mem z)),move,move,add_sub_add_left_eq_sub]
  have he := h.2
  rw [dist_eq_norm] at he
  exact (mul_comm _ _).trans_lt (mul_lt_mul_of_pos_right he
    (mul_pos (size_pos (upper_sub h.1)) (size_pos (plane_mem z))))

lemma cone_weight (h : Cone r z x) (hr : 1 < r) :
    size x ≤ (1+r)*size (plane z) := by
  have he := norm_sub_le_norm_sub_add_norm_sub (plane z) x (-north n)
  rw [sub_neg_eq_add,sub_neg_eq_add,norm_sub_rev,add_comm _ (north n),add_comm x] at he
  have h1 := h.2
  rw [dist_eq_norm] at h1
  have hh := PiLp.norm_apply_le (move x) 0
  rw [Real.norm_eq_abs,move_time] at hh
  have hv : x 0 ≤ ‖move x‖ := by linarith [le_abs_self (1+x 0)]
  have hu : ‖move (plane z)‖ ≤ (1+r) * ‖move x‖ := by
    change ‖move (plane z)‖ ≤ ‖x-plane z‖ + ‖move x‖ at he
    nlinarith
  unfold size
  rw [← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr (move_ne (plane_mem z))),
    inv_mul_le_iff₀ (norm_pos_iff.mpr (move_ne (upper_sub h.1))),mul_comm]
  exact hu

lemma cone_near (h : Cone r z x) (hr : 1 < r) (hs : size (plane z) ≤ 2*size x) :
    InCone (target n) (4*r) (chart z) (cayley x) := by
  have hp := size_pos (upper_sub h.1)
  have hh : 0 < x 0 := h.1
  have ha : 0 < r := by linarith
  refine ⟨cayley_into h.1,(cone_dist h).trans_le ?_⟩
  calc
    _ ≤ r*x 0 * (size x * (2*size x)) := by gcongr
    _ ≤ 4*r * (x 0 * size x^2) := by nlinarith [show 0 ≤ r*x 0*size x^2 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left (depth h.1) (by positivity)


lemma cone_far (h : Cone r z x) (hr : 1 < r) (hs : 2*size x < size (plane z))
    (hy : y ∈ ball 0 (size x)) : InCone (target n) (4*r) y (cayley x) := by
  have hp := size_pos (upper_sub h.1)
  have hm := size_pos (plane_mem z)
  have h1 := dist_triangle (chart z) (cayley x) 0
  rw [dist_comm (chart z) (cayley x),dist_zero_right,dist_zero_right,chart,size_eq (plane_mem z),
    size_eq (upper_sub h.1)] at h1
  have hs' : 1 < 2 * r * x 0 * size x := by
    apply lt_of_mul_lt_mul_right _ hm.le
    have he := cone_dist h
    unfold chart at he
    linarith
  refine ⟨cayley_into h.1,(dist_triangle (cayley x) 0 y).trans_lt ?_⟩
  rw [dist_zero_right,size_eq (upper_sub h.1),dist_zero_left]
  rw [mem_ball_zero_iff] at hy
  have ha : 0 < r := by linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (depth h.1) (by positivity))
  nlinarith [mul_lt_mul_of_pos_right hs' hp]

lemma cone_approach (hr : 1 < r) (z : Z) :
    Tendsto cayley (approach r z) (coneFilter (target n) (chart z) (4*r)) := by
  have hc : ContinuousAt size (plane z) :=
    ((move_reg _).continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr (move_ne (plane_mem z))))
  have ht : ∀ᶠ x in 𝓝 (plane z), size (plane z)/2 < size x :=
    hc.eventually (lt_mem_nhds (half_lt_self (size_pos (plane_mem z))))
  refine tendsto_nhdsWithin_iff.mpr ⟨(cayley_reg (plane_mem z)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds,?_⟩
  unfold approach
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht] with y hy hu
  exact cone_near hy hr (by linarith)


end Half
end Covariance
end Para
end Szego.Geometry
