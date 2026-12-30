import SzegoDomain.PoleScale

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Perturb

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {e : ℝ} {y : Space d}

lemma closed_bound (hd : 2 ≤ d) (ha : (0:V) ∈ D.inner) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y ∈ D.boundary, ‖sphereArea d • continuousTrace D ha y - 1‖ ≤ B)
    (hx : x ∈ closure D.inner) : ‖sphereArea d • closedKernel D ha x - 1‖ ≤ B := by
  by_cases hi : x ∈ D.inner
  · rw [closed_inner D ha hi]
    refine hardy_bound D (by omega) (szegoTrace D ha) 1 B hB ?_ hi
    filter_upwards [D.ae_mem_boundary,trace_ae D hd ha] with y hy he
    rw [← he];exact hb _ hy
  have hw : x ∈ D.boundary := by
    rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hx,hi⟩
  rw [closed_wall D ha hw];exact hb _ hw

theorem estimates (hd : 2 ≤ d) (j : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : SmoothDomain d) (ha : (0:V) ∈ D.inner) (e : ℝ),
      Round D e → 2*sizeK d*e ≤ 1/2 →
      (∀ x ∈ closure D.inner, ‖sphereArea d • closedKernel D ha x - 1‖ ≤ C*e) ∧
      (∀ x ∈ D.inner, ‖sphereArea d • rightField D j (regularRightTrace D j ha) x‖ ≤ C*e) ∧
      (∀ x ∈ D.inner, ‖poleScale j x *
        (sphereArea d • rightField D j (regularRightTrace D j ha) x)‖ ≤ C*e) := by
  obtain ⟨C,hC,H⟩ := trace_estimate d hd
  let R := regularCost j
  let K := scaleCost j
  have hr : 0 ≤ R := by unfold R regularCost;positivity
  have hk : 0 ≤ K := by unfold K scaleCost;positivity
  refine ⟨C+R*C+K*(R*C),by positivity,fun D ha e h hs => ?_⟩
  have hi := H D ha e h hs
  have he := h.nonneg
  have hb (x) (hx : x ∈ D.inner) := regular_bound hd j ha (mul_nonneg hC.le he)
    (fun y hy => (hi y hy).2) hx
  refine ⟨fun x hx => (closed_bound hd ha (mul_nonneg hC.le he)
    (fun y hy => (hi y hy).1) hx).trans ?_,fun x hx => (hb x hx).trans ?_,fun x hx => ?_⟩
  · gcongr;linarith [show 0 ≤ R*C by positivity,show 0 ≤ K*(R*C) by positivity]
  · change R*(C*e) ≤ _
    rw [← mul_assoc]
    gcongr;linarith [show 0 ≤ K*(R*C) by positivity]
  · have hw := scale_bound j (h.interior_radius j ha (subset_closure hx))
    refine (norm_mul_le _ _).trans ((mul_le_mul hw (hb x hx) (norm_nonneg _) hk).trans ?_)
    change K*(R*(C*e)) ≤ _
    rw [← mul_assoc R,← mul_assoc]
    gcongr;linarith [show 0 ≤ R*C by positivity]

open Para
variable {n : ℕ}

def BothUnits (D : SmoothDomain (n+1)) (ha : (0:Space (n+1)) ∈ D.inner) :=
  (∀ x ∈ closure D.inner, IsUnit (closed D ha x)) ∧
    (∀ x ∈ D.inner, x ≠ 0 → IsUnit (rightKernel D ha x))

theorem both_units (n : ℕ) (hn : 0 < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : SmoothDomain (n+1)) (ha : (0:Space (n+1)) ∈ D.inner)
      (e : ℝ), Round D e → e < δ → BothUnits D ha := by
  have hd : 2 ≤ n+1 := by omega
  obtain ⟨C,hC,H⟩ := estimates hd (0 : Fin (n+1))
  have hk := sizeK_nonneg (n+1)
  refine ⟨min (1/C) (1/(4*sizeK (n+1)+1)),by positivity,fun D ha e h he => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  have hp : C*e < 1 := (lt_div_iff₀' hC).mp h₁
  have hs : 2*sizeK (n+1)*e ≤ 1/2 := by
    linarith [(lt_div_iff₀' (by positivity : 0 < 4*sizeK (n+1)+1)).mp h₂,h.nonneg]
  obtain ⟨hf,_,hl⟩ := H D ha e h hs
  constructor
  · intro x hx
    rw [← encode_unit_iff,encode_closed D hd ha hx]
    apply scaled_unit (t := sphereArea (n+1))
    have hv := isUnit_one_sub_of_norm_lt_one (by
      rw [norm_sub_rev];exact (hf x hx).trans_lt hp :
      ‖1 - sphereArea (n+1) • closedKernel D ha x‖ < 1)
    rwa [sub_sub_cancel] at hv
  · intro x hx hh
    rw [← encode_unit_iff,rightKernel_encode ha hx]
    exact pole_unit hd _ ha hh ((hl x hx).trans_lt hp)


end Szego.Geometry.Perturb
