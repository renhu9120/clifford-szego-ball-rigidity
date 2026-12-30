import SzegoDomain.OffsetPair

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma exterior_zero (D : SmoothDomain d) (hd : 0 < d) (v : OperatorWall D)
    (hv : szegoProjection D v = 0) {z : V} (hz : z ∉ closure D.inner) :
    (∫ y, cauchy (coords d) d z y * v y ∂D.surfaceMeasure) = 0 := by
  have hn (x : V) (hx : x ∈ closure D.inner) : x ≠ z := fun h => hz (h ▸ hx)
  have h := szego_moment D v (g := cauchy (coords d) d z)
    (fun x hx => cauchy_C1 (hn x hx) _)
    (fun x hx => cauchy_right (axes_frame d) hd (hn x (subset_closure hx)))
  rwa [hv,sub_zero] at h

def offsetPairing (D : SmoothDomain d) (t : ℝ) (u v : OperatorWall D) (p : V × V) :=
  ⟪flatten d (u p.1),flatten d (cauchy (coords d) d (offset D t p.1) p.2 * v p.2)⟫

lemma offset_outside {D : SmoothDomain d} {r t : ℝ} (s : Rolling D.inner D.normal r)
    (ht : 0 < t) (hr : t < r) {x : V} (hx : x ∈ D.boundary) :
    offset D t x ∉ closure D.inner :=
  (s.sides (show x ∈ frontier D.inner by rwa [D.frontier_inner]) ht hr).2

lemma wall_closure (D : SmoothDomain d) : D.boundary ⊆ closure D.inner := by
  rw [← D.frontier_inner];exact frontier_subset_closure

lemma wall_pair_int {A H : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : SmoothDomain d) (L : A →L[ℝ] H) (u v : WallLp D A)
    (K : V × V → A) (hk : ContinuousOn K (D.boundary ×ˢ D.boundary)) :
    Integrable (fun p : V × V => ⟪L (u p.1), L (K p * v p.2)⟫) (doubleWall D) := by
  obtain ⟨C,hC⟩ := (D.isCompact_boundary.prod D.isCompact_boundary).exists_bound_of_continuousOn hk
  have hi := (Lp.memLp u).integrable (by norm_num)
  have hj := (Lp.memLp v).integrable (by norm_num)
  have hm : AEStronglyMeasurable (fun p : V × V => ⟪L (u p.1), L (K p * v p.2)⟫) (doubleWall D) :=
    (L.continuous.comp_aestronglyMeasurable
      (hi.comp_fst D.surfaceMeasure).aestronglyMeasurable).inner
    (L.continuous.comp_aestronglyMeasurable ((wall_measurable₂ D hk).mul
      (hj.comp_snd D.surfaceMeasure).aestronglyMeasurable))
  refine ((hi.norm.mul_prod hj.norm).const_mul (‖L‖^2*C)).mono' hm ?_
  filter_upwards [ae_walls D] with p hp
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have he := (norm_mul_le (K p) (v p.2)).trans
    (mul_le_mul_of_nonneg_right (hC p hp) (norm_nonneg _))
  have hb := (L.le_opNorm (K p * v p.2)).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  refine (mul_le_mul (L.le_opNorm (u p.1)) hb (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

lemma shifted_cont {D : SmoothDomain d} {r t : ℝ} (s : Rolling D.inner D.normal r)
    (ht : 0 < t) (hr : t < r) :
    ContinuousOn (fun p : V × V => cauchy (coords d) d (offset D t p.1) p.2)
      (D.boundary ×ˢ D.boundary) := by
  let S := D.boundary ×ˢ D.boundary
  have hh : ContinuousOn (fun p : V × V => D.normal p.1) S :=
    D.continuousOn_normal.comp continuous_fst.continuousOn fun _ hp =>
      D.gradient_ne_zero _ hp.1
  have hx : ContinuousOn (fun p : V × V => offset D t p.1) S :=
    continuous_fst.continuousOn.add ((continuousOn_const (c := t)).smul hh)
  let f := fun p : V × V => (offset D t p.1,p.2)
  let W : Set (V × V) := {p | p.1 ≠ p.2}
  have hc : ContinuousOn (kernelPair (coords d)) W :=
    fun p hp => (kernelPair_smooth _ hp).continuousAt.continuousWithinAt
  have hf : ContinuousOn f S := hx.prodMk continuous_snd.continuousOn
  have hmap : MapsTo f S W := by
    intro p hp
    change offset D t p.1 ≠ p.2
    exact fun e => offset_outside s ht hr hp.1 (e.symm ▸ wall_closure D hp.2)
  change ContinuousOn (kernelPair (coords d) ∘ f) S
  exact ContinuousOn.comp hc hf hmap

lemma offsetPairing_int {D : SmoothDomain d} {r t : ℝ} (s : Rolling D.inner D.normal r)
    (ht : 0 < t) (hr : t < r) (u v : OperatorWall D) :
    Integrable (offsetPairing D t u v) (doubleWall D) := by
  exact wall_pair_int D (flatten d) u v
    (fun p : V × V => cauchy (coords d) d (offset D t p.1) p.2) (shifted_cont s ht hr)

theorem offsetPairing_zero {D : SmoothDomain d} {r t : ℝ} (s : Rolling D.inner D.normal r)
    (hd : 0 < d) (ht : 0 < t) (hr : t < r) (u v : OperatorWall D)
    (hv : szegoProjection D v = 0) :
    (∫ p, offsetPairing D t u v p ∂doubleWall D) = 0 := by
  rw [integral_prod _ (offsetPairing_int s ht hr u v)]
  apply integral_eq_zero_of_ae
  filter_upwards [D.ae_mem_boundary] with x hx
  have hn := offset_outside s ht hr hx
  let K := cauchy (coords d) d (offset D t x)
  have hk : ContinuousOn K D.boundary := fun y hy =>
    (cauchy_smooth _ (show y ≠ offset D t x from fun e => hn (e ▸ wall_closure D hy))).continuousAt.continuousWithinAt
  have hi : Integrable (fun y => K y * v y) D.surfaceMeasure :=
    (wall_l2 D hk).integrable_mul (Lp.memLp v)
  change (∫ y, ⟪flatten d (u x),flatten d (K y * v y)⟫ ∂D.surfaceMeasure) = 0
  rw [integral_inner ((flatten d).integrable_comp hi),(flatten d).integral_comp_comm hi]
  rw [show (∫ y, K y * v y ∂D.surfaceMeasure) = 0 from exterior_zero D hd v hv hn,
    map_zero,inner_zero_right]

end Szego.Geometry
