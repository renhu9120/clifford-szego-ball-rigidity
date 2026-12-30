import SzegoDomain.LayerTransfer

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

def VanishesOutside (D : SmoothDomain d) (f : OperatorWall D) : Prop :=
  ∀ ⦃z⦄, z ∉ closure D.inner → (∫ y, cauchy (coords d) d z y * f y ∂D.surfaceMeasure) = 0

lemma pairing_vanish {D : SmoothDomain d} {r t : ℝ} (s : Rolling D.inner D.normal r)
    (ht : 0 < t) (hr : t < r) (u v : OperatorWall D)
    (hv : VanishesOutside D v) :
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
  rw [show (∫ y, K y * v y ∂D.surfaceMeasure) = 0 from hv hn,
    map_zero,inner_zero_right]

lemma residual_zero (D : SmoothDomain d) (hd : 2 ≤ d) (h : OperatorWall D)
    (h1 : VanishesOutside D h) (h2 : szegoProjection D (normalAction D h) = 0) : h = 0 := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hR := s.pos
  have hc : 0 ≤ comparisonFactor d r := by unfold comparisonFactor operatorFactor errorFactor;positivity
  suffices he : toHilbert D h = 0 by
    exact (hilbert_left D h).symm.trans ((congrArg (fromHilbert D) he).trans (map_zero _))
  refine comparison_zero D hd hc (toHilbert D h) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with t hp ht
  have hp' : 0 < t := hp
  have ht' : t < r := ht
  have hi := offsetPairing_int s hp' ht' h (normalAction D h)
  have hj := offsetPairing_int s hp' ht' (normalAction D h) h
  refine ⟨offsetEnergy D h t,(hi.add hj.swap).neg.congr (energy_swap D h t).symm,?_,
    offset_comparison s hp' ht' h⟩
  have hs : Integrable (fun p : V × V => offsetPairing D t (normalAction D h) h p.swap)
      (doubleWall D) := hj.swap
  rw [integral_congr_ae (energy_swap D h t),integral_neg,integral_add hi hs]
  have hswap := integral_prod_swap (μ := D.surfaceMeasure) (ν := D.surfaceMeasure)
    (offsetPairing D t (normalAction D h) h)
  rw [hswap,offsetPairing_zero s (by omega) hp' ht' _ _ h2,
    pairing_vanish s hp' ht' _ _ h1,add_zero,neg_zero]

theorem exterior_iff (D : SmoothDomain d) (hd : 2 ≤ d) (f : OperatorWall D) :
    VanishesOutside D f ↔ szegoProjection D f = 0 := by
  have hd' : 0 < d := by omega
  refine ⟨fun h => residual_zero D hd _ ?_ (project_normal_zero D (szego_mem D f)),
    fun h _ hz => exterior_zero D hd' _ h hz⟩
  intro z hz
  have hx := exterior_zero D hd' (f - szegoProjection D f)
    (by rw [map_sub,szego_fixed D (szego_mem D _),sub_self]) hz
  let K := cauchy (coords d) d z
  have hk : ContinuousOn K D.boundary := fun y hy =>
    (cauchy_smooth _ (show y ≠ z from fun e => hz (e ▸ wall_closure D hy))).continuousAt.continuousWithinAt
  have hi (g : OperatorWall D) : Integrable (fun y => K y * g y) D.surfaceMeasure :=
    (wall_l2 D hk).integrable_mul (Lp.memLp g)
  have he : (fun y => K y * ((f - szegoProjection D f : OperatorWall D) y)) =ᶠ[ae D.surfaceMeasure]
      (fun y => K y * f y - K y * szegoProjection D f y) := by
    filter_upwards [Lp.coeFn_sub f (szegoProjection D f)] with y hy
    rw [hy,Pi.sub_apply,mul_sub]
  have hb := (integral_congr_ae he).symm.trans hx
  rw [integral_sub (hi f) (hi _)] at hb
  exact (sub_eq_zero.mp hb).symm.trans (h hz)

theorem exterior_hardy (D : SmoothDomain d) (hd : 2 ≤ d) (u : WallMap D)
    (he : ∀ z ∉ closure D.inner, wallLayer D u z = 0) :
    ∃ g : traceSpace D (coords d), zeroOff D u =ᶠ[ae D.surfaceMeasure] g.val := by
  let m := wall_l2 D (zeroOff_cont D u)
  let f := m.toLp (zeroOff D u)
  have hf : (⇑f) =ᶠ[ae D.surfaceMeasure] zeroOff D u := m.coeFn_toLp
  have hv : VanishesOutside D (normalAction D f) := by
    intro z hz
    refine Eq.trans (integral_congr_ae ?_) (he z hz)
    filter_upwards [normal_ae D f,hf] with y hy hy'
    rw [hy,hy']
  have hh := (orthogonal_complement D hd _).mp ((exterior_iff D hd _).mp hv)
  rw [normal_twice] at hh
  exact ⟨⟨f,hh⟩,hf.symm⟩

end KS
end Szego.Geometry
