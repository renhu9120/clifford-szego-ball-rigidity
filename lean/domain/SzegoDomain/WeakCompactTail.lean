import SzegoDomain.WeakCompactContinuous

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Weak
open Szego.Model
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d} {f g : Space d → Ops d}
variable {u v : OperatorWall D} {A B : ℝ}


variable {K L : Space d → Space d → Ops d}

def taper (m : ℕ) (x y : V) := max (0:ℝ) (min 1 (2-m*‖x-y‖))

lemma taper_mem (m : ℕ) (x y : V) : taper m x y ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma taper_cont (m : ℕ) : Continuous (Function.uncurry (taper (d := d) m)) := by
  unfold Function.uncurry taper
  fun_prop

lemma taper_one (m : ℕ) (x : V) :
    ∀ᶠ q : V × V in 𝓝 (x,x), taper m q.1 q.2 = 1 := by
  have hc : Continuous (fun q : V × V => 2-(m:ℝ)*‖q.1-q.2‖) := by fun_prop
  have he : (1:ℝ) < 2-(m:ℝ)*‖(x,x).1-(x,x).2‖ := by simp
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds he)] with q hq
  exact (show max (0:ℝ) (min 1 (2-m*‖q.1-q.2‖)) = 1 by rw [min_eq_left hq.le,max_eq_right zero_le_one])

def nearMass (m : ℕ) (x y : V) := taper m x y * newton x y d

lemma near_nn (m : ℕ) (x y : V) : 0 ≤ nearMass m x y :=
  mul_nonneg (taper_mem m x y).1 (by unfold newton;positivity)

lemma near_le (m : ℕ) (x y : V) : nearMass m x y ≤ newton x y d :=
  mul_le_of_le_one_left (by unfold newton;positivity) (taper_mem m x y).2

lemma near_symm (m : ℕ) (x y : V) : nearMass m x y = nearMass m y x := by
  unfold nearMass newton taper
  rw [norm_sub_rev]

lemma near_cont (D : SmoothDomain d) (hd : 2 ≤ d) (m : ℕ) :
    (∀ x, Integrable (nearMass m x) D.surfaceMeasure) ∧
    Continuous (fun x => ∫ y, nearMass m x y ∂D.surfaceMeasure) := by
  have ha : ((d-2 : ℕ) : ℝ) < (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd];push_cast;linarith
  have hh : ContinuousOn (Function.uncurry (fun x y : V => newton x y d))
      {p : V × V | p.1 ≠ p.2 ∧ p.2 ∈ D.boundary} :=
    continuousOn_const.div (((continuous_fst.sub continuous_snd).norm.pow _).continuousOn)
      (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.1)))
  apply D.integrable_and_continuous_integral_of_weaklySingular hd _ (C := 1) (by positivity) ha
  · intro x y _ _ _
    rw [Real.norm_of_nonneg (near_nn _ _ _),one_mul,Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast,← one_div]
    exact near_le m x y
  · exact (taper_cont m).continuousOn.mul hh

lemma near_limit (D : SmoothDomain d) (hd : 2 ≤ d) (hx : x ∈ D.boundary) :
    Tendsto (fun m => ∫ y, nearMass m x y ∂D.surfaceMeasure) atTop (𝓝 0) := by
  have hi := (smooth_surface D hd).weak_singular x (by rwa [D.frontier_inner])
  conv_rhs => rw [← integral_zero (μ := D.surfaceMeasure) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ (fun m =>
    ((near_cont D hd m).1 x).aestronglyMeasurable) hi ?_ ?_
  · intro m
    filter_upwards with y
    rw [Real.norm_of_nonneg (near_nn _ _ _)]
    exact near_le m x y
  · filter_upwards [(smooth_surface D hd).nonatomic x (by rwa [D.frontier_inner])] with y hne
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2/‖x-y‖))] with m hm
    have he : 2 - m*‖x-y‖ ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hp).mp hm)
    rw [nearMass,taper,max_eq_left ((min_le_right _ _).trans he),zero_mul]

lemma near_uniform (D : SmoothDomain d) (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ x ∈ D.boundary, (∫ y, nearMass m x y ∂D.surfaceMeasure) ≤ ε := by
  let U := fun m : ℕ => {x : V | (∫ y, nearMass m x y ∂D.surfaceMeasure) < ε}
  have ho (m) : IsOpen (U m) := isOpen_lt (near_cont D hd m).2 continuous_const
  have hs : D.boundary ⊆ ⋃ m, U m := fun x hx =>
    mem_iUnion.mpr ((near_limit D hd hx).eventually (gt_mem_nhds he)).exists
  obtain ⟨s,hcover⟩ := D.isCompact_boundary.elim_finite_subcover U ho hs
  refine ⟨s.sup id,fun x hx => ?_⟩
  obtain ⟨m,hm,hx'⟩ := mem_iUnion₂.mp (hcover hx)
  have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm
  refine (integral_mono ((near_cont D hd (s.sup id)).1 x)
    ((near_cont D hd m).1 x) ?_).trans (le_of_lt hx')
  intro y
  unfold nearMass taper
  apply mul_le_mul_of_nonneg_right _ (by unfold newton;positivity)
  gcongr


end Szego.Geometry.KS.Weak
