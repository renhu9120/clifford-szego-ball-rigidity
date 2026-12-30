import SzegoDomain.BallEuler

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

lemma CliffordPair.analytic {side : Side} {F φ : W → Cl n}
    (h : CliffordPair side D F φ) (hd : 2 ≤ n+1) (hm : MemLp φ 2 D.surfaceMeasure) :
    AnalyticOnNhd ℝ (toLeft side n ∘ F) D.inner := by
  let m := (toLeft side n).comp_memLp' hm
  let u := m.toLp _
  have he : (u : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] toLeft side n ∘ φ := m.coeFn_toLp
  have hh := ((h.encode_pair he).recover hd).2
  have ha : AnalyticOnNhd ℝ (cauchyExtension D (coords (n+1)) u) D.inner :=
    layer_analytic D _ (layer_weight_integrable D _ u)
  intro x hx
  exact (ha _ hx).congr (eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => hh hy)

lemma rightWeight_zero (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) :
    EqOn (rightSquare hd ha φ) (fun _ => 0) D.inner ↔
      squareWeight hd ha φ ∈ traceSpace D (coords (n+1)) := by
  let v := squareWeight hd ha φ
  let w := rightProjection D 0 (boundaryTurn D 0 v)
  have ht : w = boundaryTurn D 0 (v - szegoProjection D v) := boundary_intertwining D hd 0 v
  constructor
  · intro h
    have hh : ∀ᵐ y ∂D.surfaceMeasure, decode n (w y) = 0 := by
      have hr := (nt_numerators hd ha (by norm_num : (1:ℝ) < 2) φ).2.2.2.1
      have hcone (p : W) (hy : p ∈ D.boundary) : (coneFilter D p 2).NeBot := by
        have hm := parallel_cone D (by norm_num : (1:ℝ) < 2)
        have hlim : Tendsto (fun t => D.parallelMap t p) (𝓝[>] (0:ℝ)) (coneFilter D p 2) :=
          tendsto_nhdsWithin_iff.mpr ⟨parallel_at D p,hm.mono fun _ hi => hi p hy⟩
        exact hlim.neBot
      filter_upwards [D.ae_mem_boundary,hr.2.2] with y hy hlim
      have hn := hcone y hy
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
        (eventually_of_mem ((cone_inside D y 2) self_mem_nhdsWithin) fun _ hh => (h hh).symm))
    have hzero : w = 0 := by
      apply Lp.ext
      filter_upwards [hh,right_projected_even D 0 (boundaryTurn_even D 0
        (squareWeight_even hd ha φ)),Lp.coeFn_zero (Ops (n+1)) 2 D.surfaceMeasure] with y hy h1 hz
      have he : w y ∈ evenAlg (n+1) := h1
      rw [← encode_of_mem he,hy,map_zero,hz];rfl
    have hv : v-szegoProjection D v = 0 := by
      let z := v-szegoProjection D v
      have h1 := congrArg (turn D 0) (ht.symm.trans hzero)
      unfold boundaryTurn at h1
      rw [turn_twice,map_zero] at h1
      have h2 := congrArg (rightAction D (gamma 0)) h1
      rw [map_zero] at h2
      have h3 : normalAction D z = 0 := by
        refine Eq.trans ?_ h2
        apply Lp.ext
        filter_upwards [action_ae D (gamma 0) (normalAction D z),
          action_ae D (gamma 0) (rightAction D (gamma 0) (normalAction D z))] with y hy hz
        rw [hz,hy,mul_assoc,gamma_sq,mul_one]
      have h4 := congrArg (normalAction D) h3
      rwa [normal_twice,map_zero] at h4
    change v ∈ traceSpace D (coords (n+1))
    rw [sub_eq_zero.mp hv]
    exact szego_mem D v
  · intro h
    have hz : w = 0 := by
      rw [ht,szego_fixed D (show v ∈ traceSpace D (coords (n+1)) from h),sub_self,
        boundaryTurn,map_zero,map_zero,map_zero]
    intro x _
    change decode n (rotate 0 (cauchyExtension D (coords (n+1)) (turn D 0 w) x)) = 0
    rw [hz,map_zero]
    have he : cauchyExtension D (coords (n+1)) 0 x = 0 := by
      unfold cauchyExtension layer
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero (Ops (n+1)) 2 D.surfaceMeasure] with y hy
      rw [hy];simp
    rw [he,map_zero,map_zero]

end Para
end Szego.Geometry
