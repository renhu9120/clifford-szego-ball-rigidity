import SzegoDomain.PrincipalLp

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {z y p : Space d} {r t : ℝ}

variable {f g H : Space d → Ops d} {L : NNReal}

open KS.Weak NT
variable {hd : 2 ≤ d}

theorem smooth_ae (hd : 2 ≤ d) (hf : surfaceClass D f) (hu : f =ᶠ[ae D.surfaceMeasure] u) :
    boundaryValue D f =ᶠ[ae D.surfaceMeasure] interior D hd u := by
  filter_upwards [D.ae_mem_boundary,jump_ae hd u,jump_congr D hu] with p hp hv he
  exact tendsto_nhds_unique ((jump_limit hd hf hp).congr' (Eventually.of_forall he)) hv

theorem dense_rule (D : SmoothDomain d) {P : OperatorWall D → Prop}
    (hc : IsClosed {u | P u})
    (hh : ∀ u : OperatorWall D, ∀ f : SmoothData d, f.val =ᶠ[ae D.surfaceMeasure] u → P u)
    (u : OperatorWall D) : P u := by
  have hm := wall_l2 D (f := fun _ => (1:Ops d)) continuousOn_const
  let k := hm.toLp _
  have hk : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y) := by
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [show k y = 1 from hy]
    exact isUnit_one
  have he : range (weighted D k) ⊆ {u | P u} := by
    rintro _ ⟨φ,rfl⟩
    apply hh _ φ
    filter_upwards [weighted_ae D k φ,hm.coeFn_toLp] with y hy hz
    rw [hy,show k y = 1 from hz,one_mul]
  exact closure_minimal he hc (weighted_dense D k hk u)

lemma range_hardy (hd : 2 ≤ d) (u : OperatorWall D) :
    interior D hd u ∈ traceSpace D (coords d) := by
  have ht : IsClosed (traceSpace D (coords d) : Set (OperatorWall D)) :=
    Submodule.isClosed_topologicalClosure _
  refine dense_rule D (P := fun v => interior D hd v ∈ traceSpace D (coords d))
    (ht.preimage (interior D hd).continuous) ?_ u
  intro v φ he
  have hs := smooth_class D (f := φ.val) fun _ _ => φ.property.contDiffAt.of_le (by simp)
  exact ((regular_hardy hd hs v he _ (smooth_ae hd hs he)).recover hd).1

lemma fixed (hd : 2 ≤ d) (hu : u ∈ traceSpace D (coords d)) :
    interior D hd u = u := by
  change szegoProjection D u - defectMap D hd (u-szegoProjection D u) = u
  rw [szego_fixed D hu,sub_self,map_zero,sub_zero]

theorem idempotent (hd : 2 ≤ d) (u : OperatorWall D) :
    interior D hd (interior D hd u) = interior D hd u :=
  fixed hd (range_hardy hd u)

theorem interior_extension (hd : 2 ≤ d) (u : OperatorWall D) (hx : x ∈ D.inner) :
    cauchyExtension D (coords d) (interior D hd u) x = cauchyExtension D (coords d) u x := by
  have hc := (extension_jet D (coords d) hx 0).1
  refine dense_rule D (P := fun v => cauchyExtension D (coords d) (interior D hd v) x =
    cauchyExtension D (coords d) v x) (isClosed_eq (hc.comp (interior D hd).continuous) hc) ?_ u
  intro v φ he
  have hs := smooth_class D (f := φ.val) fun _ _ => φ.property.contDiffAt.of_le (by simp)
  exact ((regular_hardy hd hs v he _ (smooth_ae hd hs he)).recover hd).2 hx

theorem nt_jump (hd : 2 ≤ d) (u : OperatorWall D) :
    ∀ᵐ p ∂D.surfaceMeasure, ∀ r : ℝ, 1 < r →
      Tendsto (cauchyAt D u) (coneFilter D p r) (𝓝 (interior D hd u p)) := by
  filter_upwards [angular_trace D (by omega) ⟨_,range_hardy hd u⟩] with p hp
  intro r hr
  apply (hp r hr).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (interior_extension hd u hy.1).trans (actual_layer (f := u) (u := u) EventuallyEq.rfl y).symm


end Szego.Geometry.Jump
