import SzegoDomain.CliffordSwitchProjection

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Switch
open Szego.Model KS NT Variation Covariance
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {f g : Space (n+1) → Cl n}
variable {x : Space (n+1)} {u v : OperatorWall D}

lemma switch_right (hd : 2 ≤ n+1) (hf : MemLp f 2 D.surfaceMeasure) :
    traceClass .right D (switchSide D f) ↔ szegoProjection D (data hf) = 0 := by
  rw [clifford_trace_iff .right hd (switch_ae (data_ae hf)),closureSpace,right_trace_iff,
    boundaryTurn,turn_twice,even_trace_iff D (Nat.succ_pos _),
    orthogonal_complement D hd]
  constructor
  · intro h
    have hh := right_invariant D (gamma 0) h.1
    rwa [Joint.action_twice] at hh
  · intro h
    exact ⟨right_invariant D _ h,Joint.shift_even (data_even hf)⟩

lemma vanish_iff (hd : 2 ≤ n+1) (hf : MemLp f 2 D.surfaceMeasure) :
    (∀ g, traceClass .left D g →
      (∫ y, coefficientPair (g y) (f y) ∂D.surfaceMeasure) = 0) ↔
      szegoProjection D (data hf) = 0 := by
  constructor
  · intro h
    obtain ⟨hp,hq,_⟩ := projected_nt .left (data_ae hf)
    have h0 := h (projection .left hf) ⟨hp,_,hq⟩
    have he := inner_transfer D (projection_ae .left hf) (data_ae hf)
    rw [sideProjection,h0,mul_zero] at he
    have hh := projection_orthogonal D (data hf)
    rw [map_sub,inner_sub_right,he,zero_sub,neg_eq_zero,inner_self_eq_zero] at hh
    rw [← hilbert_left D (szegoProjection D (data hf)),hh,map_zero]
  · intro hz g hg
    have hu := ((clifford_trace_iff .left hd (data_ae hg.1)).mp hg)
    have hh := szego_orthogonal D (data hf)
      (((even_trace_iff D (Nat.succ_pos _) _).mp hu).1)
    rw [hz,sub_zero,← surface_inner,inner_transfer D (data_ae hg.1) (data_ae hf)] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by positivity)

/-- Orthogonal complement in the coefficient inner product, with the
actual nontangential Clifford Hardy trace classes on both sides. -/
theorem complement (hd : 2 ≤ n+1) (hf : MemLp f 2 D.surfaceMeasure) :
    (∀ g, traceClass .left D g →
      (∫ y, coefficientPair (g y) (f y) ∂D.surfaceMeasure) = 0) ↔
        traceClass .right D (switchSide D f) :=
  (vanish_iff hd hf).trans (switch_right hd hf).symm

theorem complement_image (hd : 2 ≤ n+1) (hf : MemLp f 2 D.surfaceMeasure) :
    (∀ g, traceClass .left D g →
      (∫ y, coefficientPair (g y) (f y) ∂D.surfaceMeasure) = 0) ↔
        ∃ w, traceClass .right D w ∧ f =ᶠ[ae D.surfaceMeasure] unswitch D w := by
  rw [complement hd hf]
  constructor
  · intro h
    exact ⟨_,h,D.ae_mem_boundary.mono fun _ hy => (undo hy f).symm⟩
  · rintro ⟨w,hw,he⟩
    have ht : switchSide D f =ᶠ[ae D.surfaceMeasure] w := by
      filter_upwards [D.ae_mem_boundary,he] with y hy hz
      refine Eq.trans ?_ (redo hy w)
      rw [switchSide,switchSide,hz]
    rw [clifford_trace_iff .right hd ((ht.fun_comp (encode n)).trans (data_ae hw.1))]
    exact (clifford_trace_iff .right hd (data_ae hw.1)).mp hw


end Szego.Geometry.Para.Switch
