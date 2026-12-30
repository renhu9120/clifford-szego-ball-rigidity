import SzegoDomain.WallOperator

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

lemma WeakFamily.integrable (h : WeakFamily d K) (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (f : WallMap D) {x : V} (hx : x ∈ D.boundary) :
    Integrable (fun y => K t (x,y) * zeroOff D f y) D.surfaceMeasure := by
  obtain ⟨_,_,hi⟩ := h.integrands D hd ht
  exact (hi f x hx).1

lemma WeakFamily.maps_continuous (h : WeakFamily d K) (hd : 2 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    (f : WallMap D) : ContinuousOn (applyKernel D (K t) f) D.boundary := by
  obtain ⟨C,hC,hi⟩ := h.integrands D hd ht
  refine integral_continuity D hd (fun x y => K t (x,y) * zeroOff D f y)
    (fun x hx => (hi f x hx).1.aestronglyMeasurable) ?_ (C := C*‖f‖+1)
    (by positivity) ?_
  · intro x hx
    filter_upwards [(smooth_surface D hd).nonatomic _ (by rwa [D.frontier_inner] :
      x ∈ frontier D.inner)] with y hy
    have hc : ContinuousAt (fun z => (z,y)) x := continuousAt_id.prodMk_nhds continuousAt_const
    have he : ContinuousAt (fun z => K t (z,y)) x :=
      (h.off_diag ht hy).comp (f := fun z => (z,y)) hc
    exact (he.mul continuousAt_const).continuousWithinAt
  · intro x hx
    exact (hi f x hx).2.mono fun y hy => hy.trans
      (mul_le_mul_of_nonneg_right (by linarith) (by unfold newton; positivity))

abbrev EndSp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

def WeakFamily.op (h : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d)
    (t : ℝ) (ht : 0 ≤ t) : EndSp (WallMap D) := by
  let L : WallMap D →ₗ[ℝ] WallMap D :=
    { toFun := fun f => restrictWall D (h.maps_continuous hd ht f)
      map_add' := by
        intro u v
        ext x : 1
        change applyKernel D (K t) (u+v) x = applyKernel D (K t) u x + applyKernel D (K t) v x
        unfold applyKernel
        rw [← integral_add (h.integrable hd ht u x.property) (h.integrable hd ht v x.property)]
        apply integral_congr_ae
        filter_upwards [D.ae_mem_boundary] with y hy
        rw [zeroOff_on _ hy,zeroOff_on _ hy,zeroOff_on _ hy,ContinuousMap.add_apply,mul_add]
      map_smul' := by
        intro c u
        ext x : 1
        change applyKernel D (K t) (c • u) x = c • applyKernel D (K t) u x
        unfold applyKernel
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [D.ae_mem_boundary] with y hy
        rw [zeroOff_on _ hy,zeroOff_on _ hy,ContinuousMap.smul_apply,mul_smul_comm] }
  refine @LinearMap.mkContinuousOfExistsBound ℝ ℝ (WallMap D) (WallMap D) _ _ _ _ _ _ (RingHom.id ℝ) L ?_
  obtain ⟨C,hC,hi⟩ := h.integrands D hd ht
  obtain ⟨M,hM⟩ := newton_bound D hd
  refine ⟨C*|M|,fun f => ?_⟩
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  have hx : (x : V) ∈ frontier D.inner := by rw [D.frontier_inner];exact x.property
  have hn := (smooth_surface D hd).weak_singular _ hx
  refine (norm_integral_le_of_norm_le (hn.const_mul _) (hi f x x.property).2).trans ?_
  rw [integral_const_mul,mul_right_comm C |M|]
  exact mul_le_mul_of_nonneg_left ((hM _ x.property).trans (le_abs_self _)) (by positivity)

lemma WeakFamily.op_apply (h : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d)
    (t : ℝ) (ht : 0 ≤ t) (f : WallMap D) (x : D.boundary) :
    h.op D hd t ht f x = applyKernel D (K t) f x := rfl

lemma rel_weak {x y : V} (hne : x ≠ y) {t : ℝ} (ht : 0 < t) (hd : 2 ≤ d) :
    relError t x y * newton x y d ≤
      t^(1/4:ℝ) * ‖y-x‖^(-((d:ℝ)-2+1/2)) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1 : 0 < relError t x y := by unfold relError;positivity
  have h2 : relError t x y ≤ 1 := by
    unfold relError;rw [div_le_iff₀ (by positivity),one_mul];linarith [sq_nonneg ‖x-y‖]
  have h3 : relError t x y ≤ (t/‖x-y‖^2)^(1/4:ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_ge h1 h2 (by norm_num : (1:ℝ)/4 ≤ 1)
    rw [Real.rpow_one] at e
    refine e.trans (Real.rpow_le_rpow h1.le ?_ (by norm_num))
    unfold relError
    gcongr
    linarith
  refine (mul_le_mul_of_nonneg_right h3 (by unfold newton;positivity :
    0 ≤ newton x y d)).trans_eq ?_
  rw [Real.div_rpow ht.le (by positivity),← Real.rpow_natCast_mul hp.le,newton,
    ← Real.rpow_natCast,Nat.cast_sub hd,norm_sub_rev y x]
  push_cast
  rw [show (2:ℝ)*(1/4) = 1/2 by norm_num,Real.rpow_neg hp.le,Real.rpow_add hp]
  ring

end KS
end Szego.Geometry
