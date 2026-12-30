import SzegoDomain.ExteriorCriterion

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

variable {h : NormalFactor D a} {F : Space d → Ops d}

lemma Approximable.holder {f : WallMap D} (hf : Approximable h f)
    {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    HolderWall D α (zeroOff D f) := by
  obtain ⟨K,hK⟩ := hf.lipschitz
  obtain ⟨B,hB⟩ := isBounded_iff.mp D.isCompact_boundary.isBounded
  refine ⟨K*(|B|+1)^(1-α),by positivity,?_⟩
  intro x hx y hy
  by_cases he : x=y
  · subst y; simp [Real.zero_rpow ha.ne']
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have h1 := hB hx hy
  have h2 := hK.dist_le_mul _ hx _ hy
  rw [dist_eq_norm] at h1
  rw [dist_eq_norm,dist_eq_norm] at h2
  refine h2.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h3 := Real.rpow_le_rpow hp.le (h1.trans ((le_abs_self _).trans
    (by linarith : |B| ≤ |B|+1))) (sub_nonneg.mpr hb.le)
  exact (show ‖x-y‖ = ‖x-y‖^(1-α)*‖x-y‖^α by rw [← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]).trans_le
    (mul_le_mul_of_nonneg_right h3 (by positivity))

def RegularLayer (h : NormalFactor D a) (F : V → Ops d) : Prop :=
  ∃ u : WallMap D, Approximable h u ∧
    (∀ z ∉ closure D.inner, wallLayer D u z = 0) ∧
    ∀ z ∈ D.inner, F z = (sphereArea d)⁻¹ • wallLayer D u z

lemma regular_kernel (h : NormalFactor D a) (hd : 2 ≤ d) {z : V} (hz : z ∈ D.inner) :
    RegularLayer h (szegoKernel D hz) := by
  let u := restrictWall D (trace_continuous D hd hz)
  have he : zeroOff D u =ᶠ[ae D.surfaceMeasure] (szegoTrace D hz).val := by
    filter_upwards [D.ae_mem_boundary,trace_ae D hd hz] with y hy hc
    rw [zeroOff_on _ hy]
    exact hc
  have hd' : 0 < d := by omega
  refine ⟨u,smooth_approximation h hd hz,fun x hx => ?_,fun x _ => ?_⟩
  · rw [wallLayer_raw,raw_outside D hd' he hx]
  · rw [wallLayer_raw,raw_inside D hd' he,inv_smul_smul₀ (sphereArea_pos hd').ne']
    rfl

lemma RegularLayer.reg (hf : RegularLayer h F) {z : V} (hz : z ∈ D.inner) :
    ContDiffAt ℝ ∞ F z := by
  obtain ⟨u,_,_,hi⟩ := hf
  have hn : z ∉ D.boundary := (show D.ρ z < 0 from hz).ne
  refine ((contDiffAt_const (c := (sphereArea d)⁻¹)).smul
    (wallLayer_reg D u hn)).congr_of_eventuallyEq ?_
  exact eventually_of_mem (D.isOpen_inner.mem_nhds hz) hi

theorem RegularLayer.pd (hf : RegularLayer h F) (hd : 0 < d) (i : Fin d) :
    RegularLayer h (Szego.pd (axes d i) F) := by
  obtain ⟨u,hu,ho,hi⟩ := hf
  obtain ⟨f,v,he,hv,hj⟩ := hu.tangents
  refine ⟨transfer h v i,transfer_approx h i hj,fun x hx => ?_,fun x hx => ?_⟩
  · have hn : x ∉ D.boundary := fun hy => hx (wall_closure D hy)
    have hg : wallLayer D u =ᶠ[𝓝 x] fun _ => 0 :=
      eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) ho
    rw [← transfer_pd h hd he hv i hn,Szego.pd,hg.fderiv_eq,fderiv_const_apply,zero_apply]
  · have hn : x ∉ D.boundary := (show D.ρ x < 0 from hx).ne
    have hg : F =ᶠ[𝓝 x] fun y => (sphereArea d)⁻¹ • wallLayer D u y :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) hi
    have hm := (wallLayer_reg D u hn).differentiableAt (by simp)
    rw [← transfer_pd h hd he hv i hn,Szego.pd,hg.fderiv_eq]
    exact DFunLike.congr_fun (hm.hasFDerivAt.const_smul (sphereArea d)⁻¹).fderiv (axes d i)

theorem RegularLayer.extension (hf : RegularLayer h F) (hd : 2 ≤ d) :
    ∃ G : V → Ops d, ContinuousOn G (closure D.inner) ∧ EqOn G F D.inner ∧
      ∃ g : traceSpace D (coords d), EqOn G (hardyField D (coords d) g) D.inner ∧
        G =ᶠ[ae D.surfaceMeasure] g.val := by
  obtain ⟨u,hu,ho,hi⟩ := hf
  obtain ⟨g,hg⟩ := exterior_hardy D hd u ho
  let G := glued D g (zeroOff D u)
  have hd' : 0 < d := by omega
  have he (x) (hx : x ∈ D.inner) : G x = hardyField D (coords d) g x := ite_eq_left hx
  refine ⟨G,?_,fun x hx => ?_,?_⟩
  · obtain ⟨r,C,hr,hC,hl⟩ := wall_estimate D hd hg (zeroOff_cont D u)
      (α := 3/4) (β := 1/2) (by norm_num) (by norm_num) (by norm_num)
      (hu.holder (by norm_num) (by norm_num)) (hu.holder (by norm_num) (by norm_num))
    refine continuous_of_modulus D (by norm_num : (0:ℝ) < 1/2) ?_
      ⟨r,C,hr,hC,fun x hx y hy ht => ?_⟩
    · intro x hx
      exact (extension_regular D hd' (axes_frame d) g.val hx).1.continuousAt.congr_of_eventuallyEq
        (eventually_of_mem (D.isOpen_inner.mem_nhds hx) he)
    · change ‖G x - glued D g (zeroOff D u) y‖ ≤ _
      rw [glued_wall D _ _ hy]
      exact hl x hx y hy ht
  · rw [he x hx,hi x hx,wallLayer_raw,raw_inside D hd' hg,inv_smul_smul₀ (sphereArea_pos hd').ne']
  · exact ⟨g,fun x hx => he x hx,EventuallyEq.trans
      (D.ae_mem_boundary.mono fun _ hy => glued_wall D g _ hy) hg⟩

end KS
end Szego.Geometry
