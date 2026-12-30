import SzegoDomain.JetStability

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}

lemma cauchy_perturbation (hd : 2 < d) (a : V) (hg : ContDiffAt ℝ 1 G a) :
    ∀ᶠ x in 𝓝[≠] a,
    let H := fun y => cauchy (coords d) d a y - G y
    Obstructed (‖x-a‖^(d-1) • H x) (fun i => ‖x-a‖^d • jet H x i) := by
  have hd' : 0 < d := by omega
  obtain ⟨ε,hε,he⟩ := stable_shape hd
  have hb {k : ℕ} (hk : 0 < k) {J : V → Ops d} (hj : ContinuousAt J a) :
      ∀ᶠ x in 𝓝 a, ‖‖x-a‖^k • J x‖ < ε := by
    have hc : ContinuousAt (fun x => ‖x-a‖^k • J x) a :=
      (((continuous_id.sub continuous_const).norm.pow k).continuousAt).smul hj
    exact hc.norm.tendsto.eventually (gt_mem_nhds (by simp [zero_pow hk.ne',hε] : ‖‖a-a‖^k • J a‖ < ε))
  have ht : ∀ᶠ x in 𝓝 a, ∀ i : Fin d, ‖‖x-a‖^d • pd (axes d i) G x‖ < ε := by
    rw [eventually_all]
    exact fun i => hb hd' ((hg.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hb (by omega : 0 < d-1) hg.continuousAt),mem_nhdsWithin_of_mem_nhds ht,
    mem_nhdsWithin_of_mem_nhds (hg.eventually (by simp))] with x hx h1 h2 h3
  have hn : x ≠ a := hx
  intro H
  refine he _ (direction_unit (sub_ne_zero.mpr hn)) _ _ ?_ ?_
  · dsimp only [H]
    rw [smul_sub,cauchy_scaled hd' hn,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact h1
  · intro i
    have hh := ((cauchy_deriv hd' hn (coords d)).1.hasFDerivAt.fun_sub
      (h3.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hv : jet H x i = pd (axes d i) (cauchy (coords d) d a) x - pd (axes d i) G x :=
      DFunLike.congr_fun hh (axes d i)
    rw [hv,smul_sub,pd_scaled hd' hn,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact h2 i

lemma garabedian_smooth (D : SmoothDomain d) (j : Fin d) (ha : a ∈ D.inner)
    (hx : x ∈ D.inner) (hn : x ≠ a) : ContDiffAt ℝ ∞ (garabedian D j ha) x :=
  (fundamental_right j hn).1.sub (rightField_inner D j _ hx).1

lemma garabedian_lap (D : SmoothDomain d) (j : Fin d) (ha : a ∈ D.inner)
    (hx : x ∈ D.inner) (hn : x ≠ a) : solvesLaplace (garabedian D j ha) x := by
  let L := garabedian D j ha
  have hf : ContDiffAt ℝ 2 L x := (garabedian_smooth D j ha hx hn).of_le (by simp)
  have hh : lap (axes d) (rotate j ∘ L) x = 0 := by
    refine harmonic_of_left (Ω := D.inner \ {a}) (D.isOpen_inner.sdiff isClosed_singleton)
      (axes_frame _) ?_ ⟨hx,hn⟩ ((rotate j).contDiff.contDiffAt.comp x hf)
    intro y hy
    apply (rotate_dirac_iff j ((garabedian_smooth D j ha hy.1 hy.2).differentiableAt (by simp))).mpr
    exact garabedian_right D j ha hy.1 hy.2
  rw [Para.lap_map _ hf] at hh
  have h0 := congrArg (rotate j) hh
  rw [rotate_twice,map_zero] at h0
  exact ⟨hf,h0⟩

theorem garabedian_obstructed (D : SmoothDomain d) (hd : 2 < d) (j : Fin d) (ha : a ∈ D.inner) :
    ∀ᶠ x in 𝓝[≠] a, Obstructed (garabedian D j ha x) (jet (garabedian D j ha) x) := by
  let T := sphereArea d • (ContinuousLinearMap.mul ℝ (Ops d)).flip (gamma j)
  let G := rightField D j (regularRightTrace D j ha)
  let F := garabedian D j ha
  have hp := sphereArea_pos (by omega : 0 < d)
  have he : T ∘ F = fun y => cauchy (coords d) d a y - T (G y) := by
    funext y
    rw [Function.comp_apply,show F y = fundamental d j a y - G y from rfl,map_sub]
    congr 1
    change sphereArea d • (fundamental d j a y * gamma j) = _
    rw [fundamental,smul_mul_assoc,mul_assoc,gamma_sq,mul_one,smul_inv_smul₀ hp.ne']
  have hg : ContDiffAt ℝ 1 (T ∘ G) a := T.contDiff.contDiffAt.comp a
    ((rightField_inner D j _ ha).1.of_le (by simp))
  filter_upwards [cauchy_perturbation hd a hg,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (D.isOpen_inner.mem_nhds ha)] with y h hy hi
  have hn : y ≠ a := hy
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  dsimp only [Function.comp_apply] at h
  have h2 (v) : pd v (fun z => cauchy (coords d) d a z - T (G z)) y =
      sphereArea d • (pd v F y * gamma j) := by
    rw [← he]
    exact Para.pd_map T ((garabedian_smooth D j ha hi hn).differentiableAt (by simp)) v
  have h3 : cauchy (coords d) d a y - T (G y) = sphereArea d • (F y * gamma j) :=
    (congrFun he y).symm
  simp only [jet,h2,h3,smul_smul] at h
  exact Obstructed.unscale (s := ‖y-a‖^(d-1)*sphereArea d) (t := ‖y-a‖^d*sphereArea d)
    (by positivity) (gamma_sq j) h

end Szego.Geometry.Pole
