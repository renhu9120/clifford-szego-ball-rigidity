import SzegoDomain.BellProfileDouble

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

lemma equal_slope {f g : ℝ → ℂ} {u v : ℂ} (hf : HasDerivAt f u 0)
    (hg : HasDerivAt g v 0) (h0 : f 0 = 0) (h1 : g 0 = 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), ‖f t‖ = ‖g t‖) : ‖u‖ = ‖v‖ := by
  have hh : (fun t => ‖slope f 0 t‖) =ᶠ[𝓝[≠] 0] fun t => ‖slope g 0 t‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds he] with t ht
    rw [slope_def_module,slope_def_module,h0,h1,sub_zero,sub_zero,norm_smul,norm_smul,ht,sub_zero]
  exact tendsto_nhds_unique (hf.tendsto_slope.norm.congr' hh) hg.tendsto_slope.norm

lemma normal_tangent_span (hx : x ∈ Ω.boundary) (v : E) :
    ∃ a b : ℝ, v = a • Ω.normal x + b • tangent Ω x := by
  let N := point.symm (Ω.normal x)
  have hn : N ≠ 0 := norm_ne_zero_iff.mp ((normal_norm hx).trans_ne one_ne_zero)
  let z := point.symm v / N
  refine ⟨z.re,z.im,?_⟩
  apply point.symm.injective
  rw [map_add,map_smul,map_smul,tangent,LinearIsometryEquiv.symm_apply_apply]
  have he : point.symm v = z * N := (div_mul_cancel₀ _ hn).symm
  conv_lhs => rw [he,linear_split z]
  change (z.re • (1:ℂ) + z.im • Complex.I) * N =
    z.re • N + z.im • (Complex.I*N)
  rw [add_mul,smul_mul_assoc,one_mul,smul_mul_assoc]

lemma poleBell_flat (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary)
    (he : fderivWithin ℝ (poleBell hp c) (closure Ω.inner) x (tangent Ω x) = 0) :
    fderivWithin ℝ (poleBell hp c) (closure Ω.inner) x = 0 := by
  have hn := (mul_eq_zero.mp ((poleBell_CR hp c hx).symm.trans he)).resolve_left Complex.I_ne_zero
  ext v : 1
  obtain ⟨a,b,hv⟩ := normal_tangent_span hx v
  rw [hv,map_add,map_smul,map_smul,hn,he,smul_zero,smul_zero,add_zero]
  rfl

def adjustedS (hp : p ∈ Ω.inner) (x : E) := (point.symm x - point.symm p)*number (closed Ω hp x)
def adjustedL (hp : p ∈ Ω.inner) := numberL ∘ divisor hp

lemma adjustedS_smooth (hp : p ∈ Ω.inner) :
    ContDiffOn ℝ ∞ (adjustedS hp) (closure Ω.inner) :=
  (point.symm.toContinuousLinearEquiv.contDiff.contDiffOn.sub contDiffOn_const).mul
    (numberL.contDiff.comp_contDiffOn (kernel_regularity (by decide) hp))

lemma adjustedL_smooth (hp : p ∈ Ω.inner) :
    ContDiffOn ℝ ∞ (adjustedL hp) (closure Ω.inner) :=
  numberL.contDiff.comp_contDiffOn (divisor_smooth hp)

lemma adjusted_equal (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary) :
    ‖adjustedS hp x‖ = ‖adjustedL hp x‖ := by
  change ‖adjustedS hp x‖ = ‖number (divisor hp x)‖
  rw [adjustedS,divisor_number,den_eq hp (point.symm.injective.ne (not_pole hp hx)),
    boundary_complex hp hx,S,value_point,norm_mul,norm_mul,norm_mul,Complex.norm_conj,
    Complex.norm_conj,normal_norm hx,mul_one]

theorem cancel_bell (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary)
    (hz : closed Ω hp x = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ poleBell hp c x = 0 ∧
      fderivWithin ℝ (poleBell hp c) (closure Ω.inner) x = 0 := by
  obtain ⟨γ,h₀,hγ,hb⟩ := tangent_curve hx
  have hg := hb.mono fun _ hy => wall_closure Ω hy
  have hd {G : E → ℂ} (hs : ContDiffOn ℝ ∞ G (closure Ω.inner)) :=
    ((hs.differentiableOn (by simp) x (wall_closure _ hx)).hasFDerivWithinAt).comp_hasDerivAt_of_eq
      0 hγ hg h₀.symm
  have hf := hd (adjustedS_smooth hp)
  have hu := hd (adjustedL_smooth hp)
  have h1 : adjustedS hp x = 0 := by rw [adjustedS,hz,map_zero,mul_zero]
  have h2 : adjustedL hp x = 0 := by
    apply norm_eq_zero.mp
    rw [← adjusted_equal hp hx,h1,norm_zero]
  have he := equal_slope hf hu (by rw [Function.comp_apply,h₀,h1])
    (by rw [Function.comp_apply,h₀,h2]) (hb.mono fun _ hy => adjusted_equal hp hy)
  obtain ⟨c,hc,hh⟩ := unimodular_ratio he
  refine ⟨c,hc,?_,poleBell_flat hp hx ?_⟩
  · change adjustedS hp x - c*adjustedL hp x = 0
    rw [h1,h2,mul_zero,sub_zero]
  · exact ((hd (poleBell_smooth hp c)).unique (hf.fun_sub (hu.const_mul c))).trans (sub_eq_zero.mpr hh)

theorem double_bell (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary)
    (hz : closed Ω hp x = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ poleBell hp c x = 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ closure Ω.inner, ‖poleBell hp c y‖^2 ≤ C * ‖y-x‖^4 := by
  obtain ⟨c,hc,he,hd⟩ := cancel_bell hp hx hz
  exact ⟨c,hc,he,growth_two hx (poleBell_smooth hp c) he hd⟩


end Szego.Geometry.Para.Plane
