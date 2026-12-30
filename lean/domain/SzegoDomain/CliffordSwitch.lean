import SzegoDomain.TruncatedConvergence
import SzegoDomain.JumpDuality

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Switch
open Szego.Model KS NT Variation Covariance
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {f g : Space (n+1) → Cl n}
variable {x : Space (n+1)} {u v : OperatorWall D}

def unswitch (D : SmoothDomain (n+1)) (f : W → Cl n) (x : W) :=
  barMap n (normalCl D x) * barMap n (f x)

lemma bar_isometry (u v : Cl n) :
    coefficientPair (barMap n u) (barMap n v) = coefficientPair u v := by
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^(n+1) ≠ 0)
  rw [← trace_pair,← trace_pair,barMap_eq,represent_conjugate,represent_conjugate,
    transpose_twice,← trace_transpose,transpose_mul,transpose_twice,trace_cycle]

theorem pairing (hx : x ∈ D.boundary) (f g : W → Cl n) :
    coefficientPair (switchSide D f x) (switchSide D g x) =
      coefficientPair (f x) (g x) := by
  have hh : barMap n (normalCl D x) * barMap n (barMap n (normalCl D x)) =
      (1:ℝ) • (1:Cl n) := by
    rw [RightLow.invol,one_smul]
    exact reverse_inverse (normalCl_unit hx)
  rw [switchSide,switchSide,pair_right hh,one_mul,bar_isometry]

lemma undo (hx : x ∈ D.boundary) (f : W → Cl n) :
    unswitch D (switchSide D f) x = f x := by
  rw [unswitch,switchSide,bar_mul,RightLow.invol,RightLow.invol,
    ← mul_assoc,reverse_inverse (normalCl_unit hx),one_mul]

lemma redo (hx : x ∈ D.boundary) (f : W → Cl n) :
    switchSide D (unswitch D f) x = f x := by
  rw [switchSide,unswitch,bar_mul,RightLow.invol,RightLow.invol,mul_assoc,normalCl_unit hx,mul_one]

lemma conjugate_normal (D : SmoothDomain (n+1)) (x : W) :
    encode n (barMap n (normalCl D x)) = conjugateNormal D 0 x := by
  rw [normalCl,regPara_eq,barMap_eq,encode_bar,encode_apply,represent_para,conjugateNormal]

lemma encode_switch (D : SmoothDomain (n+1)) (f : W → Cl n) (x : W) :
    encode n (switchSide D f x) = Jump.J D 0 (encode n ∘ f) x := by
  rw [switchSide,encode_mul,conjugate_normal,barMap_eq,encode_bar,Jump.J,Function.comp_apply]

lemma encode_unswitch (D : SmoothDomain (n+1)) (f : W → Cl n) (x : W) :
    encode n (unswitch D f x) = Jump.Jinv D 0 (encode n ∘ f) x := by
  rw [unswitch,encode_mul,conjugate_normal,normal_parity,barMap_eq,encode_bar,
    Jump.Jinv,Function.comp_apply]

lemma switch_ae (he : encode n ∘ f =ᶠ[ae D.surfaceMeasure] u) :
    encode n ∘ switchSide D f =ᶠ[ae D.surfaceMeasure] boundaryTurn D 0 u := by
  filter_upwards [he,Jump.J_ae D 0 u] with y hy hz
  rw [Function.comp_apply,encode_switch,hz,Jump.J,Jump.J,hy]

theorem square (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (switchSide D f) 2 D.surfaceMeasure :=
  mem_of_rep D (switch_ae ((encode n).comp_memLp' hf).coeFn_toLp.symm)

theorem unswitch_square (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (unswitch D f) 2 D.surfaceMeasure := by
  have he : MemLp (fun x => barMap n (normalCl D x)) ⊤ D.surfaceMeasure := by
    have hc : ContinuousOn (fun x => barMap n (normalCl D x)) D.boundary :=
      (barMap n).continuous.comp_continuousOn ((regPara n).continuous.comp_continuousOn
        (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero _ hx))
    obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
    exact memLp_top_of_bound (SmoothDomain.aestronglyMeasurable_of_continuousOn hc) C
      (D.ae_mem_boundary.mono hC)
  exact he.fun_mul ((barMap n).comp_memLp' hf)

theorem isometry (D : SmoothDomain (n+1)) (f g : W → Cl n) :
    (∫ y, coefficientPair (switchSide D f y) (switchSide D g y) ∂D.surfaceMeasure) =
      ∫ y, coefficientPair (f y) (g y) ∂D.surfaceMeasure :=
  integral_congr_ae (D.ae_mem_boundary.mono fun _ hy => pairing hy f g)

theorem onto (hf : MemLp f 2 D.surfaceMeasure) :
    ∃ g, MemLp g 2 D.surfaceMeasure ∧ switchSide D g =ᶠ[ae D.surfaceMeasure] f :=
  ⟨_,unswitch_square hf,D.ae_mem_boundary.mono fun _ hy => redo hy f⟩


end Szego.Geometry.Para.Switch
