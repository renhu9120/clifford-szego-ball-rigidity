import SzegoDomain.ClosedDivergence

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

abbrev Regular (D : SmoothDomain 2) (f : V → ℝ) := ContDiffOn ℝ 2 f (closure D.inner)

lemma closed_nhds (hx : x ∈ D.inner) : closure D.inner ∈ 𝓝 x :=
  mem_of_superset (D.isOpen_inner.mem_nhds hx) subset_closure

lemma diff_inner (hx : x ∈ D.inner) (f : V → ℝ) :
    diff D f =ᶠ[𝓝 x] fderiv ℝ f :=
  eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy =>
    fderivWithin_of_mem_nhds (closed_nhds hy)

lemma lap_inner (hf : Regular D f) (hx : x ∈ D.inner) :
    Δ D f x = lap (axes 2) f x := by
  rw [Δ,div_inner hx,ballDiv,(diff_inner hx f).fderiv_eq]
  exact lap_div (hf.contDiffAt (closed_nhds hx))

lemma div_weight (hf : Regular D f) (hg : Regular D g) (hx : x ∈ D.inner) :
    div D (fun y => f y • diff D g y) x =
      f x * Δ D g x + crossTerm (diff D f) (diff D g) x := by
  have hh := closed_nhds hx
  rw [div_inner hx,div_scaled ((hf.contDiffAt hh).differentiableAt (by norm_num))
    (((diff_reg hg).contDiffAt hh).differentiableAt one_ne_zero),Δ,div_inner hx]
  simp only [crossTerm,(diff_inner hx f).eq_of_nhds]

lemma cross_cont (hf : Regular D f) (hg : Regular D g) :
    ContinuousOn (crossTerm (diff D f) (diff D g)) (closure D.inner) := by
  have h1 := (diff_reg hf).continuousOn
  have h2 := (diff_reg hg).continuousOn
  unfold crossTerm
  exact continuousOn_finsetSum _ fun i _ =>
    (h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const)

lemma parts (hf : Regular D f) (hg : Regular D g) :
    (∫ x in D.inner, f x * Δ D g x) + (∫ x in D.inner, crossTerm (diff D f) (diff D g) x) =
      ∫ y, f y * outward D g y ∂D.surfaceMeasure := by
  have he := closed_div ((hf.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)).fun_smul (diff_reg hg))
  rw [setIntegral_congr_fun D.isOpen_inner.measurableSet
    (show EqOn _ (fun x => f x * Δ D g x + crossTerm (diff D f) (diff D g) x) D.inner from
      fun _ hx => div_weight hf hg hx),integral_add
    (show IntegrableOn (fun x => f x * Δ D g x) D.inner volume from
      inner_integrable_cont D (hf.continuousOn.mul (lap_cont hg)))
    (inner_integrable_cont D (cross_cont hf hg))] at he
  exact he

theorem green (hf : Regular D f) (hg : Regular D g) :
    (∫ x in D.inner, f x * Δ D g x) - (∫ x in D.inner, g x * Δ D f x) =
      (∫ y, f y * outward D g y ∂D.surfaceMeasure) -
      (∫ y, g y * outward D f y ∂D.surfaceMeasure) := by
  have he : crossTerm (diff D f) (diff D g) = crossTerm (diff D g) (diff D f) := by
    funext y;unfold crossTerm
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← parts hf hg,← parts hg hf,he];ring


end Szego.Geometry.Counting
