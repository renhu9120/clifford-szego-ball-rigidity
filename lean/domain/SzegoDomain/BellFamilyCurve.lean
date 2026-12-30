import SzegoDomain.BellFamilyPole

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

lemma tangent_curve (hx : x ∈ Ω.boundary) :
    ∃ γ : ℝ → E, γ 0 = x ∧ HasDerivAt γ (tangent Ω x) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Ω.boundary := by
  obtain ⟨F,G,L,_,hF,hG,hl,hr,hρ,_,_⟩ := flatten_chart Ω hx
  let T := tangent Ω x
  let w := fderiv ℝ F x T
  have hf := (hF.differentiable (by simp) x).hasFDerivAt
  have hg := (hG.differentiableAt (by simp)).hasFDerivAt
  have e1 : G (F x) = x := hl.self_of_nhds
  have e2 : fderiv ℝ G (F x) w = T := by
    have h := (hg.comp x hf).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 x] G ∘ F from hl.mono fun y hy => hy.symm)
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_id x)) T
  have e3 : L w = 0 := by
    have h := (L.hasFDerivAt.comp x (hf.sub_const x)).congr_of_eventuallyEq
      (show Ω.ρ =ᶠ[𝓝 x] L ∘ (fun y => F y-x) from Eventually.of_forall fun y => (hρ y).symm)
    have he : L w = pd T Ω.ρ x := (DFunLike.congr_fun h.fderiv T).symm
    rw [he,Covariance.normal_diff Ω hx,tangent_perp,mul_zero]
  let α (t : ℝ) := F x + t • w
  have ha : α 0 = F x := by simp [α]
  have hd : HasDerivAt α w 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (F x))
  refine ⟨G ∘ α,by rw [Function.comp_apply,ha,e1],?_,?_⟩
  · have h : HasFDerivAt G (fderiv ℝ G (F x)) (α 0) := by rw [ha];exact hg
    have he := h.comp_hasDerivAt _ hd
    rw [e2] at he
    exact he
  · have ht : Tendsto α (𝓝 0) (𝓝 (F x)) := ha ▸ hd.continuousAt.tendsto
    filter_upwards [ht.eventually hr] with t h
    change Ω.ρ (G (α t)) = 0
    rw [← hρ,h]
    unfold α
    rw [add_sub_right_comm,map_add,hρ,map_smul,e3,smul_zero,add_zero]
    exact hx

lemma normal_smooth (hx : x ∈ Ω.boundary) : ContDiffAt ℝ ∞ Ω.normal x := by
  have hg := Ω.contDiff_gradient.contDiffAt (x := x)
  have hn := Ω.gradient_ne_zero x hx
  exact ((hg.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hg


end Szego.Geometry.Para.Plane
