import SzegoDomain.ArcMeasureLocal

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


lemma Orbit.partial_extension (h : Orbit Ω γ) {f : E → ℝ} (hf : ContDiff ℝ 2 (f ∘ γ)) :
    ∃ A B : E → ℝ, ContDiff ℝ 2 A ∧ ContDiff ℝ 2 B ∧ (∀ y, 0 ≤ B y) ∧
      (∀ y ∈ range γ, 0 < B y) ∧ ∀ y ∈ range γ, A y = f y * B y := by
  apply h.piece.compact.induction_on (p := fun S =>
    ∃ A B : E → ℝ, ContDiff ℝ 2 A ∧ ContDiff ℝ 2 B ∧ (∀ y, 0 ≤ B y) ∧
      (∀ y ∈ S, 0 < B y) ∧ ∀ y ∈ range γ, A y = f y * B y)
  · exact ⟨fun _ => 0,fun _ => 0,contDiff_const,contDiff_const,fun _ => le_rfl,
      fun _ hh => False.elim hh,fun _ _ => (mul_zero _).symm⟩
  · rintro s t hst ⟨A,B,hA,hB,hn,hp,he⟩
    exact ⟨A,B,hA,hB,hn,fun _ hy => hp _ (hst hy),he⟩
  · rintro s t ⟨A,B,hA,hB,h₁,h₂,h₃⟩ ⟨U,V,hU,hV,h₄,h₅,h₆⟩
    refine ⟨A+U,B+V,hA.add hU,hB.add hV,fun y => add_nonneg (h₁ y) (h₄ y),?_,?_⟩
    · rintro y (hy|hy)
      · exact add_pos_of_pos_of_nonneg (h₂ _ hy) (h₄ _)
      · exact add_pos_of_nonneg_of_pos (h₁ _) (h₅ _ hy)
    · intro y hy
      rw [Pi.add_apply,Pi.add_apply,h₃ y hy,h₆ y hy,mul_add]
  · intro y hy
    obtain ⟨F,hF,he⟩ := h.local_extension hf hy
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((hF.eventually (by norm_num)).and he)
    let χ : ContDiffBump y := ⟨r/4,r/2,by positivity,by linarith⟩
    refine ⟨closedBall y χ.rIn,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ χ.rIn_pos),
      fun x => F x * χ x,χ,contDiff_iff_contDiffAt.mpr ?_,χ.contDiff,fun _ => χ.nonneg,?_,?_⟩
    · intro x
      by_cases hx : x ∈ ball y r
      · exact (hs hx).1.mul χ.contDiff.contDiffAt
      have hh : χ.rOut < dist x y := by
        rw [mem_ball] at hx
        change r/2 < _;linarith
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuousAt_id.dist continuousAt_const).eventually
        (lt_mem_nhds hh)] with z hz
      change χ.rOut < dist z y at hz
      simp [χ.zero_of_le_dist (le_of_lt hz)]
    · intro x hx
      rw [χ.one_of_mem_closedBall hx];exact one_pos
    · intro x hx
      by_cases hu : x ∈ ball y r
      · exact congrArg (· * χ x) ((hs hu).2 hx)
      have hh : χ.rOut ≤ dist x y := by
        rw [mem_ball] at hu
        change r/2 ≤ _;linarith
      simp [χ.zero_of_le_dist hh]

theorem Orbit.extend (h : Orbit Ω γ) (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hg : Function.Periodic G T) (hs : ContDiff ℝ 2 G) :
    ∃ F : E → ℝ, ContDiff ℝ 2 F ∧ F ∘ γ = G := by
  obtain ⟨f,hf⟩ := same_period_values hT hp hi hg
  have he : f ∘ γ = G := funext hf
  obtain ⟨A,B,hA,hB,hn,hb,ha⟩ := h.partial_extension (he.symm ▸ hs : ContDiff ℝ 2 (f ∘ γ))
  obtain ⟨χ,hχ,h₁,h₂⟩ := separate_compact (U := {y | 0 < B y}) h.piece.compact
    (isOpen_lt continuous_const hB.continuous) (fun y hy => hb y hy)
  let D (y) := B y + (1-χ y)^2
  have hd : ContDiff ℝ 2 D := hB.add ((contDiff_const.sub (hχ.of_le (by simp))).pow 2)
  have hpos (y) : D y ≠ 0 := by
    by_cases hy : 0 < B y
    · exact (add_pos_of_pos_of_nonneg hy (sq_nonneg _)).ne'
    have ht : χ y = 0 := h₂ _ hy
    unfold D
    rw [ht]
    nlinarith [hn y]
  refine ⟨fun y => A y/D y,hA.div hd hpos,?_⟩
  funext t
  have hm : γ t ∈ range γ := mem_range_self t
  have hw : χ (γ t) = 1 := (h₁ _ hm).self_of_nhds
  simp only [Function.comp_apply,D,hw,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,ha _ hm,
    mul_div_cancel_right₀ _ (hb _ hm).ne',hf]


end Szego.Geometry.Para.Plane.Flow
