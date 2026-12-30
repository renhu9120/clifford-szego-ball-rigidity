import SzegoDomain.LocalDomainPatches

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.LocalDomain
open KS Para.Covariance
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {U S W : Set (Space d)} {x y p : Space d}
variable {ρ f g : Space d → ℝ}


lemma local_fit (ho : IsOpen U) (hl : LocalBoundary U) (p : V) :
    ∃ S ∈ 𝓝 p, ∃ f : V → ℝ, Fits U S f := by
  obtain ⟨ρ,hρ⟩ := local_data ho hl p
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hρ
  let χ : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  let f (y : V) := χ y * ρ y
  have h₀ (y) (hy : y ∉ ball p r) : f =ᶠ[𝓝 y] (fun _ => 0) := by
    have hh : χ.rOut < dist y p := by rw [mem_ball] at hy;change r/2 < _;linarith
    filter_upwards [(continuousAt_id.dist continuousAt_const).eventually (lt_mem_nhds hh)] with z hz
    change χ.rOut < dist z p at hz
    simp only [f,χ.zero_of_le_dist hz.le,zero_mul]
  have h₁ (y) (hy : y ∈ ball p χ.rIn) : f =ᶠ[𝓝 y] ρ := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    simp only [f,χ.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]
  have h₂ : ball p χ.rIn ⊆ ball p r := ball_subset_ball (by change r/4 ≤ _;linarith)
  refine ⟨ball p χ.rIn,ball_mem_nhds p χ.rIn_pos,f,?_⟩
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,?_,?_,?_,?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ ball p r
    · exact χ.contDiff.contDiffAt.mul (hs hy).1
    · exact contDiffAt_const.congr_of_eventuallyEq (h₀ _ hy)
  · intro y hyn
    by_cases hy : y ∈ ball p r
    · exact mul_nonneg χ.nonneg (le_of_not_gt (fun he => hyn ((hs hy).2.1.mpr he)))
    · exact (h₀ y hy).self_of_nhds.ge
  · intro y hyn
    by_cases hy : y ∈ ball p r
    · exact mul_nonpos_of_nonneg_of_nonpos χ.nonneg ((hs hy).2.1.mp hyn).le
    · exact (h₀ y hy).self_of_nhds.le
  · intro y hyn
    by_cases hy : y ∈ ball p r
    · unfold f;rw [(hs hy).2.2.1.mp hyn,mul_zero]
    · exact (h₀ y hy).self_of_nhds
  · intro y hy hu
    rw [(h₁ _ hy).self_of_nhds]
    exact (hs (h₂ hy)).2.1.mp hu
  · intro y hy hu
    rw [(h₁ _ hy).self_of_nhds]
    rcases lt_trichotomy (ρ y) 0 with h|h|h
    · exact False.elim (hu (subset_closure ((hs (h₂ hy)).2.1.mpr h)))
    · exact False.elim (hu (frontier_subset_closure ((hs (h₂ hy)).2.2.1.mpr h)))
    exact h
  · intro y hy hw
    unfold gradient
    rw [(h₁ _ hy).fderiv_eq]
    exact (hs (h₂ hy)).2.2.2 hw

lemma compact_fit (ho : IsOpen U) (hl : LocalBoundary U) (hs : IsCompact S) :
    ∃ f : V → ℝ, Fits U S f := by
  apply hs.induction_on (p := fun W => ∃ f : V → ℝ, Fits U W f)
  · exact ⟨fun _ => 0,contDiff_const,fun _ _ => le_rfl,fun _ _ => le_rfl,
      fun _ _ => rfl,fun _ h => False.elim h,fun _ h => False.elim h,fun _ h => False.elim h⟩
  · rintro s t hst ⟨f,h⟩
    exact ⟨f,h.mono hst⟩
  · rintro s t ⟨f,h⟩ ⟨g,k⟩
    exact ⟨_,h.combine k hl⟩
  · intro p _
    obtain ⟨W,hw,h⟩ := local_fit ho hl p
    exact ⟨W,mem_nhdsWithin_of_mem_nhds hw,h⟩


end Szego.Geometry.LocalDomain
