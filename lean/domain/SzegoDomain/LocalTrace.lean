import SzegoDomain.MainTheorems

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry
open Szego.Model KS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p : Space d}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space d → E}

/-- Extrinsic local smoothness of a boundary function. The values of f away
from the boundary play no role. Each representative is smooth on an open
neighbourhood common to all orders. -/
def LocalTrace (D : SmoothDomain d) (f : V → E) : Prop :=
  ∀ p ∈ D.boundary, ∃ (U : Set V) (g : V → E), p ∈ U ∧ IsOpen U ∧
    ContDiffOn ℝ ∞ g U ∧ EqOn g f (U ∩ D.boundary)

namespace LocalTrace

lemma restrict {g : V → E} (hg : ContDiff ℝ ∞ g) (he : EqOn g f D.boundary) :
    LocalTrace D f :=
  fun _ _ => ⟨univ,g,mem_univ _,isOpen_univ,hg.contDiffOn,he.mono inter_subset_right⟩

/-- Finite gluing by a scalar weight. The same recursion is applied to
the weight and to the field, so that the resulting weight is exactly one
on the boundary and no quotient is needed. -/
theorem extend (hf : LocalTrace D f) :
    ∃ F : V → E, ContDiff ℝ ∞ F ∧ EqOn F f D.boundary := by
  let P := fun T : Set V => ∃ (χ : V → ℝ) (F : V → E), ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ F ∧
    (∀ y ∈ T, χ y = 1) ∧ ∀ y ∈ D.boundary, F y = χ y • f y
  suffices h : P D.boundary by
    obtain ⟨χ,F,_,hs,h₁,h₂⟩ := h
    exact ⟨F,hs,fun y hy => by rw [h₂ y hy,h₁ y hy,one_smul]⟩
  apply D.isCompact_boundary.induction_on (p := P)
  · exact ⟨fun _ => 0,fun _ => 0,contDiff_const,contDiff_const,fun _ h => False.elim h,
      fun _ _ => (zero_smul ℝ _).symm⟩
  · rintro U W h ⟨χ,F,hχ,hF,h₁,h₂⟩
    exact ⟨χ,F,hχ,hF,fun _ hy => h₁ _ (h hy),h₂⟩
  · rintro U W ⟨χ,F,hχ,hF,h₁,h₂⟩ ⟨ψ,G,hψ,hG,h₃,h₄⟩
    refine ⟨fun y => χ y + (1-χ y)*ψ y,fun y => F y + (1-χ y) • G y,
      hχ.add ((contDiff_const.sub hχ).mul hψ),hF.add ((contDiff_const.sub hχ).smul hG),?_,?_⟩
    · rintro y (hy | hy)
      · simp [h₁ y hy]
      · simp [h₃ y hy]
    · intro y hy
      dsimp only
      rw [h₂ y hy,h₄ y hy,add_smul,mul_smul]
  · intro p hp
    obtain ⟨U,g,hp',ho,hg,he⟩ := hf p hp
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hp')
    let χ : ContDiffBump p := ⟨r/2,r,by positivity,by linarith⟩
    refine ⟨closedBall p χ.rIn,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ χ.rIn_pos),
      χ,fun y => χ y • g y,χ.contDiff,?_,fun _ hy => χ.one_of_mem_closedBall hy,?_⟩
    · rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : y ∈ U
      · exact (show ContDiff ℝ ∞ (χ : V → ℝ) from χ.contDiff).contDiffAt.smul
          (hg.contDiffAt (ho.mem_nhds hy))
      · have hs : y ∈ (closedBall p r)ᶜ := fun h => hy (hsub h)
        refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hs] with z hz
        have hh : χ z = 0 := χ.zero_of_le_dist (le_of_not_ge fun h => hz (mem_closedBall.mpr h))
        simp only [hh,zero_smul]
    · intro y hy
      by_cases hu : y ∈ U
      · exact congrArg (χ y • ·) (he ⟨hu,hy⟩)
      · have hh : χ y = 0 :=
          χ.zero_of_le_dist (le_of_not_ge fun h => hu (hsub (mem_closedBall.mpr h)))
        simp only [hh,zero_smul]

theorem iff_global : LocalTrace D f ↔ ∃ F : V → E, ContDiff ℝ ∞ F ∧ EqOn F f D.boundary :=
  ⟨extend,by rintro ⟨F,hF,he⟩;exact restrict hF he⟩

lemma ae {g : V → E} (he : EqOn g f D.boundary) : g =ᶠ[MeasureTheory.ae D.surfaceMeasure] f :=
  D.ae_mem_boundary.mono fun _ hy => he hy

end LocalTrace

end Szego.Geometry
