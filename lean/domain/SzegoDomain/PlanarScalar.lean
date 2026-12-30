import SzegoDomain.InterpolationData

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Variation
variable {x : Space (n+1)}

namespace Plane
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

def realEntry : Ops 2 →L[ℝ] ℝ := entry (fun _ => false) (fun _ => false)
def scalarPart : Ops 2 →L[ℝ] Ops 2 := realEntry.smulRight 1

lemma scalar_fixed (r : ℝ) : scalarPart (r • 1) = r • 1 := by
  have h : realEntry 1 = 1 := by
    change (Pi.single (fun _ : Fin 2 => false) (1:ℝ) : Spin 2) (fun _ => false) = 1
    exact Pi.single_eq_same _ _
  rw [map_smul,scalarPart,ContinuousLinearMap.smulRight_apply,h,one_smul]

lemma plane_real (z : Cl 1) : ∃ r : ℝ, z + barMap 1 z = r • (1:Cl 1) := by
  have h (s : Finset (Fin 1)) : ∃ r : ℝ, word s + barMap 1 (word s) = r • (1:Cl 1) := by
    have e (l : List (Fin 1)) (hl : l.Nodup) : ∃ r : ℝ, (l.map generator).prod +
        barMap 1 (l.map generator).prod = r • (1:Cl 1) := by
      have hs := hl.length_le_card
      rw [Fintype.card_fin] at hs
      match l with
      | [] =>
        have h1 : barMap 1 1 = 1 := by
          rw [barMap_eq];apply represent_injective 1
          rw [represent_conjugate,map_one,transpose_one]
        exact ⟨2,by simp [h1,two_smul]⟩
      | [a] => exact ⟨0,by simp [bar_generator]⟩
      | _::_::_ => simp at hs
    exact e _ (Finset.sort_nodup _ _)
  choose r hr using h
  let c := (bladeBasis 1).repr z
  have hx : ∑ s, c s • word s = z := by
    simpa only [bladeBasis_apply] using (bladeBasis 1).sum_repr z
  refine ⟨∑ s, c s * r s,?_⟩
  conv_lhs => rw [← hx]
  rw [map_sum,← Finset.sum_add_distrib,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,← smul_add,hr,smul_smul]

lemma matrix_real {u : Ops 2} (he : u ∈ evenAlg 2) (hs : Model.trans 2 u = u) :
    ∃ c : ℝ, u = c • (1:Ops 2) := by
  obtain ⟨r,hr⟩ := plane_real (decode 1 u)
  have h := congrArg (encode 1) hr
  rw [map_add,barMap_eq,encode_bar,encode_of_mem (n := 1) he,hs,map_smul,
    show encode 1 1 = 1 from map_one (represent 1),← two_smul ℝ u] at h
  exact ⟨(2:ℝ)⁻¹*r,by rw [mul_smul,← h,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]⟩

lemma kernel_scalar (hp : p ∈ Ω.inner) {y : E} (hy : y ∈ closure Ω.inner) :
    ∃ c : ℝ, closedKernel Ω hp y * Model.trans 2 (closedKernel Ω hp y) = c • (1:Ops 2) := by
  have he : closedKernel Ω hp y ∈ evenAlg 2 := by
    rw [← encode_closed Ω (by decide) hp hy]
    exact represent_even _
  apply matrix_real ((evenAlg _).mul_mem he (even_transpose he))
  rw [transpose_mul,transpose_twice]

end Plane
end Para
end Szego.Geometry
