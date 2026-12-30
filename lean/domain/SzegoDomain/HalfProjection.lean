import SzegoDomain.CayleyHardy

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

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

variable {g : (Fin n → ℝ) → Cl n}

variable {z : Fin n → ℝ} {r : ℝ}

variable {side : Side}

def Projection (s : Side) (r : ℝ) (φ ψ : (Fin n → ℝ) → Cl n) (F : W → Cl n) :=
  MemLp φ 2 ∧ MemLp ψ 2 ∧ Trace s r F ψ ∧
  ∀ g G, MemLp g 2 → Trace s r G g →
    (∫ z, coefficientPair (g z) (φ z - ψ z)) = 0

lemma transport_sub (s : Side) (φ ψ : W → Cl n) (z : Z) :
    transport s (fun y => φ y - ψ y) z = transport s φ z - transport s ψ z := by
  cases s <;> simp only [transport,mul_sub,sub_mul]

theorem to_projection (hn : 0 < n) (hr : 1 < r) {φ ψ : W → Cl n}
    (hp : HardyProjection side (target n) r φ ψ f) :
    Projection side r (transport side φ) (transport side ψ) (field side f) := by
  refine ⟨(transport_iff hn side).mp hp.1,(transport_iff hn side).mp hp.2.1,
    to_half hn hr hp.2.1 (hp.2.2.1.to_pair hr),?_⟩
  intro g G hg ht
  obtain ⟨v,⟨hv,w,hw⟩,rfl⟩ := hardy_onto hn hr hg ht
  have hu := hardy_trace_all (by omega : 2 ≤ n+1) (u := ((encode n).comp_memLp' hv).toLp _)
    ((encode n).comp_memLp' hv).coeFn_toLp.symm hw hr
  have he := isometry hn side v (fun y => φ y - ψ y)
  simp only [transport_sub] at he
  exact he.trans (hp.2.2.2 v w hv hu)

theorem projection_iff (hn : 0 < n) (hr : 1 < r) {φ ψ : W → Cl n} :
    (∃ F, HardyProjection side (target n) r φ ψ F) ↔
      ∃ G, Projection side r (transport side φ) (transport side ψ) G := by
  constructor
  · rintro ⟨F,hF⟩
    exact ⟨_,to_projection hn hr hF⟩
  rintro ⟨G,hG⟩
  have hm := (transport_iff hn side).mpr hG.2.1
  obtain ⟨_,F,hF⟩ := from_half hn hr hm hG.2.2.1
  have ht := hardy_trace_all (by omega : 2 ≤ n+1) (u := ((encode n).comp_memLp' hm).toLp _)
    ((encode n).comp_memLp' hm).coeFn_toLp.symm hF hr
  refine ⟨F,(transport_iff hn side).mpr hG.1,hm,ht,?_⟩
  intro v w hv hw
  have he := isometry hn side v (fun y => φ y - ψ y)
  simp only [transport_sub] at he
  exact he.symm.trans (hG.2.2.2 _ _ ((transport_iff hn side).mp hv)
    (to_half hn hr hv (hw.to_pair hr)))

theorem projection_exists (hn : 0 < n) (hr : 1 < r) (side : Side) (hg : MemLp g 2) :
    ∃ ψ F, Projection side r g ψ F := by
  obtain ⟨φ,hφ,rfl⟩ := transport_onto hn side hg
  have hp := projection_realized side (by omega : 2 ≤ n+1) hr
    (u := ((encode n).comp_memLp' hφ).toLp _) ((encode n).comp_memLp' hφ).coeFn_toLp.symm
  exact ⟨_,_,to_projection hn hr hp⟩

lemma normal_weight (z : Z) :
    barMap n (mult z) * normalCl (target n) (chart z) = mult z := by
  have he : -(-mult z * mult z) = areaWeight z • normalCl (target n) (chart z) := chart_spin z
  rw [neg_mul,neg_neg] at he
  apply (smul_right_inj (M := Cl n) (area_pos z).ne').mp
  rw [← mul_smul_comm,← he,← mul_assoc,bar_mult,smul_mul_assoc,one_mul]

theorem normal_operators (φ : W → Cl n) (z : Z) :
    -transport .left φ z = out (timesNormal (target n) φ) z ∧
    -barMap n (transport .left φ z) = transport .right (switchSide (target n) φ) z := by
  have he := congrArg (barMap n) (normal_weight z)
  rw [bar_mul,RightLow.invol] at he
  constructor
  · rw [transport,out,timesNormal,map_neg,neg_mul,← mul_assoc,normal_weight]
  · rw [transport,transport,switchSide,bar_mul,mul_neg,mul_assoc,he]


end Half
end Covariance
end Para
end Szego.Geometry
