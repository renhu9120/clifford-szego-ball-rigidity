import SzegoDomain.UnitAxis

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

open Low NT

namespace RightLow
variable {u v w : Cl n}

variable {Z : Fin (n+1) → Cl n}

variable {F G : Space (n+1) → Cl n} {x : Space (n+1)} {U : Set (Space (n+1))}

lemma bar_cancel {z : Cl n} (h : barMap n z * z = 0) : z = 0 := by
  apply zero_squares (z := fun _ : Fin 1 => z) _ 0
  simpa using h

lemma symmetric_injective (hs : barMap n u = u) {v : Cl n}
    (hv : v ∈ LinearMap.range (LinearMap.mulLeft ℝ u)) (h : u*v = 0) : v = 0 := by
  obtain ⟨w,hw⟩ := hv
  change u*w = v at hw
  apply bar_cancel
  rw [← hw,bar_mul,hs,mul_assoc,hw,h,mul_zero]

lemma stable_range (hs : barMap n u = u) :
    ∀ᶠ z in 𝓝 u, ∀ v ∈ LinearMap.range (LinearMap.mulLeft ℝ u), z*v = 0 → v = 0 := by
  let E := LinearMap.range (LinearMap.mulLeft ℝ u)
  let S := sphere (0 : Cl n) 1 ∩ (E : Set (Cl n))
  have : ProperSpace (Cl n) := FiniteDimensional.proper_real (Cl n)
  have hk : IsCompact S := (isCompact_sphere _ _).inter_right E.isClosed_of_finiteDimensional
  have ho : IsOpen {p : Cl n × Cl n | p.1*p.2 ≠ 0} :=
    isOpen_ne_fun (continuous_fst.mul continuous_snd) continuous_const
  have he : ({u} : Set (Cl n)) ×ˢ S ⊆ {p : Cl n × Cl n | p.1*p.2 ≠ 0} := by
    rintro ⟨z,v⟩ ⟨hz,hv⟩ h0
    have heq : z = u := hz
    subst z
    have hh : v = 0 := symmetric_injective hs hv.2 h0
    have hi : v ∈ sphere (0:Cl n) 1 := hv.1
    rw [mem_sphere,dist_zero_right,hh,norm_zero] at hi
    exact zero_ne_one hi
  obtain ⟨A,B,ha,_,hu,hS,h⟩ := generalized_tube_lemma isCompact_singleton hk ho he
  filter_upwards [ha.mem_nhds (hu (mem_singleton _))] with z hz
  intro v hv h0
  by_contra hn
  have hp := norm_ne_zero_iff.mpr hn
  have hh : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨?_,E.smul_mem _ hv⟩
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp]
  have he' : z * (‖v‖⁻¹ • v) ≠ 0 := h (show (z,‖v‖⁻¹ • v) ∈ A ×ˢ B from ⟨hz,hS hh⟩)
  exact he' (by rw [mul_smul_comm,h0,smul_zero])

lemma fixed_null (hn : n ≤ 3) (ho : IsOpen U) (hu : U.Nonempty)
    (hc : ∀ x ∈ U, ContinuousAt F x)
    (hs : ∀ x ∈ U, barMap n (F x) = F x) (hh : ∀ x ∈ U, ¬ IsUnit (F x)) :
    ∃ x ∈ U, ∃ z : Cl n, z ≠ 0 ∧ ∀ᶠ y in 𝓝 x, F y * z = 0 := by
  let K := fun y => LinearMap.ker (LinearMap.mulLeft ℝ (F y))
  let m := fun y => Module.finrank ℝ (K y)
  obtain ⟨x,hx,heq⟩ := Nat.sInf_mem (hu.image m)
  have hmin (y) (hy : y ∈ U) : m x ≤ m y := heq.trans_le (Nat.sInf_le ⟨y,hy,rfl⟩)
  have hne : K x ≠ ⊥ := by
    intro h
    have hi : Function.Injective (LinearMap.mulLeft ℝ (F x)) := LinearMap.ker_eq_bot.mp h
    obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective hi 1
    exact hh _ hx (inverse_pair (show F x*w = 1 from hw)).1
  obtain ⟨z,hz,hz'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨x,hx,z,hz',?_⟩
  filter_upwards [(hc _ hx).eventually (stable_range (hs _ hx)),ho.mem_nhds hx] with y hy hy'
  have hle : K y ≤ K x := by
    intro v hv
    change F y * v = 0 at hv
    apply hy (F x * v) ⟨v,rfl⟩
    rw [← mul_assoc,← (symm_central hn (hs x hx) (F y)).eq,mul_assoc,hv,mul_zero]
  have he := Submodule.eq_of_le_of_finrank_le hle (hmin y hy')
  exact show z ∈ K y by rwa [he]

end RightLow
end Para
end Szego.Geometry
