import SzegoDomain.MainTheorems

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

open NT Covariance
namespace UnitExample
variable {x : Space (n+1)}

open Direct

lemma fixed_at (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ D.inner) : fixedTerm hd ha x = barMap n (regPara n x) := by
  rw [fixedTerm,secondProduct,smooth_right_eq,numerator hd ha he hx,
    unit_mass hd ha he,div_one,sub_zero,smul_mul_assoc,one_mul,
    inv_smul_smul₀ (sphereArea_pos (Nat.succ_pos n)).ne',regPara_eq,barMap_eq]

theorem fixed_harmonic (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ D.inner) : solvesLaplace (fixedTerm hd ha) x := by
  have hl : solvesLaplace (regPara n) x := by
    refine ⟨(regPara n).contDiff.contDiffAt,?_⟩
    have hh (v : W) : pd v (regPara n) = fun _ => regPara n v := by
      funext z;rw [pd,(regPara n).hasFDerivAt.fderiv]
    unfold lap
    simp_rw [hh]
    simp [pd]
  exact solves_congr (eventually_of_mem (D.isOpen_inner.mem_nhds hx)
    (fun _ hy => (fixed_at hd ha he hy).symm)) (solves_map (barMap n) hl)

theorem literal_fails (hn : 1 < n) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ D.inner) (hne : x ≠ 0) : ¬solvesLaplace (literalTerm D ha) x := by
  have hd : 2 ≤ n+1 := by omega
  let L := sphereArea (n+1) • barMap n
  have hu := sphereArea_pos (Nat.succ_pos n)
  have hw : (L ∘ literalTerm D ha) =ᶠ[𝓝 x] leadingAt 0 := by
    filter_upwards [D.isOpen_inner.mem_nhds hx,isOpen_compl_singleton.mem_nhds hne] with y hy hz
    rw [Function.comp_apply,(two_values hd ha he hy hz).2]
    unfold L
    rw [smul_apply,map_smul,RightLow.invol,smul_smul,leadingAt,leading,sub_zero]
  intro hh
  have hv := (solves_congr hw (solves_map L hh)).2
  rw [leading_lap hn hne,sub_zero] at hv
  have hp := norm_pos_iff.mpr hne
  have ht : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have he' : regPara n x ≠ 0 := by
    intro hz
    have h := norm_para x
    rw [hz,mul_zero] at h
    exact smul_ne_zero (pow_ne_zero 2 hp.ne') (one_ne_zero : (1:Cl n) ≠ 0) h.symm
  exact (smul_ne_zero (by positivity) he') hv

theorem same_trace (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    {y : W} (hy : y ∈ D.boundary) :
    Tendsto (fixedTerm hd ha) (𝓝[D.inner] y) (𝓝 (barMap n (regPara n y))) ∧
    Tendsto (literalTerm D ha) (𝓝[D.inner] y) (𝓝 (barMap n (regPara n y))) := by
  have hu := (unit_wall hd he hy).1
  have hn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hu];exact one_ne_zero)
  have hc : Continuous (fun z => barMap n (regPara n z)) :=
    (barMap n).continuous.comp (regPara n).continuous
  have ht : Continuous (fun z : W => ‖z‖^(n-1) • barMap n (regPara n z)) :=
    (continuous_id.norm.pow _).smul hc
  have hv := ht.continuousWithinAt (s := D.inner) (x := y) |>.tendsto
  simp only [hu,one_pow,one_smul] at hv
  refine ⟨hc.continuousWithinAt.tendsto.congr' (eventually_of_mem self_mem_nhdsWithin
    (fun _ hz => (fixed_at hd ha he hz).symm)),hv.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_compl_singleton.mem_nhds hn)] with z hz hz'
  exact (two_values hd ha he hz hz').2.symm


end UnitExample

end Para
end Szego.Geometry
