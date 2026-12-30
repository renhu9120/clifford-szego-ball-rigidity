import SzegoDomain.JumpAdjoint
import SzegoDomain.TruncatedAll

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump
open Szego.Model KS NT
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p x y : Space d} {r t s R : ℝ}
variable {f g : Space d → Ops d}

open KS.Weak
variable {u v : OperatorWall D} {A B : ℝ} {h k : Space d → ℝ}

lemma norm_from_integral (hf : MemLp f 2 D.surfaceMeasure) :
    ENNReal.ofReal (Real.sqrt (∫ p, ‖f p‖^2 ∂D.surfaceMeasure)) = eLpNorm f 2 D.surfaceMeasure := by
  have he : (∫ p, ‖f p‖^2 ∂D.surfaceMeasure) = ‖hf.toLp f‖^2 := by
    rw [← NT.wall_energy D (hf.toLp f)]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp]
  rw [he,Real.sqrt_sq (norm_nonneg _),Lp.norm_toLp,ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

lemma norm_limit {F : ℝ → V → Ops d}
    (hf : ∀ t : ℝ, 0 < t → MemLp (F t) 2 D.surfaceMeasure)
    (hh : MemLp h 2 D.surfaceMeasure)
    (hb : ∀ᵐ p ∂D.surfaceMeasure, ∀ t : ℝ, 0 < t → ‖F t p‖ ≤ h p)
    (ht : ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun t => F t p) (𝓝[>] 0) (𝓝 (u p))) :
    Tendsto (fun t => eLpNorm (F t - (u : V → Ops d)) 2 D.surfaceMeasure) (𝓝[>] 0) (𝓝 0) := by
  have hl := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[>] (0:ℝ)) (F := fun t p => ‖(F t - (u : V → Ops d)) p‖^2)
    (f := fun _ => 0) (fun p => (h p + ‖u p‖)^2)
    (eventually_of_mem self_mem_nhdsWithin fun t hw =>
      ((hf t hw).sub (Lp.memLp u)).norm.integrable_sq.aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun t hw => by
      filter_upwards [hb] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _),Pi.sub_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_left (hp t hw) _)) 2)
    ((hh.add (Lp.memLp u).norm).integrable_sq) (by
      filter_upwards [ht] with p hp
      simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),Pi.sub_apply] using
        ((hp.sub (tendsto_const_nhds (x := u p))).norm.pow 2))
  rw [integral_zero] at hl
  have he := ENNReal.tendsto_ofReal hl.sqrt
  rw [Real.sqrt_zero,ENNReal.ofReal_zero] at he
  exact he.congr' (eventually_of_mem self_mem_nhdsWithin fun t hw =>
    norm_from_integral ((hf t hw).sub (Lp.memLp u)))

theorem left_convergence (hd : 2 ≤ d) (u : OperatorWall D) :
    Tendsto (fun t => eLpNorm (jumpLeft D t u - (interior D hd u : V → Ops d)) 2 D.surfaceMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,_,H⟩ := truncated_all D hd
  obtain ⟨g,hg,_,_,hb⟩ := H u
  exact norm_limit (fun _ ht => jumpLeft_square ht (Lp.memLp u)) hg
    (hb.mono fun _ h t ht => (h t ht).1) (jump_ae hd u)

theorem adj_convergence (hd : 2 ≤ d) (u : OperatorWall D) :
    Tendsto (fun t => eLpNorm (jumpAdj D t u - (dualMap D hd u : V → Ops d)) 2 D.surfaceMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,_,H⟩ := truncated_all D hd
  obtain ⟨g,hg,_,_,hb⟩ := H u
  exact norm_limit (fun _ ht => jumpAdj_square ht (Lp.memLp u)) hg
    (hb.mono fun _ h t ht => (h t ht).2.1) (adjoint_ae hd u)

theorem right_convergence (hd : 2 ≤ d) (j : Fin d) (u : OperatorWall D) :
    Tendsto (fun t => eLpNorm (jumpRight D j t u - (rightMap D hd j u : V → Ops d)) 2
      D.surfaceMeasure) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨_,_,H⟩ := truncated_all D hd
  obtain ⟨g,hg,_,_,hb⟩ := H (turn D j u)
  refine norm_limit (fun _ ht => jumpRight_square j ht (Lp.memLp u))
    (hg.const_mul ‖rotate j‖) ?_ (right_ae hd j u)
  filter_upwards [hb,turn_ae D j u] with p hp he
  intro t ht
  have hu : jumpRight D j t u p = rotate j (jumpLeft D t (turn D j u) p) := by
    simp only [jumpLeft,map_add,map_smul,he,rotate_twice,jumpRight,cutRight,
      cutLeft_congr D t (turn_ae D j u),Function.comp_apply]
  rw [hu]
  exact ((rotate j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hp t ht).1 (norm_nonneg _))


end Szego.Geometry.Jump
