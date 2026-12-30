import SzegoDomain.KernelChoice

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

lemma grid {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ n, scaleTime n ≤ t ∧ t ≤ 2*scaleTime n := by
  have he : ∃ n, scaleTime n ≤ t := by
    obtain ⟨n,hn⟩ := (scale_limit.eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht))).exists
    exact ⟨n,le_of_lt hn⟩
  let n := Nat.find he
  refine ⟨n,Nat.find_spec he,?_⟩
  by_cases hn : n = 0
  · rw [hn];norm_num [scaleTime];linarith
  have hb : t < scaleTime (n-1) := lt_of_not_ge (Nat.find_min he (show n-1 < n by omega))
  refine hb.le.trans ?_
  unfold scaleTime
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_add_cancel,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (1:ℝ) ≤ n from by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn]

variable {f : Space d → ℝ}

def rowMax (hf : Integrable f D.surfaceMeasure) : ℕ → PositiveKernel V
  | 0 => poissonKernel d _ (scale_pos 0)
  | n+1 => (rowMax hf n).larger (poissonKernel d _ (scale_pos (n+1))) hf

lemma rowMax_rows (hf : Integrable f D.surfaceMeasure) (n : ℕ) : PoissonRows (rowMax hf n) := by
  intro x
  induction n with
  | zero => exact ⟨_,scale_pos 0,rfl⟩
  | succ n ih =>
    rw [rowMax]
    rcases PositiveKernel.larger_row (rowMax hf n) (poissonKernel d _ (scale_pos (n+1))) hf x
      with h|h
    · rw [h];exact ih
    · exact ⟨_,scale_pos (n+1),h⟩

lemma rowMax_mono (hf : Integrable f D.surfaceMeasure) :
    Monotone (fun n => (rowMax hf n).act D.surfaceMeasure f) := by
  apply monotone_nat_of_le_succ
  intro n x
  dsimp
  rw [rowMax,PositiveKernel.larger_act]
  exact le_max_left _ _

lemma rowMax_dominates (hf : Integrable f D.surfaceMeasure) (n : ℕ) (x : V) :
    (poissonKernel d _ (scale_pos n)).act D.surfaceMeasure f x ≤
    (rowMax hf n).act D.surfaceMeasure f x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [rowMax,PositiveKernel.larger_act]
    exact le_max_right _ _

theorem poisson_maximal (D : SmoothDomain d) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ f : V → ℝ, MemLp f 2 D.surfaceMeasure → (∀ y, 0 ≤ f y) →
      ∃ g : V → ℝ, MemLp g 2 D.surfaceMeasure ∧ (∀ y, 0 ≤ g y) ∧
        (∫ y, g y^2 ∂D.surfaceMeasure) ≤ A*(∫ y, f y^2 ∂D.surfaceMeasure) ∧
        ∀ᵐ x ∂D.surfaceMeasure, ∀ t : ℝ, 0 < t → t ≤ 1 →
          (∫ y, approxKernel t x y * f y ∂D.surfaceMeasure) ≤ 2*g x := by
  obtain ⟨C,hC,h⟩ := poisson_overlap D hd
  refine ⟨4*C^2,by positivity,?_⟩
  intro f hf hp
  have hi := hf.integrable (by norm_num)
  have hb : 0 ≤ (4*C^2)*(∫ y, f y^2 ∂D.surfaceMeasure) :=
    mul_nonneg (by positivity) (integral_nonneg (fun _ => sq_nonneg _))
  obtain ⟨g,hg,hn,he,hu⟩ := envelope
    (fun n => (rowMax hi n).act_meas hi) (fun n => (rowMax hi n).act_nonneg D.surfaceMeasure hp)
    (rowMax_mono hi) (fun n => (rowMax hi n).act_mem hi) hb
    (fun n => (h _ (rowMax_rows hi n)).energy hC hf hp)
  refine ⟨g,hg,hn,he,?_⟩
  filter_upwards [hu] with x hx
  intro t ht ht'
  obtain ⟨n,hs,hs'⟩ := grid ht ht'
  have hu := (rowMax_dominates hi n x).trans (hx n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
  change (∫ y, approxKernel t x y * f y ∂D.surfaceMeasure) ≤
    2*(∫ y, approxKernel (scaleTime n) x y * f y ∂D.surfaceMeasure)
  rw [← integral_const_mul]
  apply integral_mono ((poissonKernel d _ ht).row_int hi x)
    (((poissonKernel d _ (scale_pos n)).row_int hi x).const_mul 2)
  intro y
  change approxKernel t x y * f y ≤ 2*(approxKernel (scaleTime n) x y * f y)
  rw [← mul_assoc,approxKernel,approxKernel,← mul_div_assoc]
  apply mul_le_mul_of_nonneg_right _ (hp y)
  have hh := scale_pos n
  gcongr

end Szego.Geometry.NT
