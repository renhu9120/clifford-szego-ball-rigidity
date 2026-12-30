import SzegoDomain.WeakCompactTail

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Weak
open Szego.Model
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d} {f g : Space d → Ops d}
variable {u v : OperatorWall D} {A B : ℝ}


variable {K L : Space d → Space d → Ops d}

def farPart (D : SmoothDomain d) (m : ℕ) (x y : V) :=
  (1-taper m x y) • kernelSum D 0 x y

def remPart (D : SmoothDomain d) (m : ℕ) (x y : V) :=
  taper m x y • kernelSum D 0 x y

lemma far_schur (D : SmoothDomain d) (hd : 2 ≤ d) (m : ℕ) :
    Schur D (farPart D m) (schur_bound D hd).choose := by
  refine (schur_bound D hd).choose_spec.subordinate
    ((measurable_const.sub (taper_cont m).measurable).smul (measurableSum D 0)) ?_
  intro x y
  rw [farPart,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (taper_mem m x y).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (taper_mem m x y).1)

lemma rem_small (D : SmoothDomain d) (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, Schur D (remPart D m) ε := by
  obtain ⟨C,hC,hk⟩ := size_bound D hd
  obtain ⟨m,hm⟩ := near_uniform D hd (div_pos he hC)
  refine ⟨m,dominated (w := fun x y => C*nearMass m x y) hd
    ((taper_cont m).measurable.smul (measurableSum D 0)) he ?_ ?_ ?_⟩
  · intro x hx
    refine ⟨((near_cont D hd m).1 x).const_mul C,?_⟩
    rw [integral_const_mul]
    exact (le_div_iff₀' hC).mp (hm x hx)
  · intro x y;rw [near_symm m x y]
  · intro x hx y hy hn
    rw [remPart,norm_smul,Real.norm_of_nonneg (taper_mem m x y).1,nearMass,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hk _ hx _ hy hn) (taper_mem m x y).1

lemma off_diagonal (D : SmoothDomain d) {p : V × V} (hw : p ∈ D.boundary ×ˢ D.boundary) (hp : p.1 ≠ p.2) :
    ContinuousWithinAt (Function.uncurry (kernelSum D 0)) (D.boundary ×ˢ D.boundary) p := by
  let S := D.boundary ×ˢ D.boundary
  have hn : ContinuousOn (normalMatrix D) D.boundary :=
    (coords d).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun _ h => D.gradient_ne_zero _ h)
  have h₁ : ContinuousOn (fun q : V × V => normalMatrix D q.1) S :=
    hn.comp continuousOn_fst (fun _ h => h.1)
  have h₂ : ContinuousOn (fun q : V × V => normalMatrix D q.2) S :=
    hn.comp continuousOn_snd (fun _ h => h.2)
  have hu : Continuous (fun q : V × V => coords d (q.1-q.2)) :=
    (coords d).continuous.comp (continuous_fst.sub continuous_snd)
  have hi : ContinuousOn (Function.uncurry (numerator D)) S :=
    (hu.continuousOn.mul h₂).add (h₁.mul hu.continuousOn)
  have hm : ContinuousAt (fun q : V × V => 1/‖q.1-q.2‖^d) p :=
    continuousAt_const.div ((continuous_fst.sub continuous_snd).norm.pow _).continuousAt
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)))
  rw [show Function.uncurry (kernelSum D 0) =
    (fun q : V × V => (1/‖q.1-q.2‖^d) • Function.uncurry (numerator D) q) from
      funext fun q => kernel_numerator D _ _]
  exact hm.continuousWithinAt.smul (hi p hw)

lemma far_cont (D : SmoothDomain d) (m : ℕ) :
    ContinuousOn (Function.uncurry (farPart D m)) (D.boundary ×ˢ D.boundary) := by
  rintro ⟨x,y⟩ hxy
  by_cases he : x = y
  · subst y
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := (0 : Ops d))).congr ?_
    filter_upwards [taper_one m x] with q hq
    rw [Function.uncurry,farPart,hq,sub_self,zero_smul]
  · exact ((continuous_const.sub (taper_cont m)).continuousWithinAt).smul (off_diagonal D hxy he)


end Szego.Geometry.KS.Weak
