import SzegoDomain.KernelOverlap

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

namespace PositiveKernel
variable {K : PositiveKernel X} {f g : X → ℝ} {C : ℝ}

lemma act_meas (K : PositiveKernel X) (hf : Integrable f μ) : Measurable (K.act μ f) := by
  let m := hf.aestronglyMeasurable
  have h : StronglyMeasurable (fun p : X × X => K.val p.1 p.2 * m.mk f p.2) :=
    (K.meas.mul (m.stronglyMeasurable_mk.measurable.comp measurable_snd)).stronglyMeasurable
  have he : K.act μ f = K.act μ (m.mk f) := by
    funext x
    apply integral_congr_ae
    filter_upwards [m.ae_eq_mk] with y hy
    rw [hy]
  rw [he]
  exact h.integral_prod_right'.measurable

open scoped Classical in
def select (K L : PositiveKernel X) {s : Set X} (hs : MeasurableSet s) :
    PositiveKernel X where
  val := s.piecewise K.val L.val
  meas := by
    classical
    have he : Function.uncurry (s.piecewise K.val L.val) =
        (Prod.fst ⁻¹' s : Set (X × X)).piecewise (Function.uncurry K.val)
          (Function.uncurry L.val) := by
      funext p
      by_cases hp : p.1 ∈ s <;> simp [Function.uncurry,piecewise,hp]
    rw [he]
    exact K.meas.piecewise (measurable_fst hs) L.meas
  pos := by
    intro x y
    by_cases hx : x ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hx];exact K.pos x y
    · rw [piecewise_eq_of_notMem _ _ _ hx];exact L.pos x y
  bound := by
    obtain ⟨a,ha,h⟩ := K.bound
    obtain ⟨b,hb,h'⟩ := L.bound
    refine ⟨a+b,by positivity,fun x y => ?_⟩
    by_cases hx : x ∈ s
    · rw [piecewise_eq_of_mem _ _ _ hx];exact le_add_of_le_of_nonneg (h x y) hb
    · rw [piecewise_eq_of_notMem _ _ _ hx];exact le_add_of_nonneg_of_le ha (h' x y)

def larger (K L : PositiveKernel X) (hf : Integrable f μ) :=
  select K L (measurableSet_le (L.act_meas hf) (K.act_meas hf))

open scoped Classical in
lemma larger_row (K L : PositiveKernel X) (hf : Integrable f μ) (x : X) :
    (larger K L hf).val x = K.val x ∨ (larger K L hf).val x = L.val x := by
  simp only [larger,select,piecewise]
  split <;> simp

open scoped Classical in
lemma larger_act (K L : PositiveKernel X) (hf : Integrable f μ) (x : X) :
    (larger K L hf).act μ f x = max (K.act μ f x) (L.act μ f x) := by
  by_cases hx : L.act μ f x ≤ K.act μ f x
  · rw [max_eq_left hx,act,larger,select]
    simp only [piecewise,Set.mem_setOf_eq,hx,ite_true,ite_false]
    rfl
  · rw [max_eq_right (le_of_not_ge hx),act,larger,select]
    simp only [piecewise,Set.mem_setOf_eq,hx,ite_true,ite_false]
    rfl

end PositiveKernel

open scoped ENNReal in
lemma envelope {u : ℕ → X → ℝ} (hu : ∀ n, Measurable (u n)) (hp : ∀ n x, 0 ≤ u n x)
    (hm : Monotone u) (hi : ∀ n, MemLp (u n) 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ n, (∫ x, (u n x)^2 ∂μ) ≤ B) :
    ∃ g : X → ℝ, MemLp g 2 μ ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x^2 ∂μ) ≤ B ∧
      ∀ᵐ x ∂μ, ∀ n, u n x ≤ g x := by
  let v := fun n x => ENNReal.ofReal ((u n x)^2)
  let h := fun x => ⨆ n, v n x
  have hv (n) : Measurable (v n) := ((hu n).pow_const 2).ennreal_ofReal
  have hh : Measurable h := Measurable.iSup hv
  have hl : (∫⁻ x, h x ∂μ) ≤ ENNReal.ofReal B := by
    unfold h
    rw [lintegral_iSup hv (fun i j hij x => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (hp i x) (hm hij x) _))]
    refine iSup_le fun n => ?_
    unfold v
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl
  have ha := ae_lt_top hh ht
  let g := fun x => Real.sqrt (h x).toReal
  have he (x) : g x ^ 2 = (h x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  refine ⟨g,?_,fun _ => Real.sqrt_nonneg _,?_,?_⟩
  · rw [memLp_two_iff_integrable_sq hh.ennreal_toReal.sqrt.aestronglyMeasurable]
    simp only [Real.sq_sqrt ENNReal.toReal_nonneg]
    exact integrable_toReal_of_lintegral_ne_top hh.aemeasurable ht
  · simp_rw [he]
    rw [integral_toReal hh.aemeasurable ha]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hB)
  · filter_upwards [ha] with x hx
    intro n
    apply (Real.le_sqrt (hp n x) ENNReal.toReal_nonneg).mpr
    have hl' : v n x ≤ h x := le_iSup (fun j => v j x) n
    simpa only [v,ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono hx.ne hl'

end Szego.Geometry.NT
