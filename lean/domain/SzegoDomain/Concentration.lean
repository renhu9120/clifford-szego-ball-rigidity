import SzegoDomain.SurfaceProduct

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def sqSize (D : SmoothDomain d) (h : HilbertWall D) (x : V) := ‖h x‖^2

lemma sqSize_int (D : SmoothDomain d) (h : HilbertWall D) :
    Integrable (sqSize D h) D.surfaceMeasure :=
  (Lp.memLp h).norm.integrable_sq.congr (Eventually.of_forall fun _ => rfl)

lemma sqSize_total (D : SmoothDomain d) (h : HilbertWall D) :
    (∫ x, sqSize D h x ∂D.surfaceMeasure) = ‖h‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [sqSize,real_inner_self_eq_norm_sq]

def NiceWall (D : SmoothDomain d) (v : HilbertWall D) : Prop :=
  ∃ L : ℝ, ∀ᵐ p ∂doubleWall D, ‖v p.1 - v p.2‖^2 ≤ L * ‖p.1-p.2‖

theorem nice_dense (D : SmoothDomain d) : Dense {v : HilbertWall D | NiceWall D v} := by
  have hm := wall_l2 D (f := fun _ => (1 : Ops d)) continuousOn_const
  let k := hm.toLp _
  have hk : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y) := by
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [show k y = 1 from hy]
    exact isUnit_one
  have hs : Function.Surjective (toHilbert D) := fun x => ⟨_,hilbert_right D x⟩
  have hd := hs.denseRange.comp (weighted_dense D k hk) (toHilbert D).continuous
  apply hd.mono
  rintro _ ⟨φ,rfl⟩
  let f := flatten d ∘ φ.val
  have he : (toHilbert D (weighted D k φ) : V → Coeff d) =ᶠ[ae D.surfaceMeasure] f := by
    filter_upwards [(flatten d).coeFn_compLpL (weighted D k φ),weighted_ae D k φ,hm.coeFn_toLp]
      with y h1 h2 h3
    refine h1.trans ?_
    rw [h2,show k y = 1 from h3,one_mul]
    rfl
  have hc : ContDiff ℝ 1 f := (flatten d).contDiff.comp (φ.property.of_le (by simp))
  have hl : LocallyLipschitzOn D.boundary f := by
    intro y _
    obtain ⟨K,S,hS,hK⟩ := (hc.contDiffAt (x := y)).exists_lipschitzOnWith
    exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hS,hK⟩
  obtain ⟨K,hK⟩ := hl.exists_lipschitzOnWith_of_compact D.isCompact_boundary
  obtain ⟨B,hB⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc.continuous.continuousOn
  refine ⟨(2*B)*K,?_⟩
  filter_upwards [ae_walls D,Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with p hp h1 h2
  rw [Function.comp_apply,h1,h2,sq,mul_assoc]
  have h₁ := (norm_sub_le (f p.1) (f p.2)).trans (add_le_add (hB _ hp.1) (hB _ hp.2))
  have h₂ := hK.dist_le_mul _ hp.1 _ hp.2
  rw [dist_eq_norm,dist_eq_norm] at h₂
  exact mul_le_mul (h₁.trans_eq (two_mul _).symm) h₂ (norm_nonneg _)
    ((norm_nonneg _).trans (h₁.trans_eq (two_mul _).symm))

lemma square_three {E : Type*} [NormedAddCommGroup E] (a b x y : E) :
    ‖a-b‖^2 ≤ 3*(‖a-x‖^2 + ‖b-y‖^2 + ‖x-y‖^2) := by
  have h := norm_sub_le_norm_sub_add_norm_sub a x b
  have h' := norm_sub_le_norm_sub_add_norm_sub x y b
  rw [norm_sub_rev y b] at h'
  have hi := pow_le_pow_left₀ (norm_nonneg (a-b))
    (h.trans (add_le_add_right h' _)) 2
  nlinarith [sq_nonneg (‖a-x‖ - ‖b-y‖),sq_nonneg (‖a-x‖ - ‖x-y‖),
    sq_nonneg (‖b-y‖ - ‖x-y‖)]


def SymmetricComparison (D : SmoothDomain d) (t C : ℝ) (h : HilbertWall D)
    (E : V × V → ℝ) : Prop :=
  ∀ᵐ p ∂doubleWall D, pWeight t (sqSize D h) p ≤ E p +
    C * approxKernel t p.1 p.2 * (‖h p.1-h p.2‖^2 +
      ‖p.1-p.2‖ * (sqSize D h p.1 + sqSize D h p.2))

lemma comparison_estimate (D : SmoothDomain d) {t C c B : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (hlo : ∀ x ∈ D.boundary, c ≤ ∫ y, approxKernel t x y ∂D.surfaceMeasure)
    (hhi : ∀ x : V, (∫ y, approxKernel t x y ∂D.surfaceMeasure) ≤ B)
    (h v : HilbertWall D) {L : ℝ}
    (hl : ∀ᵐ p ∂doubleWall D, ‖v p.1 - v p.2‖^2 ≤ L * ‖p.1-p.2‖)
    {E : V × V → ℝ} (hi : Integrable E (doubleWall D)) (hz : (∫ p, E p ∂doubleWall D) = 0)
    (hc : SymmetricComparison D t C h E) :
    c * ‖h‖^2 ≤ 2*(3*C*(B*‖h-v‖^2) +
      C*(∫ p, pError t (fun x => sqSize D h x + 3*L/2) p ∂doubleWall D)) := by
  let b := fun x => sqSize D h x + 3*L/2
  have hb : Integrable b D.surfaceMeasure := (sqSize_int D h).add (integrable_const _)
  let g := fun p => 3*C*pWeight t (sqSize D (h-v)) p + C*pError t b p
  have hi₁ := pWeight_int D ht (sqSize_int D (h-v))
  have hi₂ := pError_int D ht hb
  have hg : Integrable g (doubleWall D) := (hi₁.const_mul _).add (hi₂.const_mul _)
  have hle : (pWeight t (sqSize D h)) ≤ᵐ[doubleWall D] fun p => E p + (g p + g p.swap) := by
    filter_upwards [hc,hl,Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_sub h v),
      Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_sub h v)] with p h1 h2 h3 h4
    apply h1.trans
    apply add_le_add_right
    have he := (square_three (h p.1) (h p.2) (v p.1) (v p.2)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right h2 _) (by norm_num))
    refine (mul_le_mul_of_nonneg_left (add_le_add_left he _)
      (mul_nonneg hC (approx_nn ht _ _))).trans ?_
    unfold g b pWeight pError sqSize
    simp only [Prod.fst_swap,Prod.snd_swap,h3,h4,Pi.sub_apply,approx_symm t p.2 p.1,
      norm_sub_rev p.2 p.1]
    exact le_of_eq (by ring)
  have h1 := (pWeight_bounds D ht hlo hhi (sqSize_int D h) (fun _ => sq_nonneg _)).1
  have h2 := (pWeight_bounds D ht hlo hhi (sqSize_int D (h-v)) (fun _ => sq_nonneg _)).2
  rw [sqSize_total] at h1 h2
  have h3 := h1.trans (integral_mono_ae (pWeight_int D ht (sqSize_int D h))
    (hi.add (hg.add hg.swap)) hle)
  rw [integral_add' hi (hg.add hg.swap),integral_add' hg hg.swap] at h3
  change c * ‖h‖^2 ≤ _ + ((∫ p, g p ∂doubleWall D) + ∫ p, g p.swap ∂doubleWall D) at h3
  rw [integral_prod_swap g,hz,
    zero_add,← two_mul] at h3
  unfold g at h3
  rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _),integral_const_mul,integral_const_mul] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3*C)) _) (by norm_num))

theorem comparison_zero (D : SmoothDomain d) (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (h : HilbertWall D)
    (hc : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ E : V × V → ℝ,
      Integrable E (doubleWall D) ∧ (∫ p, E p ∂doubleWall D) = 0 ∧
      SymmetricComparison D t C h E) : h = 0 := by
  obtain ⟨c,hc',hlo⟩ := mass_lower D (by omega)
  obtain ⟨B,_,hhi⟩ := mass_upper D (by omega)
  have hle (v : HilbertWall D) (hv : NiceWall D v) : c*‖h‖^2 ≤ 2*(3*C*(B*‖h-v‖^2)) := by
    obtain ⟨L,hL⟩ := hv
    have lim := pError_limit D hd ((sqSize_int D h).add (integrable_const (3*L/2)))
    have ht := ((lim.const_mul C).const_add (3*C*(B*‖h-v‖^2))).const_mul 2
    rw [mul_zero,add_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [hc,hlo,self_mem_nhdsWithin] with t h1 h2 h3
    obtain ⟨E,hi,hz,hcmp⟩ := h1
    exact comparison_estimate D h3 hC h2 (hhi t h3) h v hL hi hz hcmp
  have h0 : c*‖h‖^2 ≤ 2*(3*C*(B*‖h-h‖^2)) :=
    closure_minimal (show {v | NiceWall D v} ⊆ {v | c*‖h‖^2 ≤ 2*(3*C*(B*‖h-v‖^2))}
      from fun v => hle v) (isClosed_le continuous_const (by fun_prop)) (nice_dense D h)
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero] at h0
  by_contra hn
  exact (not_lt.mpr h0) (mul_pos hc' (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))

end Szego.Geometry
