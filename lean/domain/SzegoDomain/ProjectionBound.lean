import SzegoDomain.SourceEstimate

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def oneLp (D : SmoothDomain d) : WallLp D ℝ :=
  (memLp_const (1:ℝ)).toLp _

lemma sizeOne_bound (D : SmoothDomain d) (v : OperatorWall D) :
    sizeOne D v ≤ ‖oneLp D‖ * ‖v‖ := by
  let w := (Lp.memLp v).norm.toLp _
  have h1 : (oneLp D : V → ℝ) =ᶠ[ae D.surfaceMeasure] fun _ => 1 :=
    (memLp_const (p := 2) (1:ℝ)).coeFn_toLp
  have h2 : (w : V → ℝ) =ᶠ[ae D.surfaceMeasure] fun y => ‖v y‖ := (Lp.memLp v).norm.coeFn_toLp
  have he : sizeOne D v = ⟪oneLp D,w⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h1,h2] with y hy hz
    rw [hy,hz];simp
  have hw : ‖w‖ = ‖v‖ := by
    unfold w
    rw [Lp.norm_toLp,eLpNorm_norm _ (Lp.aestronglyMeasurable v),Lp.norm_def]
  rw [he,← hw]
  exact real_inner_le_norm _ _

def Costs (D : SmoothDomain d) (θ : V → ℝ) (v : OperatorWall D) (A : ℝ) : Prop :=
  ∀ x ∈ D.boundary, θ x ≠ 0 → ∃ b : Ops d, Integrable (radialCost D v x b) D.surfaceMeasure ∧
    (∫ y, radialCost D v x b y ∂D.surfaceMeasure) ≤ A

lemma cost_bound (D : SmoothDomain d) (hd : 2 ≤ d)
    {θ : V → ℝ} (hθ : ContDiff ℝ ∞ θ) (hu : ∀ x, θ x ∈ Icc (0:ℝ) 1)
    (v : OperatorWall D) {A : ℝ} (ha : 0 ≤ A) (h : Costs D θ v A) :
    ∀ᵐ x ∂D.surfaceMeasure, θ x * ‖integralOp D 0 (szegoProjection D v) x +
        sphereArea d • szegoProjection D v x‖ ≤ fieldCost d * A := by
  let k := szegoProjection D v
  obtain ⟨r,s⟩ := smooth_rolling D
  have hh (x : V) : ∃ q : Ops d, x ∈ D.boundary →
      Tendsto (fun t => θ x • integralOp D t k x) (𝓝[>] (0:ℝ)) (𝓝 q) := by
    by_cases h0 : x ∈ D.boundary
    · by_cases ht : θ x = 0
      · exact ⟨0,fun _ => by simp [ht,tendsto_const_nhds]⟩
      obtain ⟨b,hi,_⟩ := h x h0 ht
      obtain ⟨q,hq⟩ := (radial_limit s hd v h0 hi).1
      exact ⟨_,fun _ => (tendsto_const_nhds (x := θ x)).smul hq⟩
    exact ⟨0,fun hx => (h0 hx).elim⟩
  choose q hq using hh
  have hf : 0 ≤ fieldCost d := by unfold fieldCost;positivity
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.boundary,
      ‖θ x • integralOp D t k x‖ ≤ fieldCost d * A := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)] with t ht hr
    intro x hx
    by_cases hz : θ x = 0
    · rw [hz,zero_smul,norm_zero];exact mul_nonneg hf ha
    obtain ⟨b,hi,he⟩ := h x hx hz
    rw [norm_smul,Real.norm_of_nonneg (hu x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu x).2).trans
      (((radial_limit s hd v hx hi).2 t ht hr).trans (mul_le_mul_of_nonneg_left he hf))
  filter_upwards [localized_eq D hd k hθ q hb hq,D.ae_mem_boundary] with x he hx
  rw [← Real.norm_of_nonneg (hu x).1,← norm_smul,he]
  exact le_of_tendsto (hq x hx).norm (hb.mono fun t ht => ht x hx)

theorem projection_bound (D : SmoothDomain d) (hd : 2 < d)
    {χ : V → ℝ} (hs : ContDiff ℝ ∞ χ) (hu : ∀ x, χ x ∈ Icc (0:ℝ) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (v : OperatorWall D) (A : ℝ), 0 ≤ A → Costs D χ v A →
      ∀ᵐ x ∂D.surfaceMeasure, χ x = 1 → ‖szegoProjection D v x‖ ≤ K * (A + ‖v‖) := by
  obtain ⟨L,hL,hl⟩ := localized_bound D hd.le hs hu
  let C := ‖oneLp D‖*‖szegoProjection D‖
  have hc : 0 ≤ C := by unfold C;positivity
  have hf : 0 ≤ fieldCost d := by unfold fieldCost;positivity
  refine ⟨1+L*(fieldCost d+C),by positivity,?_⟩
  intro v A ha h
  have hw (x) : (χ^(d-2)) x ∈ Icc (0:ℝ) 1 :=
    ⟨pow_nonneg (hu x).1 _,pow_le_one₀ (hu x).1 (hu x).2⟩
  have hh : Costs D (χ^(d-2)) v A := by
    intro x hx hn
    have he : 0 < d-2 := by omega
    exact h x hx (fun e => hn (by rw [Pi.pow_apply,e,zero_pow he.ne']))
  have hi := hl (szegoProjection D v) _ (mul_nonneg hf ha) (cost_bound D hd.le (hs.pow _) hw v ha hh)
  have h1 : sizeOne D (szegoProjection D v) ≤ C*‖v‖ := by
    unfold C
    rw [mul_assoc]
    exact (sizeOne_bound D _).trans
      (mul_le_mul_of_nonneg_left ((szegoProjection D).le_opNorm v) (norm_nonneg (oneLp D)))
  filter_upwards [hi] with x hx
  intro he
  rw [he,one_pow,one_mul] at hx
  apply hx.trans
  linarith only [ha,norm_nonneg v,mul_le_mul_of_nonneg_left h1 hL,
    show 0 ≤ L*fieldCost d*‖v‖ by positivity,show 0 ≤ L*C*A by positivity]

end KS
end Szego.Geometry
