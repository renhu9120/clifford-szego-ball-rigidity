import SzegoDomain.TurningVelocity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

lemma edge_scale (ht : t ∈ Ioo 0 T) :
    DifferentiableAt ℝ (fun s => (T-s)⁻¹*s⁻¹) t :=
  ((differentiableAt_const _).sub differentiableAt_id).inv (sub_ne_zero.mpr ht.2.ne') |>.mul
    (differentiableAt_id.inv ht.1.ne')

/-- The logarithm has the same increment around both routes from (0,0)
to (T,T). The two outer edges have identical angular derivatives. -/
theorem turning_identity (hg : ContDiff ℝ ∞ g) (ht : 0 < T) (h : Function.Periodic g T)
    (hi : InjOn g (Ico 0 T)) (hd : ∀ t, deriv g t ≠ 0)
    {C H : ℝ → ℝ}
    (hc : ∀ t ∈ Ioo 0 T, (deriv (deriv g) t / deriv g t).im = C t)
    (hh : ∀ t ∈ Ioo 0 T, (deriv g t / (g t-g 0)).im = H t)
    (ic : IntervalIntegrable C volume 0 T) (ih : IntervalIntegrable H volume 0 T) :
    (∫ s in (0:ℝ)..T, C s) = 2 * (∫ s in (0:ℝ)..T, H s) := by
  obtain ⟨L,hL,he⟩ := chord_log hg ht h hi hd
  have diag (t : ℝ) (h₁ : t ∈ Icc 0 T) : (t,t) ∈ triangle T := ⟨⟨h₁,h₁⟩,(le_rfl : t ≤ t)⟩
  have hdg : Differentiable ℝ (deriv g) := ((hg.of_le (show 1+1 ≤ (∞:ℕ∞ω) by simp)).deriv').differentiable one_ne_zero
  have h₁ := angle_integral ht (L := fun t => L (t,t)) (g := deriv g) (w := deriv (deriv g))
    (c := fun _ => T⁻¹)
    (hL.comp (continuous_id.prodMk continuous_id).continuousOn (fun _ ht => diag _ ht))
    (fun _ ht' => (he _ (diag _ (Ioo_subset_Icc_self ht'))).trans (chord_diag ht g _))
    (fun _ _ => differentiableAt_const _) (fun _ _ => (hdg _).hasDerivAt) hc ic
  have ve (s : ℝ) (_ : s ∈ Ioo 0 T) :
      HasDerivAt (fun t => g t-g 0) (deriv g s) s :=
    ((hg.differentiable (by simp) _).hasDerivAt).sub_const _
  have first (s : ℝ) (hx : s ∈ Icc 0 T) : (0,s) ∈ triangle T :=
    ⟨⟨⟨le_rfl,ht.le⟩,hx⟩,hx.1⟩
  have last (s : ℝ) (hx : s ∈ Icc 0 T) : (s,T) ∈ triangle T :=
    ⟨⟨hx,⟨ht.le,le_rfl⟩⟩,hx.2⟩
  have h₂ := angle_integral ht (L := fun t => L (0,t)) (g := fun t => g t-g 0)
    (w := deriv g) (c := fun s => (T-s)⁻¹*s⁻¹)
    (hL.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id).continuousOn
      (fun _ hs => first _ hs))
    (fun _ hs => (he _ (first _ (Ioo_subset_Icc_self hs))).trans (chord_edge ht h hs).1)
    (fun _ hs => edge_scale hs) ve hh ih
  have h₃ := angle_integral ht (L := fun t => L (t,T)) (g := fun t => g t-g 0)
    (w := deriv g) (c := fun s => -((T-s)⁻¹*s⁻¹))
    (hL.comp (continuous_id.prodMk (continuous_const (y := T))).continuousOn
      (fun _ hs => last _ hs))
    (fun _ hs => (he _ (last _ (Ioo_subset_Icc_self hs))).trans (chord_edge ht h hs).2)
    (fun _ hs => (edge_scale hs).neg) ve hh ih
  linarith


end Szego.Geometry.Para.Plane.Turning
