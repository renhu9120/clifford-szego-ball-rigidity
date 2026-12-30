import SzegoDomain.EulerJet

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Euler

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F G : E → A} {x a b : E} {R : E →L[ℝ] A} {β : ℝ}

lemma pd_smooth (hf : ContDiffAt ℝ ∞ F a) (v : E) :
    ContDiffAt ℝ ∞ (pd v F) a := (hf.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))).clm_apply
      (contDiffAt_const (c := v))

lemma jet_pd (hf : ContDiffAt ℝ ∞ F a) (v : E) (k : ℕ) (w : Fin k → E) :
    iteratedFDeriv ℝ k (pd v F) a w = iteratedFDeriv ℝ (k+1) F a (Fin.snoc w v) := by
  let L := ContinuousLinearMap.apply ℝ A v
  have he : pd v F = L ∘ fderiv ℝ F := rfl
  rw [he,L.iteratedFDeriv_comp_left (hf.fderiv_right (by simp : ∞+1 ≤ (∞:ℕ∞ω))) (by simp),
    iteratedFDeriv_succ_apply_right,Fin.init_snoc,Fin.snoc_last]
  rfl

lemma jet_pd_zero (hf : ContDiffAt ℝ ∞ F a) {k : ℕ} (he : iteratedFDeriv ℝ (k+1) F a = 0)
    (v : E) : iteratedFDeriv ℝ k (pd v F) a = 0 := by
  ext w
  rw [jet_pd hf,he]
  rfl

theorem Equation.jet (he : Equation a b R β F G) (hr : R b = 1) (hp : 0 < β)
    (hf : ContDiffAt ℝ ∞ F a) (hg : ContDiffAt ℝ ∞ G a)
    (k : ℕ) (hz : iteratedFDeriv ℝ k G a = 0) : iteratedFDeriv ℝ k F a = 0 := by
  induction k generalizing F G β with
  | zero =>
    have h0 : G a = 0 := by
      rw [← iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := G) (x := a) (fun _ => (0:E)),hz]
      rfl
    have hi := Eventually.self_of_nhds he
    rw [sub_self,map_zero,map_zero,zero_mul,h0,add_zero,zero_add] at hi
    ext w
    rw [iteratedFDeriv_zero_apply,(smul_eq_zero.mp hi).resolve_left hp.ne']
    rfl
  | succ k ih =>
    have hF := hf.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
    have hG := hg.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
    have hb := ih (he.axis hF hG hr) hp (pd_smooth hf b) (pd_smooth hg b)
      (jet_pd_zero hg hz b)
    have h1 (v : E) : iteratedFDeriv ℝ k (pd v F) a = 0 := by
      let L := ContinuousLinearMap.mul ℝ A (R v)
      have hl : ContDiffAt ℝ ∞ (L ∘ pd b F) a :=
        L.contDiff.contDiffAt.comp a (pd_smooth hf b)
      apply ih (he.diff hF hG v) (by positivity) (pd_smooth hf v) (hl.add (pd_smooth hg v))
      change iteratedFDeriv ℝ k ((L ∘ pd b F) + pd v G) a = 0
      rw [iteratedFDeriv_add_apply (hl.of_le (by simp)) ((pd_smooth hg v).of_le (by simp)),
        L.iteratedFDeriv_comp_left (pd_smooth hf b) (by simp),hb,jet_pd_zero hg hz v,add_zero]
      ext w
      exact map_zero L
    ext w
    have e := jet_pd hf (w (Fin.last k)) k (Fin.init w)
    rw [Fin.snoc_init_self,h1] at e
    exact e.symm

lemma analytic_zero [CompleteSpace A] (hf : AnalyticAt ℝ F a)
    (hz : ∀ k, iteratedFDeriv ℝ k F a = 0) : F =ᶠ[𝓝 a] fun _ => 0 := by
  obtain ⟨p,r,hp⟩ := hf
  filter_upwards [Metric.eball_mem_nhds a hp.r_pos] with y hy
  have he (k) : p k (fun _ => y-a) = 0 := by
    have h := hp.factorial_smul (y-a) k
    rw [hz k] at h
    change k.factorial • (p k (fun _ => y-a)) = 0 at h
    rw [← Nat.cast_smul_eq_nsmul ℝ] at h
    exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast (Nat.factorial_ne_zero k))
  have hs := hp.hasSum_sub hy
  simp_rw [he] at hs
  exact hs.unique hasSum_zero

theorem Equation.rigid [CompleteSpace A] (hr : R b = 1) (hp : 0 < β)
    (he : Equation a b R β F (fun _ => 0)) {U : Set E} (hu : IsPreconnected U)
    (ha : a ∈ U) (hf : AnalyticOnNhd ℝ F U) : EqOn F (fun _ => 0) U := by
  refine hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hu ha
    (analytic_zero (hf a ha) (fun k => he.jet hr hp (hf a ha).contDiffAt contDiffAt_const k ?_))
  cases k with
  | zero => ext;rw [iteratedFDeriv_zero_apply];rfl
  | succ k => rw [iteratedFDeriv_const_of_ne (by omega)];rfl

end Szego.Geometry.Euler
