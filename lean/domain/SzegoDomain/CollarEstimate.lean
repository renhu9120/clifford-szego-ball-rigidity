import SzegoDomain.NormalCancellation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}

lemma rises {f : V → ℝ} {v : V} (hf : DifferentiableAt ℝ f x) (hp : 0 < pd v f x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f x < f (x+t • v) := by
  have he : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hi : HasFDerivAt f (fderiv ℝ f x) (x+(0:ℝ) • v) := by simpa using hf.hasFDerivAt
  have hl := (hi.comp_hasDerivAt (f := fun t : ℝ => x+t • v) 0 he).tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin,hl.eventually (lt_mem_nhds hp)] with t ht hh
  have ht' : 0 < t := ht
  simp only [Function.comp_apply,zero_add,zero_smul,add_zero,smul_eq_mul,mem_Ioi] at hh
  exact sub_pos.mp (pos_of_mul_pos_right hh (by positivity))

lemma collar_max (s : Collar D) {f : V → ℝ} (hc : ContinuousOn f (closure D.inner))
    (hz : ∀ x ∈ D.boundary, f x = 0)
    (hp : ∀ x ∈ D.inner, |D.ρ x| ≤ s.radius →
      DifferentiableAt ℝ f x ∧ 0 < pd (s.flow x) f x)
    (hx : x ∈ closure D.inner) (hs : |D.ρ x| ≤ s.radius) :
    f x ≤ 0 := by
  let S := closure D.inner ∩ {y | |D.ρ y| ≤ s.radius}
  have hS : IsCompact S := D.isCompact_closure_inner.inter_right
    (isClosed_le D.continuous.abs continuous_const)
  have h : x ∈ S := ⟨hx,hs⟩
  obtain ⟨y,hy,hm⟩ := hS.exists_isMaxOn ⟨x,h⟩ (hc.mono inter_subset_left)
  by_cases hi : y ∈ D.inner
  · obtain ⟨hd,hg⟩ := hp y hi hy.2
    have ht : Tendsto (fun t : ℝ => y+t • s.flow y) (𝓝[>] 0) (𝓝 y) := by
      have hcont : Continuous (fun t : ℝ => y+t • s.flow y) := by fun_prop
      simpa using (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have hρ : 0 < pd (s.flow y) D.ρ y := by rw [pd,s.flow_one hy.2];exact one_pos
    obtain ⟨t,h1,h2,h3⟩ := ((rises hd hg).and ((rises (D.differentiable y) hρ).and
      (ht.eventually (D.isOpen_inner.mem_nhds hi)))).exists
    have hh : y+t • s.flow y ∈ S := by
      refine ⟨subset_closure h3,?_⟩
      change |D.ρ _| ≤ s.radius
      rw [abs_of_neg (show D.ρ _ < 0 from h3)]
      exact (neg_le_neg h2.le).trans ((neg_le_abs _).trans hy.2)
    exact False.elim (not_lt.mpr (hm hh) h1)
  · have hb : y ∈ D.boundary := by
      rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hy.1,hi⟩
    exact (hm h).trans_eq (hz _ hb)

theorem collar_bound (s : Collar D) (hf : SmoothTest D F) (hz : ∀ y ∈ D.boundary, F y = 0)
    {A : ℝ} (ha : 0 ≤ A) (he : ∀ y ∈ D.inner, |D.ρ y| ≤ s.radius →
      ‖pd (s.flow y) F y‖ ≤ |D.ρ y|^m*A)
    (hx : x ∈ D.inner) (hs : |D.ρ x| ≤ s.radius) :
    ‖F x‖ ≤ (A+1)*|D.ρ x|^(m+1) := by
  obtain ⟨L,hL,hxL⟩ := exists_dual_vector' ℝ (F x)
  let φ := fun y => L (F y) - (A+1)*(-D.ρ y)^(m+1)
  have hc : ContinuousOn φ (closure D.inner) :=
    (L.continuous.comp_continuousOn (ContDiffOn.continuousOn hf)).sub
      (continuous_const.mul (D.continuous.neg.pow _)).continuousOn
  have h0 (y) (hy : y ∈ D.boundary) : φ y = 0 := by
    simp [φ,hz y hy,show D.ρ y = 0 from hy]
  have h1 (y) (hy : y ∈ D.inner) (ht : |D.ρ y| ≤ s.radius) :
      DifferentiableAt ℝ φ y ∧ 0 < pd (s.flow y) φ y := by
    have hd := (L.hasFDerivAt.comp y ((hf.reg hy).differentiableAt (by simp)).hasFDerivAt).fun_sub
      ((((D.differentiable y).hasFDerivAt.neg).pow (m+1)).const_mul (A+1))
    have he' : fderiv ℝ φ y = _ := hd.fderiv
    refine ⟨hd.differentiableAt,?_⟩
    have hh := (L.le_opNorm (pd (s.flow y) F y))
    rw [hL,one_mul,Real.norm_eq_abs,abs_le] at hh
    have hy' := show D.ρ y < 0 from hy
    have hu := he y hy ht
    rw [abs_of_neg hy'] at hu
    have hlow := (neg_le_neg hu).trans hh.1
    unfold pd at hlow
    rw [pd,he']
    simp only [sub_apply,ContinuousLinearMap.comp_apply,smul_apply,neg_apply,smul_eq_mul,
      s.flow_one ht,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_succ,Pi.neg_apply]
    have hpos := pow_pos (neg_pos.mpr hy') m
    have hbig : 0 ≤ (A+1)*(-D.ρ y)^m*m := by positivity
    nlinarith
  have h2 := collar_max s hc h0 h1 (subset_closure hx) hs
  unfold φ at h2
  rw [hxL] at h2
  rw [abs_of_neg (show D.ρ x < 0 from hx)]
  exact sub_nonpos.mp h2

end KS
end Szego.Geometry
