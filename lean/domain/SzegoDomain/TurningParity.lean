import SzegoDomain.TurningIntegral

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

lemma half_exp_flip {z w : ℂ} (hz : Complex.exp z = Complex.exp w)
    (hi : z.im-w.im = 2*Real.pi ∨ z.im-w.im = -(2*Real.pi)) :
    Complex.exp (z/2) = -Complex.exp (w/2) := by
  have hr := congrArg norm hz
  rw [Complex.norm_exp,Complex.norm_exp,Real.exp_eq_exp] at hr
  have hf : Complex.exp (z/2-w/2) = -1 := by
    rcases hi with h|h
    · rw [show z/2-w/2 = (Real.pi:ℂ)*Complex.I by
        apply Complex.ext <;> simp <;> linarith,Complex.exp_pi_mul_I]
    · rw [show z/2-w/2 = -((Real.pi:ℂ)*Complex.I) by
        apply Complex.ext <;> simp <;> linarith,Complex.exp_neg,
        Complex.exp_pi_mul_I,inv_neg,inv_one]
  rw [Complex.exp_sub,div_eq_iff (Complex.exp_ne_zero _),neg_one_mul] at hf
  exact hf

lemma square_no_flip (ht : 0 < T) (f : ℝ → ℂ) (hf : ContinuousOn f (Icc 0 T))
    (hz : f 0 ≠ 0) (hs : ∀ t ∈ Icc 0 T, f t ^ 2 = f 0 ^ 2) :
    f T ≠ -f 0 := by
  intro he
  have h : f 0 ≠ -f 0 := by
    intro h'
    exact hz ((mul_eq_zero.mp (show (2:ℂ) * f 0 = 0 by rw [two_mul,← sub_neg_eq_add,← h',sub_self])).resolve_left (by norm_num))
  let U := ({f 0} : Set ℂ)ᶜ
  let V := ({-f 0} : Set ℂ)ᶜ
  have h₁ : f '' Icc 0 T ⊆ U ∪ V := by
    intro x _
    change x ≠ f 0 ∨ x ≠ -f 0
    exact or_iff_not_imp_left.mpr fun hx => (not_not.mp hx).symm ▸ h
  have h₂ : f '' Icc 0 T ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨⟨s,hs',rfl⟩,hu,hv⟩
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hs s hs')).elim hu hv
  rcases isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_Icc.image _ hf)
    U V isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl h₁ h₂ with h₃|h₃
  · exact h₃ ⟨0,⟨le_rfl,ht.le⟩,rfl⟩ rfl
  · exact h₃ ⟨T,⟨ht.le,le_rfl⟩,rfl⟩ he

lemma tangent_root (h : Orbit Ω γ) (ht : 0 < T) (hp : Function.Periodic γ T)
    (hc : (∫ s in (0:ℝ)..T, curvature Ω (γ s)) = 2*Real.pi ∨
      (∫ s in (0:ℝ)..T, curvature Ω (γ s)) = -(2*Real.pi)) :
    ∃ r : ℝ → ℂ, ContinuousOn r (Icc 0 T) ∧ r T = -r 0 ∧
      ∀ t ∈ Icc 0 T, r t ^ 2 = Complex.I * point.symm (Ω.normal (γ t)) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.le⟩
  have hT : T ∈ Icc 0 T := ⟨ht.le,le_rfl⟩
  obtain ⟨L,hL,he⟩ := compact_log isCompact_Icc h0 ((convex_Icc _ _).starConvex h0)
    ((path_smooth h).continuous_deriv (by simp)).continuousOn (fun _ _ => path_regular h _)
  have hd := ((path_smooth h).of_le (show 1+1 ≤ (∞:ℕ∞ω) by simp)).deriv'.differentiable one_ne_zero
  have hh := angle_integral ht (L := L) (g := deriv (path γ)) (w := deriv (deriv (path γ)))
    (c := fun _ => 1) hL (fun t ht' => by rw [one_smul];exact he _ (Ioo_subset_Icc_self ht'))
    (fun _ _ => differentiableAt_const _) (fun t _ => (hd _).hasDerivAt)
    (fun t _ => angular_curvature h t) ((continuous_curvature h).intervalIntegrable _ _)
  have hw : Complex.exp (L T) = Complex.exp (L 0) := by
    simp only [he _ hT,he _ h0,path_deriv h,show γ T = γ 0 by simpa using hp 0]
  rw [hh] at hc
  refine ⟨fun s => Complex.exp (L s/2),Complex.continuous_exp.comp_continuousOn
    (hL.div_const _),half_exp_flip hw hc,fun s hs => ?_⟩
  rw [sq,← Complex.exp_add,add_halves,he s hs,path_deriv h]


end Szego.Geometry.Para.Plane.Turning
