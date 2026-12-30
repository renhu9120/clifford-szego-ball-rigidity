import SzegoDomain.AffineReversion

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Affine
open KS NT Covariance Szego.Model
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {a x : Space (n+1)}
variable {A B F φ : Space (n+1) → Cl n} {side : Side}


lemma LeftSystem.smooth (hn : 0 < n) (h : LeftSystem D A) (hx : x ∈ D.inner) :
    ContDiffAt ℝ ∞ A x := by
  by_cases hs : n = 1
  · subst n
    have he (y) (hy : y ∈ D.inner) : equation .right A y := by
      change rightD (axes 2) (gen 1) A y = 0
      rw [rightD,Fin.sum_univ_succ,Fin.sum_univ_one,gen_zero,gen_succ,mul_one,
        (h y hy).2,mul_assoc,gen_sq,mul_neg_one,add_neg_cancel]
    exact local_smooth hn (fun _ hy => (h _ hy).1.1.of_le (by norm_num)) he hx
  have hn' : 1 < n := by omega
  obtain ⟨r,hr,hc⟩ := Metric.mem_nhds_iff.mp (D.isOpen_inner.mem_nhds hx)
  let P := Half.roundDomain x r hr
  have hi : P.inner = ball x r := Half.round_inner _ hr
  have hP : LeftSystem P A := fun _ hy => h _ (hc (hi ▸ hy))
  have hconn : IsPreconnected P.inner := by rw [hi];exact isPreconnected_ball
  obtain ⟨b,c,he⟩ := ((left_criterion hn).mpr hP).affine hn' hconn
  have hu : ContDiffAt ℝ ∞ (fun y => b + c * regPara n y) x :=
    contDiffAt_const.add (contDiffAt_const.mul (regPara n).contDiff.contDiffAt)
  refine hu.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hr] with y hy
  rw [he _ (hi.symm ▸ hy),regPara_eq]

lemma RightSystem.smooth (hn : 0 < n) (h : RightSystem D B) (hx : x ∈ D.inner) :
    ContDiffAt ℝ ∞ B x := by
  have hv := (systems_turn.mp h).smooth hn hx
  have hw := (rev n).contDiff.contDiffAt.comp x hv
  rwa [rev_comp] at hw

theorem multiplier_criterion (hn : 0 < n) (D : SmoothDomain (n+1)) (A B : W → Cl n) :
    (LeftProducts D A ↔ LeftSystem D A) ∧
    (RightProducts D B ↔ RightSystem D B) ∧
    (1 < n → IsPreconnected D.inner →
      (LeftProducts D A ↔ LeftForm D A) ∧ (RightProducts D B ↔ RightForm D B)) :=
  ⟨left_criterion hn,right_criterion hn,fun h h' =>
    ⟨left_affine_iff h h',right_affine_iff h h'⟩⟩


end Szego.Geometry.Para.Affine
