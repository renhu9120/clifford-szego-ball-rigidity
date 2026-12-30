import SzegoDomain.LocalDomainGluing

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.LocalDomain
open KS Para.Covariance
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {U S W : Set (Space d)} {x y p : Space d}
variable {ρ f g : Space d → ℝ}


/-- Every nonempty bounded open set with regular local smooth defining
functions has a globally smooth defining function whose sublevel set
at height one is compact. -/
theorem realization (ho : IsOpen U) (hb : Bornology.IsBounded U) (hn : U.Nonempty)
    (hl : LocalBoundary U) : ∃ D : SmoothDomain d, D.inner = U := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨r,hr⟩ := hb.closure.subset_ball (0:V)
  have hp : 0 < r := (dist_nonneg (x := a) (y := 0)).trans_lt (hr (subset_closure ha))
  let χ : ContDiffBump (0:V) := ⟨r,r+1,hp,lt_add_one _⟩
  let K := closedBall (0:V) χ.rOut
  have hk : IsCompact K := isCompact_closedBall _ _
  have hu : closure U ⊆ K :=
    hr.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall χ.rIn_lt_rOut.le))
  obtain ⟨f,hf⟩ := compact_fit ho hl hk
  let ρ (x : V) := f x + 2*(1-χ x)
  have hρ : ContDiff ℝ ∞ ρ :=
    hf.smooth.add (contDiff_const.mul (contDiff_const.sub χ.contDiff))
  have he (x) (hx : x ∈ closure U) : ρ =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_ball.mem_nhds (hr hx)] with y hy
    simp only [ρ,χ.one_of_mem_closedBall (ball_subset_closedBall hy),sub_self,mul_zero,add_zero]
  have hneg (x) (hx : x ∈ U) : ρ x < 0 := by
    rw [(he _ (subset_closure hx)).self_of_nhds]
    exact hf.negative _ (hu (subset_closure hx)) hx
  have hpos (x) (hx : x ∉ U) : 0 ≤ ρ x :=
    add_nonneg (hf.outside _ hx) (mul_nonneg (by norm_num) (sub_nonneg.mpr χ.le_one))
  have high (x) (hx : x ∉ K) : 1 < ρ x := by
    have hw : x ∉ U := fun hy => hx (hu (subset_closure hy))
    have hz : χ x = 0 := χ.zero_of_le_dist (le_of_not_ge (fun h => hx (mem_closedBall.mpr h)))
    rw [show ρ x = f x + 2*(1-χ x) from rfl,hz]
    linarith [hf.outside _ hw]
  have hlow : IsCompact {x | ρ x ≤ 1} :=
    hk.of_isClosed_subset (isClosed_le hρ.continuous continuous_const)
      (fun x hx => by_contradiction (fun hh => (high x hh).not_ge hx))
  have hg (x) (hx : ρ x = 0) : gradient ρ x ≠ 0 := by
    have hxk : x ∈ K := by_contradiction fun h => (high x h).not_ge (hx.trans_le zero_le_one)
    have hux : x ∉ U := fun hy => (hneg _ hy).ne hx
    have hcx : x ∈ closure U := by
      by_contra hh
      have ht : 0 < ρ x := add_pos_of_pos_of_nonneg (hf.positive _ hxk hh)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr χ.le_one))
      exact ht.ne' hx
    have hw : x ∈ frontier U := by rw [ho.frontier_eq];exact ⟨hcx,hux⟩
    unfold gradient
    rw [(he _ hcx).fderiv_eq]
    exact hf.normal x hxk hw
  refine ⟨⟨ρ,hρ,hlow,hg,⟨a,hneg a ha⟩⟩,?_⟩
  ext x
  change ρ x < 0 ↔ x ∈ U
  exact ⟨fun hh => by_contradiction fun hy => (hpos x hy).not_gt hh,hneg x⟩

theorem characterization (U : Set V) :
    (∃ D : SmoothDomain d, D.inner = U) ↔
      IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧ LocalBoundary U := by
  constructor
  · rintro ⟨D,rfl⟩
    refine ⟨D.isOpen_inner,D.isCompact_closure_inner.isBounded.subset subset_closure,
      D.exists_neg,fun p hp => ?_⟩
    rw [D.frontier_inner] at hp
    exact ⟨univ,D.ρ,isOpen_univ,mem_univ _,D.contDiff.contDiffOn,hp,
      D.gradient_ne_zero _ hp,fun _ _ => Iff.rfl⟩
  · rintro ⟨ho,hb,hn,hl⟩
    exact realization ho hb hn hl


end Szego.Geometry.LocalDomain
