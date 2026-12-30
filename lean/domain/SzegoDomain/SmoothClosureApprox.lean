import SzegoDomain.SmoothClosureFields

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.SmoothClosure
open KS Szego.Model NT Variation Joint
variable {n d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}
variable {side : Side} {φ ψ F : Space (n+1) → Cl n} {u : OperatorWall D}


lemma approximate_matrices (s : Side) (hd : 2 ≤ n+1) (he : u ∈ H D) :
    ∃ (G : ℕ → W → Cl n) (w : ℕ → OperatorWall D),
      (∀ i, SmoothField s D (G i)) ∧ (∀ i, Coordinates s D (w i) (G i)) ∧
      Tendsto w atTop (𝓝 u) := by
  let k : OperatorWall D := Lp.const 2 D.surfaceMeasure 1
  have hk : (k : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] fun _ => 1 :=
    Lp.coeFn_const _ _ _
  have hu : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y) :=
    hk.mono fun y hy => (show k y = 1 from hy) ▸ isUnit_one
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (weighted_dense D k hu u)
  choose f hf using hv
  let w (i : ℕ) := szegoProjection D (evenWall D (v i))
  have hG (i : ℕ) : ∃ g : W → Cl n, SmoothField s D g ∧ Coordinates s D (w i) g := by
    apply smooth_projected s hd ((evenPart (n+1)).contDiff.comp (f i).property)
    · rw [← hf i]
      filter_upwards [evenWall_ae D (weighted D k (f i)),weighted_ae D k (f i),hk] with y h₁ h₂ h₃
      rw [h₁,h₂,h₃,one_mul,Function.comp_apply]
    · filter_upwards [evenWall_ae D (v i)] with y hy
      rw [hy]
      exact part_mem _
  choose G hs hw using hG
  have hm := (mem_H D u).mp he
  have h := ((szegoProjection D).continuous.tendsto _).comp
    (((evenWall D).continuous.tendsto _).comp ht)
  rw [(evenWall_fixed D _).mpr hm.2,szego_fixed D hm.1] at h
  exact ⟨G,w,hs,hw,h⟩

def traceLp (D : SmoothDomain (n+1)) (φ : W → Cl n) (hm : MemLp φ 2 D.surfaceMeasure) :=
  hm.toLp φ

lemma coordinates_toLp (he : Coordinates side D u φ) (hm : MemLp φ 2 D.surfaceMeasure) :
    (fromLeft side n).compLpL 2 D.surfaceMeasure u = traceLp D φ hm := by
  apply Lp.ext
  filter_upwards [(fromLeft side n).coeFn_compLpL u,he,hm.coeFn_toLp] with y hv hy hw
  rw [hv,hy,Function.comp_apply,from_to]
  exact hw.symm

/-- The same sequence converges in both the Clifford coefficient norm and
the induced operator norm on L². All interior derivatives converge uniformly
on compact sets. -/
theorem approximate (hd : 2 ≤ n+1) (hm : MemLp φ 2 D.surfaceMeasure)
    (hf : CliffordPair side D F φ) :
    ∃ (G : ℕ → W → Cl n) (hg : ∀ i, SmoothField side D (G i)),
      Approx D φ F G G ∧
      Tendsto (fun i => traceLp D (G i) (hg i).mem) atTop (𝓝 (traceLp D φ hm)) := by
  obtain ⟨u,hu⟩ := all_coordinates side hm
  obtain ⟨G,w,hg,hw,ht⟩ := approximate_matrices side hd ((hu.membership hd).mpr ⟨hm,F,hf⟩)
  refine ⟨G,hg,coord_approx hd hu hf hw (fun i => (hg i).pair) ht,?_⟩
  have he := (((fromLeft side n).compLpL 2 D.surfaceMeasure).continuous.tendsto _).comp ht
  rw [coordinates_toLp hu hm] at he
  exact he.congr' (Eventually.of_forall fun i => coordinates_toLp (hw i) (hg i).mem)


end Szego.Geometry.Para.SmoothClosure
