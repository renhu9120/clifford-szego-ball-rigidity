import SzegoDomain.JointCompact

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Joint
open KS Szego.Model NT Variation
variable {n d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

variable {side : Side} {φ ψ F : Space (n+1) → Cl n} {u : OperatorWall D}

/-- Coordinate values on the two Hardy spaces represented in the same
left matrix trace model. The right coordinate includes the rotation. -/
def extend (s : Side) (D : SmoothDomain (n+1)) (u : OperatorWall D) : W → Cl n :=
  fromLeft s n ∘ cauchyExtension D (coords (n+1)) (szegoProjection D u)

lemma extend_eq (hd : 2 ≤ n+1) (he : Coordinates side D u φ) (h : CliffordPair side D F φ) :
    EqOn (extend side D u) F D.inner := by
  obtain ⟨hu,ht⟩ := h.recovery hd he
  rw [extend,szego_fixed D hu]
  exact ht

theorem extend_jets (s : Side) {v : ℕ → OperatorWall D} (hv : Tendsto v atTop (𝓝 u))
    (k : ℕ) {K : Set W} (hc : IsCompact K) (hs : K ⊆ D.inner) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (extend s D (v i)))
      (iteratedFDeriv ℝ k (extend s D u)) atTop K := by
  refine compact_jets D.isOpen_inner _ ?_ ?_ hv k hc hs
  · intro w y hy
    exact (fromLeft s n).contDiff.contDiffAt.comp _
      (extension_regular D (Nat.succ_pos _) (axes_frame _) (szegoProjection D w) hy).1
  · intro y hy
    exact ⟨(fromLeft s n).comp ((testAt D hy).comp (szegoProjection D)),
      fun w => congrArg (fromLeft s n) (test_project hy w)⟩

lemma coord_sub {v : OperatorWall D} (he : Coordinates side D u φ)
    (hv : Coordinates side D v ψ) : Coordinates side D (u-v) (fun y => φ y - ψ y) := by
  filter_upwards [Lp.coeFn_sub u v,he,hv] with y hy hz ht
  simp only [hy,Pi.sub_apply,hz,ht,Function.comp_apply,map_sub]

def traceError (D : SmoothDomain (n+1)) (φ ψ : W → Cl n) :=
  ∫ y, coefficientPair (φ y - ψ y) (φ y - ψ y) ∂D.surfaceMeasure

def Approx (D : SmoothDomain (n+1)) (φ F : W → Cl n)
    (ψ G : ℕ → W → Cl n) : Prop :=
  Tendsto (fun i => traceError D (ψ i) φ) atTop (𝓝 0) ∧
    ∀ (k : ℕ) (K : Set W), IsCompact K → K ⊆ D.inner →
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (G i))
      (iteratedFDeriv ℝ k F) atTop K

theorem coord_approx (hd : 2 ≤ n+1)
    {ψ G : ℕ → W → Cl n} {v : ℕ → OperatorWall D}
    (he : Coordinates side D u φ) (h : CliffordPair side D F φ)
    (hv : ∀ i, Coordinates side D (v i) (ψ i))
    (hG : ∀ i, CliffordPair side D (G i) (ψ i))
    (ht : Tendsto v atTop (𝓝 u)) :
    Approx D φ F ψ G := by
  constructor
  · have hc : Continuous (cost D) :=
      ((toHilbert D).continuous.norm.pow 2).div_const _
    have hh := (hc.tendsto _).comp (ht.sub (tendsto_const_nhds (x := u)))
    rw [sub_self,show cost D 0 = 0 by simp [cost]] at hh
    exact hh.congr' (Eventually.of_forall fun i => (coord_sub (hv i) he).energy)
  · intro k K hc hs
    have hh := extend_jets side ht k hc hs
    rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
    intro ε hε
    filter_upwards [hh ε hε] with i hi
    intro x hx
    have h₁ : extend side D u =ᶠ[𝓝 x] F :=
      eventually_of_mem (D.isOpen_inner.mem_nhds (hs hx)) fun _ hy => extend_eq hd he h hy
    have h₂ : extend side D (v i) =ᶠ[𝓝 x] G i :=
      eventually_of_mem (D.isOpen_inner.mem_nhds (hs hx)) fun _ hy => extend_eq hd (hv i) (hG i) hy
    rw [← (h₁.iteratedFDeriv ℝ k).eq_of_nhds,← (h₂.iteratedFDeriv ℝ k).eq_of_nhds]
    exact hi _ hx


end Szego.Geometry.Para.Joint
