import SzegoDomain.UnequalAxes

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Joint
open KS Szego.Model NT Variation
variable {n d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

lemma even_left {A : Ops d} (h : A ∈ evenAlg d) (B : Ops d) :
    evenPart d (A * B) = A * evenPart d B := by
  refine Algebra.adjoin_induction (p := fun w _ => ∀ b, evenPart d (w*b) = w * evenPart d b)
    ?_ ?_ ?_ ?_ h B
  · intro w hw B
    obtain ⟨u,v,rfl⟩ := hw
    exact part_intertwines u v B
  · intro r B
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
      smul_mul_assoc,one_mul]
  · intro u v _ _ hu hv B
    rw [add_mul,map_add,hu,hv,add_mul]
  · intro u v _ _ hu hv B
    rw [mul_assoc,hu,hv,mul_assoc]

def input (D : SmoothDomain (n+1)) (ha : a ∈ D.inner) (φ : Data n) : OperatorWall D :=
  weighted D (szegoTrace D ha).val (asData φ)

lemma even_weight (ha : a ∈ D.inner) (φ : SmoothData (n+1)) :
    evenWall D (weighted D (szegoTrace D ha).val φ) = input D ha (fromData φ) := by
  apply Lp.ext
  filter_upwards [evenWall_ae D (weighted D (szegoTrace D ha).val φ),
    weighted_ae D (szegoTrace D ha).val φ,
    weighted_ae D (szegoTrace D ha).val (asData (fromData φ)),
    trace_even D (Nat.succ_pos _) ha] with y hy hz hv hf
  unfold input
  rw [hy,hz,hv,even_left hf]
  simp only [asData,fromData,Function.comp_apply,encode_decode]

theorem approximate_even (ha : a ∈ D.inner)
    (hunit : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (leftBoundary D ha y))
    {u : OperatorWall D} (he : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1)) :
    ∃ φ : ℕ → Data n, Tendsto (fun j => input D ha (φ j)) atTop (𝓝 u) := by
  have h : ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y) := by
    filter_upwards [hunit,trace_even D (Nat.succ_pos _) ha] with y hy hz
    rw [← encode_of_mem (n := n) hz]
    exact (encode_unit_iff _).mpr hy
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp
    (weighted_dense D (szegoTrace D ha).val h u)
  choose ψ hψ using hv
  have hm := ((evenWall D).continuous.tendsto _).comp ht
  rw [(evenWall_fixed _ _).mpr he] at hm
  refine ⟨fun j => fromData (ψ j),hm.congr' (Eventually.of_forall fun j => ?_)⟩
  rw [Function.comp_apply,← hψ j,even_weight]


end Szego.Geometry.Para.Joint
