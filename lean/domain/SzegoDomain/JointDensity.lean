import SzegoDomain.JointHardy

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Joint
open KS Szego.Model NT Variation
variable {n d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

def leftTrace (D : SmoothDomain (n+1)) (ha : a ∈ D.inner) (φ : Data n) :=
  decode n ∘ szegoProjection D (input D ha φ)

def rightTrace (D : SmoothDomain (n+1)) (ha : a ∈ D.inner) (φ : Data n) :=
  decode n ∘ rightProjection D 0 (boundaryTurn D 0 (input D ha φ))

lemma projected_pair (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : Data n) {r : ℝ} (hr : 1 < r) :
    HardyProjection .left D r (fun y => leftBoundary D ha y * φ.val y)
      (leftTrace D ha φ) (leftInput D ha φ) ∧
    HardyProjection .right D r (fun y => conjugate (φ.val y) * rightBoundary D ha y)
      (rightTrace D ha φ) (rightInput D ha φ) := by
  have h := nt_numerators hd ha hr (includeSmooth D φ)
  rw [smooth_left_eq,smooth_right_eq,smooth_weight_eq] at h
  exact h

lemma left_coord (ha : a ∈ D.inner) (φ : Data n) :
    Coordinates .left D (jointMap D (input D ha φ)).1 (leftTrace D ha φ) := by
  have hu := weighted_even D (Nat.succ_pos _) ha (asData_even D φ)
  filter_upwards [projected_even D (Nat.succ_pos _) hu] with y hy
  exact (encode_of_mem (n := n) hy).symm

lemma right_coord (ha : a ∈ D.inner) (φ : Data n) :
    Coordinates .right D (jointMap D (input D ha φ)).2 (rightTrace D ha φ) := by
  have hu := weighted_even D (Nat.succ_pos _) ha (asData_even D φ)
  let u := rightProjection D 0 (boundaryTurn D 0 (input D ha φ))
  have he : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1) :=
    right_projected_even D 0 (boundaryTurn_even D 0 hu)
  have hh : (jointMap D (input D ha φ)).2 = turn D 0 u := by
    unfold u rightProjection boundaryTurn
    rw [turn_twice,turn_twice]
    rfl
  rw [hh]
  refine (turn_ae D 0 u).trans ?_
  filter_upwards [he] with y hy
  exact congrArg (rotate 0) (encode_of_mem (n := n) hy).symm

/-- Lemma dense for the actual Clifford-valued projection numerators. Both
traces use the same smooth datum at each stage. The trace error is the
square of the coefficient L² norm. The Fréchet derivatives converge
uniformly on every compact subset at every order. -/
theorem dense (hd : 2 ≤ n+1) (ha : a ∈ D.inner)
    (hunit : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (leftBoundary D ha y))
    {f g h k : W → Cl n} (hf : MemLp f 2 D.surfaceMeasure) (hg : MemLp g 2 D.surfaceMeasure)
    (hh : CliffordPair .left D h f) (hk : CliffordPair .right D k g) :
    ∃ φ : ℕ → Data n,
      Approx D f h (fun j => leftTrace D ha (φ j)) (fun j => leftInput D ha (φ j)) ∧
      Approx D g k (fun j => rightTrace D ha (φ j)) (fun j => rightInput D ha (φ j)) := by
  obtain ⟨u,hu⟩ := all_coordinates .left hf
  obtain ⟨v,hv⟩ := all_coordinates .right hg
  obtain ⟨φ,hφ⟩ := joint_dense ha hunit ((hu.membership hd).mpr ⟨hf,h,hh⟩)
    ((hv.membership hd).mpr ⟨hg,k,hk⟩)
  rw [nhds_prod_eq] at hφ
  have hp (j : ℕ) := projected_pair hd ha (φ j) (by norm_num : (1:ℝ) < 2)
  exact ⟨φ,coord_approx hd hu hh (fun j => left_coord ha (φ j))
    (fun j => (hp j).1.2.2.1.to_pair (by norm_num)) hφ.fst,
    coord_approx hd hv hk (fun j => right_coord ha (φ j))
    (fun j => (hp j).2.2.2.1.to_pair (by norm_num)) hφ.snd⟩


end Szego.Geometry.Para.Joint
