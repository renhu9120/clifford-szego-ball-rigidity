import SzegoDomain.ParaTransfer

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

abbrev Data (n : ℕ) := {f : Space (n+1) → Cl n // ContDiff ℝ ∞ f}

def asData (φ : Data n) : SmoothData (n+1) :=
  ⟨encode n ∘ φ.val,(encode n).contDiff.comp φ.property⟩

lemma asData_even (D : SmoothDomain (n+1)) (φ : Data n) :
    evenDatum D (asData φ) := fun y _ => represent_even (φ.val y)

def fromData (φ : SmoothData (n+1)) : Data n :=
  ⟨decode n ∘ φ.val,(decode n).contDiff.comp φ.property⟩

lemma data_same (D : SmoothDomain (n+1)) (k : OperatorWall D) {φ : SmoothData (n+1)}
    (he : evenDatum D φ) : weighted D k (asData (fromData φ)) = weighted D k φ := by
  apply Lp.ext
  filter_upwards [weighted_ae D k (asData (fromData φ)),weighted_ae D k φ,D.ae_mem_boundary]
    with y hy hz ht
  rw [hy,hz,show (asData (fromData φ)).val y = evenPart _ (φ.val y) from encode_decode _,
    part_fixed (he _ ht)]

lemma encode_of_mem {u : Ops (n+1)} (hu : u ∈ evenAlg (n+1)) :
    encode n (decode n u) = u := (encode_decode _).trans (part_fixed hu)

lemma projected_field_even (D : SmoothDomain d) (hd : 0 < d) {u : OperatorWall D}
    (he : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg d) {x : V} (hx : x ∈ D.inner) :
    hardyField D (coords d) (projected D u) x ∈ evenAlg d := by
  rw [projected_value D hx]
  refine even_integral (inner_integrable D _ _) ?_
  filter_upwards [trace_even D hd hx,he] with y hk hy
  exact (evenAlg d).mul_mem (even_transpose hk) hy

lemma weighted_even (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    {φ : SmoothData d} (he : evenDatum D φ) :
    ∀ᵐ y ∂D.surfaceMeasure, weighted D (szegoTrace D ha).val φ y ∈ evenAlg d := by
  filter_upwards [weighted_ae D (szegoTrace D ha).val φ,trace_even D hd ha,
    D.ae_mem_boundary] with y hy hz ht
  rw [hy]
  exact (evenAlg d).mul_mem hz (he _ ht)

lemma boundaryTurn_even (D : SmoothDomain d) (j : Fin d) {u : OperatorWall D}
    (he : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg d) :
    ∀ᵐ y ∂D.surfaceMeasure, boundaryTurn D j u y ∈ evenAlg d := by
  filter_upwards [boundaryTurn_ae D j u,he] with y hy hz
  rw [hy]
  exact (evenAlg d).mul_mem (even_transpose hz) (even_transpose (paravector_even _ _))

lemma right_field_even (D : SmoothDomain d) (j : Fin d) {u : OperatorWall D}
    (he : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg d) {x : V} (hx : x ∈ D.inner) :
    rightField D j (rightProjection D j u) x ∈ evenAlg d := by
  have h : ∀ᵐ y ∂D.surfaceMeasure, turn D j u y ∈ evenAlg d := by
    filter_upwards [turn_ae D j u,he] with y hy hz
    rw [hy]
    exact rotate_even j hz
  rw [rightField,rightProjection,turn_twice]
  exact rotate_even j (projected_field_even D (Nat.zero_lt_of_lt j.isLt) h hx)

def leftBoundary (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  decode n ∘ (szegoTrace D ha).val

def rightBoundary (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  decode n ∘ rightBoundaryKernel D 0 ha

def kernel (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  decode n ∘ szegoKernel D ha

def leftInput (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (φ : Data n) :=
  decode n ∘ firstNumerator D ha (asData φ)

def rightInput (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (φ : Data n) :=
  decode n ∘ rightNumerator D 0 ha (asData φ)

lemma encode_left (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (φ : Data n)
    {x : W} (hx : x ∈ D.inner) :
    encode n (leftInput D ha φ x) = firstNumerator D ha (asData φ) x :=
  encode_of_mem (projected_field_even D (Nat.succ_pos _)
    (weighted_even D (Nat.succ_pos _) ha (asData_even D φ)) hx)

lemma encode_right (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (φ : Data n)
    {x : W} (hx : x ∈ D.inner) :
    encode n (rightInput D ha φ x) = rightNumerator D 0 ha (asData φ) x :=
  encode_of_mem (right_field_even D 0 (boundaryTurn_even D 0
    (weighted_even D (Nat.succ_pos _) ha (asData_even D φ))) hx)

lemma encode_kernel (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner)
    {x : W} (hx : x ∈ D.inner) : encode n (kernel D ha x) = szegoKernel D ha x :=
  encode_of_mem (kernel_even D (Nat.succ_pos _) ha hx)

end Para
end Szego.Geometry
