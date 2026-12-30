import SzegoDomain.ScalarTests

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- The concrete even subalgebra of the real regular matrix representation. -/
def evenAlg (d : ℕ) : Subalgebra ℝ (Ops d) :=
  Algebra.adjoin ℝ {w | ∃ u v : Space d, w = coords d u * coords d v}

lemma even_product (u v : V) : coords d u * coords d v ∈ evenAlg d :=
  Algebra.subset_adjoin ⟨u,v,rfl⟩

def evenVectors (d : ℕ) : Submodule ℝ (Coeff d) :=
  (evenAlg d).toSubmodule.comap (assemble d).toLinearMap

def evenPart (d : ℕ) : Ops d →L[ℝ] Ops d :=
  (assemble d).comp ((evenVectors d).starProjection.comp (flatten d))

lemma flat_even (u : Ops d) :
    flatten d (evenPart d u) = (evenVectors d).starProjection (flatten d u) :=
  flatten_assemble _

lemma part_mem (u : Ops d) : evenPart d u ∈ evenAlg d :=
  (evenVectors d).starProjection_apply_mem (flatten d u)

lemma even_flat {u : Ops d} (hu : u ∈ evenAlg d) : flatten d u ∈ evenVectors d := by
  change assemble d (flatten d u) ∈ evenAlg d
  rwa [assemble_flatten]

lemma part_fixed {u : Ops d} (hu : u ∈ evenAlg d) : evenPart d u = u := by
  change assemble d ((evenVectors d).starProjection (flatten d u)) = _
  rw [Submodule.starProjection_eq_self_iff.mpr (even_flat hu),assemble_flatten]

lemma part_self (u v : Ops d) :
    ⟪flatten d (evenPart d u),flatten d v⟫ = ⟪flatten d u,flatten d (evenPart d v)⟫ := by
  rw [flat_even,flat_even,Submodule.inner_starProjection_left_eq_right]

lemma left_adjoint (w u v : Ops d) :
    ⟪flatten d (w * u),flatten d v⟫ = ⟪flatten d u,flatten d (Model.trans d w * v)⟫ := by
  rw [frobenius,frobenius,transpose_mul,mul_assoc]

lemma transpose_coord (u : V) : Model.trans d (coords d u) = coords d u :=
  rev_position (axes_pairing d) u

/-- Left multiplication by an even generator reduces the even subspace. -/
theorem part_intertwines (u v : V) (B : Ops d) :
    evenPart d (coords d u * coords d v * B) =
      coords d u * coords d v * evenPart d B := by
  let w := coords d u * coords d v
  have hw := even_product u v
  have ht : Model.trans d w ∈ evenAlg d := by
    unfold w
    rw [transpose_mul,transpose_coord,transpose_coord]
    exact even_product v u
  have he : (evenVectors d).starProjection (flatten d (w*B)) =
      flatten d (w * evenPart d B) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (even_flat ((evenAlg d).mul_mem hw (part_mem B)))
    intro z hz
    have hm : assemble d z ∈ evenAlg d := hz
    have h := Submodule.starProjection_inner_eq_zero (K := evenVectors d)
      (flatten d B) _ (even_flat ((evenAlg d).mul_mem ht hm))
    rw [← flat_even,inner_sub_left,← left_adjoint,← left_adjoint,flatten_assemble] at h
    rwa [inner_sub_left]
  change assemble d ((evenVectors d).starProjection (flatten d (w*B))) = _
  rw [he,assemble_flatten]

lemma part_monogenic {f : V → Ops d} {x : V} (hd : 0 < d)
    (hf : DifferentiableAt ℝ f x)
    (hl : leftD (axes d) (coords d ∘ axes d) f x = 0) :
    leftD (axes d) (coords d ∘ axes d) (evenPart d ∘ f) x = 0 := by
  let j : Fin d := ⟨0,hd⟩
  let w := coords d (axes d j)
  have hw : w * w = 1 := (axes_frame d).sq j
  have h (v : V) : pd v (evenPart d ∘ f) x = evenPart d (pd v f x) :=
    DFunLike.congr_fun ((evenPart d).hasFDerivAt.comp x hf.hasFDerivAt).fderiv v
  have eq : w * leftD (axes d) (coords d ∘ axes d) (evenPart d ∘ f) x =
      evenPart d (w * leftD (axes d) (coords d ∘ axes d) f x) := by
    simp only [w,leftD,Finset.mul_sum,map_sum,Function.comp_apply,h,← mul_assoc,part_intertwines]
  rw [hl,mul_zero,map_zero] at eq
  have ho := congrArg (w * ·) eq
  rwa [← mul_assoc,hw,one_mul,mul_zero] at ho

end Szego.Geometry
