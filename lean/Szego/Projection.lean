import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-! Two Hilbert space arguments for the projection and interpolation criteria. -/
namespace Szego

section Interpolation
variable {H : Type*} {K : Type*} [LinearOrder K]

/-- Proposition 7.1, variational step. A minimizer for each problem
must be supplied, and uniqueness is needed only for the original problem. -/
theorem strict_interpolation {cost : H → K} {S : Set H} {p : H → Prop}
    {u v : H} (hu : u ∈ S) (hv : v ∈ S) (hp : p v)
    (best : ∀ x ∈ S, cost u ≤ cost x)
    (unique : ∀ x ∈ S, cost u = cost x → x = u)
    (extra : ∀ x ∈ S, p x → cost v ≤ cost x) :
    cost u < cost v ↔ ¬ p u := by
  constructor
  · exact fun h hpu => (not_le.mpr h) (extra u hu hpu)
  · intro hn
    apply lt_of_le_of_ne (best v hv)
    intro h
    exact hn ((unique v hv h) ▸ hp)

end Interpolation

section Orthogonal
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M P T B : H →L[ℝ] H}

/-- The density used in the product-space separation. The map Q is
the onto pair of projections and f parametrizes the smooth data. -/
theorem dense_pair {J K : Type*} [TopologicalSpace K] {f : J → H} {Q : H → K}
    (hs : DenseRange f) (hm : DenseRange M) (hq : Function.Surjective Q)
    (hc : Continuous Q) : DenseRange (Q ∘ M ∘ f) :=
  hq.denseRange.comp (hm.comp hs M.continuous) hc

lemma projected_idempotent (inj : Function.Injective M)
    (idem : ∀ x, P (P x) = P x) (inter : ∀ x, M (T x) = P (M x)) (x : H) :
    T (T x) = T x := by
  apply inj
  rw [inter, inter, idem]

lemma orthogonal_self_adjoint (idem : ∀ x, T (T x) = T x)
    (orth : ∀ x, ⟪T x, x - T x⟫ = 0) (x y : H) : ⟪T x,y⟫ = ⟪x,T y⟫ := by
  have van (u v : H) : ⟪T u,v - T v⟫ = 0 := by
    have h := orth (T u + (v - T v))
    rw [map_add, map_sub, idem, idem, sub_self, add_zero, add_sub_cancel_left] at h
    exact h
  have h := van x y
  have k := van y x
  rw [inner_sub_right] at h k
  rw [real_inner_comm x, real_inner_comm (T x)] at k
  linarith

/-- Theorem 5.1, operator step. B is the adjoint of M. Orthogonality
on a dense set suffices once T is a continuous linear extension. -/
theorem orthogonal_commutation {J : Type*} (f : J → H) (dense : DenseRange f)
    (inj : Function.Injective M) (idem : ∀ x, P (P x) = P x)
    (self : ∀ x y, ⟪P x,y⟫ = ⟪x,P y⟫)
    (adj : ∀ x y, ⟪M x,y⟫ = ⟪x,B y⟫)
    (inter : ∀ x, M (T x) = P (M x))
    (orth : ∀ j, ⟪T (f j), f j - T (f j)⟫ = 0)
    (u : H) : P (M (B u)) = M (B (P u)) := by
  have all (x) : ⟪T x, x - T x⟫ = 0 :=
    dense.induction_on (p := fun z => ⟪T z, z - T z⟫ = 0) x
      (isClosed_eq (T.continuous.inner (continuous_id.sub T.continuous))
        continuous_const) orth
  have selfT := orthogonal_self_adjoint (projected_idempotent inj idem inter) all
  rw [← inter]
  apply congrArg M
  apply ext_inner_right ℝ
  intro v
  rw [selfT, real_inner_comm (T v), ← adj, inter, self, adj, real_inner_comm]

end Orthogonal
end Szego
