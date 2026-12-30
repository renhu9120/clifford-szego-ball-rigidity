import SzegoDomain.Summands

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma cross_square {A : Type*} [Ring A] {u v : A} (hu : u*u=1) (hv : v*v=1)
    (he : v*u = -(u*v)) : u*v*(u*v) = -1 := by
  rw [← mul_assoc,mul_assoc _ v u,he,mul_neg,neg_mul,← mul_assoc,hu,one_mul,hv]

/-- An interior test property for the actual matrix kernel and its
boundary class. The multiplier extends across the wall even though the
kernel is still only an L² class there. -/
structure Reduced (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (U : V → Ops d) : Prop where
  smooth : ContDiff ℝ 2 U
  harmonic : ∀ x ∈ D.inner, lap (axes d) U x = 0
  wall : ∀ᵐ y ∂D.surfaceMeasure, U y * (szegoTrace D ha).val y = 1
  products : ∀ h : traceSpace D (coords d), ∀ x ∈ D.inner,
    lap (axes d) (fun y => U y * hardyField D (coords d) h y) x = 0

theorem first_reduction {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    (h : firstCondition D ha) :
    ∃ U, Reduced D ha U := by
  obtain ⟨A,htr,ht⟩ := h
  let X := coords (n+1)
  let e := (axes (n+1)).toBasis
  let T := hardyExtension D (Nat.succ_pos n) (axes_frame _)
  have dense := first_dense D ha (limit_units D htr)
  have unit : ∃ u, EqOn (T.ext u) (fun _ => 1) D.inner :=
    hardy_unit D (Nat.succ_pos _) (axes_frame _)
  have hu := multiplier_smooth T (U := A) dense unit (fun j x hx => (ht j x hx).1)
  have hall (x) (hx : x ∈ D.inner) (u) :
      lap e (fun y => A y * T.ext u y) x = 0 :=
    dense_products T dense (hu x hx) hx (fun j => (ht j x hx).2) u
  have pass (p : Space (n+1) → Ops (n+1)) (hp : ∃ u, EqOn (T.ext u) p D.inner)
      (x) (hx : x ∈ D.inner) : lap e (fun y => A y * p y) x = 0 := by
    obtain ⟨u,hu⟩ := hp
    have he : (fun y => A y * p y) =ᶠ[𝓝 x] fun y => A y * T.ext u y :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy =>
        congrArg (A y * ·) (hu hy).symm
    exact (lap_congr he).trans (hall x hx u)
  have h0 : ∀ x ∈ D.inner, lap e A x = 0 := by
    simpa only [mul_one] using pass (fun _ => 1) unit
  have frame : Szego.Frame e X := axes_frame _
  have he : para e X (e 0) = 1 := frame.sq 0
  have sq (j : Fin n) : para e X (e j.succ) * para e X (e j.succ) = -1 := by
    change X (e 0) * X (e j.succ) * (X (e 0) * X (e j.succ)) = _
    exact cross_square (frame.sq 0) (frame.sq j.succ) (frame.anti _ _ (Fin.succ_ne_zero j))
  obtain ⟨b,c,heq⟩ := multiplier_affine e (para e X) hn D.isOpen_inner hc a ha he sq hu h0
    (fun x hx j => pass _ (hardy_linear D (axes_frame _) j) x hx)
  let U := fun y => b + c * para e X y
  have hs : ContDiff ℝ 2 U := contDiff_const.add (contDiff_const.mul (para e X).contDiff)
  have eq (x) (hx : x ∈ D.inner) : U =ᶠ[𝓝 x] A :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => (heq y hy).symm
  refine ⟨U,hs,fun x hx => (lap_congr (eq x hx)).trans (h0 x hx),?_,?_⟩
  · filter_upwards [htr] with y hy
    obtain ⟨l,t,hl,hly,hc',ha'⟩ := hy
    have he' : A =ᶠ[l] U := eventually_of_mem (hly self_mem_nhdsWithin) heq
    have lim := (hs.continuous.continuousAt (x := y)).tendsto.mono_left
      (hly.trans nhdsWithin_le_nhds)
    rw [tendsto_nhds_unique lim (ha'.congr' he')]
    exact hc'
  · intro u x hx
    exact (lap_congr (b := ⇑e) (F := fun z => A z * T.ext u z)
      ((eq x hx).mono fun z hz => congrArg (· * T.ext u z) hz)).trans (hall x hx u)

end Szego.Geometry
