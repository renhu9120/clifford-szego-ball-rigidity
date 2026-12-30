import SzegoDomain.DirichletBall

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

def Multiplies (D : SmoothDomain d) (A : V → Ops d) :=
  ∀ x ∈ D.inner, ContDiffAt ℝ 2 A x ∧ ∀ u : traceSpace D (coords d),
    lap (axes d) (fun z => A z * hardyField D (coords d) u z) x = 0

lemma split_pair (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    {A C : V → Ops d} (hi : inverseLimit D ha A)
    (ht : ∀ φ : SmoothData d, ∀ x ∈ D.inner, solvesLaplace (combined D ha A C φ) x) :
    Multiplies D A ∧ Multiplies D C := by
  have dense := pair_dense D ha (limit_units D hi)
  let T := hardyExtension D hd (axes_frame d)
  have h0 : ∃ h, T.ext h = fun _ => 0 := hardy_zero D (coords d)
  obtain ⟨t,ht'⟩ := hardy_unit D hd (axes_frame d)
  have sep (x) (hx : x ∈ D.inner) :=
    separate_harmonic_sum T T (U := A) («V» := C) dense hx h0
      ⟨t,ht' hx⟩ h0 ⟨t,by rw [show T.ext t x = 1 from ht' hx];exact isUnit_one⟩ (fun j => ht j x hx)
  exact ⟨fun x hx => ⟨(sep x hx).1.1,(sep x hx).2.1⟩,
    fun x hx => ⟨(sep x hx).1.2,(sep x hx).2.2⟩⟩

lemma Multiplies.extension {n : ℕ} {D : SmoothDomain (n+1)} (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    {A : Space (n+1) → Ops (n+1)} (h : Multiplies D A) :
    ∃ U : Space (n+1) → Ops (n+1), ContDiff ℝ 2 U ∧ EqOn U A D.inner ∧
      ∀ x ∈ D.inner, lap (axes (n+1)) U x = 0 := by
  let X := coords (n+1)
  let e := (axes (n+1)).toBasis
  let T := hardyExtension D (Nat.succ_pos n) (axes_frame _)
  have unit : ∃ u, EqOn (T.ext u) (fun _ => 1) D.inner :=
    hardy_unit D (Nat.succ_pos _) (axes_frame _)
  have hu (x) (hx : x ∈ D.inner) := (h x hx).1
  have hall (x) (hx : x ∈ D.inner) := (h x hx).2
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
  exact ⟨U,hs,fun _ hx => (heq _ hx).symm,fun x hx => (lap_congr (eq x hx)).trans (h0 x hx)⟩

lemma Multiplies.unique {n : ℕ} {D : SmoothDomain (n+1)} (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner)
    {A B : Space (n+1) → Ops (n+1)} (h : Multiplies D A) (k : Multiplies D B)
    (he : ∀ᵐ y ∂D.surfaceMeasure, ∃ c, angularLimit D A y c ∧ angularLimit D B y c) :
    EqOn A B D.inner := by
  obtain ⟨U,hU,hu,h₁⟩ := h.extension hn hc ha
  obtain ⟨W,hW,hw,h₂⟩ := k.extension hn hc ha
  have h3 : U =ᶠ[ae D.surfaceMeasure] W := by
    filter_upwards [D.ae_mem_boundary,he] with y hy hh
    obtain ⟨z,hz,hz'⟩ := hh
    obtain ⟨r,hr,hne⟩ := cone_nonempty D hy
    have h₀ := cone_inside D y r
    have eq1 : A =ᶠ[coneFilter D y r] U :=
      eventually_of_mem (h₀ self_mem_nhdsWithin) (fun _ ht => (hu ht).symm)
    have eq2 : B =ᶠ[coneFilter D y r] W :=
      eventually_of_mem (h₀ self_mem_nhdsWithin) (fun _ ht => (hw ht).symm)
    have t1 := (hU.continuous.tendsto y).mono_left (h₀.trans nhdsWithin_le_nhds)
    have t2 := (hW.continuous.tendsto y).mono_left (h₀.trans nhdsWithin_le_nhds)
    exact (tendsto_nhds_unique t1 ((hz r hr).congr' eq1)).trans
      (tendsto_nhds_unique ((hz' r hr).congr' eq2) t2)
  have h4 := KS.wall_ext D (by omega) hU.continuous.continuousOn hW.continuous.continuousOn h3
  have hd (x) (hx : x ∈ D.inner) : lap (axes (n+1)) (fun y => U y-W y) x = 0 := by
    have hneg := Para.solves_map (-ContinuousLinearMap.id ℝ (Ops (n+1)))
      (f := W) (x := x) ⟨hW.contDiffAt,h₂ x hx⟩
    have h' : solvesLaplace (fun z => -W z) x := hneg
    simp_rw [sub_eq_add_neg]
    rw [lap_add_algebra hU.contDiffAt h'.1,h₁ x hx,h'.2,add_zero]
  intro x hx
  rw [← hu hx,← hw hx]
  apply sub_eq_zero.mp
  have hax : innerSL ℝ (axes (n+1) 0) (axes (n+1) 0) = 1 := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,(axes (n+1)).orthonormal.1 0,one_pow]
  refine dirichlet_constant (b := ⇑(axes (n+1))) (f := fun y => U y-W y) (c := 0)
    D.isOpen_inner D.isCompact_closure_inner _ 0 hax (hU.sub hW).continuous.continuousOn
    (fun _ _ => (hU.sub hW).contDiffAt) hd ?_ (subset_closure hx)
  rw [D.frontier_inner]
  exact fun _ hy => sub_eq_zero.mpr (h4 hy)

end Szego.Geometry.NT
