import SzegoDomain.SelfAdjointTrace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Low
open KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

variable {ha : a ∈ D.inner} {q : Ops d}

lemma self_adjoint_deriv {N : V → Ops d} {x : V} (hn : solvesLaplace N x)
    (hs : solvesLaplace (fun z => N z * N z) x)
    (he : ∀ᶠ z in 𝓝 x, Model.trans d (N z) = N z) : fderiv ℝ N x = 0 := by
  have hz := hs.2
  rw [lap_mul hn.1 hn.1,hn.2,zero_mul,mul_zero,add_zero,zero_add] at hz
  have h0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  let P := axes_pairing d
  let T := Model.trans d
  have h (i) : T (pd (axes d i) N x) = pd (axes d i) N x := by
    rw [← Para.pd_map T (hn.1.differentiableAt (by norm_num))]
    have hv : T ∘ N =ᶠ[𝓝 x] N := he
    rw [pd,hv.fderiv_eq]
    rfl
  have hp : (∑ i, P.sc (T (pd (axes d i) N x) * pd (axes d i) N x)) = 0 := by
    simp_rw [h]
    rw [← map_sum,h0,map_zero]
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => P.positive (pd (axes d i) N x))).mp hp
  have hj (i) : pd (axes d i) N x = 0 := P.definite _ (ht i (Finset.mem_univ _))
  ext v : 1
  have hv := congrArg (fderiv ℝ N x) ((axes d).sum_repr v)
  simp only [map_sum,map_smul,show ∀ i, fderiv ℝ N x (axes d i) = 0 from hj,smul_zero,
    Finset.sum_const_zero] at hv
  exact hv.symm

lemma Block.self_adjoint (h : Block D ha q) (hd : 2 < d)
    (he : ∀ x ∈ D.inner, ProductEquation D ha q x) :
    ∀ y ∈ D.inner, Model.trans d (closedKernel D ha y * q) = closedKernel D ha y * q := by
  let N := fun y => closedKernel D ha y * q
  let L := Model.trans d - ContinuousLinearMap.id ℝ (Ops d)
  have hn : ContinuousOn N (closure D.inner) :=
    (closed_continuous D hd.le ha).mul continuousOn_const
  have hs (x) (hx : x ∈ D.inner) : solvesLaplace (L ∘ N) x := by
    apply Para.solves_map
    exact Para.solves_congr (eventually_of_mem (D.isOpen_inner.mem_nhds hx)
      (fun _ hy => congrArg (· * q) (closed_inner D ha hy).symm))
      (kernel_product D (by omega) ha q hx)
  have hb : EqOn (Model.trans d ∘ N) N D.boundary := wall_ext D hd.le
    (((Model.trans d).continuous.comp_continuousOn hn).mono (wall_closure D))
    (hn.mono (wall_closure D)) (h.self_adjoint_wall hd he)
  intro x hx
  have hd' : 0 < d := by omega
  let i : Fin d := ⟨0,hd'⟩
  have hi : innerSL ℝ (axes d i) (axes d i) = 1 := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,(axes d).orthonormal.1 i,one_pow]
  apply sub_eq_zero.mp
  refine dirichlet_constant (b := ⇑(axes d)) (f := L ∘ N) (c := 0)
    D.isOpen_inner D.isCompact_closure_inner _ i hi (L.continuous.comp_continuousOn hn)
    (fun _ hy => (hs _ hy).1) (fun _ hy => (hs _ hy).2) ?_ (subset_closure hx)
  rw [D.frontier_inner]
  exact fun _ hy => sub_eq_zero.mpr (hb hy)

theorem Block.rigid (h : Block D ha q) (hd : 2 < d) (hc : IsPreconnected D.inner)
    (he : ∀ x ∈ D.inner, ProductEquation D ha q x) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  let N := fun y => szegoKernel D ha y * q
  have hn (x) (hx : x ∈ D.inner) : solvesLaplace N x := kernel_product D (by omega) ha q hx
  have hz : EqOn (fderiv ℝ N) 0 D.inner := by
    intro x hx
    have hs : solvesLaplace (fun y => szegoKernel D ha y * N y) x := by
      have ht := ((szego_interior D (by omega) ha hx).1.of_le
        (by simp : (2:ℕ∞ω) ≤ ∞)).mul (hn _ hx).1
      exact ⟨ht,harmonic_of_left D.isOpen_inner (axes_frame _) he hx ht⟩
    apply self_adjoint_deriv (hn _ hx)
    · apply Para.solves_congr _ hs
      filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
      have hh := h.square_eq (subset_closure hy)
      rw [closed_inner D ha hy] at hh
      exact hh.symm
    · filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
      have hh := h.self_adjoint hd he y hy
      rw [closed_inner D ha hy] at hh
      exact hh
  have hconst : EqOn N (fun _ => N a) D.inner := fun x hx =>
    D.isOpen_inner.is_const_of_fderiv_eq_zero hc (fun z hz' =>
      ((hn z hz').1.differentiableAt (by norm_num)).differentiableWithinAt) hz hx ha
  have hb := EqOn.of_subset_closure (f := fun y => closedKernel D ha y * q) (g := fun _ => N a)
    (s := D.inner) (fun y hy => (congrArg (· * q) (closed_inner D ha hy)).trans (hconst hy))
    ((closed_continuous D hd.le ha).mul continuousOn_const) continuousOn_const
    subset_closure (Subset.refl _)
  apply trace_column_ball D hd ha h.nonzero (c := N a)
  filter_upwards [closed_ae D hd.le ha,D.ae_mem_boundary] with y hy hw
  rw [← hy]
  exact hb (wall_closure D hw)

end Low
end Szego.Geometry
