import SzegoDomain.CliffordSwitch

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Switch
open Szego.Model KS NT Variation Covariance
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {f g : Space (n+1) → Cl n}
variable {x : Space (n+1)} {u v : OperatorWall D}

def data (hf : MemLp f 2 D.surfaceMeasure) : OperatorWall D :=
  ((encode n).comp_memLp' hf).toLp _

lemma data_ae (hf : MemLp f 2 D.surfaceMeasure) :
    encode n ∘ f =ᶠ[ae D.surfaceMeasure] data hf :=
  ((encode n).comp_memLp' hf).coeFn_toLp.symm

lemma data_even (hf : MemLp f 2 D.surfaceMeasure) :
    ∀ᵐ x ∂D.surfaceMeasure, data hf x ∈ evenAlg (n+1) := by
  filter_upwards [data_ae hf] with x hx
  rw [← hx]
  exact represent_even (f x)

lemma data_switch (hf : MemLp f 2 D.surfaceMeasure) :
    data (square hf) = boundaryTurn D 0 (data hf) :=
  Lp.ext ((data_ae (square hf)).symm.trans (switch_ae (data_ae hf)))

def projection (s : Side) (hf : MemLp f 2 D.surfaceMeasure) : W → Cl n :=
  decode n ∘ sideProjection s D (data hf)

lemma projects (hd : 2 ≤ n+1) (s : Side) (hf : MemLp f 2 D.surfaceMeasure)
    {r : ℝ} (hr : 1 < r) :
    ∃ F, HardyProjection s D r f (projection s hf) F :=
  ⟨_,projection_realized s hd hr (data_ae hf)⟩

lemma projection_ae (s : Side) (hf : MemLp f 2 D.surfaceMeasure) :
    encode n ∘ projection s hf =ᶠ[ae D.surfaceMeasure] sideProjection s D (data hf) := by
  have hh : ∀ᵐ y ∂D.surfaceMeasure, sideProjection s D (data hf) y ∈ evenAlg (n+1) := by
    cases s with
    | left => exact projected_even D (Nat.succ_pos _) (data_even hf)
    | right => exact right_projected_even D 0 (data_even hf)
  exact hh.mono fun _ hy => encode_of_mem hy

lemma residual_ae (hf : MemLp f 2 D.surfaceMeasure) :
    encode n ∘ (f - projection .left hf) =ᶠ[ae D.surfaceMeasure]
      (data hf - szegoProjection D (data hf) : OperatorWall D) := by
  filter_upwards [data_ae hf,projection_ae .left hf,
    Lp.coeFn_sub (data hf) (szegoProjection D (data hf))] with y hy hz hw
  simp only [Function.comp_apply,sideProjection] at hy hz
  simp only [Function.comp_apply,Pi.sub_apply,map_sub,hw,hy,hz]

theorem intertwine (hd : 2 ≤ n+1) (hf : MemLp f 2 D.surfaceMeasure) :
    switchSide D (f - projection .left hf) =ᶠ[ae D.surfaceMeasure] projection .right (square hf) := by
  have he := projection_ae .right (square hf)
  rw [sideProjection,data_switch hf,boundary_intertwining D hd] at he
  exact ((switch_ae (residual_ae hf)).trans he.symm).mono fun _ hy =>
    represent_injective n hy

theorem decomposition (hd : 2 ≤ n+1) (hf : MemLp f 2 D.surfaceMeasure) :
    f - projection .left hf =ᶠ[ae D.surfaceMeasure]
      unswitch D (projection .right (square hf)) := by
  filter_upwards [D.ae_mem_boundary,intertwine hd hf] with x hx he
  have hh := undo hx (f - projection .left hf)
  rw [unswitch,he] at hh
  exact hh.symm


end Szego.Geometry.Para.Switch
