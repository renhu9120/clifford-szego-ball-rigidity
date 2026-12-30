import SzegoDomain.ComplexPlaneKernels

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

lemma not_pole (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary) : x ≠ p := by
  rintro rfl
  exact (show Ω.ρ x < 0 from hp).ne hx

def wallL (hp : p ∈ Ω.inner) (x : E) := poleData 1 p x - regularPart hp x

lemma wallL_number (hp : p ∈ Ω.inner) (x : E) :
    number (wallL hp x) = L hp (point.symm x) := by
  rw [L,LinearIsometryEquiv.apply_symm_apply,R,value_point,wallL,map_sub]

lemma wallL_trace (hp : p ∈ Ω.inner) : wallL hp =ᶠ[ae Ω.surfaceMeasure] rightBoundary Ω hp := by
  have he : rightBoundaryKernel Ω 0 hp = fundamentalLp Ω 0 hp - regularRightTrace Ω 0 hp :=
    boundary_split Ω (by decide) 0 (datumLp Ω hp)
  filter_upwards [regular_wall hp,Lp.coeFn_sub (fundamentalLp Ω 0 hp)
    (regularRightTrace Ω 0 hp),fundamental_ae Ω 0 hp] with y hy hz ht
  rw [wallL,hy,rightBoundary,Function.comp_apply,he,Function.comp_apply,hz,Pi.sub_apply,ht,map_sub]
  rfl

lemma wallL_cont (hp : p ∈ Ω.inner) : ContinuousOn (wallL hp) Ω.boundary := by
  have hc : ContinuousOn (poleData 1 p) Ω.boundary := fun x hx =>
    ((decode 1).continuous.continuousAt.comp
      (fundamental_right (0:Fin 2) (not_pole hp hx)).1.continuousAt).continuousWithinAt
  exact hc.sub ((regular_smooth hp).continuousOn.mono (wall_closure Ω))

def partner (hp : p ∈ Ω.inner) (x : E) :=
  barMap 1 (closed Ω hp x) * barMap 1 (regPara 1 (Ω.normal x))

lemma boundary_partner_ae (hp : p ∈ Ω.inner) :
    wallL hp =ᶠ[ae Ω.surfaceMeasure] partner hp := by
  filter_upwards [wallL_trace hp,boundaryTurn_ae Ω 0 (szegoTrace Ω hp).val,
    right_even Ω hp,closed_ae Ω (by decide) hp,Ω.ae_mem_boundary] with y hy ht hr hs hw
  apply represent_injective 1
  change encode 1 _ = encode 1 _
  rw [hy,rightBoundary,Function.comp_apply,encode_of_mem hr,partner,encode_mul,barMap_eq,
    encode_bar,encode_bar,encode_closed Ω (by decide) hp (wall_closure _ hw),hs,
    regPara_eq,encode_apply,represent_para]
  exact ht

lemma boundary_partner (hp : p ∈ Ω.inner) : EqOn (wallL hp) (partner hp) Ω.boundary := by
  have hc : ContinuousOn (partner hp) Ω.boundary :=
    ((barMap 1).continuous.comp_continuousOn
      ((closed_cont Ω (by decide) hp).mono (wall_closure _))).mul
      ((barMap 1).continuous.comp_continuousOn
        ((regPara 1).continuous.comp_continuousOn
          (Ω.continuousOn_normal.mono fun y hy => Ω.gradient_ne_zero y hy)))
  have hs := (smooth_surface Ω (by decide)).support.2
    {x | wallL hp x = partner hp x} (boundary_partner_ae hp)
  rw [Ω.frontier_inner] at hs
  exact (show EqOn (wallL hp) (partner hp)
    ({x | wallL hp x = partner hp x} ∩ Ω.boundary) from fun _ hx => hx.1).of_subset_closure
      (wallL_cont hp) hc inter_subset_right hs

theorem boundary_complex (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary) :
    L hp (point.symm x) = conj (S hp (point.symm x)) * conj (point.symm (Ω.normal x)) := by
  rw [← wallL_number,boundary_partner hp hx,partner,map_mul,number_bar,number_bar,
    number_para,S,value_point]

theorem boundary_differential (hp : p ∈ Ω.inner) (hx : x ∈ Ω.boundary) :
    S hp (point.symm x) * L hp (point.symm x) * point.symm (Ω.normal x) =
      (‖S hp (point.symm x)‖:ℂ)^2 := by
  have hu := Complex.conj_mul' (point.symm (Ω.normal x))
  rw [LinearIsometryEquiv.norm_map,Ω.norm_normal_of_mem_boundary hx,Complex.ofReal_one,one_pow] at hu
  rw [boundary_complex hp hx,mul_assoc,mul_assoc,hu,mul_one,mul_comm,Complex.conj_mul']


end Szego.Geometry.Para.Plane
