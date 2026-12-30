import SzegoDomain.LogMass

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

def radial (p x : V) := ‖x-p‖^2
def indexFlux (D : SmoothDomain 2) (p x : V) := -2 * Geometry.flux D.normal p x 2

lemma radial_reg (p : V) : ContDiff ℝ 2 (radial p) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

lemma radial_d (p x : V) :
    HasFDerivAt (radial p) ((2:ℝ) • innerSL ℝ (x-p)) x := by
  have hh := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p).norm_sq
  refine hh.congr_fderiv ?_
  ext v : 1
  simp only [two_smul,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,id_eq]

lemma radial_slope (hy : y ∈ D.boundary) (p : V) :
    outward D (radial p) y = indexFlux D p y * radial p y := by
  rw [outward,diff,(radial_d p y).hasFDerivWithinAt.fderivWithin
    (unique_closure D y (wall_closure D hy)),smul_apply,smul_eq_mul,innerSL_apply_apply,
    real_inner_comm,indexFlux,Geometry.flux,radial,norm_sub_rev p y,← neg_sub y p,inner_neg_right]
  by_cases hn : y = p
  · simp [hn]
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  field_simp

open Classical in
def mass (D : SmoothDomain 2) (p : V) := if p ∈ D.inner then 2 * sphereArea 2 else sphereArea 2

lemma index_total (hp : p ∈ closure D.inner) :
    Integrable (indexFlux D p) D.surfaceMeasure ∧
    (∫ y, indexFlux D p y ∂D.surfaceMeasure) = mass D p ∧
    ∀ᵐ y ∂D.surfaceMeasure, 0 < radial p y := by
  by_cases hi : p ∈ D.inner
  · have hn : p ∉ frontier D.inner := by rw [D.isOpen_inner.frontier_eq];exact fun h => h.2 hi
    obtain ⟨h1,h2⟩ := gauss_off_domain D (by decide) p hn
    refine ⟨h1.const_mul _,?_,D.ae_mem_boundary.mono fun y hy =>
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun (e : y = p) => (show D.ρ p < 0 from hi).ne (e ▸ hy))) _⟩
    rw [ite_eq_left hi] at h2
    unfold indexFlux
    rw [integral_const_mul,h2,mass,ite_eq_left hi];ring
  · have hw : p ∈ frontier D.inner := by rw [D.isOpen_inner.frontier_eq];exact ⟨hp,hi⟩
    obtain ⟨h1,h2⟩ := (smooth_surface D (by decide)).half p hw
    refine ⟨h1.const_mul _,?_,((smooth_surface D (by decide)).nonatomic p hw).mono fun y hy =>
      pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)) _⟩
    unfold indexFlux
    rw [integral_const_mul,h2,mass,ite_eq_right hi];ring

lemma point_data (hp : p ∈ closure D.inner) :
    BoundaryData D (radial p) (indexFlux D p) :=
  ⟨(radial_reg p).contDiffOn,fun _ _ => sq_nonneg _,(index_total hp).2.2,
    (index_total hp).1,fun _ hy => radial_slope hy _⟩

lemma radial_lap (p x : V) : lap (axes 2) (radial p) x = 4 := by
  have h1 (v : V) : pd v (radial p) = fun y => 2*⟪y-p,v⟫ := by
    funext y;rw [pd,(radial_d _ _).fderiv,smul_apply,smul_eq_mul,innerSL_apply_apply]
  have h2 (v : V) : pd v (fun y => 2*⟪y-p,v⟫) x = 2*‖v‖^2 := by
    have he : HasFDerivAt (fun y => 2*⟪y-p,v⟫) ((2:ℝ) • innerSL ℝ v) x := by
      have hu := ((innerSL ℝ v).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const p)).const_mul (2:ℝ)
      simpa only [Function.comp_def,innerSL_apply_apply,real_inner_comm v,id_eq,
        ContinuousLinearMap.comp_id] using hu
    rw [pd,he.fderiv,smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  unfold lap
  simp only [h1,h2,(axes 2).orthonormal.1,one_pow,mul_one]
  norm_num

lemma radial_grad (p x : V) : gradSquare (radial p) x = 4*radial p x := by
  unfold gradSquare crossTerm radial
  have hh := (axes 2).sum_sq_inner_left (x-p)
  change (∑ i, fderiv ℝ (radial p) x (axes 2 i) * fderiv ℝ (radial p) x (axes 2 i)) =
    4*‖x-p‖^2
  rw [(radial_d p x).fderiv,← hh,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_apply,smul_eq_mul,innerSL_apply_apply];ring

lemma radial_charge (hx : x ∈ D.inner) (p : V) (ht : 0 < t) :
    Δ D (logPlus t (radial p)) x = 4*t/(t+radial p x)^2 := by
  have hn (y) : 0 < t+radial p y := add_pos_of_pos_of_nonneg ht (sq_nonneg _)
  have he : Regular D (logPlus t (radial p)) :=
    fun _ _ => (contDiffWithinAt_const.add (radial_reg p).contDiffWithinAt).log (hn _).ne'
  rw [lap_inner he hx,log_lap (radial_reg p).contDiffAt (hn x).ne',radial_lap,radial_grad]
  ring


end Szego.Geometry.Counting
