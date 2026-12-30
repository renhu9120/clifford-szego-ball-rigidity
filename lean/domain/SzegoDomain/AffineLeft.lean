import SzegoDomain.AffineFields

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Affine
open KS NT Covariance Szego.Model
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {a x : Space (n+1)}
variable {A B F φ : Space (n+1) → Cl n} {side : Side}


def LeftProducts (D : SmoothDomain (n+1)) (A : W → Cl n) : Prop :=
  ∀ F, HardyField .left D F → ∀ x ∈ D.inner, solvesLaplace (fun y => A y * F y) x

def RightProducts (D : SmoothDomain (n+1)) (B : W → Cl n) : Prop :=
  ∀ F, HardyField .right D F → ∀ x ∈ D.inner, solvesLaplace (fun y => F y * B y) x

def LeftSystem (D : SmoothDomain (n+1)) (A : W → Cl n) : Prop :=
  ∀ x ∈ D.inner, solvesLaplace A x ∧ ∀ j : Fin n,
    pd (axes (n+1) j.succ) A x = pd (axes (n+1) 0) A x * generator j

def RightSystem (D : SmoothDomain (n+1)) (B : W → Cl n) : Prop :=
  ∀ x ∈ D.inner, solvesLaplace B x ∧ ∀ j : Fin n,
    pd (axes (n+1) j.succ) B x = generator j * pd (axes (n+1) 0) B x

lemma LeftProducts.system (h : LeftProducts D A) : LeftSystem D A := by
  intro x hx
  have h0 : solvesLaplace A x := by
    simpa only [mul_one] using h _ (hardy_one .left D) x hx
  refine ⟨h0,fun j => ?_⟩
  have ht (i : Fin n) := (h _ (hardy_test D i) x hx).2
  have hh := multiplier_equation (axes (n+1)).toBasis (regPara n) h0.1
    (by rw [OrthonormalBasis.coe_toBasis];exact h0.2)
    (by rw [OrthonormalBasis.coe_toBasis];exact ht) j
  rwa [OrthonormalBasis.coe_toBasis,test_axis,gen_succ] at hh

lemma LeftSystem.all_axes (h : LeftSystem D A) (hx : x ∈ D.inner) (i : Fin (n+1)) :
    pd (axes (n+1) i) A x = pd (axes (n+1) 0) A x * gen n i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [gen_zero,mul_one]
  · rw [gen_succ];exact (h x hx).2 j

lemma LeftSystem.local_mul (h : LeftSystem D A) (hx : x ∈ D.inner)
    (hf : solvesLaplace F x) (he : equation .left F x) :
    solvesLaplace (fun y => A y * F y) x := by
  have ha := (h x hx).1
  refine ⟨ha.1.mul hf.1,?_⟩
  have hu : (∑ i, pd (axes (n+1) i) A x * pd (axes (n+1) i) F x) =
      pd (axes (n+1) 0) A x * leftD (axes (n+1)) (gen n) F x := by
    rw [leftD,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h.all_axes hx i,mul_assoc]
  change leftD _ _ F x = 0 at he
  rw [lap_mul ha.1 hf.1,ha.2,hf.2,hu,he,zero_mul,mul_zero,mul_zero,smul_zero,zero_add,zero_add]

theorem left_criterion (hn : 0 < n) : LeftProducts D A ↔ LeftSystem D A := by
  refine ⟨LeftProducts.system,fun h F hf x hx => ?_⟩
  refine h.local_mul hx (hf.harmonic hn hx) ?_
  obtain ⟨_,_,hp⟩ := hf
  exact (hp.1 x hx).2

def LeftForm (D : SmoothDomain (n+1)) (A : W → Cl n) : Prop :=
  ∃ b c : Cl n, ∀ x ∈ D.inner, A x = b + c * paraElement x

def RightForm (D : SmoothDomain (n+1)) (B : W → Cl n) : Prop :=
  ∃ p q : Cl n, ∀ x ∈ D.inner, B x = p + paraElement x * q

lemma LeftProducts.affine (h : LeftProducts D A) (hn : 1 < n) (hc : IsPreconnected D.inner) :
    LeftForm D A := by
  obtain ⟨y,hy⟩ := D.exists_neg
  have h0 (x) (hx : x ∈ D.inner) := (h.system x hx).1
  have sq (j : Fin n) :
      regPara n ((axes (n+1)).toBasis j.succ) * regPara n ((axes (n+1)).toBasis j.succ) =
      -1 := by rw [OrthonormalBasis.coe_toBasis,test_axis,gen_succ,gen_sq]
  have ht (x) (hx : x ∈ D.inner) (i : Fin n) := (h _ (hardy_test D i) x hx).2
  obtain ⟨b,c,he⟩ := multiplier_affine (axes (n+1)).toBasis (regPara n) hn D.isOpen_inner hc y hy
    test_real sq (fun _ hx => (h0 _ hx).1) (by rw [OrthonormalBasis.coe_toBasis]
                                               exact fun _ hx => (h0 _ hx).2)
    (by rw [OrthonormalBasis.coe_toBasis];exact ht)
  exact ⟨b,c,fun x hx => by rw [← regPara_eq];exact he x hx⟩

lemma LeftForm.system (h : LeftForm D A) : LeftSystem D A := by
  obtain ⟨b,c,he⟩ := h
  let L := (ContinuousLinearMap.mul ℝ (Cl n) c).comp (regPara n)
  have hd (y) (hy : y ∈ D.inner) : HasFDerivAt A L y := by
    refine (L.hasFDerivAt.const_add b).congr_of_eventuallyEq ?_
    filter_upwards [D.isOpen_inner.mem_nhds hy] with z hz
    rw [he z hz,← regPara_eq]
    rfl
  intro x hx
  have hs : ContDiffAt ℝ 2 A x := by
    have ht : ContDiffAt ℝ 2 (fun y => b + L y) x := contDiffAt_const.add L.contDiff.contDiffAt
    apply ht.congr_of_eventuallyEq
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    rw [he y hy,← regPara_eq];rfl
  refine ⟨⟨hs,Finset.sum_eq_zero fun i _ => ?_⟩,fun j => ?_⟩
  · have hv : pd (axes (n+1) i) A =ᶠ[𝓝 x] fun _ => L (axes (n+1) i) :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy =>
        DFunLike.congr_fun (hd y hy).fderiv _
    rw [pd,hv.fderiv_eq]; simp
  · rw [pd,pd,(hd x hx).fderiv]
    simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply',test_axis,
      gen_succ,gen_zero,mul_one]

theorem left_affine_iff (hn : 1 < n) (hc : IsPreconnected D.inner) :
    LeftProducts D A ↔ LeftForm D A :=
  ⟨fun h => h.affine hn hc,fun h => (left_criterion (by omega)).mpr h.system⟩


end Szego.Geometry.Para.Affine
