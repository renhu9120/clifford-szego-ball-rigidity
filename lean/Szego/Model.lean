import Szego.Bridge

/-! Signed blade permutations in every dimension. The real regular
module is indexed by bit strings. Its endomorphisms carry the operator
norm. The transpose below uses the Euclidean blade pairing. -/
noncomputable section
namespace Szego.Model
open Finset
abbrev Blade (d : ℕ) := Fin d → Bool
abbrev Spin (d : ℕ) := Blade d → ℝ
abbrev Ops (d : ℕ) := Spin d →L[ℝ] Spin d
variable {d : ℕ}

def toggle (i : Fin d) (s : Blade d) : Blade d :=
  fun k => if k = i then !(s k) else s k

@[simp] lemma toggle_self (i : Fin d) (s : Blade d) : toggle i (toggle i s) = s := by
  funext k
  by_cases h : k = i <;> simp [toggle,h]

lemma toggle_comm (i j : Fin d) (s : Blade d) :
    toggle j (toggle i s) = toggle i (toggle j s) := by
  funext k
  unfold toggle
  split_ifs <;> simp

def sign (i : Fin d) (s : Blade d) : ℝ :=
  ∏ k ∈ Finset.Iio i, (if s k then (-1 : ℝ) else 1)

lemma sign_sq (i : Fin d) (s : Blade d) : sign i s * sign i s = 1 := by
  unfold sign
  rw [← prod_mul_distrib]
  exact prod_eq_one fun k _ => by split <;> norm_num

lemma sign_toggle (i j : Fin d) (s : Blade d) :
    sign i (toggle j s) = (if j < i then -1 else 1) * sign i s := by
  unfold sign
  have h : (if j < i then (-1 : ℝ) else 1) =
      ∏ k ∈ Finset.Iio i, if k = j then (-1 : ℝ) else 1 := by simp
  rw [h, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  by_cases e : k = j
  · subst k; cases hs : s j <;> simp [toggle,hs]
  · simp [toggle,e]

def gamma (i : Fin d) : Ops d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun f s => sign i s * f (toggle i s)
    map_add' := by intro f g; funext s; simp [mul_add]
    map_smul' := by intro r f; funext s; simp [mul_left_comm] }

@[simp] lemma gamma_apply (i : Fin d) (f : Spin d) (s : Blade d) :
    gamma i f s = sign i s * f (toggle i s) := rfl

def position (d : ℕ) : (Fin d → ℝ) →L[ℝ] Ops d :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (gamma i)

@[simp] lemma position_axis (i : Fin d) :
    position d (Pi.basisFun ℝ (Fin d) i) = gamma i := by
  simp [position, ContinuousLinearMap.sum_apply, Pi.basisFun_apply, Pi.single_apply,
    ite_smul]

theorem regular_frame (d : ℕ) : Frame (Pi.basisFun ℝ (Fin d)) (position d) where
  sq i := by
    rw [position_axis]
    apply ContinuousLinearMap.ext
    intro f
    funext s
    simp [sign_toggle, ← mul_assoc, sign_sq]
  anti i j h := by
    rw [position_axis, position_axis]
    apply ContinuousLinearMap.ext
    intro f
    funext s
    rcases lt_or_gt_of_ne h with hij | hji
    · simp [sign_toggle,hij,not_lt.mpr hij.le,toggle_comm i j s]
      ring
    · simp [sign_toggle,hji,not_lt.mpr hji.le,toggle_comm i j s]
      ring

def basis (s : Blade d) : Spin d := Pi.single s 1

lemma expand (F : Ops d) (f : Spin d) (s : Blade d) :
    F f s = ∑ t, F (basis t) s * f t := by
  have he : ∑ t, f t • basis t = f := by
    funext i
    simp [Finset.sum_apply,basis,Pi.single_apply]
  conv_lhs => rw [← he]
  simp [map_sum,Finset.sum_apply,mul_comm]

def entry (i j : Blade d) : Ops d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : Spin d →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (Spin d) (basis i))

def trans (d : ℕ) : Ops d →L[ℝ] Ops d :=
  ∑ i : Blade d, ∑ j : Blade d, (entry i j).smulRight
    ((ContinuousLinearMap.proj j : Spin d →L[ℝ] ℝ).smulRight (basis i))

@[simp] lemma trans_entry (F : Ops d) (i j : Blade d) :
    trans d F (basis i) j = F (basis j) i := by
  simp [trans, entry, ContinuousLinearMap.sum_apply, Finset.sum_apply, basis,
    Pi.single_apply, ite_smul]

lemma basis_ext {F G : Ops d} (h : ∀ i j, F (basis i) j = G (basis i) j) : F = G := by
  apply ContinuousLinearMap.ext
  intro v
  funext s
  rw [expand F, expand G]
  exact sum_congr rfl fun _ _ => by rw [h]

theorem transpose_mul (F G : Ops d) :
    trans d (F * G) = trans d G * trans d F := by
  apply basis_ext
  intro i j
  rw [trans_entry, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      expand F, expand (trans d G)]
  exact sum_congr rfl fun _ _ => by rw [trans_entry, trans_entry, mul_comm]

theorem transpose_gamma (i : Fin d) : trans d (gamma i) = gamma i := by
  apply basis_ext
  intro u v
  rw [trans_entry, gamma_apply, gamma_apply]
  by_cases h : toggle i v = u
  · subst u
    rw [toggle_self]
    simp [basis, sign_toggle]
  · have h' : toggle i u ≠ v := fun e => h (by rw [← e, toggle_self])
    simp [basis,h,h']

def tr (d : ℕ) : Ops d →L[ℝ] ℝ := ∑ i, entry i i

lemma trace_square (F : Ops d) :
    tr d (trans d F * F) = ∑ i, ∑ j, (F (basis i) j)^2 := by
  unfold tr
  rw [ContinuousLinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  change trans d F (F (basis i)) i = _
  rw [expand (trans d F)]
  simp only [trans_entry, sq]

def regular_pairing (d : ℕ) : Pairing (position d) (Pi.basisFun ℝ (Fin d)) where
  rev := trans d
  sc := tr d
  rev_mul := transpose_mul
  rev_gen i := by rw [position_axis, transpose_gamma]
  positive F := by
    rw [trace_square]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  definite F h := by
    rw [trace_square] at h
    apply basis_ext
    intro i j
    have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)).mp h i (mem_univ i)
    have hj := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (mem_univ j)
    exact sq_eq_zero_iff.mp hj


open MeasureTheory

/-- A concrete specialization of the constant-kernel result on ℝ^d.
The reproducing property is still explicit. -/
theorem regular_closed_constant (hd : 2 < d)
    {Ω : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ]
    {a : Fin d → ℝ} {F G : (Fin d → ℝ) → Ops d}
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (supp : WallSupport Ω μ)
    (rep : Reproduces Ω μ a (Pi.basisFun ℝ (Fin d)) (position d) F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD (Pi.basisFun ℝ (Fin d)) gamma F x = 0)
    (hg : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 G x)
    (harm : ∀ x ∈ Ω, lap (Pi.basisFun ℝ (Fin d)) G x = 0)
    (inv : ∀ x ∈ Ω, F x * G x = 1) :
    (∀ x ∈ closure Ω, F x = F a) ∧ μ.real Set.univ • F a = 1 := by
  have he : position d ∘ Pi.basisFun ℝ (Fin d) = gamma := funext position_axis
  exact closed_constant hd ho hk ha _ (regular_frame d) (regular_pairing d)
    supp rep hf (by rwa [he]) hg harm inv

end Szego.Model
