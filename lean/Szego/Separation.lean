import Szego.Centred

/-! Separating the two multipliers under the sum-only hypothesis.
In positive coordinates the second product is C w, where
w = γ₀ conjugate(k) and C = conjugate(B) γ₀. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology
namespace Szego

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {Ω : Set E} {b : Fin d → E} {x : E} {U V : E → A}
  {H K J : Type*} [TopologicalSpace H] [TopologicalSpace K]
  (T : HardyExtension H Ω b A) (W : HardyExtension K Ω b A)
  {pairs : J → H × K}

lemma lap_add_algebra {w : E → A} (hv : ContDiffAt ℝ 2 U x) (hw : ContDiffAt ℝ 2 w x) :
    lap b (fun y => U y + w y) x = lap b U x + lap b w x := by
  unfold lap
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : pd (b i) (fun y => U y + w y) =ᶠ[𝓝 x] fun y => pd (b i) U y + pd (b i) w y := by
    filter_upwards [hv.eventually (by norm_num), hw.eventually (by norm_num)] with y hy hz
    unfold pd
    rw [fderiv_fun_add (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))]
    rfl
  change fderiv ℝ (pd (b i) (fun y => U y + w y)) x (b i) = _
  rw [he.fderiv_eq, fderiv_fun_add (pd_differentiable hv _) (pd_differentiable hw _)]
  rfl

lemma local_quotient [CompleteSpace A] {f g : E → A}
    (hg : ContDiffAt ℝ 2 g x) (hf : ContDiffAt ℝ 2 f x) (hi : IsUnit (g x))
    (he : ∀ y, U y * g y = f y) : ContDiffAt ℝ 2 U x := by
  have hr : ContDiffAt ℝ 2 Ring.inverse (g x) := by
    simpa only [hi.unit_spec] using (contDiffAt_ringInverse ℝ (n := 2) hi.unit)
  have hn : ∀ᶠ y in 𝓝 x, IsUnit (g y) :=
    hg.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hi)
  apply (hf.mul (hr.comp x hg)).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  change U y = f y * Ring.inverse (g y)
  rw [← he y,mul_assoc,Ring.mul_inverse_cancel _ hy,mul_one]

lemma recover_multipliers [CompleteSpace A] (dense : DenseRange pairs)
    (hx : x ∈ Ω) (h0 : ∃ h, T.ext h x = 0) (h1 : ∃ h, T.ext h x = 1)
    (k1 : ∃ k, IsUnit (W.ext k x))
    (ht : ∀ j, ContDiffAt ℝ 2
      (fun y => U y * T.ext (pairs j).1 y + V y * W.ext (pairs j).2 y) x) :
    ContDiffAt ℝ 2 U x ∧ ContDiffAt ℝ 2 V x := by
  obtain ⟨z,hz⟩ := h0
  obtain ⟨h,hh⟩ := h1
  obtain ⟨k,hk⟩ := k1
  have hc := (T.evaluation x hx).comp (continuous_fst (X := H) (Y := K))
  have hd := (W.evaluation x hx).comp (continuous_snd (X := H) (Y := K))
  let p := fun j => T.ext (pairs j).1
  let q := fun j => W.ext (pairs j).2
  let f := fun j y => U y * p j y + V y * q j y
  have he : IsOpen {w : H × K | IsUnit (T.ext w.1 x)} := Units.isOpen.preimage hc
  obtain ⟨i,hi⟩ := dense.exists_mem_open he ⟨(h,k),by
    change IsUnit (T.ext h x)
    rw [hh]; exact isUnit_one⟩
  have hu : IsUnit (p i x) := hi
  let v := fun y => q i y * Ring.inverse (p i y)
  have hv : ContDiffAt ℝ 2 v x := by
    have hr : ContDiffAt ℝ 2 Ring.inverse (p i x) := by
      simpa only [hu.unit_spec] using (contDiffAt_ringInverse ℝ (n := 2) hu.unit)
    exact (W.smooth _ x hx).mul (hr.comp x (T.smooth _ x hx))
  have hop : IsOpen {w : H × K | IsUnit (W.ext w.2 x - v x * T.ext w.1 x)} :=
    Units.isOpen.preimage (hd.sub (continuous_const.mul hc))
  obtain ⟨j,hj⟩ := dense.exists_mem_open hop ⟨(z,k),by
    change IsUnit (W.ext k x - v x * T.ext z x)
    rwa [hz,mul_zero,sub_zero]⟩
  let g := fun y => q j y - v y * p j y
  have hg : ContDiffAt ℝ 2 g x :=
    (W.smooth _ x hx).sub (hv.mul (T.smooth _ x hx))
  have hr : ContDiffAt ℝ 2 Ring.inverse (p i x) := by
    simpa only [hu.unit_spec] using (contDiffAt_ringInverse ℝ (n := 2) hu.unit)
  have hn : ∀ᶠ y in 𝓝 x, IsUnit (p i y) :=
    (T.smooth _ x hx).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hu)
  have hvp : ContDiffAt ℝ 2 (fun y => V y * g y) x := by
    have hl : ContDiffAt ℝ 2 (fun y => f j y -
        f i y * Ring.inverse (p i y) * p j y) x :=
      (ht j).sub (((ht i).mul (hr.comp x (T.smooth _ x hx))).mul (T.smooth _ x hx))
    apply hl.congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    simp only [f,g,v,add_mul,mul_sub,mul_assoc]
    rw [← mul_assoc (p i y),Ring.mul_inverse_cancel _ hy,one_mul]
    abel
  have vh : ContDiffAt ℝ 2 V x := local_quotient hg hvp hj (fun _ => rfl)
  have uh : ContDiffAt ℝ 2 (fun y => U y * p i y) x := by
    have h' : ContDiffAt ℝ 2 (fun y => f i y - V y * q i y) x :=
      (ht i).sub (vh.mul (W.smooth _ x hx))
    simpa only [f, add_sub_cancel_right] using h'
  exact ⟨local_quotient (T.smooth _ _ hx) uh hu (fun _ => rfl),vh⟩

lemma lap_product_cont (hx : x ∈ Ω) (hu : ContDiffAt ℝ 2 U x) :
    Continuous (fun h => lap b (fun y => U y * T.ext h y) x) := by
  have h : (fun h => lap b (fun y => U y * T.ext h y) x) =
      fun h => lap b U x * T.ext h x +
        (2 : ℝ) • ∑ i, pd (b i) U x * pd (b i) (T.ext h) x := by
    funext h
    rw [lap_mul hu (T.smooth h x hx), T.harmonic h x hx, mul_zero,add_zero]
  rw [h]
  exact (continuous_const.mul (T.evaluation x hx)).add
    (continuous_const.smul (continuous_total (f := fun i h => pd (b i) U x * pd (b i) (T.ext h) x) fun i =>
      continuous_const.mul (T.gradient x hx i)))


theorem separate_harmonic_sum [CompleteSpace A] (dense : DenseRange pairs)
    (hx : x ∈ Ω) (h0 : ∃ h, T.ext h = fun _ => 0)
    (h1 : ∃ h, T.ext h x = 1) (k0 : ∃ k, W.ext k = fun _ => 0)
    (k1 : ∃ k, IsUnit (W.ext k x))
    (ht : ∀ j, ContDiffAt ℝ 2
      (fun y => U y * T.ext (pairs j).1 y + V y * W.ext (pairs j).2 y) x ∧
      lap b (fun y => U y * T.ext (pairs j).1 y + V y * W.ext (pairs j).2 y) x = 0) :
    (ContDiffAt ℝ 2 U x ∧ ContDiffAt ℝ 2 V x) ∧
    (∀ h, lap b (fun y => U y * T.ext h y) x = 0) ∧
    (∀ k, lap b (fun y => V y * W.ext k y) x = 0) := by
  obtain ⟨h,he⟩ := h0
  obtain ⟨k,ke⟩ := k0
  have sm := recover_multipliers T W (U := U) (V := V) dense hx
    ⟨h,congrFun he x⟩ h1 k1 (fun j => (ht j).1)
  have zpd (v : E) : pd v (fun _ : E => (0 : A)) = fun _ => 0 := by
    funext y
    simp [pd]
  refine ⟨sm, split_products dense (lap_product_cont T hx sm.1)
    (lap_product_cont W hx sm.2) h k ?_ ?_ ?_⟩
  · simp [he, lap, zpd]
  · simp [ke, lap, zpd]
  · intro j
    exact (lap_add_algebra (b := b) (sm.1.mul (T.smooth (pairs j).1 x hx))
      (sm.2.mul (W.smooth (pairs j).2 x hx))).symm.trans (ht j).2

end Szego
