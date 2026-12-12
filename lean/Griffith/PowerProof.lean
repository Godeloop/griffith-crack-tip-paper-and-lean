module

public import Griffith.WeakAiry
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Weak second derivatives of the positive-part profiles

Two integrations by parts on a finite positive interval compute the weak
second derivative. Continuity and vanishing of both the function and its
first derivative at zero rule out any singular endpoint terms. The classical
second derivative need only be locally integrable.
-/

@[expose] public noncomputable section
open MeasureTheory Set Real Filter
open scoped ContDiff
namespace Griffith.Planar

private theorem positive_interval {f φ : ℝ → ℝ} {R : ℝ} (hr : 0 < R)
    (hf : ∀ t ≤ 0, f t = 0) (hφ : ∀ t ≥ R, φ t = 0) :
    (∫ x, f x * φ x) = ∫ x in (0:ℝ)..R, f x * φ x := by
  rw [intervalIntegral.integral_of_le hr.le]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards with x
  intro hx
  by_cases h : x ≤ 0
  · rw [hf x h, zero_mul]
  have h' : R < x := not_le.mp fun hh => hx ⟨not_le.mp h,hh⟩
  rw [hφ x h'.le, mul_zero]

theorem positive_weak_second {f d g : ℝ → ℝ}
    (hf : Continuous f) (hd : Continuous d) (hg : LocallyIntegrable g volume)
    (hzero : ∀ t ≤ 0, f t = 0 ∧ d t = 0 ∧ g t = 0)
    (hdf : ∀ t > 0, HasDerivAt f (d t) t) (hdg : ∀ t > 0, HasDerivAt d (g t) t) :
    W2line f g := by
  refine ⟨hf.locallyIntegrable,hg,?_⟩
  rintro φ ⟨hφ,hc⟩
  obtain ⟨M,hM⟩ := hc.isCompact.bddAbove
  let R := max M 0 + 1
  have hr : 0 < R := by dsimp [R]; linarith [le_max_right M 0]
  have ht : ∀ t ≥ R, t ∉ tsupport φ := by
    intro t h hmem
    have hm : t ≤ M := hM hmem
    dsimp [R] at h
    linarith [le_max_left M 0]
  have hφ' := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ'' := (contDiff_infty_iff_deriv.mp hφ').2
  have hder (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
    ((contDiff_infty_iff_deriv.mp hφ).1 x).hasDerivAt
  have hder' (x : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    ((contDiff_infty_iff_deriv.mp hφ').1 x).hasDerivAt
  have hig : IntervalIntegrable g volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr
      (locallyIntegrable_iff.mp hg _ isCompact_Icc)
  have hip (x : ℝ) (hx : x ∈ Ioo (min 0 R) (max 0 R)) : 0 < x := by
    simpa only [min_eq_left hr.le] using hx.1
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hf.continuousOn hφ'.continuous.continuousOn (fun x hx => hdf x (hip x hx))
    (fun x _ => hder' x) (hd.intervalIntegrable 0 R)
    (hφ''.continuous.intervalIntegrable 0 R)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hd.continuousOn hφ.continuous.continuousOn (fun x hx => hdg x (hip x hx))
    (fun x _ => hder x) hig (hφ'.continuous.intervalIntegrable 0 R)
  have hr' (x : ℝ) (hx : R ≤ x) : φ x = 0 := image_eq_zero_of_notMem_tsupport (ht x hx)
  have hr'' (x : ℝ) (hx : R ≤ x) : deriv (deriv φ) x = 0 :=
    deriv_of_notMem_tsupport (fun h => ht x hx (tsupport_deriv_subset h))
  rw [positive_interval hr (fun x hx => (hzero x hx).1) hr'',
    positive_interval hr (fun x hx => (hzero x hx).2.2) hr', h1, h2,
    (hzero 0 le_rfl).1, (hzero 0 le_rfl).2.1, hr' R le_rfl,
    deriv_of_notMem_tsupport (ht R le_rfl)]
  ring

theorem inv_sqrt_local : LocallyIntegrable (fun t : ℝ => (√t)⁻¹) volume := by
  have he : (fun t : ℝ => (√t)⁻¹) =
      (Ioi 0).indicator (fun t : ℝ => t ^ (-(1/2) : ℝ)) := by
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (mem_Ioi.mpr ht), Real.rpow_neg ht.le, Real.sqrt_eq_rpow]
    · simp [ht, Real.sqrt_eq_zero_of_nonpos (not_lt.mp ht)]
  rw [he]
  apply LocallyIntegrable.indicator _ measurableSet_Ioi
  apply locallyIntegrable_iff.mpr
  intro K hk
  obtain ⟨b,hb⟩ := hk.bddBelow
  obtain ⟨d,hd⟩ := hk.bddAbove
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(1/2) : ℝ)) volume (min b d) d :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply ((intervalIntegrable_iff_integrableOn_Icc_of_le (min_le_right b d)).mp hi).mono_set
  intro x hx
  exact ⟨(min_le_left b d).trans (hb hx), hd hx⟩

private theorem sqrt_power_deriv (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => (√x)^(n+2)) (((n:ℝ)+2)/2 * (√t)^n) t := by
  have hp : 0 < √t := Real.sqrt_pos.mpr ht
  have h := (Real.hasDerivAt_sqrt ht.ne').pow (n+2)
  have he : (↑(n+2 : ℕ) : ℝ) * (√t)^(n+2-1) * (1/(2*√t)) = ((n:ℝ)+2)/2 * (√t)^n := by
    rw [show n + 2 - 1 = n+1 by omega, pow_succ]
    push_cast
    field_simp
  rw [he] at h
  exact h

/-- The profile in the Airy integral. Real square root and inversion at
zero give the extensions by zero on the nonpositive half-line. -/
theorem power_three :
    W2line (fun t => (√t)^3) (fun t => 3/4 * (√t)⁻¹) := by
  apply positive_weak_second (d := fun t => 3/2 * √t)
    (continuous_sqrt.pow 3) (continuous_const.mul continuous_sqrt)
    (inv_sqrt_local.smul (3/4 : ℝ))
  · intro t ht
    simp [Real.sqrt_eq_zero_of_nonpos ht]
  · intro t ht
    change HasDerivAt (fun x => (√x)^3) (3/2 * √t) t
    have h := sqrt_power_deriv 1 ht
    norm_num at h
    exact h
  · intro t ht
    have h := (Real.hasDerivAt_sqrt ht.ne').const_mul (3/2 : ℝ)
    change HasDerivAt (fun x => 3 / 2 * √x) (3 / 4 * (√t)⁻¹) t
    convert h using 1
    ring

private theorem power_large (m : ℕ) :
    W2line (fun t => (√t)^(m+5))
      (fun t => (((m:ℝ)+5)/2)*(((m:ℝ)+5)/2-1) * (√t)^(m+1)) := by
  apply positive_weak_second (d := fun t => ((m:ℝ)+5)/2 * (√t)^(m+3))
  · fun_prop
  · fun_prop
  · apply Continuous.locallyIntegrable
    fun_prop
  · intro t ht
    simp [Real.sqrt_eq_zero_of_nonpos ht]
  · intro t ht
    have h := sqrt_power_deriv (m+3) ht
    rw [show m+3+2 = m+5 by omega, Nat.cast_add, Nat.cast_ofNat, show (m:ℝ)+3+2 = m+5 by ring] at h
    exact h
  · intro t ht
    have h := (sqrt_power_deriv (m+1) ht).const_mul (((m:ℝ)+5)/2)
    rw [show m+1+2 = m+3 by omega, Nat.cast_add, Nat.cast_one] at h
    convert h using 1
    ring

/-- All exponents in the general `WeakRules.powers` input. For n = 4 the
integer-power convention would give a nonzero value on the negative axis. -/
theorem power_profiles (n : ℕ) (hn : 3 ≤ n) (hne : n ≠ 4) :
    W2line (fun t => (√t)^n)
      (fun t => ((n:ℝ)/2)*((n:ℝ)/2-1) * (√t)^((n:ℤ)-4)) := by
  by_cases h : n = 3
  · subst n
    norm_num
    exact power_three
  · obtain ⟨m,hm⟩ : ∃ m : ℕ, n = m+5 := ⟨n-5,by omega⟩
    subst n
    rw [show ((↑(m+5 : ℕ) : ℤ)-4) = (↑(m+1 : ℕ) : ℤ) by omega]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    exact power_large m

end Griffith.Planar
