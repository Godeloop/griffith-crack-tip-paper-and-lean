module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.LinearCombination

/-! Angular representation of the mode-I Airy potential.
The positive part to the power 3/2 is encoded by x * √x, since Real.sqrt
is zero on the negative axis. All integrals here are genuine real integrals. -/
@[expose] public noncomputable section
open Real Set intervalIntegral
namespace Griffith

theorem semicircle_integral (d : ℝ) (hd : 0 ≤ d) :
    (∫ y in -d..d, √(d^2-y^2)) = π/2 * d^2 := by
  have h := integral_comp_mul_deriv (a := (-1:ℝ)) (b := 1)
    (f := fun x => d*x) (f' := fun _ => d) (g := fun y => √(d^2-y^2))
    (fun x _ => by simpa using (hasDerivAt_id' x).const_mul d)
    continuousOn_const (by fun_prop)
  simp only [Function.comp_apply, mul_neg_one, mul_one] at h
  rw [← h]
  have he (x : ℝ) : √(d^2-(d*x)^2) * d = d^2 * √(1-x^2) := by
    rw [show d^2-(d*x)^2=d^2*(1-x^2) by ring, Real.sqrt_mul (sq_nonneg d),
      Real.sqrt_sq hd]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sqrt_one_sub_sq, mul_comm]

private theorem sin_part (t : ℝ) :
    (∫ a in -(π/2)..π/2, √(cos t ^ 2 - sin (a-t) ^ 2) * cos (a-t)) =
    ∫ y in -cos t..cos t, √(cos t ^ 2 - y ^ 2) := by
  have h := integral_comp_mul_deriv (a := -(π/2)) (b := π/2)
    (f := fun a => sin (a-t)) (f' := fun a => cos (a-t))
    (g := fun y => √(cos t ^ 2 - y ^ 2))
    (fun a _ => by simpa using ((hasDerivAt_id' a).sub_const t).sin)
    (by fun_prop) (by fun_prop)
  simpa only [Function.comp_apply, sin_sub (-(π/2)) t, sin_sub (π/2) t, sin_neg,
    cos_neg, sin_pi_div_two, cos_pi_div_two, zero_mul, sub_zero, neg_one_mul, one_mul]
    using h

private theorem cos_part (t : ℝ) :
    (∫ a in -(π/2)..π/2, √(cos t ^ 2 - sin (a-t) ^ 2) * (-sin (a-t))) = 0 := by
  have h := integral_comp_mul_deriv (a := -(π/2)) (b := π/2)
    (f := fun a => cos (a-t)) (f' := fun a => -sin (a-t))
    (g := fun y => √(y ^ 2 - sin t ^ 2))
    (fun a _ => by simpa using ((hasDerivAt_id' a).sub_const t).cos)
    (by fun_prop) (by fun_prop)
  simp only [Function.comp_apply, cos_sub (-(π/2)) t, cos_sub (π/2) t, sin_neg,
    cos_neg, sin_pi_div_two, cos_pi_div_two, zero_mul, zero_add, neg_one_mul, one_mul] at h
  have hc (a : ℝ) : cos t ^ 2 - sin (a-t) ^ 2 = cos (a-t) ^ 2 - sin t ^ 2 := by
    linear_combination Real.cos_sq_add_sin_sq t - Real.cos_sq_add_sin_sq (a-t)
  simp_rw [hc]
  rw [h]
  have hz : EqOn (fun y => √(y ^ 2 - sin t ^ 2)) (fun _ => (0:ℝ))
      (uIcc (-sin t) (sin t)) := by
    intro y hy
    apply Real.sqrt_eq_zero_of_nonpos
    rcases mem_uIcc.mp hy with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  rw [integral_congr hz]; simp

/-- Positive-part power in the integrand, with t the half-angle. -/
theorem airy_angular (t : ℝ) (ht : t ∈ Set.Icc (-(π/2)) (π/2)) :
    (∫ a in -(π/2)..π/2, √(cos a) * √(cos (2*t-a)) * cos (2*t-a)) =
      π/2 * cos t ^ 3 := by
  let w := fun a : ℝ => √(cos t ^ 2 - sin (a-t) ^ 2)
  have h : EqOn (fun a : ℝ => √(cos a) * √(cos (2*t-a)) * cos (2*t-a))
        (fun a => cos t * (w a * cos (a-t)) - sin t * (w a * (-sin (a-t))))
        (uIcc (-(π/2)) (π/2)) := by
    intro a ha
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at ha
    have hc : cos a = cos t * cos (a-t) - sin t * sin (a-t) := by
      rw [← Real.cos_add]
      congr 1
      ring
    have hp : cos a * cos (2*t-a) = cos t ^ 2 - sin (a-t) ^ 2 := by
      rw [hc, show 2*t-a=t-(a-t) by ring, Real.cos_sub t (a-t)]
      linear_combination (cos t)^2 * Real.cos_sq_add_sin_sq (a-t) -
        (sin (a-t))^2 * Real.cos_sq_add_sin_sq t
    dsimp only [w]
    rw [← Real.sqrt_mul (Real.cos_nonneg_of_mem_Icc ha), hp,
        show 2*t-a=t-(a-t) by ring, Real.cos_sub t (a-t)]
    ring
  have hw : Continuous w := by unfold w; fun_prop
  rw [integral_congr h, integral_sub, integral_const_mul, integral_const_mul]
  · dsimp only [w]
    rw [sin_part, cos_part, semicircle_integral _ (cos_nonneg_of_mem_Icc ht)]
    ring
  · exact (show Continuous (fun a => cos t * (w a * cos (a-t))) by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun a => sin t * (w a * (-sin (a-t)))) by fun_prop).intervalIntegrable _ _

theorem airy_potential (r θ : ℝ) (hr : 0 ≤ r) (hθ : θ ∈ Icc (-π) π) :
    (∫ a in -(π/2)..π/2, √(cos a) * √(r * cos (θ-a)) * (r * cos (θ-a))) =
      π/2 * (r * √r) * cos (θ/2) ^ 3 := by
  have hh := airy_angular (θ/2) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  rw [show 2 * (θ / 2) = θ by ring] at hh
  have he (a : ℝ) : √(cos a) * √(r * cos (θ-a)) * (r * cos (θ-a)) =
      (r * √r) * (√(cos a) * √(cos (θ-a)) * cos (θ-a)) := by
    rw [Real.sqrt_mul hr]; ring
  simp_rw [he]
  rw [integral_const_mul, hh]
  ring
end Griffith
