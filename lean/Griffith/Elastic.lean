module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Fourier-mode elastic energy in the orthonormal frame (p,q).
x, y, z are the complex entries pp, pq, qq of the transformed strain. -/
@[expose] public noncomputable section
namespace Griffith
open Real

def modulus (l μ : ℝ) : ℝ := 4 * μ * (l+μ) / (l+2*μ)
def opening (E : ℝ) : ℝ := 4 / √(π * E)
def stressCoeff (E : ℝ) : ℝ := √E / (2 * √π)

theorem modulus_pos {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) :
    0 < modulus l μ := by
  have hd : 0 < l+2*μ := by linarith
  unfold modulus
  positivity

theorem critical_constants {E : ℝ} (he : 0 < E) :
    E * opening E ^ 2 / 8 = 2 / π ∧ stressCoeff E = E * opening E / 8 := by
  have hp := Real.pi_pos
  unfold opening stressCoeff
  constructor
  · rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ π * E)]
    field_simp
    ring
  · rw [Real.sqrt_mul hp.le]
    field_simp
    nlinarith [Real.sq_sqrt he.le]

def modeEnergy (l μ : ℝ) (x y z : ℂ) : ℝ :=
  2*μ*(‖x‖^2+2*‖y‖^2+‖z‖^2) + l*‖x+z‖^2

def normalTraction (l μ : ℝ) (x z : ℂ) : ℂ := ↑(l+2*μ) * x + ↑l * z

theorem mode_identity {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) (x y z : ℂ) :
    modeEnergy l μ x y z = modulus l μ * ‖z‖^2 + 4*μ*‖y‖^2 +
      ‖normalTraction l μ x z‖^2 / (l+2*μ) := by
  have hd : 0 < l+2*μ := by linarith
  unfold modeEnergy modulus normalTraction
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

theorem mode_bound {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) (x y z : ℂ) :
    modulus l μ * ‖z‖^2 ≤ modeEnergy l μ x y z := by
  have hd : 0 < l+2*μ := by linarith
  rw [mode_identity hm hl]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

theorem mode_equality {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) (x y z : ℂ) :
    modeEnergy l μ x y z = modulus l μ * ‖z‖^2 ↔
    y = 0 ∧ normalTraction l μ x z = 0 := by
  have hd : 0 < l+2*μ := by linarith
  rw [mode_identity hm hl]
  constructor
  · intro h
    constructor
    · by_contra hy
      have h₁ : 0 < 4*μ*‖y‖^2 := by positivity
      have h₂ : 0 ≤ ‖normalTraction l μ x z‖^2 / (l+2*μ) := by positivity
      linarith
    · by_contra hn
      have h₁ : 0 ≤ 4*μ*‖y‖^2 := by positivity
      have h₂ : 0 < ‖normalTraction l μ x z‖^2 / (l+2*μ) := by positivity
      linarith
  · rintro ⟨hy,hn⟩
    simp [hy,hn]

theorem line_opening (J c t : ℝ) (hc : 0 < c) :
    c * (J * √(-t / c)) = (J * √c) * √(-t) := by
  rw [Real.sqrt_div' _ hc.le]
  have hp := Real.sqrt_pos.mpr hc
  field_simp
  rw [Real.sq_sqrt hc.le]
  ring
end Griffith
