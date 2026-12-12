module

public import Griffith.Comparison
public import Griffith.Elastic

/-!
# From Fourier data and the stress pairing to the energy comparison

The independent variables are the angle and the signed radial frequency.
The Jacobian and the two-dimensional Plancherel factor occur in both integrands.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set
namespace Griffith

structure Modes where
  pp : ℝ × ℝ → ℂ
  pq : ℝ × ℝ → ℂ
  qq : ℝ × ℝ → ℂ

def freq : Measure (ℝ × ℝ) := angles.prod volume

def jac (z : ℝ × ℝ) : ℝ := |z.2| / (2 * π) ^ 2

def Modes.full (m : Modes) (l μ : ℝ) (z : ℝ × ℝ) : ℝ :=
  jac z * modeEnergy l μ (m.pp z) (m.pq z) (m.qq z)

def Modes.retained (m : Modes) (z : ℝ × ℝ) : ℝ :=
  jac z * ‖m.qq z‖ ^ 2

/-- The full Plancherel integral and the radial slice identity are hypotheses.
The quadratic lower bound and integrability of the retained term will follow. -/
structure SpectralData (l μ A : ℝ) (m : Modes) (F : ℝ → ℝ → ℝ) : Prop where
  shear : 0 < μ
  bulk : 0 < l + μ
  integrable : Integrable (m.full l μ) freq
  measurable : AEStronglyMeasurable m.retained freq
  plancherel : A = ∫ z, m.full l μ z ∂freq
  radial : (fun a => 2 * π * ∫ r : ℝ, m.retained (a, r)) =ᵐ[angles]
    (fun a => halfEnergy (F a))

variable {l μ R A L U : ℝ} {m : Modes} {F : ℝ → ℝ → ℝ}

namespace SpectralData
variable (d : SpectralData l μ A m F)
include d

theorem pointwise (z : ℝ × ℝ) : modulus l μ * m.retained z ≤ m.full l μ z := by
  rw [Modes.retained, Modes.full, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mode_bound d.shear d.bulk _ _ _) (by unfold jac; positivity)

theorem retained_integrable : Integrable m.retained freq := by
  have he := modulus_pos d.shear d.bulk
  apply (d.integrable.const_mul (modulus l μ)⁻¹).mono' d.measurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ m.retained z by
    unfold Modes.retained jac
    positivity), ← div_eq_inv_mul, le_div_iff₀ he, mul_comm]
  exact d.pointwise z

theorem angular_integrable : Integrable (fun a => halfEnergy (F a)) angles :=
  (d.retained_integrable.integral_prod_left.const_mul (2 * π)).congr d.radial

theorem retained_integral :
    (∫ z, modulus l μ * m.retained z ∂freq) =
    modulus l μ / (2 * π) * ∫ a, halfEnergy (F a) ∂angles := by
  rw [integral_const_mul, ← integral_congr_ae d.radial, integral_const_mul,
    freq, integral_prod m.retained d.retained_integrable]
  field_simp

theorem quadratic :
    modulus l μ / (2 * π) * (∫ a, halfEnergy (F a) ∂angles) ≤ A := by
  rw [← d.retained_integral, d.plancherel]
  exact integral_mono (d.retained_integrable.const_mul _) d.integrable d.pointwise

/-- A zero remainder enforces the two Fourier equilibrium equations almost
everywhere in the signed polar coordinates. -/
theorem equilibrium (h : remainder (modulus l μ) A F = 0) :
    ∀ᵐ z ∂freq, m.pq z = 0 ∧ normalTraction l μ (m.pp z) (m.qq z) = 0 := by
  let g := fun z => m.full l μ z - modulus l μ * m.retained z
  have hi : Integrable g freq := d.integrable.sub (d.retained_integrable.const_mul _)
  have hn : 0 ≤ᵐ[freq] g := Filter.Eventually.of_forall fun z => sub_nonneg.mpr (d.pointwise z)
  have he : (∫ z, g z ∂freq) = 0 := by
    unfold g
    rw [integral_sub d.integrable (d.retained_integrable.const_mul _), d.retained_integral,
      ← d.plancherel]
    exact h
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he
  have hr : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
  have hj : ∀ᵐ z ∂freq, z.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae hr
  filter_upwards [hz, hj] with z hzero hz'
  have hjac : 0 < jac z := by unfold jac; positivity
  have hmode : m.full l μ z = modulus l μ * m.retained z := sub_eq_zero.mp hzero
  rw [Modes.full, Modes.retained, mul_left_comm (modulus l μ)] at hmode
  exact (mode_equality d.shear d.bulk _ _ _).mp (mul_left_cancel₀ hjac.ne' hmode)

end SpectralData

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {τ : X → ℝ} {S : ℝ → Set ℝ}

/-- Geometric, line, and mixed-term input in the original physical constants.
The cross term uses the stress coefficient C rather than the opening coefficient J. -/
structure ModeData (ν : Measure X) (τ : X → ℝ) (S : ℝ → Set ℝ) (F : ℝ → ℝ → ℝ)
    (l μ R A L U : ℝ) (m : Modes) : Prop where
  spectral : SpectralData l μ A m F
  radius : 0 ≤ R
  length : 0 ≤ U
  tangent : Measurable τ
  slices : ∀ᵐ a ∂angles, IsCompact (S a) ∧ S a ⊆ Icc (-R) R ∧
    volume.real (S a) ≤ projected ν τ a ∧ TraceData R (F a) ∧
    (∀ᵐ t, t ∉ silhouette R (cos a) (S a) →
      F a t = cos a * (opening (modulus l μ) * √(-t / cos a)))
  mixed_integrable : Integrable (fun a => √(cos a) * pairing (F a)) angles
  mixed : L = 4 * stressCoeff (modulus l μ) / π *
    ∫ a, √(cos a) * pairing (F a) ∂angles

theorem ModeData.comparison (d : ModeData ν τ S F l μ R A L U m) :
    ComparisonData ν τ S F (modulus l μ) (opening (modulus l μ)) R A L U := by
  have he := modulus_pos d.spectral.shear d.spectral.bulk
  obtain ⟨hcrit, hstress⟩ := critical_constants he
  refine ⟨d.radius, he, ?_, ?_, d.length, d.tangent, ?_,
    d.spectral.angular_integrable, ?_, d.spectral.quadratic, ?_⟩
  · unfold opening
    positivity
  · rw [show 16 / π = 8 * (2 / π) by ring, ← hcrit]
    ring
  · filter_upwards [ae_cos_pos, d.slices] with a hc hs
    obtain ⟨hk, hin, hproj, htrace, hline⟩ := hs
    refine ⟨hk, hin, hproj, htrace, ?_⟩
    filter_upwards [hline] with t ht hn
    exact (ht hn).trans (line_opening _ _ _ hc)
  · simpa only [amplitude, mul_assoc] using d.mixed_integrable.const_mul (opening (modulus l μ))
  · simp_rw [amplitude, mul_assoc (opening (modulus l μ))]
    rw [d.mixed, hstress, integral_const_mul]
    ring

/-- Conditional comparison and the necessary equality conditions using only
the scalar estimate and the mode data, for arbitrary finite crack measures. -/
theorem comparison_from_modes [IsFiniteMeasure ν] (hscalar : ScalarEstimate)
    (d : ModeData ν τ S F l μ R A L U m) :
    0 ≤ energyChange ν R A L U ∧
    (energyChange ν R A L U = 0 → U = 0 ∧ (∀ᵐ x ∂ν, |cos (τ x)| = 1) ∧
      (∀ᵐ z ∂freq, m.pq z = 0 ∧ normalTraction l μ (m.pp z) (m.qq z) = 0)) := by
  refine ⟨energy_nonneg hscalar d.comparison, fun h => ?_⟩
  obtain ⟨hr, hu, ht⟩ := equality_conditions hscalar d.comparison h
  exact ⟨hu, ht, d.spectral.equilibrium hr⟩

end Griffith
