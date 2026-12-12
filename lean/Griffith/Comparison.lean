module

public import Griffith.Scalar

/-!
# Quantitative energy comparison
The input data model a compact perturbation inside a disk of radius R.
The scalar, slicing, projection, and elastic hypotheses are explicit.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set
namespace Griffith

def amplitude (J a : ℝ) : ℝ := J * √(cos a)

def remainder (E A : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  A - E / (2 * π) * ∫ a, halfEnergy (F a) ∂angles

variable {X : Type*} [MeasurableSpace X]

/-- The rectifiable length is the mass of μ. The unrectifiable length is U.
A and L are respectively the quadratic term and the cross term. -/
def energyChange (μ : Measure X) (R A L U : ℝ) : ℝ :=
  A + L + (μ.real univ + U - R)

/-- One line family, including the projected length estimate after removing
the purely unrectifiable part. M is the integral of the projected tangent length. -/
structure Slice (R J a M : ℝ) (S : Set ℝ) (f : ℝ → ℝ) : Prop where
  compact : IsCompact S
  inside : S ⊆ Icc (-R) R
  projection : volume.real S ≤ M
  trace : TraceData R f
  line : ∀ᵐ t, t ∉ silhouette R (cos a) S → f t = amplitude J a * √(-t)

theorem directional_comparison {E J R a M : ℝ} {f : ℝ → ℝ} {S : Set ℝ}
    (hscalar : ScalarEstimate) (hR : 0 ≤ R) (hE : 0 < E) (hJ : 0 < J)
    (hcrit : E * J ^ 2 = 16 / π) (hc : 0 < cos a) (hs : Slice R J a M S f) :
    2 / π * (R * cos a ^ 2 - cos a * M) ≤
    E / (2 * π) * (halfEnergy f + amplitude J a * pairing f) := by
  have hA : 0 < amplitude J a := mul_pos hJ (sqrt_pos.mpr hc)
  have hq := slice_comparison hscalar hR hc.le (cos_le_one _) hA
    hs.inside hs.compact hs.trace hs.line
  have hδ := (excess_le hR hc.le (cos_le_one _) hs.inside).trans
    (sub_le_sub hs.projection le_rfl)
  have hnorm : E / (2 * π) * (π / 4) * J ^ 2 = 2 / π := by
    calc
      _ = E * J ^ 2 / 8 := by field_simp; ring
      _ = _ := by rw [hcrit]; ring
  have hA2 : amplitude J a ^ 2 = J ^ 2 * cos a := by
    rw [amplitude, mul_pow, sq_sqrt hc.le]
  calc
    _ = 2 / π * cos a * -(M - R * cos a) := by ring
    _ ≤ 2 / π * cos a * -excess R (silhouette R (cos a) S) :=
      mul_le_mul_of_nonneg_left (neg_le_neg hδ) (by positivity)
    _ = E / (2 * π) * (-(π / 4) * amplitude J a ^ 2 *
        excess R (silhouette R (cos a) S)) := by
      rw [← hnorm, hA2]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)

/-- The input needed from geometry, slicing, Fourier analysis and the stress
representation. No angular comparison or total energy estimate is assumed. -/
structure ComparisonData (μ : Measure X) (τ : X → ℝ) (S : ℝ → Set ℝ) (F : ℝ → ℝ → ℝ)
    (E J R A L U : ℝ) : Prop where
  radius : 0 ≤ R
  modulus : 0 < E
  jump : 0 < J
  critical : E * J ^ 2 = 16 / π
  length : 0 ≤ U
  tangent : Measurable τ
  slices : ∀ᵐ a ∂angles, Slice R J a (projected μ τ a) (S a) (F a)
  q_integrable : Integrable (fun a => halfEnergy (F a)) angles
  b_integrable : Integrable (fun a => amplitude J a * pairing (F a)) angles
  quadratic : E / (2 * π) * (∫ a, halfEnergy (F a) ∂angles) ≤ A
  cross : L = E / (2 * π) * ∫ a, amplitude J a * pairing (F a) ∂angles

variable {μ : Measure X} [IsFiniteMeasure μ] {τ : X → ℝ}
    {S : ℝ → Set ℝ} {F : ℝ → ℝ → ℝ} {E J R A L U : ℝ}

/-- Integrate the slice comparison directly. Neither measurability of the
projected sets as a family nor a uniform bound on the rescaled traces occurs. -/
theorem bulk_comparison (hscalar : ScalarEstimate)
    (d : ComparisonData μ τ S F E J R A L U) :
    remainder E A F + R - (∫ x, weight (τ x) ∂μ) ≤ A + L := by
  have h₁ : Integrable (fun a => R * cos a ^ 2) angles :=
    (continuous_integrable_angles (f := fun a => cos a ^ 2) (by fun_prop)).const_mul R
  have h₂ := integrable_weighted_projected (μ := μ) d.tangent
  have hleft : Integrable (fun a => R * cos a ^ 2 - cos a * projected μ τ a) angles :=
    h₁.sub h₂
  have hright : Integrable (fun a => halfEnergy (F a) + amplitude J a * pairing (F a))
      angles := d.q_integrable.add d.b_integrable
  have hi := integral_mono_ae (hleft.const_mul (2 / π)) (hright.const_mul (E / (2 * π)))
    (by
      filter_upwards [ae_cos_pos, d.slices] with a hc hs
      exact directional_comparison hscalar d.radius d.modulus d.jump d.critical hc hs)
  rw [integral_const_mul, integral_const_mul, integral_sub h₁ h₂,
    integral_const_mul, integral_cos_square, integral_add d.q_integrable d.b_integrable,
    mul_sub, weighted_projection_formula d.tangent,
    show 2 / π * (R * (π / 2)) = R by field_simp] at hi
  rw [remainder, d.cross]
  linarith only [hi]

/-- Quantitative bound with all three nonnegative terms retained. -/
theorem quantitative_comparison (hscalar : ScalarEstimate)
    (d : ComparisonData μ τ S F E J R A L U) :
    remainder E A F + U + (∫ x, 1 - weight (τ x) ∂μ) ≤ energyChange μ R A L U := by
  have h := bulk_comparison hscalar d
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_weight d.tangent),
    integral_const, smul_eq_mul, energyChange]
  linarith only [h]

theorem angular_nonneg (μ : Measure X) (τ : X → ℝ) :
    0 ≤ ∫ x, 1 - weight (τ x) ∂μ :=
  integral_nonneg fun x => sub_nonneg.mpr (weight_le_one (τ x))

theorem energy_nonneg (hscalar : ScalarEstimate)
    (d : ComparisonData μ τ S F E J R A L U) :
    0 ≤ energyChange μ R A L U :=
  (add_nonneg (add_nonneg (show 0 ≤ remainder E A F from sub_nonneg.mpr d.quadratic)
    d.length) (angular_nonneg μ τ)).trans (quantitative_comparison hscalar d)

/-- Equality forces vanishing Fourier remainder, zero unrectifiable length,
and horizontal tangents almost everywhere on the rectifiable part. -/
theorem equality_conditions (hscalar : ScalarEstimate)
    (d : ComparisonData μ τ S F E J R A L U) (h : energyChange μ R A L U = 0) :
    remainder E A F = 0 ∧ U = 0 ∧ (∀ᵐ x ∂μ, |cos (τ x)| = 1) := by
  have hq := quantitative_comparison hscalar d
  have hr : 0 ≤ remainder E A F := sub_nonneg.mpr d.quadratic
  have ha := angular_nonneg μ τ
  have hu := d.length
  refine ⟨?_, ?_, ae_horizontal_of_zero_defect d.tangent ?_⟩ <;> linarith

end Griffith
