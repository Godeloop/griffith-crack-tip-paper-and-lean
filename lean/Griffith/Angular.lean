module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Angular averaging for planar Griffith energy
Lebesgue angles on an open half-circle parametrize unoriented lines.
The measure on the rectifiable part of the crack is an arbitrary finite measure.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set
open scoped Interval

namespace Griffith

/-- Angular integration uses ordinary Lebesgue measure, with no averaging factor. -/
def angles : Measure ℝ := volume.restrict (Ioo (-(π / 2)) (π / 2))

instance : IsFiniteMeasure angles := by
  unfold angles
  exact Real.isFiniteMeasure_restrict_Ioo _ _

theorem ae_cos_pos : ∀ᵐ a ∂angles, 0 < cos a :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ ha => cos_pos_of_mem_Ioo ha

theorem continuous_integrable_angles {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f angles :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Normalization of the projected squared length of every unit tangent. -/
theorem integral_shift_cos_square (b : ℝ) :
    ∫ a, cos (a - b) ^ 2 ∂angles = π / 2 := by
  have h : -(π / 2) ≤ π / 2 := by linarith [Real.pi_pos]
  unfold angles
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_comp_sub_right (fun x => cos x ^ 2) b, integral_cos_sq,
    show -(π / 2) - b = (π / 2 - b) - π by ring, Real.cos_sub_pi, Real.sin_sub_pi]
  ring

theorem integral_cos_square : ∫ a, cos a ^ 2 ∂angles = π / 2 := by
  simpa using integral_shift_cos_square 0

def weight (b : ℝ) : ℝ :=
  2 / π * ∫ a, cos a * |cos (a - b)| ∂angles

/-- The exact directional defect, without any integration hypotheses. -/
theorem weight_defect (b : ℝ) :
    1 - weight b = (1 / π) * ∫ a, (cos a - |cos (a - b)|) ^ 2 ∂angles := by
  have h₁ := continuous_integrable_angles (f := fun a => cos a ^ 2) (by fun_prop)
  have h₂ := continuous_integrable_angles (f := fun a => cos (a - b) ^ 2) (by fun_prop)
  have h₃ := continuous_integrable_angles (f := fun a => cos a * |cos (a - b)|) (by fun_prop)
  have e : (fun a => (cos a - |cos (a - b)|)^2) =
      fun a => cos a ^ 2 + cos (a - b) ^ 2 - 2 * (cos a * |cos (a - b)|) := by
    funext a
    rw [sub_sq, sq_abs]
    ring
  have h₄ : Integrable (fun a => cos a ^ 2 + cos (a - b) ^ 2) angles := h₁.add h₂
  unfold weight
  rw [e, integral_sub h₄ (h₃.const_mul 2), integral_add h₁ h₂,
    integral_const_mul, integral_cos_square, integral_shift_cos_square]
  field_simp
  ring

theorem weight_le_one (b : ℝ) : weight b ≤ 1 := by
  rw [← sub_nonneg, weight_defect]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem weight_one_implies_horizontal {b : ℝ} (hb : weight b = 1) :
    |cos b| = 1 := by
  have h := weight_defect b
  rw [hb, sub_self] at h
  have he := (mul_eq_zero.mp h.symm).resolve_left (by positivity)
  have hf : Continuous (fun a => (cos a - |cos (a - b)|)^2) := by fun_prop
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall (fun a => sq_nonneg _))
    (continuous_integrable_angles hf)).mp he
  have h0 : (0 : ℝ) ∈ Ioo (-(π / 2)) (π / 2) := by
    constructor <;> linarith [pi_pos]
  have hpt := Measure.eqOn_Ioo_of_ae_eq (μ := volume) (a := -(π/2)) (b := π/2) hae hf.continuousOn continuousOn_const h0
  change (cos 0 - |cos (0 - b)|)^2 = (0 : ℝ) at hpt
  simpa using (sub_eq_zero.mp (sq_eq_zero_iff.mp hpt)).symm

section Averaging

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {τ : X → ℝ}

/-- Projected lengths counted with multiplicity via the tangent angle. -/
def projected (μ : Measure X) (τ : X → ℝ) (a : ℝ) : ℝ :=
  ∫ x, |cos (a - τ x)| ∂μ

private theorem integrable_kernel (hτ : Measurable τ) :
    Integrable (Function.uncurry fun a x => cos a * |cos (a - τ x)|) (angles.prod μ) := by
  apply (integrable_const (1 : ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry
    simp_rw [← Real.norm_eq_abs]
    exact measurable_fst.cos.mul ((measurable_fst.sub
      (hτ.comp measurable_snd)).cos.norm)
  · filter_upwards with z
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (Real.abs_cos_le_one _)

theorem integrable_weighted_projected (hτ : Measurable τ) :
    Integrable (fun a => cos a * projected μ τ a) angles := by
  simpa only [Function.uncurry_apply_pair, integral_const_mul, projected] using
    (integrable_kernel (μ := μ) hτ).integral_prod_left

theorem integrable_weight (hτ : Measurable τ) :
    Integrable (fun x => weight (τ x)) μ := by
  exact (integrable_kernel (μ := μ) hτ).integral_prod_right.const_mul _

/-- Fubini turns directional projection integrals into an integral over the crack. -/
theorem weighted_projection_formula (hτ : Measurable τ) :
    2 / π * (∫ a, cos a * projected μ τ a ∂angles) =
      ∫ x, weight (τ x) ∂μ := by
  unfold weight
  rw [integral_const_mul]
  congr 1
  simpa only [projected, integral_const_mul] using
    (integral_integral_swap (integrable_kernel (μ := μ) hτ))

/-- Saturation of the angular bound forces horizontal tangent almost everywhere. -/
theorem ae_horizontal_of_zero_defect (hτ : Measurable τ)
    (h : (∫ x, 1 - weight (τ x) ∂μ) = 0) : ∀ᵐ x ∂μ, |cos (τ x)| = 1 := by
  have hi : Integrable (fun x => 1 - weight (τ x)) μ :=
    (integrable_const 1).sub (integrable_weight hτ)
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sub_nonneg.mpr (weight_le_one (τ x))) hi).mp h
  filter_upwards [he] with x hx
  exact weight_one_implies_horizontal (sub_eq_zero.mp hx).symm

end Averaging

end Griffith
