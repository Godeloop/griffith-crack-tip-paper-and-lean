module

public import Griffith.Angular

/-!
# From the scalar bound to the signed projected length
The one-dimensional variational bound is an explicit hypothesis. The energy,
its homogeneity, admissibility under rescaling, and the length bound use
Lebesgue integrals and Lebesgue measure on the actual line.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set

namespace Griffith

def density (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) ^ 2 / (z.1 - z.2) ^ 2

def halfEnergy (f : ℝ → ℝ) : ℝ :=
  1 / (2 * π) * ∫ z : ℝ × ℝ, density f z

/-- The kernel vanishes on the negative half-line and at zero. -/
def pairing (f : ℝ → ℝ) : ℝ :=
  ∫ t, f t / √t

def excess (R : ℝ) (P : Set ℝ) : ℝ :=
  volume.real (P ∩ Icc (-R) R) - R

def silhouette (R c : ℝ) (S : Set ℝ) : Set ℝ :=
  Iic (-(R * c)) ∪ S

/-- L² membership, finite Gagliardo energy, integrability against the kernel,
and essential support in the radius-R interval. -/
structure TraceData (R : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : AEStronglyMeasurable f volume
  square : Integrable (fun t => f t ^ 2)
  seminorm : Integrable (density f)
  kernel : Integrable (fun t => f t / √t)
  support : ∀ᵐ t, t ∉ Icc (-R) R → f t = 0

/-- The scalar input, with R simultaneously enclosing the support and
the changes to the reference half-line. No restriction on the sign of the excess. -/
def ScalarEstimate : Prop :=
  ∀ (R : ℝ) (P : Set ℝ) (h : ℝ → ℝ), 0 ≤ R → IsClosed P →
    (∀ t, t ∉ Icc (-R) R → (t ∈ P ↔ t ≤ 0)) →
    TraceData R h → (∀ᵐ t, t ∉ P → √(-t) + h t = 0) →
    -(π / 4) * excess R P ≤ halfEnergy h - pairing h

theorem density_mul (b : ℝ) (f : ℝ → ℝ) :
    density (fun t => b * f t) = fun z => b ^ 2 * density f z := by
  funext z
  unfold density
  ring

theorem pairing_mul (b : ℝ) (f : ℝ → ℝ) :
    pairing (fun t => b * f t) = b * pairing f := by
  unfold pairing
  simp_rw [mul_div_assoc]
  rw [integral_const_mul]

theorem halfEnergy_mul (b : ℝ) (f : ℝ → ℝ) :
    halfEnergy (fun t => b * f t) = b ^ 2 * halfEnergy f := by
  unfold halfEnergy
  rw [density_mul, integral_const_mul]
  ring

theorem TraceData.mul {R : ℝ} {f : ℝ → ℝ} (hf : TraceData R f) (b : ℝ) :
    TraceData R (fun t => b * f t) where
  measurable := hf.measurable.const_mul _
  square := by simpa only [mul_pow] using hf.square.const_mul (b ^ 2)
  seminorm := by rw [density_mul]; exact hf.seminorm.const_mul _
  kernel := by simpa only [mul_div_assoc] using hf.kernel.const_mul b
  support := by
    filter_upwards [hf.support] with t ht hn
    rw [ht hn, mul_zero]

section Slice

variable {R c A : ℝ} {S : Set ℝ} {F : ℝ → ℝ}

theorem silhouette_outside (hR : 0 ≤ R) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hS : S ⊆ Icc (-R) R) (t : ℝ) (ht : t ∉ Icc (-R) R) :
    t ∈ silhouette R c S ↔ t ≤ 0 := by
  have htS : t ∉ S := fun h => ht (hS h)
  simp only [silhouette, mem_union, mem_Iic, htS, or_false]
  constructor
  · intro h
    linarith [mul_nonneg hR hc]
  · intro h
    have hlt : t < -R := lt_of_not_ge fun hh => ht ⟨hh, h.trans hR⟩
    linarith [mul_le_of_le_one_right hR hc']

theorem excess_le (hR : 0 ≤ R) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hS : S ⊆ Icc (-R) R) :
    excess R (silhouette R c S) ≤ volume.real S - R * c := by
  have eq : silhouette R c S ∩ Icc (-R) R = Icc (-R) (-(R * c)) ∪ S := by
    ext t
    constructor
    · rintro ⟨(h | h), ht⟩
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨Or.inl h.2, h.1, h.2.trans (by linarith [mul_nonneg hR hc])⟩
      · exact ⟨Or.inr h, hS h⟩
  have h := measureReal_union_le (μ := volume) (Icc (-R) (-(R * c))) S
  rw [Real.volume_real_Icc_of_le (neg_le_neg (mul_le_of_le_one_right hR hc'))] at h
  rw [excess, eq]
  linarith

/-- Rescale a single line trace. Small positive amplitudes are allowed. -/
theorem slice_comparison (hs : ScalarEstimate) (hR : 0 ≤ R) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hA : 0 < A) (hS : S ⊆ Icc (-R) R) (hk : IsCompact S)
    (hf : TraceData R F)
    (hline : ∀ᵐ t, t ∉ silhouette R c S → F t = A * √(-t)) :
    -(π / 4) * A ^ 2 * excess R (silhouette R c S) ≤ halfEnergy F + A * pairing F := by
  have hh : ∀ᵐ t, t ∉ silhouette R c S → √(-t) + (-A⁻¹) * F t = 0 := by
    filter_upwards [hline] with t ht hn
    rw [ht hn]
    field_simp
    ring
  have h := hs R _ _ hR (isClosed_Iic.union hk.isClosed)
    (silhouette_outside hR hc hc' hS) (hf.mul (-A⁻¹)) hh
  rw [halfEnergy_mul, pairing_mul] at h
  calc
    _ = A ^ 2 * (-(π / 4) * excess R (silhouette R c S)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg A)
    _ = _ := by field_simp; ring

end Slice
end Griffith
