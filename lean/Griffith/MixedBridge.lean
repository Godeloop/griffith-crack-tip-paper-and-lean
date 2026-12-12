module
public import Griffith.Pairing
public import Griffith.FourierBridge

/-! The mixed term follows from the displacement, the Airy integral, the chain
rule, and absolute Fubini estimates. No stress identity is an input. -/
@[expose] public noncomputable section
open MeasureTheory Set Real
namespace Griffith.Planar

theorem flux_slice {D : ℂ → Sym} (a : ℝ)
    (hi : Integrable (fun x => fluxKernel D x a)) :
    (∫ x, fluxKernel D x a) = √(cos a) * pairing (lines D a) := by
  let f := fun x => fluxKernel D x a
  have h : Integrable (f ∘ frame a) (volume.prod volume) :=
    (frame_preserving a).integrable_comp_of_integrable hi
  rw [← (frame_preserving a).integral_comp (frame a).measurableEmbedding f]
  change (∫ z, (f ∘ frame a) z ∂volume.prod volume) = _
  rw [integral_prod _ h]
  simp only [Function.comp_apply, f, fluxKernel, ker, frame_apply, project_coords, integral_const_mul,
    pairing, lines]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

theorem mixed_bridge {v : Pair} {B : Set ℂ} {R l μ : ℝ}
    (cal : PolarRules) (w : WeakRules) (hm : 0 < μ) (hl : 0 < l+μ)
    (hB : B ⊆ Metric.ball 0 R)
    (hxx : MemLp (fun x => (delta v (tip l μ) x).xx) 2)
    (hxy : MemLp (fun x => (delta v (tip l μ) x).xy) 2)
    (hyy : MemLp (fun x => (delta v (tip l μ) x).yy) 2)
    (hs : ∀ᵐ x, x ∉ B → delta v (tip l μ) x = ⟨0,0,0⟩) :
    Integrable (fun a => √(cos a) * pairing (lines (delta v (tip l μ)) a)) angles ∧
    interactionTerm l μ v (tip l μ) B = 4 * stressCoeff (modulus l μ) / π *
      ∫ a, √(cos a) * pairing (lines (delta v (tip l μ)) a) ∂angles := by
  let D := delta v (tip l μ)
  have hi := flux_integrable cal w hxx hxy hyy hB hs
  have he : (fun a => ∫ x, fluxKernel D x a) =ᵐ[angles]
      fun a => √(cos a) * pairing (lines D a) :=
    hi.prod_left_ae.mono fun a ha => flux_slice a ha
  refine ⟨hi.integral_prod_right.congr he, ?_⟩
  change (∫ x in B, mix l μ (strain (tip l μ) x) (D x)) =
    4 * stressCoeff (modulus l μ) / π * (∫ a, √(cos a) * pairing (lines D a) ∂angles)
  have hz : ∀ᵐ x, x ∉ B → mix l μ (strain (tip l μ) x) (D x) = 0 := by
    filter_upwards [hs] with x hx h
    simp [D,hx h,mix]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz, ← integral_congr_ae he,
    ← integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [off_slit,stress_kernel cal w hm hl] with x hx he'
  exact he' hx _
end Griffith.Planar
