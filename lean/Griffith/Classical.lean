module
public import Griffith.PullbackProof
public import Griffith.PowerProof
public import Griffith.ScalarField

/-!
# Planar Griffith comparison with classical analytic and geometric hypotheses

The main entry point is `conjecture_from_classical`. The hypotheses are
listed in the theorem type. They do not include a Griffith comparison,
a Griffith energy identity, or facts about a specific elastic competitor.
-/

@[expose] public noncomputable section
open MeasureTheory Set Real
open Griffith.ScalarBridge
namespace Griffith.Planar

theorem weakRules : WeakRules := makeWeakRules power_three pullback_rule

/-- The angular stress formula is now an actual consequence of the Airy integral. -/
theorem stress_representation {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) :
    ∀ᵐ x, ∀ d : Sym, mix l μ (strain (tip l μ) x) d =
      4 * stressCoeff (modulus l μ) / π * ∫ a, ker a x * qq a d ∂angles := by
  filter_upwards [off_slit,stress_kernel polarRules weakRules hm hl] with x hx he
  exact he hx

/-- This version of the mixed pairing has no distributional inputs. -/
theorem mixed_of_competitor {v : Pair} {B : Set ℂ} {l μ : ℝ}
    (hm : 0 < μ) (hl : 0 < l+μ) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hmatch : Matches v (tip l μ) B) :
    Integrable (fun a => √(cos a) * pairing (lines (delta v (tip l μ)) a)) angles ∧
    interactionTerm l μ v (tip l μ) B = 4 * stressCoeff (modulus l μ) / π *
      ∫ a, √(cos a) * pairing (lines (delta v (tip l μ)) a) ∂angles := by
  obtain ⟨R,hB⟩ := hb.subset_ball 0
  have sd := strain_difference hm hl hv (reference_admissible _ _) ho hb hmatch
  exact mixed_bridge polarRules weakRules hm hl hB sd.xx sd.xy sd.yy sd.outside

theorem analytic_of_classical (acl : SobolevSlices) (geom : GeometryFacts)
    {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) : AnalyticInput l μ :=
  data_of_analysis weakRules fourierFacts acl geom hm hl

/-- Main result. The seven external principles are kept visible. The
two fields in GeometryFacts are the projection and area theorems.
No equality/uniqueness claim is part of Conjecture. -/
theorem conjecture_from_classical
    (bd : BonnetDavid) (trace : HalfPlaneTrace) (green : HalfPlaneGreen)
    (extension : PoissonFacts) (acl : SobolevSlices) (geom : GeometryFacts) :
    Conjecture :=
  conjecture_of_inputs (scalar_of_half_plane bd trace green extension)
    (fun l μ _ _ => reference_admissible l μ)
    (fun _ _ hm hl => analytic_of_classical acl geom hm hl)

end Griffith.Planar
