module
public import Griffith.MixedBridge
public import Griffith.AverageProof
public import Griffith.PolarProof
public import Griffith.GeometryBridge
public import Griffith.SlicingBridge
public import Griffith.StrainBridge
public import Griffith.ScalarBridge

/-! Assembly of the planar energy comparison for arbitrary compact changes.
No premise prescribes a property of the unknown Griffith competitor beyond
admissibility and exterior agreement. Intermediate data are constructed here. -/

@[expose] public noncomputable section
open MeasureTheory Set Real
open Griffith.ScalarBridge
namespace Griffith.Planar

/-- The distributional chain rule for the pullback along a linear submersion
onto the real line. The one-dimensional input is fully arbitrary. -/
def LinearPullback : Prop :=
  ∀ (f g : ℝ → ℝ), W2line f g → ∀ (a : ℝ) (i j : Bool) (b : ℝ),
    W2 i j (fun x => b * f (project a x))
      (fun x => b * (unit i a * unit j a * g (project a x)))

theorem makeWeakRules (hp : W2line (fun t => (√t)^3) (fun t => 3/4*(√t)⁻¹))
    (hl : LinearPullback) : WeakRules :=
  ⟨smoothThree,hp,hl,chord_bound,weak_average,identify_weak⟩

/-- The explicit reference pair satisfies all the planar admissibility tests. -/
theorem reference_admissible (l μ : ℝ) : Admissible l μ (Planar.tip l μ) :=
  tip_admissible polarRules weak_of_classical slit_length l μ

theorem data_of_analysis (w : WeakRules) (fourier : FourierFacts)
    (acl : SobolevSlices) (geom : GeometryFacts)
    {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) : AnalyticInput l μ := by
  intro v B ho hb hv matchesExt
  obtain ⟨R,T,τ,gd⟩ := geometry_bridge geom ho hb hv matchesExt
  have hu := reference_admissible l μ
  have sd := strain_difference hm hl hv hu ho hb matchesExt
  obtain ⟨hs,ht⟩ := fourier_bridge fourier hm hl ho gd.encloses gd.radius
    sd.xx sd.xy sd.yy sd.outside
  obtain ⟨hi,he⟩ := mixed_bridge polarRules w hm hl gd.encloses sd.xx sd.xy sd.yy sd.outside
  refine ⟨R,T,τ,gd.encloses,gd.part,gd.finite,sd.integrable,gd.surface,gd.radius,
    gd.tangent,hs,gd.projection,ht,?_,hi,he⟩
  exact slicing_of_sobolev acl hm hl hv hu matchesExt

theorem comparison_via_analysis (w : WeakRules) (fourier : FourierFacts)
    (acl : SobolevSlices) (geom : GeometryFacts) (bd : BonnetDavid)
    (st : TipFacts) (green : GreenFormula) (poisson : PoissonFacts) : Conjecture :=
  conjecture_of_inputs (scalar_of_classical bd st green poisson)
    (fun l μ _ _ => reference_admissible l μ)
    (fun _ _ hm hl => data_of_analysis w fourier acl geom hm hl)

end Griffith.Planar
