module
public import Griffith.Classical
public import Griffith.VerticalProjection
public import Griffith.BallComparison

/-! The comparison in balls and the first necessary conditions for equality.
The displacement rigidity statement is separate. -/

@[expose] public noncomputable section
open MeasureTheory Set Real
open Griffith.ScalarBridge
namespace Griffith.Planar

theorem ball_from_classical
    (bd : BonnetDavid) (trace : HalfPlaneTrace) (green : HalfPlaneGreen)
    (extension : PoissonFacts) (acl : SobolevSlices) (geom : GeometryFacts) :
    BallConjecture :=
  conjecture_iff_ball.mp (conjecture_from_classical bd trace green extension acl geom)

/-- Use the same decomposition for the comparison and the vertical projection. -/
theorem reduction_for_geometry (acl : SobolevSlices)
    {l μ R : ℝ} {v : Pair} {B T : Set ℂ} {τ : ℂ → ℝ}
    (hm : 0 < μ) (hl : 0 < l+μ) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hmatch : Matches v (tip l μ) B)
    (gd : GeometryData v B R T τ) : Reduction l μ v B R T τ := by
  have hu := reference_admissible l μ
  have sd := strain_difference hm hl hv hu ho hb hmatch
  obtain ⟨hs,ht⟩ := fourier_reduction hm hl ho gd.encloses gd.radius
    sd.xx sd.xy sd.yy sd.outside
  obtain ⟨hi,he⟩ := mixed_of_competitor hm hl ho hb hv hmatch
  refine ⟨gd.encloses,gd.part,gd.finite,sd.integrable,gd.surface,gd.radius,
    gd.tangent,hs,gd.projection,ht,?_,hi,he⟩
  exact slicing_of_sobolev acl hm hl hv hu hmatch

/-- The entire vertical projection is closed and null. Its direction cannot be
chosen by specializing an almost-everywhere statement in the angle. -/
theorem equality_from_classical
    (bd : BonnetDavid) (trace : HalfPlaneTrace) (green : HalfPlaneGreen)
    (extension : PoissonFacts) (acl : SobolevSlices) (geom : GeometryFacts)
    {l μ : ℝ} {v : Pair} {B : Set ℂ}
    (hm : 0 < μ) (hl : 0 < l+μ) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hmatch : Matches v (tip l μ) B)
    (he : energy l μ v B = energy l μ (tip l μ) B) :
    let m := modes (delta v (tip l μ))
    IsClosed (Complex.im '' v.crack) ∧ volume (Complex.im '' v.crack) = 0 ∧
    (∀ᵐ z ∂freq, m.pq z = 0 ∧ normalTraction l μ (m.pp z) (m.qq z) = 0) := by
  obtain ⟨R,T,τ,gd,hvert⟩ := geometry_with_vertical geom ho hb hv hmatch
  have d := reduction_for_geometry acl hm hl ho hb hv hmatch gd
  obtain ⟨hz,hh,hq⟩ := necessary_of_equality (scalar_of_half_plane bd trace green extension)
    (reference_admissible _ _) hv ho hb hmatch d he
  exact ⟨vertical_closed hv.closed hmatch,hvert hz hh,hq⟩

end Griffith.Planar
