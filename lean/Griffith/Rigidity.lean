module
public import Griffith.ResidualLength
public import Griffith.SlitRecovery
public import Griffith.StripCover
public import Griffith.FirstVariation
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Equality for the planar Griffith opening field

The extra classical input is interior real analyticity for weak solutions
of the constant-coefficient homogeneous Lamé system. No condition is imposed
on the boundary of the open region. Only the equality result uses this input.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open Griffith.ScalarBridge
namespace Griffith.Planar

/-- General interior regularity on an open set. The closed set in the field
data merely designates the complement of its Sobolev domain. -/
def LameRegularity : Prop :=
  ∀ l μ : ℝ, 0 < μ → 0 < l+μ → ∀ v : Pair, IsClosed v.crack →
    localSquare v.crack v.u → localSquare v.crack v.dx → localSquare v.crack v.dy →
    weak v.crack v.u v.dx 1 → weak v.crack v.u v.dy Complex.I →
    ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ v.crackᶜ → WeakEquilibrium l μ v Ω →
      ∃ f : ℂ → ℂ, AnalyticOnNhd ℝ f Ω ∧ v.u =ᵐ[volume.restrict Ω] f

theorem analytic_agreement {v u f g : ℂ → ℂ} {Ω U : Set ℂ}
    (ho : IsOpen Ω) (hc : IsConnected Ω) (hU : IsOpen U)
    (hne : U.Nonempty) (hs : U ⊆ Ω)
    (hf : AnalyticOnNhd ℝ f Ω) (hg : AnalyticOnNhd ℝ g Ω)
    (hv : v =ᵐ[volume.restrict Ω] f) (hu : u =ᵐ[volume.restrict Ω] g)
    (he : v =ᵐ[volume.restrict U] u) : v =ᵐ[volume.restrict Ω] u := by
  obtain ⟨x,hx⟩ := hne
  have hv' : f =ᵐ[volume.restrict U] v := ae_restrict_of_ae_restrict_of_subset hs hv.symm
  have hu' : u =ᵐ[volume.restrict U] g := ae_restrict_of_ae_restrict_of_subset hs hu
  have he' : f =ᵐ[volume.restrict U] g := hv'.trans (he.trans hu')
  have hfg := Measure.eqOn_open_of_ae_eq he' hU
    (hf.continuousOn.mono hs) (hg.continuousOn.mono hs)
  have hn : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfg hy
  have hall := hf.eqOn_of_preconnected_of_eventuallyEq hg hc.isPreconnected (hs hx) hn
  filter_upwards [hv,hu,ae_restrict_mem ho.measurableSet] with y hy hy' hΩ
  exact hy.trans ((hall hΩ).trans hy'.symm)

theorem analytic_local_minimum (reg : LameRegularity)
    {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) {v : Pair} (hv : Admissible l μ v)
    {Ω : Set ℂ} (ho : IsOpen Ω) (hs : Ω ⊆ v.crackᶜ) (h : LocalMinimum l μ v Ω) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℝ f Ω ∧ v.u =ᵐ[volume.restrict Ω] f :=
  reg l μ hm hl v hv.closed hv.squareU hv.squareX hv.squareY hv.weakX hv.weakY
    Ω ho hs (first_variation hm hl hv hs h)

/-- This route to local equilibrium uses compact displacement variations.
It does not require a converse Fourier theorem for distributions. -/
theorem displacement_rigidity (h : Conjecture) (reg : LameRegularity)
    {l μ : ℝ} {v : Pair} {B : Set ℂ}
    (hm : 0 < μ) (hl : 0 < l+μ) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hmatch : Matches v (tip l μ) B)
    (he : energy l μ v B = energy l μ (tip l μ) B)
    (hc : IsClosed (Complex.im '' v.crack)) (hz : volume (Complex.im '' v.crack) = 0) :
    v.u =ᵐ[volume] tipU l μ := by
  have hu := (h l μ hm hl).1
  have selfMatch : Matches (tip l μ) (tip l μ) B :=
    ⟨∅,isCompact_empty, empty_subset _, rfl, Filter.EventuallyEq.rfl⟩
  apply strip_cover hb hmatch hc hz rfl
  intro Ω hΩ hconn hΩv hΩu U hU hn hsub hagree
  obtain ⟨f,hf,hf'⟩ := analytic_local_minimum reg hm hl hv hΩ hΩv
    (local_minimum h hm hl ho hb hv hmatch he hΩv)
  obtain ⟨g,hg,hg'⟩ := analytic_local_minimum reg hm hl hu hΩ hΩu
    (local_minimum h hm hl ho hb hu selfMatch rfl hΩu)
  exact analytic_agreement hΩ hconn hU hn hsub hf hg hf' hg' hagree

theorem rigidity_from_classical
    (bd : BonnetDavid) (trace : HalfPlaneTrace) (green : HalfPlaneGreen)
    (extension : PoissonFacts) (acl : SobolevSlices) (geom : GeometryFacts)
    (reg : LameRegularity) {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ) : Rigidity l μ := by
  intro v B ho hb hv hmatch he
  have h := conjecture_from_classical bd trace green extension acl geom
  obtain ⟨hc,hz,_⟩ := equality_from_classical bd trace green extension acl geom
    hm hl ho hb hv hmatch he.symm
  have hd := displacement_rigidity h reg hm hl ho hb hv hmatch he.symm hc hz
  have hs := slit_recovery acl hm hl hv hd
  have hk : v.crack \ B = (tip l μ).crack \ B := by
    obtain ⟨A,_,hAB,hA,_⟩ := hmatch
    ext x
    have hiff : x ∈ v.crack \ A ↔ x ∈ (tip l μ).crack \ A := by rw [hA]
    by_cases hx : x ∈ B
    · simp [hx]
    simpa [hx, mt (@hAB x) hx] using hiff
  exact ⟨hd,hs,residual_length_zero ho hb hv (h l μ hm hl).1 hk hz hd hs he.symm⟩

/-- The comparison and both directions of the equality assertion for arbitrary
bounded open sets, including those whose boundary has positive area. -/
theorem comparison_and_rigidity
    (bd : BonnetDavid) (trace : HalfPlaneTrace) (green : HalfPlaneGreen)
    (extension : PoissonFacts) (acl : SobolevSlices) (geom : GeometryFacts)
    (reg : LameRegularity)
    {l μ : ℝ} {v : Pair} {B : Set ℂ}
    (hm : 0 < μ) (hl : 0 < l+μ) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hk : v.crack \ B = slit \ B)
    (he : v.u =ᵐ[volume.restrict Bᶜ] tipU l μ) :
    energy l μ (tip l μ) B ≤ energy l μ v B ∧
    (energy l μ v B = energy l μ (tip l μ) B ↔
      v.u =ᵐ[volume] tipU l μ ∧ slit ⊆ v.crack ∧ length (v.crack \ slit) = 0) := by
  have h := open_from_classical bd trace green extension acl geom l μ hm hl
  refine ⟨h.2 v B ho hb hv hk he, ?_, fun ⟨hd,hs,hn⟩ => energy_eq_of_same_pair hv hd hs hn B⟩
  intro heq
  obtain ⟨R,hR⟩ := hb.closure.subset_ball (0:ℂ)
  have hM : Matches v (tip l μ) (Metric.ball 0 R) := by
    refine ⟨closure B, hb.isCompact_closure, hR, ?_,
      ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr subset_closure) he⟩
    ext x
    have hiff : x ∈ v.crack \ B ↔ x ∈ slit \ B := by rw [hk]
    by_cases hx : x ∈ closure B
    · simp [hx]
    simpa [tip,hx, mt (@subset_closure ℂ _ B x) hx] using hiff
  have hd := open_delta_outside acl hv h.1 ho hk he
  have hc := cancel_exterior hv h.1 ho Metric.isOpen_ball Metric.isBounded_ball
    (subset_closure.trans hR) hk hd
  rw [heq, sub_self, sub_eq_zero] at hc
  exact rigidity_from_classical bd trace green extension acl geom reg hm hl v _
    Metric.isOpen_ball Metric.isBounded_ball hv hM hc.symm

end Griffith.Planar
