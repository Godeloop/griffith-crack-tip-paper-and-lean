module

public import Griffith.Planar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Convex.Topology

/-!
# Propagation of equality through horizontal strips

A closed null set of excluded heights leaves a countable cover by open
horizontal strips with rational endpoints. Every nonempty strip meets
the region where the displacements already agree. Local continuation on
connected open subsets of the common domain then gives planar equality.
-/

@[expose] public noncomputable section
open MeasureTheory Set

namespace Griffith.Planar

private theorem ae_height_avoids {N : Set ℝ} (hn : volume N = 0) :
    ∀ᵐ z : ℂ, z.im ∉ N := by
  have ht : ∀ᵐ t : ℝ, t ∉ N := by simp only [ae_iff, not_not, ofPred_mem_eq, hn]
  have hp : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), p.2 ∉ N :=
    Measure.quasiMeasurePreserving_snd.ae ht
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

/-- Null exceptional subsets may depend on the strip. Rational endpoints
keep their union null. Neither displacement needs a continuous representative. -/
private theorem ae_of_horizontal_strips {f g : ℂ → ℂ} {N : Set ℝ}
    (hc : IsClosed N) (hn : volume N = 0)
    (hs : ∀ l r : ℝ, l < r → Ioo l r ⊆ Nᶜ →
       f =ᵐ[volume.restrict (Complex.im ⁻¹' Ioo l r)] g) : f =ᵐ[volume] g := by
  have h : ∀ᵐ z : ℂ, ∀ p q : ℚ, (p : ℝ) < q → Ioo (p : ℝ) q ⊆ Nᶜ →
      z.im ∈ Ioo (p : ℝ) q → f z = g z := by
    apply ae_all_iff.mpr
    intro p
    apply ae_all_iff.mpr
    intro q
    by_cases hpq : (p : ℝ) < q
    · by_cases hi : Ioo (p : ℝ) q ⊆ Nᶜ
      · have he := ae_imp_of_ae_restrict (hs p q hpq hi)
        filter_upwards [he] with z hz
        exact fun _ _ hmem => hz hmem
      · exact Filter.Eventually.of_forall fun _ _ h => (hi h).elim
    · exact Filter.Eventually.of_forall fun _ h => (hpq h).elim
  filter_upwards [ae_height_avoids hn,h] with z hz hall
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hc.isOpen_compl.mem_nhds (show z.im ∈ Nᶜ from hz))
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hlr.1
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlr.2
  refine hall p q (hp'.trans hq) ?_ ⟨hp',hq⟩
  exact fun t ht => hsub ⟨hp.trans ht.1, ht.2.trans hq'⟩

/-- Local uniqueness on connected common subdomains implies equality of the
two displacements almost everywhere if the new crack has closed null
vertical projection and the reference crack is the horizontal slit. -/
theorem strip_cover {v u : Pair} {B : Set ℂ} (hb : Bornology.IsBounded B)
    (hmatch : Matches v u B)
    (hc : IsClosed (Complex.im '' v.crack)) (hz : volume (Complex.im '' v.crack) = 0)
    (hk : u.crack = slit)
    (hlocal : ∀ Ω : Set ℂ, IsOpen Ω → IsConnected Ω → Ω ⊆ v.crackᶜ → Ω ⊆ u.crackᶜ →
      ∀ U : Set ℂ, IsOpen U → U.Nonempty → U ⊆ Ω → v.u =ᵐ[volume.restrict U] u.u →
        v.u =ᵐ[volume.restrict Ω] u.u) :
    v.u =ᵐ[volume] u.u := by
  obtain ⟨A,hA,hAB,_,he⟩ := hmatch
  obtain ⟨R,hR⟩ := hb.subset_ball (0 : ℂ)
  let N := (Complex.im '' v.crack) ∪ {0}
  have hclosed : IsClosed N := hc.union isClosed_singleton
  have hnull : volume N = 0 := measure_union_null hz (measure_singleton _)
  apply ae_of_horizontal_strips hclosed hnull
  intro l r hlr hN
  let Ω := Complex.im ⁻¹' Ioo l r
  have ho : IsOpen Ω := isOpen_Ioo.preimage Complex.continuous_im
  obtain ⟨s,hs⟩ := exists_between hlr
  let z : ℂ := ⟨R,s⟩
  have hmem : z ∈ Ω := hs
  have hout : z ∉ A := by
    intro ha
    have hlt := hR (hAB ha)
    rw [Metric.mem_ball, dist_zero_right] at hlt
    exact (not_lt.mpr ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))) hlt
  have hconn : IsConnected Ω :=
    ((convex_Ioo l r).linear_preimage Complex.imLm).isConnected ⟨z,hmem⟩
  have hv : Ω ⊆ v.crackᶜ := fun x hx h => hN hx (.inl ⟨x,h,rfl⟩)
  have hu : Ω ⊆ u.crackᶜ := by
    rw [hk]
    exact fun x hx h => hN hx (.inr h.1)
  exact hlocal Ω ho hconn hv hu (Ω ∩ Aᶜ) (ho.inter hA.isClosed.isOpen_compl)
    ⟨z,hmem,hout⟩ inter_subset_left
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right he)

end Griffith.Planar
