module

public import Griffith.SlicingBridge
public import Griffith.FourierBridge
public import Mathlib.Topology.Order.Separable

/-!
# Locality on the exterior of an arbitrary open set

No assumption on the area of the boundary is needed. A differentiable
function on a line has zero derivative at every accumulation point of
its zero set which lies in that set. The isolated points form a countable
set. Applying this to the agreement set of two slice representatives
yields locality of the longitudinal strains.
-/

@[expose] public noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace Griffith.Planar

/-- One-dimensional derivative locality. No measurability of the agreement
set is required, because the only exceptional set used here is countable. -/
theorem ae_deriv_equal_on_coincidence (f g : ℝ → ℝ) :
    ∀ᵐ t : ℝ, f t = g t → ∀ p q : ℝ, HasDerivAt f p t → HasDerivAt g q t → p = q := by
  let S := {t | f t = g t}
  have h : ∀ᵐ t : ℝ, t ∉ {x ∈ S | 𝓝[S \ {x}] x = ⊥} := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    exact countable_ofPred_isolated_within.measure_zero volume
  filter_upwards [h] with t ht
  intro he p q hp hq
  have hu : UniqueDiffWithinAt ℝ S t := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
    exact ⟨fun hbot => ht ⟨he,hbot⟩⟩
  exact hu.eq_deriv _ hp.hasDerivWithinAt
    (hq.hasDerivWithinAt.congr (fun _ h => h) he)

/-- Directional strains admit measurable representatives, with the definition
on the crack fixed to zero. No coercivity is used. -/
private theorem measurable_longitudinal {v : Pair} {l μ : ℝ}
    (hv : Admissible l μ v) (a : ℝ) :
    AEStronglyMeasurable (fun x => qq a (strain v x)) volume := by
  have hd : AEStronglyMeasurable (longitudinalDerivative v a)
      (volume.restrict v.crackᶜ) := by
    have hx := (hv.squareX.locallyIntegrable hv.closed).aestronglyMeasurable
    have hy := (hv.squareY.locallyIntegrable hv.closed).aestronglyMeasurable
    have hc : Continuous (longitudinal a) :=
      (continuous_const.mul Complex.continuous_re).add
        (continuous_const.mul Complex.continuous_im)
    exact hc.comp_aestronglyMeasurable ((hx.const_smul (-sin a)).add (hy.const_smul (cos a)))
  have he : (fun x => qq a (strain v x)) = v.crackᶜ.indicator (longitudinalDerivative v a) := by
    funext x
    by_cases h : x ∈ v.crack
    · simp [h, strain, qq]
    · rw [indicator_of_mem (mem_compl h), derivative_is_qq h]
  rw [he]
  exact (aestronglyMeasurable_indicator_iff hv.closed.measurableSet.compl).mpr hd

private theorem ae_zero_of_frame {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume)
    (a : ℝ) (hs : ∀ᵐ t, ∀ᵐ s, f (coords a t s) = 0) : ∀ᵐ x, f x = 0 := by
  let g := hf.mk f
  have hg : Measurable g := hf.stronglyMeasurable_mk.measurable
  have he : ∀ᵐ z ∂volume.prod volume, f (frame a z) = g (frame a z) :=
    (frame_preserving a).quasiMeasurePreserving.ae hf.ae_eq_mk
  have hz : ∀ᵐ z ∂volume.prod volume, g (frame a z) = 0 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hg.comp (frame a).measurable) measurable_const)).mpr
    filter_upwards [hs, Measure.ae_ae_of_ae_prod he] with t ht het
    filter_upwards [ht,het] with s hs hes
    rw [Function.comp_apply, ← hes, frame_apply]
    exact hs
  have h : ∀ᵐ x, g (frame a ((frame a).symm x)) = 0 :=
    (frame_preserving a).symm.quasiMeasurePreserving.ae hz
  filter_upwards [hf.ae_eq_mk,h] with x hx hx'
  rw [hx]
  simpa only [MeasurableEquiv.apply_symm_apply] using hx'

private theorem qq_delta (v u : Pair) (a : ℝ) (x : ℂ) :
    qq a (delta v u x) = qq a (strain v x) - qq a (strain u x) := by
  unfold qq delta diff
  ring

/-- Longitudinal strain locality, including any positive-area portion of
the boundary. The only analytic input is the usual local ACL property. -/
theorem qq_outside (acl : SobolevSlices) {v u : Pair} {l μ : ℝ} {B : Set ℂ}
    (hv : Admissible l μ v) (hu : Admissible l μ u) (hB : IsOpen B)
    (hk : v.crack \ B = u.crack \ B) (he : v.u =ᵐ[volume.restrict Bᶜ] u.u) (a : ℝ) :
    ∀ᵐ x, x ∉ B → qq a (delta v u x) = 0 := by
  let f := Bᶜ.indicator (fun x => qq a (delta v u x))
  have hf : AEStronglyMeasurable f volume := by
    apply AEStronglyMeasurable.indicator _ hB.measurableSet.compl
    simp_rw [qq_delta]
    exact (measurable_longitudinal hv a).sub (measurable_longitudinal hu a)
  have he' : ∀ᵐ z ∂volume.prod volume, frame a z ∉ B → v.u (frame a z) = u.u (frame a z) :=
    (frame_preserving a).quasiMeasurePreserving.ae (ae_imp_of_ae_restrict he)
  have hs : ∀ᵐ t, ∀ᵐ s, f (coords a t s) = 0 := by
    filter_upwards [acl v hv.closed hv.squareU hv.squareX hv.squareY hv.weakX hv.weakY a,
      acl u hu.closed hu.squareU hu.squareX hu.squareY hu.weakX hu.weakY a,
      Measure.ae_ae_of_ae_prod he'] with t hV hU het
    obtain ⟨V,hV⟩ := hV
    obtain ⟨U,hU⟩ := hU
    filter_upwards [hV.agrees, hU.agrees, hV.derivative, hU.derivative, het,
      ae_deriv_equal_on_coincidence V U] with s hv' hu' hdv hdu hes hloc
    rw [frame_apply] at hes
    let x := coords a t s
    by_cases hx : x ∈ B
    · exact indicator_of_notMem (show x ∉ Bᶜ from not_not.mpr hx) _
    change Bᶜ.indicator _ x = 0
    rw [indicator_of_mem (mem_compl hx), qq_delta]
    have hcr : x ∈ v.crack ↔ x ∈ u.crack := by
      have h : x ∈ v.crack \ B ↔ x ∈ u.crack \ B := by rw [hk]
      simpa [hx] using h
    by_cases h : x ∈ v.crack
    · simp [strain, h, hcr.mp h]
    have h' : x ∉ u.crack := mt hcr.mpr h
    have hagree : V s = U s := (hv' h).trans
      ((congrArg (longitudinal a) (hes hx)).trans (hu' h').symm)
    rw [← derivative_is_qq h, ← derivative_is_qq h']
    exact sub_eq_zero.mpr (hloc hagree _ _ (hdv h) (hdu h'))
  filter_upwards [ae_zero_of_frame hf a hs] with x hx
  intro h
  exact (indicator_of_mem (mem_compl h) (fun y => qq a (delta v u y))).symm.trans hx

end Griffith.Planar
