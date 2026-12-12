module

public import Griffith.Planar
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The bulk strain difference for arbitrary planar competitors

From the weak formulation in `Planar`, testing against smooth functions
on a common open set proves locality of the weak gradients. Coercivity
then gives square integrability of the three components without requiring
the full gradients to have finite energy near the cracks.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace Griffith.Planar

theorem localSquare.locallyIntegrable {K : Set ℂ} {f : ℂ → ℂ}
    (hf : localSquare K f) (hc : IsClosed K) :
    LocallyIntegrableOn f Kᶜ volume := by
  apply (locallyIntegrableOn_iff hc.isOpen_compl.isLocallyClosed).mpr
  intro A hA hk
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  exact (hf A hk hA).integrable (by norm_num)

private theorem weak.global_test {K : Set ℂ} {f d : ℂ → ℂ} {b : ℂ}
    (hw : weak K f d b) {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ Kᶜ) :
    (∫ x, fderiv ℝ φ x b • f x) = -(∫ x, φ x • d x) := by
  have h := hw φ hφ hc ht
  have h1 : ∀ᵐ x : ℂ, x ∉ Kᶜ → fderiv ℝ φ x b • f x = 0 := by
    filter_upwards with x
    intro hx
    rw [fderiv_of_notMem_tsupport ℝ (mt (@ht x) hx)]
    simp
  have h2 : ∀ᵐ x : ℂ, x ∉ Kᶜ → φ x • d x = 0 := by
    filter_upwards with x
    intro hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx), zero_smul]
  rwa [setIntegral_eq_integral_of_ae_compl_eq_zero h1,
    setIntegral_eq_integral_of_ae_compl_eq_zero h2] at h

private theorem integrable_test {Ω : Set ℂ} {f : ℂ → ℂ} {φ : ℂ → ℝ}
    (hf : LocallyIntegrableOn f Ω volume) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ Ω) :
    Integrable (fun x => φ x • f x) := by
  have hi := hf.integrableOn_compact_subset ht hc
  apply (hi.continuousOn_smul hφ.continuous.continuousOn hc).integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- Weak directional derivatives agree on every open set where the two
displacements agree almost everywhere, away from both excluded sets. -/
theorem weak_locality {K L Ω : Set ℂ} {f g d e : ℂ → ℂ} {b : ℂ}
    (hw : weak K f d b) (hw' : weak L g e b)
    (hd : LocallyIntegrableOn d Ω volume) (he : LocallyIntegrableOn e Ω volume)
    (ho : IsOpen Ω) (hk : Ω ⊆ Kᶜ) (hl : Ω ⊆ Lᶜ)
    (hfg : f =ᵐ[volume.restrict Ω] g) :
    ∀ᵐ x : ℂ, x ∈ Ω → d x = e x := by
  have hzero : ∀ᵐ x : ℂ, x ∈ Ω → (d - e) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.sub he)
    intro φ hφ hc ht
    have hsum : (∫ x, fderiv ℝ φ x b • f x) = ∫ x, fderiv ℝ φ x b • g x := by
      apply integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict hfg] with x hx
      by_cases h : x ∈ Ω
      · rw [hx h]
      · rw [fderiv_of_notMem_tsupport ℝ (mt (@ht x) h)]
        simp
    rw [hw.global_test hφ hc (ht.trans hk), hw'.global_test hφ hc (ht.trans hl)] at hsum
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (integrable_test hd hφ hc ht) (integrable_test he hφ hc ht),
      sub_eq_zero]
    exact neg_injective hsum
  simpa only [Pi.sub_apply, sub_eq_zero] using hzero

/-- Exterior support follows by testing on the open complement of the
compact change and both cracks. At a common crack point both strains are
zero by the definition of the bulk extension. -/
theorem Matches.delta_outside {l μ : ℝ} {v u : Pair} {B : Set ℂ}
    (hm : Matches v u B) (hv : Admissible l μ v) (hu : Admissible l μ u) :
    ∀ᵐ x : ℂ, x ∉ B → delta v u x = ⟨0,0,0⟩ := by
  obtain ⟨A,hA,hAB,hcr,he⟩ := hm
  let Ω := Aᶜ ∩ v.crackᶜ ∩ u.crackᶜ
  have ho : IsOpen Ω :=
    (hA.isClosed.isOpen_compl.inter hv.closed.isOpen_compl).inter hu.closed.isOpen_compl
  have hvΩ : Ω ⊆ v.crackᶜ := fun _ h => h.1.2
  have huΩ : Ω ⊆ u.crackᶜ := fun _ h => h.2
  have hΩ : Ω ⊆ Aᶜ := fun _ h => h.1.1
  have he' : v.u =ᵐ[volume.restrict Ω] u.u := ae_restrict_of_ae_restrict_of_subset hΩ he
  have hdx := weak_locality hv.weakX hu.weakX
    ((hv.squareX.locallyIntegrable hv.closed).mono_set hvΩ)
    ((hu.squareX.locallyIntegrable hu.closed).mono_set huΩ) ho hvΩ huΩ he'
  have hdy := weak_locality hv.weakY hu.weakY
    ((hv.squareY.locallyIntegrable hv.closed).mono_set hvΩ)
    ((hu.squareY.locallyIntegrable hu.closed).mono_set huΩ) ho hvΩ huΩ he'
  filter_upwards [hdx,hdy] with x hx hy
  intro hb
  have ha : x ∉ A := mt (@hAB x) hb
  have hiff : x ∈ v.crack ↔ x ∈ u.crack := by
    have hm' : x ∈ v.crack \ A ↔ x ∈ u.crack \ A := by rw [hcr]
    simpa [ha] using hm'
  by_cases h : x ∈ v.crack
  · simp [delta, diff, strain, h, hiff.mp h]
  have h' := mt hiff.mpr h
  have hxΩ : x ∈ Ω := ⟨⟨ha,h⟩,h'⟩
  simp [delta, diff, strain, h, h', hx hxΩ, hy hxΩ]

private theorem strain_measurable {l μ : ℝ} {v : Pair} (hv : Admissible l μ v) :
    AEStronglyMeasurable (fun x => (strain v x).xx) volume ∧
    AEStronglyMeasurable (fun x => (strain v x).xy) volume ∧
    AEStronglyMeasurable (fun x => (strain v x).yy) volume := by
  let X := v.crackᶜ.indicator v.dx
  let Y := v.crackᶜ.indicator v.dy
  have hx : AEStronglyMeasurable X volume :=
    (aestronglyMeasurable_indicator_iff hv.closed.measurableSet.compl).mpr
      (hv.squareX.locallyIntegrable hv.closed).aestronglyMeasurable
  have hy : AEStronglyMeasurable Y volume :=
    (aestronglyMeasurable_indicator_iff hv.closed.measurableSet.compl).mpr
      (hv.squareY.locallyIntegrable hv.closed).aestronglyMeasurable
  have he (x : ℂ) : strain v x = ⟨(X x).re, ((X x).im + (Y x).re) / 2, (Y x).im⟩ := by
    by_cases h : x ∈ v.crack <;> simp [X,Y,strain,h]
  simp only [he]
  refine ⟨Complex.continuous_re.comp_aestronglyMeasurable hx, ?_,
    Complex.continuous_im.comp_aestronglyMeasurable hy⟩
  have hc : Continuous (fun t : ℝ => t / 2) := by fun_prop
  exact hc.comp_aestronglyMeasurable ((Complex.continuous_im.comp_aestronglyMeasurable hx).add
    (Complex.continuous_re.comp_aestronglyMeasurable hy))

/-- Coercivity for the entire stable two-dimensional range, allowing a
negative first Lamé coefficient. -/
theorem W_coercive (l μ : ℝ) (s : Sym) :
    2 * min μ (l+μ) * (s.xx ^ 2 + 2 * s.xy ^ 2 + s.yy ^ 2) ≤ W l μ s := by
  have h1 := mul_le_mul_of_nonneg_right (min_le_left μ (l+μ))
    (show 0 ≤ (s.xx - s.yy)^2 + 4 * s.xy^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right μ (l+μ)) (sq_nonneg (s.xx + s.yy))
  unfold W
  linarith only [h1,h2]

private theorem memLp_component {l μ : ℝ} {v : Pair} {B : Set ℂ}
    (hμ : 0 < μ) (hl : 0 < l + μ)
    (hi : IntegrableOn (stored l μ v) B)
    {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hbound : ∀ x, f x ^ 2 ≤
      (strain v x).xx ^ 2 + 2 * (strain v x).xy ^ 2 + (strain v x).yy ^ 2) :
    MemLp f 2 (volume.restrict B) := by
  apply (memLp_two_iff_integrable_sq hf.restrict).mpr
  apply (Integrable.div_const hi (2 * min μ (l+μ))).mono' (hf.restrict.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hc : 0 < 2 * min μ (l+μ) := by positivity
  apply (hbound x).trans
  rw [le_div_iff₀ hc, mul_comm]
  exact W_coercive l μ _

theorem Admissible.strain_L2 {l μ : ℝ} {v : Pair} {B : Set ℂ}
    (hv : Admissible l μ v) (hμ : 0 < μ) (hl : 0 < l + μ)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) :
    MemLp (fun x => (strain v x).xx) 2 (volume.restrict B) ∧
    MemLp (fun x => (strain v x).xy) 2 (volume.restrict B) ∧
    MemLp (fun x => (strain v x).yy) 2 (volume.restrict B) := by
  obtain ⟨hx,hy,hz⟩ := strain_measurable hv
  have hi := (hv.finite B ho hb).1
  refine ⟨memLp_component hμ hl hi hx ?_, memLp_component hμ hl hi hy ?_,
    memLp_component hμ hl hi hz ?_⟩
  all_goals
    intro x
    linarith only [sq_nonneg (strain v x).xx, sq_nonneg (strain v x).xy, sq_nonneg (strain v x).yy]

private theorem extend_L2 {f : ℂ → ℝ} {B : Set ℂ}
    (ho : IsOpen B) (hf : MemLp f 2 (volume.restrict B)) (hz : ∀ᵐ x, x ∉ B → f x = 0) :
    MemLp f 2 volume := by
  have hi := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hf
  apply hi.ae_eq
  filter_upwards [hz] with x hx
  by_cases h : x ∈ B <;> simp [h,show x ∉ B → f x = 0 from hx]

theorem W_integrable_of_L2 {D : ℂ → Sym} (l μ : ℝ)
    (hx : MemLp (fun x => (D x).xx) 2 volume)
    (hy : MemLp (fun x => (D x).xy) 2 volume)
    (hz : MemLp (fun x => (D x).yy) 2 volume) :
    Integrable (fun x => W l μ (D x)) := by
  exact (((hx.integrable_sq.add (hy.integrable_sq.const_mul 2)).add
    hz.integrable_sq).const_mul (2*μ)).add ((hx.add hz).integrable_sq.const_mul l)

structure StrainDifference (l μ : ℝ) (v u : Pair) (B : Set ℂ) : Prop where
  xx : MemLp (fun x => (delta v u x).xx) 2 volume
  xy : MemLp (fun x => (delta v u x).xy) 2 volume
  yy : MemLp (fun x => (delta v u x).yy) 2 volume
  outside : ∀ᵐ x, x ∉ B → delta v u x = ⟨0,0,0⟩
  integrable : IntegrableOn (fun x => W l μ (delta v u x)) B

/-- Global L² bounds and support of the bulk strain difference, with no
regularity assumptions on either crack beyond admissibility. -/
theorem strain_difference {l μ : ℝ} {v u : Pair} {B : Set ℂ}
    (hμ : 0 < μ) (hl : 0 < l+μ) (hv : Admissible l μ v) (hu : Admissible l μ u)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hm : Matches v u B) :
    StrainDifference l μ v u B := by
  obtain ⟨hvx,hvy,hvz⟩ := hv.strain_L2 hμ hl ho hb
  obtain ⟨hux,huy,huz⟩ := hu.strain_L2 hμ hl ho hb
  have h0 := hm.delta_outside hv hu
  have hx : MemLp (fun x => (delta v u x).xx) 2 volume := by
    apply extend_L2 ho (hvx.sub hux)
    filter_upwards [h0] with x h using fun hn => congrArg Sym.xx (h hn)
  have hy : MemLp (fun x => (delta v u x).xy) 2 volume := by
    apply extend_L2 ho (hvy.sub huy)
    filter_upwards [h0] with x h using fun hn => congrArg Sym.xy (h hn)
  have hz : MemLp (fun x => (delta v u x).yy) 2 volume := by
    apply extend_L2 ho (hvz.sub huz)
    filter_upwards [h0] with x h using fun hn => congrArg Sym.yy (h hn)
  exact ⟨hx,hy,hz,h0,(W_integrable_of_L2 l μ hx hy hz).integrableOn⟩

end Griffith.Planar
