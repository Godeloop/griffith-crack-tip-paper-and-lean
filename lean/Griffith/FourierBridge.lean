module

public import Griffith.Planar
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Fourier reduction for compactly supported planar symmetric tensor fields

All transform phases are in angular frequency. The polar parameter covers
the frequency plane once, using an open half circle and a signed radius.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Griffith.Planar

/-- The one-dimensional integral Fourier transform. -/
def lineFT (f : ℝ → ℝ) (r : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-Complex.I * ↑(r * t)) * ↑(f t)

/-- The two-dimensional integral Fourier transform in Cartesian coordinates. -/
def planeFT (f : ℂ → ℝ) (k : ℝ × ℝ) : ℂ :=
  ∫ x : ℂ, Complex.exp (-Complex.I * ↑(k.1 * x.re + k.2 * x.im)) * ↑(f x)

def signedPolar (z : ℝ × ℝ) : ℝ × ℝ := (z.2 * cos z.1, z.2 * sin z.1)

def fieldFT (f : ℂ → ℝ) (z : ℝ × ℝ) : ℂ :=
  planeFT f (signedPolar z)

theorem fieldFT_eq (f : ℂ → ℝ) (z : ℝ × ℝ) :
    fieldFT f z = ∫ x : ℂ, Complex.exp (-Complex.I * ↑(z.2 * project z.1 x)) * ↑(f x) := by
  simp only [fieldFT, planeFT, signedPolar, project, mul_add, mul_assoc]

/-- Rotation followed by the standard identification of ℝ² with ℂ. -/
def frame (a : ℝ) : ℝ × ℝ ≃ᵐ ℂ :=
  Complex.measurableEquivRealProd.symm.trans (rotation (Circle.exp a)).toHomeomorph.toMeasurableEquiv

theorem frame_apply (a : ℝ) (z : ℝ × ℝ) : frame a z = coords a z.1 z.2 := by
  change rotation (Circle.exp a) (Complex.measurableEquivRealProd.symm z) = _
  rw [rotation_apply, Circle.coe_exp, Complex.measurableEquivRealProd_symm_apply]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, coords] <;> ring

theorem frame_preserving (a : ℝ) : MeasurePreserving (frame a) volume volume :=
  (rotation (Circle.exp a)).measurePreserving.comp
    Complex.volume_preserving_equiv_real_prod.symm

theorem project_coords (a t s : ℝ) : project a (coords a t s) = t := by
  simp only [project, coords]
  linear_combination t * cos_sq_add_sin_sq a

theorem coords_norm_sq (a t s : ℝ) : ‖coords a t s‖ ^ 2 = t ^ 2 + s ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [coords]
  linear_combination (t ^ 2 + s ^ 2) * cos_sq_add_sin_sq a

private theorem weighted_L1 {f : ℂ → ℝ} (hf : Integrable f) (z : ℝ × ℝ) :
    Integrable (fun x : ℂ => Complex.exp (-Complex.I * ↑(z.2 * project z.1 x)) * ↑(f x)) := by
  apply hf.norm.mono'
  · apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold project
      fun_prop
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  · filter_upwards with x
    simp [Complex.norm_exp]

def stripIntegral (f : ℂ → ℝ) (a t : ℝ) : ℝ := ∫ s : ℝ, f (coords a t s)

theorem strip_L1 {f : ℂ → ℝ} (hf : Integrable f) (a : ℝ) :
    Integrable (stripIntegral f a) := by
  unfold stripIntegral
  simpa only [Function.comp_apply, frame_apply] using
    ((frame_preserving a).integrable_comp_of_integrable hf).integral_prod_left

/-- The Fourier-slice identity follows from Fubini and rotation invariance. -/
theorem slice_transform {f : ℂ → ℝ} (hf : Integrable f) (a r : ℝ) :
    fieldFT f (a,r) = lineFT (stripIntegral f a) r := by
  let g := fun x : ℂ => Complex.exp (-Complex.I * ↑(r * project a x)) * ↑(f x)
  have h : Integrable (g ∘ frame a) (volume.prod volume) :=
    (frame_preserving a).integrable_comp_of_integrable (weighted_L1 hf (a, r))
  rw [fieldFT_eq]
  change (∫ x, g x) = _
  rw [← (frame_preserving a).integral_comp (frame a).measurableEmbedding g]
  change (∫ z, (g ∘ frame a) z ∂volume.prod volume) = _
  rw [integral_prod _ h]
  simp only [Function.comp_apply, g, frame_apply, project_coords, integral_const_mul,
    integral_complex_ofReal, lineFT, stripIntegral]

section Lines

theorem compact_L1 {f : ℂ → ℝ} {R : ℝ} (hf : MemLp f 2)
    (hs : ∀ᵐ x, R < ‖x‖ → f x = 0) : Integrable f := by
  let B := Metric.closedBall (0 : ℂ) R
  have hb : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hi : IntegrableOn f B := (hf.restrict B).integrable (by norm_num)
  apply (hi.integrable_indicator hb).congr
  filter_upwards [hs] with x hx
  by_cases h : x ∈ B
  · exact indicator_of_mem h f
  · rw [indicator_of_notMem h]
    symm
    apply hx
    simpa [B, Metric.mem_closedBall, dist_zero_right] using h

private theorem compact_coords {f : ℂ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hs : ∀ᵐ x, R < ‖x‖ → f x = 0) (a : ℝ) :
    ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, (t ∉ Icc (-R) R ∨ s ∉ Icc (-R) R) → f (coords a t s) = 0 := by
  have h := (frame_preserving a).quasiMeasurePreserving.ae hs
  filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
  filter_upwards [ht] with s hts ho
  rw [frame_apply] at hts
  apply hts
  by_contra! hle
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [coords_norm_sq] at hsq
  rcases ho with h | h
  · exact h (abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) hR))
  · exact h (abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg t]) hR))

theorem strip_support {f : ℂ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hs : ∀ᵐ x, R < ‖x‖ → f x = 0) (a : ℝ) :
    ∀ᵐ t, t ∉ Icc (-R) R → stripIntegral f a t = 0 := by
  filter_upwards [compact_coords hR hs a] with t ht ho
  have he : (fun s => f (coords a t s)) =ᵐ[volume] (fun _ => (0 : ℝ)) :=
    ht.mono fun _ he => he (Or.inl ho)
  rw [stripIntegral, integral_congr_ae he, integral_zero]

private theorem integral_square_bound {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hi : Integrable f ν) (hq : Integrable (fun x => f x ^ 2) ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ (1 + ν.real univ) * ∫ x, f x ^ 2 ∂ν := by
  let t := 1 + ν.real univ
  let b := (∫ x, f x ∂ν) / t
  have h₁ : Integrable (fun x => f x ^ 2 - 2 * b * f x) ν := hq.sub (hi.const_mul _)
  have h₂ : 0 ≤ ∫ x, f x ^ 2 - 2 * b * f x + b ^ 2 ∂ν := by
    apply integral_nonneg
    intro x
    dsimp
    nlinarith [sq_nonneg (f x - b)]
  rw [integral_add h₁ (integrable_const _), integral_sub hq (hi.const_mul _),
    integral_const_mul, integral_const, smul_eq_mul] at h₂
  have ht : 0 < t := by unfold t; positivity
  have hb : (∫ x, f x ∂ν) = t * b := by unfold b; field_simp
  rw [hb] at h₂ ⊢
  change (t * b) ^ 2 ≤ t * _
  have h₃ : t * b ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
    unfold t at *
    nlinarith [sq_nonneg b]
  nlinarith [mul_le_mul_of_nonneg_left h₃ ht.le]

/-- A compactly supported L² field has a square-integrable line integral
in every direction. Compact support is only required almost everywhere. -/
theorem strip_L2 {f : ℂ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : MemLp f 2) (hs : ∀ᵐ x, R < ‖x‖ → f x = 0) (a : ℝ) :
    Integrable (fun t => stripIntegral f a t ^ 2) := by
  let I := Icc (-R) R
  let ν : Measure ℝ := volume.restrict I
  have hi : Integrable (fun z : ℝ × ℝ => f (coords a z.1 z.2)) (volume.prod volume) := by
    simpa only [Function.comp_def, frame_apply] using!
      (frame_preserving a).integrable_comp_of_integrable (compact_L1 hf hs)
  have hq : Integrable (fun z : ℝ × ℝ => f (coords a z.1 z.2) ^ 2) (volume.prod volume) := by
    simpa only [Function.comp_def, frame_apply] using!
      (frame_preserving a).integrable_comp_of_integrable hf.integrable_sq
  apply (hq.integral_prod_left.const_mul (1 + ν.real univ)).mono'
  · exact (strip_L1 (compact_L1 hf hs) a).aestronglyMeasurable.pow 2
  filter_upwards [hi.prod_right_ae, hq.prod_right_ae, compact_coords hR hs a] with t ht ht₂ hts
  have hh : ∀ᵐ s : ℝ, s ∉ I → f (coords a t s) = 0 := hts.mono fun _ h ho => h (.inr ho)
  have hh₂ : ∀ᵐ s : ℝ, s ∉ I → f (coords a t s) ^ 2 = 0 := hh.mono fun _ h ho => by
    rw [h ho]; norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), stripIntegral]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hh, ← setIntegral_eq_integral_of_ae_compl_eq_zero hh₂]
  exact integral_square_bound (ν := volume.restrict I) ht.integrableOn ht₂.integrableOn

end Lines

section Polar

private def polarDomain : Set (ℝ × ℝ) :=
  Ioo (-(π/2)) (π/2) ×ˢ ({0} : Set ℝ)ᶜ

private theorem polarDomain_measurable : MeasurableSet polarDomain :=
  measurableSet_Ioo.prod (measurableSet_singleton 0).compl

private theorem freq_eq : freq = volume.restrict polarDomain := by
  have h : (volume : Measure ℝ).restrict {0}ᶜ = volume := by
    have he : ({0} : Set ℝ)ᶜ =ᵐ[volume] univ := by simp [ae_eq_univ]
    rw [Measure.restrict_congr_set he, Measure.restrict_univ]
  unfold polarDomain
  change _ = (volume.prod volume).restrict _
  rw [← Measure.prod_restrict, h]
  rfl

private theorem signedPolar_inj : InjOn signedPolar polarDomain := by
  have inv (z : ℝ × ℝ) (hz : z ∈ polarDomain) :
      arctan ((signedPolar z).2 / (signedPolar z).1) = z.1 := by
    have hr : z.2 ≠ 0 := hz.2
    rw [signedPolar, mul_div_mul_left _ _ hr, ← tan_eq_sin_div_cos]
    exact arctan_tan hz.1.1 hz.1.2
  intro z hz w hw he
  have h : z.1 = w.1 := by rw [← inv z hz, ← inv w hw, he]
  apply Prod.ext h
  have h₁ : z.2 * cos z.1 = w.2 * cos w.1 := congrArg Prod.fst he
  rw [h] at h₁
  exact mul_right_cancel₀ (cos_pos_of_mem_Ioo hw.1).ne' h₁

private theorem signedPolar_image : (signedPolar '' polarDomain) =ᵐ[volume] univ := by
  have h : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  have hx : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [hx] with x hx
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  let a := arctan (x.2 / x.1)
  have ha : a ∈ Ioo (-(π/2)) (π/2) := arctan_mem_Ioo _
  have hc := (cos_pos_of_mem_Ioo ha).ne'
  have ht : sin a / cos a = x.2 / x.1 := by rw [← tan_eq_sin_div_cos]; exact tan_arctan _
  refine ⟨(a, x.1 / cos a), ⟨ha, div_ne_zero hx hc⟩, ?_⟩
  apply Prod.ext
  · exact div_mul_cancel₀ _ hc
  · change x.1 / cos a * sin a = x.2
    rw [div_mul_eq_mul_div, mul_div_assoc, ht]
    field_simp

private def polarDifferential (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-z.2 * sin z.1, cos z.1; z.2 * cos z.1, sin z.1]).toContinuousLinearMap

private theorem polar_deriv (z : ℝ × ℝ) :
    HasFDerivAt signedPolar (polarDifferential z) z := by
  unfold polarDifferential signedPolar
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert!
    HasFDerivAt.prodMk (𝕜 := ℝ)
      (hasFDerivAt_snd.mul ((hasDerivAt_cos z.1).comp_hasFDerivAt z hasFDerivAt_fst))
      (hasFDerivAt_snd.mul ((hasDerivAt_sin z.1).comp_hasFDerivAt z hasFDerivAt_fst)) using 2 <;>
    simp [smul_smul, add_comm, neg_mul, smul_neg, neg_smul _ (ContinuousLinearMap.fst ℝ ℝ ℝ)]

private theorem polar_det (z : ℝ × ℝ) : (polarDifferential z).det = -z.2 := by
  unfold polarDifferential
  rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  linear_combination -z.2 * cos_sq_add_sin_sq z.1

/-- Signed polar change of variables, including absolute integrability. -/
theorem signed_polar_integral {g : ℝ × ℝ → ℝ} (hg : Integrable g) :
    Integrable (fun z => |z.2| * g (signedPolar z)) freq ∧
    (∫ z, |z.2| * g (signedPolar z) ∂freq) = ∫ x, g x := by
  have hder : ∀ z ∈ polarDomain,
      HasFDerivWithinAt signedPolar (polarDifferential z) polarDomain z :=
    fun z _ => (polar_deriv z).hasFDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarDomain_measurable hder signedPolar_inj g).mp hg.integrableOn
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    polarDomain_measurable hder signedPolar_inj g
  rw [setIntegral_congr_set signedPolar_image, setIntegral_univ] at he
  rw [freq_eq]
  simp only [polar_det, abs_neg, smul_eq_mul] at hi he
  exact ⟨hi, he.symm⟩

end Polar

section Plancherel

open FourierTransform SchwartzMap
open scoped ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem ft_cont {f : E → ℂ} (hi : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hi

/-- Identify the pointwise transform with the L² transform by testing
their tempered distributions on compactly supported smooth functions. -/
theorem fourier_coe_ae {f : E → ℂ} (hi : Integrable f) (hf : MemLp f 2) :
    𝓕 f =ᵐ[volume] ⇑(𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure E)) := by
  let g := hf.toLp f
  apply ae_eq_of_integral_contDiff_smul_eq (ft_cont hi).locallyIntegrable
    ((Lp.memLp (𝓕 g : Lp ℂ 2 (volume : Measure E))).locallyIntegrable (by norm_num))
  intro ψ hd hc
  let φ : 𝓢(E, ℂ) := (hc.comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hd)
  have hflip : (∫ x, 𝓕 φ x • f x) = ∫ x, φ x • 𝓕 f x := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
      continuous_fourierChar continuous_inner φ.integrable hi
  have hcast (z : E) (c : ℂ) : ψ z • c = φ z • c := Complex.real_smul
  simp_rw [hcast]
  rw [← hflip]
  calc
    _ = ∫ x, 𝓕 φ x • g x := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [show g x = f x from hx]
    _ = _ := by
      rw [← Lp.toTemperedDistribution_apply g, ← TemperedDistribution.fourier_apply,
        Lp.fourier_toTemperedDistribution_eq, Lp.toTemperedDistribution_apply]

/-- Plancherel for an L¹∩L² function with the integral Fourier transform. -/
theorem integral_form_plancherel {f : E → ℂ} (hi : Integrable f) (hf : MemLp f 2) :
    Integrable (fun x => ‖𝓕 f x‖ ^ 2) ∧
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let g := hf.toLp f
  have he := fourier_coe_ae hi hf
  have hq : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 g : Lp ℂ 2 (volume : Measure E))).ae_eq he.symm
  refine ⟨(memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq, ?_⟩
  have hL2 (u : Lp ℂ 2 (volume : Measure E)) :
      inner ℂ u u = ((∫ x, ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    simp only [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  calc
    _ = ∫ x, ‖𝓕 g x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    _ = ∫ x, ‖g x‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [← hL2, ← hL2, Lp.inner_fourier_eq]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [show g x = f x from hx]

private theorem planeFT_scale (f : ℂ → ℝ) (k : ℝ × ℝ) :
    planeFT f k = 𝓕 (fun x => (f x : ℂ))
      ((2 * π)⁻¹ • Complex.measurableEquivRealProd.symm k) := by
  rw [Real.fourier_eq', planeFT]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, real_inner_smul_right]
  have hk : inner ℝ x (Complex.measurableEquivRealProd.symm k) = k.1 * x.re + k.2 * x.im := by
    change (Complex.measurableEquivRealProd.symm k * (starRingEnd ℂ) x).re = _
    simp [Complex.measurableEquivRealProd_symm_apply]
  rw [hk, show -2 * π * ((2 * π)⁻¹ * (k.1 * x.re + k.2 * x.im)) =
    -(k.1 * x.re + k.2 * x.im) by field_simp, Complex.ofReal_neg, neg_mul, neg_mul,
    mul_comm Complex.I]

theorem plane_plancherel {f : ℂ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    Integrable (fun k => ‖planeFT f k‖ ^ 2) ∧
    (∫ k, ‖planeFT f k‖ ^ 2) = (2 * π) ^ 2 * ∫ x, f x ^ 2 := by
  let g := fun x : ℂ => ‖𝓕 (fun y => (f y : ℂ)) x‖ ^ 2
  have hh : Integrable g ∧ (∫ x, g x) = ∫ x, f x ^ 2 := by
    simpa only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      integral_form_plancherel (f := fun y => (f y : ℂ)) hi.ofReal hf.ofReal
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod.symm
  have hfun : (fun k => ‖planeFT f k‖ ^ 2) = (fun x => g ((2 * π)⁻¹ • x)) ∘ e := by
    funext k
    rw [planeFT_scale]
    rfl
  rw [hfun]
  refine ⟨he.integrable_comp_of_integrable (hh.1.comp_smul (by positivity)), ?_⟩
  rw [show (∫ k, ((fun x => g ((2 * π)⁻¹ • x)) ∘ e) k) =
      ∫ x, g ((2 * π)⁻¹ • x) from he.integral_comp e.measurableEmbedding (fun x => g ((2 * π)⁻¹ • x)),
    Measure.integral_comp_inv_smul_of_nonneg volume g (by positivity : 0 ≤ 2 * π),
    Complex.finrank_real_complex, hh.2, smul_eq_mul]

end Plancherel

section Tensor

def rayPower (f : ℂ → ℝ) (z : ℝ × ℝ) : ℝ := jac z * ‖fieldFT f z‖ ^ 2

theorem ray_power_plancherel {f : ℂ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    Integrable (rayPower f) freq ∧ (∫ z, rayPower f z ∂freq) = ∫ x, f x ^ 2 := by
  obtain ⟨hg, he⟩ := plane_plancherel hi hf
  obtain ⟨hg', he'⟩ := signed_polar_integral hg
  have hr : rayPower f = fun z => ((2 * π) ^ 2)⁻¹ *
      (|z.2| * ‖planeFT f (signedPolar z)‖ ^ 2) := by
    funext z
    unfold rayPower jac fieldFT
    ring
  rw [hr]
  refine ⟨hg'.const_mul _, ?_⟩
  rw [integral_const_mul, he', he]
  field_simp

private theorem fieldFT_continuous {f : ℂ → ℝ} (hi : Integrable f) :
    Continuous (fieldFT f) := by
  have he : fieldFT f = fun z => FourierTransform.fourier (fun x => (f x : ℂ))
      ((2 * π)⁻¹ • Complex.measurableEquivRealProd.symm (signedPolar z)) :=
    funext fun z => planeFT_scale f _
  rw [he]
  apply (ft_cont (f := fun x => (f x : ℂ)) hi.ofReal).comp
  change Continuous (fun z => (2 * π)⁻¹ • Complex.equivRealProdCLM.symm (signedPolar z))
  unfold signedPolar
  fun_prop

private theorem ft_add {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (z : ℝ × ℝ) : fieldFT (fun x => f x + g x) z = fieldFT f z + fieldFT g z := by
  simp only [fieldFT_eq, Complex.ofReal_add, mul_add]
  exact integral_add (weighted_L1 hf z) (weighted_L1 hg z)

private theorem ft_sub {f g : ℂ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (z : ℝ × ℝ) : fieldFT (fun x => f x - g x) z = fieldFT f z - fieldFT g z := by
  simp only [fieldFT_eq, Complex.ofReal_sub, mul_sub]
  exact integral_sub (weighted_L1 hf z) (weighted_L1 hg z)

private theorem ft_scale (c : ℝ) (f : ℂ → ℝ) (z : ℝ × ℝ) :
    fieldFT (fun x => c * f x) z = (c : ℂ) * fieldFT f z := by
  simp only [fieldFT_eq, Complex.ofReal_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

private def rotX (a : ℝ) (x y z : ℂ) : ℂ :=
  ↑(cos a ^ 2) * x + ↑(2 * cos a * sin a) * y + ↑(sin a ^ 2) * z
private def rotY (a : ℝ) (x y z : ℂ) : ℂ :=
  ↑(cos a * sin a) * (z - x) + ↑(cos a ^ 2 - sin a ^ 2) * y
private def rotZ (a : ℝ) (x y z : ℂ) : ℂ :=
  ↑(sin a ^ 2) * x - ↑(2 * cos a * sin a) * y + ↑(cos a ^ 2) * z

theorem W_rotate (l μ a : ℝ) (s : Sym) :
    W l μ ⟨pp a s, pq a s, qq a s⟩ = W l μ s := by
  calc
    _ = (cos a ^ 2 + sin a ^ 2) ^ 2 * W l μ s := by
      unfold W pp pq qq
      ring
    _ = _ := by rw [cos_sq_add_sin_sq]; ring

private theorem mode_rotate (l μ a : ℝ) (x y z : ℂ) :
    modeEnergy l μ (rotX a x y z) (rotY a x y z) (rotZ a x y z) =
    modeEnergy l μ x y z := by
  have split (u v w : ℂ) :
      modeEnergy l μ u v w = W l μ ⟨u.re, v.re, w.re⟩ + W l μ ⟨u.im, v.im, w.im⟩ := by
    unfold modeEnergy W
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [split, split x y z]
  simp only [rotX, rotY, rotZ, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact congrArg₂ (· + ·) (W_rotate l μ a ⟨x.re,y.re,z.re⟩) (W_rotate l μ a ⟨x.im,y.im,z.im⟩)

variable {D : ℂ → Sym}

private theorem transformed_modes (z : ℝ × ℝ)
    (hx : Integrable (fun x => (D x).xx)) (hy : Integrable (fun x => (D x).xy))
    (hz : Integrable (fun x => (D x).yy)) :
    let X := fieldFT (fun x => (D x).xx) z
    let Y := fieldFT (fun x => (D x).xy) z
    let Z := fieldFT (fun x => (D x).yy) z
    (modes D).pp z = rotX z.1 X Y Z ∧
    (modes D).pq z = rotY z.1 X Y Z ∧
    (modes D).qq z = rotZ z.1 X Y Z := by
  dsimp only
  have tr (e : ℝ → Sym → ℝ) :
      transform e D z = fieldFT (fun x => e z.1 (D x)) z := (fieldFT_eq _ _).symm
  simp only [modes, tr]
  constructor
  · unfold pp rotX
    rw [ft_add (f := fun x => cos z.1 ^ 2 * (D x).xx + 2 * cos z.1 * sin z.1 * (D x).xy)
      ((hx.const_mul _).add (hy.const_mul _)) (hz.const_mul _),
      ft_add (hx.const_mul _) (hy.const_mul _), ft_scale, ft_scale, ft_scale]
  constructor
  · unfold pq rotY
    have hd : Integrable (fun x => (D x).yy - (D x).xx) := hz.sub hx
    rw [ft_add (hd.const_mul _) (hy.const_mul _), ft_scale, ft_scale,
      ft_sub hz hx]
  · unfold qq rotZ
    rw [ft_add (f := fun x => sin z.1 ^ 2 * (D x).xx - 2 * cos z.1 * sin z.1 * (D x).xy)
      ((hx.const_mul _).sub (hy.const_mul _)) (hz.const_mul _),
      ft_sub (hx.const_mul _) (hy.const_mul _), ft_scale, ft_scale, ft_scale]

private theorem retained_measurable
    (hx : Integrable (fun x => (D x).xx)) (hy : Integrable (fun x => (D x).xy))
    (hz : Integrable (fun x => (D x).yy)) :
    AEStronglyMeasurable (modes D).retained freq := by
  have he : (modes D).qq = fun z => rotZ z.1 (fieldFT (fun x => (D x).xx) z)
      (fieldFT (fun x => (D x).xy) z) (fieldFT (fun x => (D x).yy) z) :=
    funext fun z => (transformed_modes z hx hy hz).2.2
  have hx' := fieldFT_continuous hx
  have hy' := fieldFT_continuous hy
  have hz' := fieldFT_continuous hz
  apply Continuous.aestronglyMeasurable
  unfold Modes.retained
  simp_rw [he]
  unfold jac rotZ
  fun_prop

private theorem full_formula (l μ : ℝ)
    (hx : Integrable (fun x => (D x).xx)) (hy : Integrable (fun x => (D x).xy))
    (hz : Integrable (fun x => (D x).yy)) :
    (modes D).full l μ = fun z =>
      2 * μ * (rayPower (fun x => (D x).xx) z + 2 * rayPower (fun x => (D x).xy) z +
        rayPower (fun x => (D x).yy) z) + l * rayPower (fun x => (D x).xx + (D x).yy) z := by
  funext z
  obtain ⟨h₁,h₂,h₃⟩ := transformed_modes z hx hy hz
  rw [Modes.full, h₁, h₂, h₃, mode_rotate]
  unfold modeEnergy rayPower
  rw [ft_add hx hz]
  ring

private theorem energy_sum {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f g h k : X → ℝ} (l μ : ℝ) (hf : Integrable f ν) (hg : Integrable g ν)
    (hh : Integrable h ν) (hk : Integrable k ν) :
    Integrable (fun x => 2 * μ * (f x + 2 * g x + h x) + l * k x) ν ∧
    (∫ x, 2 * μ * (f x + 2 * g x + h x) + l * k x ∂ν) =
      2 * μ * ((∫ x, f x ∂ν) + 2 * (∫ x, g x ∂ν) + ∫ x, h x ∂ν) + l * ∫ x, k x ∂ν := by
  have hi : Integrable (fun x => f x + 2 * g x) ν := hf.add (hg.const_mul _)
  have hj : Integrable (fun x => f x + 2 * g x + h x) ν := hi.add hh
  refine ⟨(hj.const_mul _).add (hk.const_mul _), ?_⟩
  rw [integral_add (hj.const_mul _) (hk.const_mul _), integral_const_mul,
    integral_add hi hh, integral_add hf (hg.const_mul _), integral_const_mul, integral_const_mul]

/-- Cartesian Plancherel, followed by signed polar substitution and invariance
of the isotropic elastic form under the frequency-dependent frame change. -/
theorem tensor_plancherel (l μ : ℝ)
    (hx : Integrable (fun x => (D x).xx)) (hy : Integrable (fun x => (D x).xy))
    (hz : Integrable (fun x => (D x).yy))
    (hxx : MemLp (fun x => (D x).xx) 2) (hxy : MemLp (fun x => (D x).xy) 2)
    (hyy : MemLp (fun x => (D x).yy) 2) :
    Integrable ((modes D).full l μ) freq ∧
    (∫ z, (modes D).full l μ z ∂freq) = ∫ x, W l μ (D x) := by
  have ht : Integrable (fun x => (D x).xx + (D x).yy) := hx.add hz
  have htt : MemLp (fun x => (D x).xx + (D x).yy) 2 := hxx.add hyy
  obtain ⟨h₁, he₁⟩ := ray_power_plancherel hx hxx
  obtain ⟨h₂, he₂⟩ := ray_power_plancherel hy hxy
  obtain ⟨h₃, he₃⟩ := ray_power_plancherel hz hyy
  obtain ⟨h₄, he₄⟩ := ray_power_plancherel ht htt
  rw [full_formula l μ hx hy hz]
  obtain ⟨hi, he⟩ := energy_sum l μ h₁ h₂ h₃ h₄
  refine ⟨hi, ?_⟩
  rw [he, he₁, he₂, he₃, he₄]
  exact (energy_sum l μ hxx.integrable_sq hxy.integrable_sq hyy.integrable_sq
    htt.integrable_sq).2.symm

private theorem retained_L1 {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l + μ)
    (hi : Integrable ((modes D).full l μ) freq)
    (hmeas : AEStronglyMeasurable (modes D).retained freq) :
    Integrable (modes D).retained freq := by
  have he := modulus_pos hm hl
  apply (hi.const_mul (modulus l μ)⁻¹).mono' hmeas
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (modes D).retained z by
    unfold Modes.retained jac
    positivity), ← div_eq_inv_mul, le_div_iff₀ he, mul_comm, Modes.retained, Modes.full,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mode_bound hm hl _ _ _) (by unfold jac; positivity)

end Tensor

section HalfOrder

/-- A standard one-dimensional input independent of cracks, line
families, supports, elastic moduli and the choice of a reference field. -/
structure FourierFacts : Prop where
  gagliardo : ∀ f : ℝ → ℝ, Integrable f → MemLp f 2 →
    Integrable (fun r => |r| * ‖lineFT f r‖ ^ 2) →
    Integrable (density f) ∧
      (∫ z, density f z) = ∫ r, |r| * ‖lineFT f r‖ ^ 2

private theorem density_nonneg (f : ℝ → ℝ) (z : ℝ × ℝ) : 0 ≤ density f z :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Average the pointwise difference over an interval of length b. -/
private theorem local_square_bound {f : ℝ → ℝ} {t b : ℝ} (hb : 0 < b)
    (hi : Integrable (fun s => f s ^ 2)) (hd : Integrable (fun s => density f (t,s))) :
    b * f t ^ 2 ≤ 2 * (∫ s, f s ^ 2) + 2 * b ^ 2 * (∫ s, density f (t,s)) := by
  let I := Icc t (t + b)
  have h : (fun _ => f t ^ 2) ≤ᵐ[volume.restrict I]
      (fun s => 2 * f s ^ 2 + 2 * b ^ 2 * density f (t,s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs₁ : t ≤ s := hs.1
    have hs₂ : s ≤ t + b := hs.2
    have hsq : (t - s) ^ 2 ≤ b ^ 2 := by nlinarith
    have he : (t - s) ^ 2 * density f (t,s) = (f t - f s) ^ 2 := by
      unfold density
      dsimp
      by_cases heq : t = s
      · simp [heq]
      exact mul_div_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr heq))
    nlinarith [mul_le_mul_of_nonneg_right hsq (density_nonneg f (t,s)),
      sq_nonneg (f t - 2 * f s)]
  have hi' : Integrable (fun s => 2 * f s ^ 2 + 2 * b ^ 2 * density f (t,s)) :=
    (hi.const_mul _).add (hd.const_mul _)
  have htot := (integral_mono_ae (integrable_const (f t ^ 2)) hi'.integrableOn h).trans
    (setIntegral_le_integral hi' (Filter.Eventually.of_forall fun s =>
      add_nonneg (by positivity) (mul_nonneg (by positivity) (density_nonneg _ _))))
  rw [setIntegral_const, smul_eq_mul, show volume.real I = b by
      rw [show I = Icc t (t+b) from rfl, Real.volume_real_Icc_of_le (by linarith)]
      ring, integral_add (hi.const_mul _) (hd.const_mul _), integral_const_mul,
      integral_const_mul] at htot
  exact htot

private theorem kernel_majorant {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun s => f s ^ 2)) (hd : Integrable (fun s => density f (t,s))) :
    ‖f t / √t‖ ≤ √(2 * (∫ s, f s ^ 2)) * t ^ (-3 / 4 : ℝ) +
      t ^ (-1 / 2 : ℝ) + (∫ s, density f (t,s)) := by
  let C := ∫ s, f s ^ 2
  let J := ∫ s, density f (t,s)
  let b := √t
  have hb : 0 < b := sqrt_pos.mpr ht
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => density_nonneg _ _
  let k := √(2 * C) / √b
  have hk : 0 ≤ k := by unfold k; positivity
  have h₁ : b * k ^ 2 = 2 * C := by
    unfold k
    rw [div_pow, sq_sqrt (by positivity), sq_sqrt hb.le]
    field_simp
  have h₂ : f t ^ 2 ≤ k ^ 2 + 2 * b * J := by
    apply le_of_mul_le_mul_left _ hb
    have h₀ : b * f t ^ 2 ≤ 2 * C + 2 * b ^ 2 * J := local_square_bound hb hi hd
    nlinarith only [h₁,h₀]
  have h₃ : |f t| ≤ k + 1 + b * J := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (b * J), mul_nonneg hk (mul_nonneg hb.le hJ)]
  have he : t ^ (-3 / 4 : ℝ) = (√b)⁻¹ * b⁻¹ := by
    unfold b
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le,
      ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    norm_num
  have he' : t ^ (-1 / 2 : ℝ) = b⁻¹ := by
    unfold b
    rw [sqrt_eq_rpow, ← Real.rpow_neg ht.le]
    norm_num
  rw [he, he', Real.norm_eq_abs, abs_div, abs_of_pos (sqrt_pos.mpr ht)]
  calc
    _ ≤ (k + 1 + b * J) / b := div_le_div_of_nonneg_right h₃ hb.le
    _ = √(2 * C) * ((√b)⁻¹ * b⁻¹) + b⁻¹ + J := by
      unfold k
      field_simp

/-- A direct estimate for the square-root kernel. It uses only square
integrability, the Gagliardo integral and essential compact support. -/
theorem compact_pairing_integrable {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : MemLp f 2) (hd : Integrable (density f))
    (hs : ∀ᵐ t, t ∉ Icc (-R) R → f t = 0) :
    Integrable (fun t => f t / √t) := by
  let I := Ioo 0 (R + 1)
  have hp : 0 < R + 1 := by linarith
  have hu : IntegrableOn (fun t => t ^ (-3 / 4 : ℝ)) I :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hp).mpr (by norm_num)
  have hv : IntegrableOn (fun t => t ^ (-1 / 2 : ℝ)) I :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hp).mpr (by norm_num)
  have hI : IntegrableOn (fun t => f t / √t) I := by
    apply (((hu.const_mul (√(2 * (∫ s, f s ^ 2)))).add hv).add
      hd.integral_prod_left.integrableOn).mono'
    · exact (hf.aestronglyMeasurable.restrict.aemeasurable.div
        continuous_sqrt.measurable.aemeasurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hd.prod_right_ae]
      with t ht hdt
    exact kernel_majorant ht.1 hf.integrable_sq hdt
  apply (hI.integrable_indicator measurableSet_Ioo).congr
  filter_upwards [hs] with t ht
  by_cases h : t ∈ I
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  by_cases ht' : t ≤ 0
  · rw [sqrt_eq_zero_of_nonpos ht', div_zero]
  · have hn : t ∉ Icc (-R) R := fun hh => h ⟨lt_of_not_ge ht', by linarith [hh.2]⟩
    rw [ht hn, zero_div]

private theorem radial_step {f : ℂ → ℝ} {R : ℝ} (facts : FourierFacts) (hR : 0 ≤ R)
    (hf : MemLp f 2) (hs : ∀ᵐ x, R < ‖x‖ → f x = 0) (a : ℝ)
    (hi : Integrable (fun r => rayPower f (a, r))) :
    2 * π * (∫ r, rayPower f (a, r)) = halfEnergy (stripIntegral f a) ∧
    TraceData R (stripIntegral f a) := by
  have h₁ := compact_L1 hf hs
  have h₂ := strip_L1 h₁ a
  have h₃ := strip_L2 hR hf hs a
  have h₄ := strip_support hR hs a
  have hmem : MemLp (stripIntegral f a) 2 :=
    (memLp_two_iff_integrable_sq h₂.aestronglyMeasurable).mpr h₃
  have he : (fun r => |r| * ‖lineFT (stripIntegral f a) r‖ ^ 2) =
      (fun r => (2 * π) ^ 2 * rayPower f (a,r)) := by
    funext r
    rw [rayPower, slice_transform h₁, jac]
    dsimp
    field_simp
  have hi' := hi.const_mul ((2 * π) ^ 2)
  rw [← he] at hi'
  obtain ⟨hd, hd'⟩ := facts.gagliardo _ h₂ hmem hi'
  constructor
  · rw [halfEnergy, hd', he, integral_const_mul]
    field_simp
  · exact ⟨h₂.aestronglyMeasurable, h₃, hd,
      compact_pairing_integrable hR hmem hd h₄, h₄⟩

end HalfOrder

/-- A bridge for arbitrary planar symmetric fields. Applied with the actual
strain difference, the first integral is definitionally the quadratic term.
The spatial components need only L² membership and essential support in B. -/
theorem fourier_bridge {D : ℂ → Sym} {B : Set ℂ} {R l μ : ℝ}
    (facts : FourierFacts) (hm : 0 < μ) (hl : 0 < l + μ)
    (_ho : IsOpen B) (hB : B ⊆ Metric.ball 0 R) (hr : 0 ≤ R)
    (hxx : MemLp (fun x => (D x).xx) 2) (hxy : MemLp (fun x => (D x).xy) 2)
    (hyy : MemLp (fun x => (D x).yy) 2)
    (hs : ∀ᵐ x, x ∉ B → D x = ⟨0,0,0⟩) :
    SpectralData l μ (∫ x in B, W l μ (D x)) (modes D) (lines D) ∧
    ∀ᵐ a ∂angles, TraceData R (lines D a) := by
  have hc : ∀ᵐ x, R < ‖x‖ → D x = ⟨0,0,0⟩ := by
    filter_upwards [hs] with x hx hn
    apply hx
    intro hb
    have h := hB hb
    rw [Metric.mem_ball, dist_zero_right] at h
    exact lt_asymm hn h
  have hx := compact_L1 hxx (R := R) (hc.mono fun x h ho => by rw [h ho])
  have hy := compact_L1 hxy (R := R) (hc.mono fun x h ho => by rw [h ho])
  have hz := compact_L1 hyy (R := R) (hc.mono fun x h ho => by rw [h ho])
  obtain ⟨hi, he⟩ := tensor_plancherel l μ hx hy hz hxx hxy hyy
  have hmeas := retained_measurable hx hy hz
  have hret := retained_L1 hm hl hi hmeas
  have ha : ∀ᵐ a ∂angles,
      2 * π * (∫ r : ℝ, (modes D).retained (a,r)) = halfEnergy (lines D a) ∧
      TraceData R (lines D a) := by
    filter_upwards [hret.prod_right_ae] with a ha
    let f := fun x => qq a (D x)
    have hf : MemLp f 2 := ((hxx.const_mul (sin a ^ 2)).sub
      (hxy.const_mul (2 * cos a * sin a))).add (hyy.const_mul (cos a ^ 2))
    have hfs : ∀ᵐ x, R < ‖x‖ → f x = 0 :=
      hc.mono fun x h ho => by simp [f, h ho, qq]
    have ht : (fun r => (modes D).retained (a,r)) = fun r => rayPower f (a,r) := by
      funext r
      rw [rayPower, fieldFT_eq]
      rfl
    rw [ht] at ha ⊢
    exact radial_step facts hr hf hfs a ha
  refine ⟨⟨hm, hl, hi, hmeas, ?_, ha.mono fun _ h => h.1⟩, ha.mono fun _ h => h.2⟩
  rw [he]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hs] with x hx hn
  simp [hx hn, W]

section Gagliardo

open FourierTransform

theorem lineFT_scale (f : ℝ → ℝ) (r : ℝ) :
    lineFT f r = 𝓕 (fun x => (f x : ℂ)) ((2 * π)⁻¹ • r) := by
  rw [Real.fourier_real_eq_integral_exp_smul, lineFT]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, smul_eq_mul, show -2 * π * x * ((2 * π)⁻¹ * r) =
    -(r * x) by field_simp, Complex.ofReal_neg, neg_mul, neg_mul, mul_comm Complex.I]

theorem line_plancherel {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2) :
    Integrable (fun r => ‖lineFT f r‖ ^ 2) ∧
    (∫ r, ‖lineFT f r‖ ^ 2) = 2 * π * ∫ t, f t ^ 2 := by
  let g := fun x : ℝ => ‖𝓕 (fun y => (f y : ℂ)) x‖ ^ 2
  have hh : Integrable g ∧ (∫ x, g x) = ∫ x, f x ^ 2 := by
    simpa only [g, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      integral_form_plancherel (f := fun y => (f y : ℂ)) hi.ofReal hf.ofReal
  have he : (fun r => ‖lineFT f r‖ ^ 2) = fun x => g ((2 * π)⁻¹ • x) := by
    funext r
    rw [lineFT_scale]
  rw [he]
  refine ⟨hh.1.comp_smul (by positivity), ?_⟩
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g (by positivity : 0 ≤ 2 * π),
    Module.finrank_self, pow_one, hh.2, smul_eq_mul]

private def phase (r t : ℝ) := Complex.exp (-Complex.I * ↑(r * t))

private def multiplier (h r : ℝ) := ‖phase h r - 1‖ ^ 2 / h ^ 2

private theorem indicator_transform {a b h : ℝ} (ha : a ≤ b) (hh : h ≠ 0) :
    ‖lineFT ((Ioc a b).indicator 1) h‖ ^ 2 =
      ‖phase h b - phase h a‖ ^ 2 / h ^ 2 := by
  let c := -Complex.I * (h : ℂ)
  have hc : c ≠ 0 := by unfold c; simp [hh]
  have he : lineFT ((Ioc a b).indicator 1) h = (phase h b - phase h a) / c := by
    have hfun : (fun x => Complex.exp (-Complex.I * ↑(h * x)) *
        (↑((Ioc a b).indicator (1 : ℝ → ℝ) x) : ℂ)) =
        (Ioc a b).indicator (fun x => Complex.exp (c * x)) := by
      funext x
      by_cases hx : x ∈ Ioc a b <;> simp [hx, c, mul_assoc]
    rw [lineFT, hfun, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le ha,
      integral_exp_mul_complex hc]
    simp [c, phase, mul_assoc]
  rw [he, norm_div, div_pow]
  simp [c, Complex.norm_real, Real.norm_eq_abs]

/-- Plancherel applied to a real interval computes the normalization of
the translation multiplier without an oscillatory improper integral. -/
private theorem multiplier_integral (r : ℝ) :
    Integrable (fun h => multiplier h r) ∧ (∫ h, multiplier h r) = 2 * π * |r| := by
  let a := min 0 r
  let b := max 0 r
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  let g := (Ioc a b).indicator (1 : ℝ → ℝ)
  have hi : Integrable g := (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator
    measurableSet_Ioc
  have hg : (fun t => g t ^ 2) = g := by
    funext t
    by_cases ht : t ∈ Ioc a b <;> simp [g,ht]
  have hq : MemLp g 2 := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr (by rw [hg]; exact hi)
  have hval : (∫ t, g t ^ 2) = |r| := by
    rw [hg, show g = _ from rfl, integral_indicator measurableSet_Ioc]
    simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hab]
    rcases le_total 0 r with hr | hr
    · simp [a,b,hr,abs_of_nonneg hr]
    · simp [a,b,hr,abs_of_nonpos hr]
  have he : (fun h => ‖lineFT g h‖ ^ 2) =ᵐ[volume] (fun h => multiplier h r) := by
    have hn : ∀ᵐ h : ℝ, h ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with h hh
    simp only [g, indicator_transform hab hh, multiplier]
    rcases le_total 0 r with hr | hr
    · simp [a,b,hr,phase]
    · simp [a,b,hr,phase,norm_sub_rev]
  obtain ⟨hint,heq⟩ := line_plancherel hi hq
  exact ⟨hint.congr he, by rw [← integral_congr_ae he, heq, hval]⟩


private theorem phase_L1 {f : ℝ → ℝ} (hi : Integrable f) (r : ℝ) :
    Integrable (fun t => phase r t * (f t : ℂ)) := by
  apply hi.norm.mono'
  · apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold phase
      fun_prop
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable
  · filter_upwards with t
    simp [phase, Complex.norm_exp]

private def increment (f : ℝ → ℝ) (h t : ℝ) := f t - f (t + h)

private theorem increment_identity {f : ℝ → ℝ} (hi : Integrable f) (h r : ℝ) :
    lineFT (increment f h) r = (1 - phase h (-r)) * lineFT f r := by
  have hh : Integrable (fun t => f (t+h)) :=
    (measurePreserving_add_right volume h).integrable_comp_of_integrable hi
  have ht : (∫ t, phase r t * (f (t+h) : ℂ)) = phase h (-r) * lineFT f r := by
    let g := fun t => phase r t * (f t : ℂ)
    change _ = _ * ∫ t, g t
    rw [← integral_add_right_eq_self g h, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    unfold g phase
    rw [← mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [sub_mul, one_mul, ← ht]
  simp only [lineFT, increment, Complex.ofReal_sub, mul_sub]
  exact integral_sub (phase_L1 hi r) (phase_L1 hh r)

private def osc (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  multiplier z.1 (-z.2) * ‖lineFT f z.2‖ ^ 2

private theorem osc_nonneg (f : ℝ → ℝ) (z : ℝ × ℝ) : 0 ≤ osc f z := by
  unfold osc multiplier
  positivity

private theorem osc_integral {f : ℝ → ℝ} (hi : Integrable f)
    (hr : Integrable (fun r => |r| * ‖lineFT f r‖ ^ 2)) :
    Integrable (osc f) (volume.prod volume) ∧
    (∫ r, ∫ h, osc f (h,r)) = 2 * π * ∫ r, |r| * ‖lineFT f r‖ ^ 2 := by
  have hc : Continuous (lineFT f) := by
    have h : Continuous (𝓕 (fun t => (f t : ℂ))) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hi.ofReal
    rw [show lineFT f = fun r => 𝓕 (fun t => (f t : ℂ)) ((2 * π)⁻¹ • r) from funext (lineFT_scale f)]
    exact h.comp (show Continuous (fun r : ℝ => (2 * π)⁻¹ • r) by fun_prop)
  have hm : AEStronglyMeasurable (osc f) (volume.prod volume) := by
    apply Measurable.aestronglyMeasurable
    unfold osc multiplier phase
    fun_prop
  have hv : (fun r => ∫ h, osc f (h,r)) = fun r => 2 * π * (|r| * ‖lineFT f r‖ ^ 2) := by
    funext r
    simp only [osc]
    rw [integral_mul_const, (multiplier_integral (-r)).2, abs_neg, mul_assoc]
  constructor
  · apply (integrable_prod_iff' hm).mpr
    constructor
    · exact Filter.Eventually.of_forall fun r => (multiplier_integral (-r)).1.mul_const (‖lineFT f r‖ ^ 2)
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (osc_nonneg _ _), hv]
      exact hr.const_mul _
  · rw [hv, integral_const_mul]

private theorem increment_plancherel {f : ℝ → ℝ} (hi : Integrable f) (hf : MemLp f 2)
    (h : ℝ) :
    Integrable (fun t => density f (t,t+h)) ∧
    (∫ t, density f (t,t+h)) = (2 * π)⁻¹ * ∫ r, osc f (h,r) := by
  have he : (fun t => density f (t,t+h)) = fun t => (increment f h t) ^ 2 / h ^ 2 := by
    funext t
    simp [density, increment]
  have hI : Integrable (increment f h) :=
    hi.sub ((measurePreserving_add_right volume h).integrable_comp_of_integrable hi)
  have hQ : MemLp (increment f h) 2 :=
    hf.sub (hf.comp_measurePreserving (measurePreserving_add_right volume h))
  have hP := (line_plancherel hI hQ).2
  have hm : (fun r => osc f (h,r)) = fun r => ‖lineFT (increment f h) r‖ ^ 2 / h ^ 2 := by
    funext r
    rw [increment_identity hi, norm_mul, mul_pow, norm_sub_rev]
    unfold osc multiplier
    dsimp
    ring
  rw [he, hm]
  refine ⟨hQ.integrable_sq.div_const _, ?_⟩
  rw [integral_div, integral_div, hP]
  by_cases hh : h = 0
  · simp [hh]
  field_simp


private def shear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.2,z.2+z.1)
  invFun z := (z.2-z.1,z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  measurable_toFun := measurable_snd.prodMk (measurable_snd.add measurable_fst)
  measurable_invFun := (measurable_snd.sub measurable_fst).prodMk measurable_fst

/-- The Gagliardo identity at exponent one half, with finiteness on the
physical side deduced from the weighted Fourier integral. -/
theorem gagliardo_fourier (f : ℝ → ℝ) (hi : Integrable f) (hf : MemLp f 2)
    (hr : Integrable (fun r => |r| * ‖lineFT f r‖ ^ 2)) :
    Integrable (density f) ∧
      (∫ z, density f z) = ∫ r, |r| * ‖lineFT f r‖ ^ 2 := by
  have hd : AEStronglyMeasurable (density f) (volume.prod volume) := by
    apply AEMeasurable.aestronglyMeasurable
    have hm := hi.aestronglyMeasurable.aemeasurable
    exact (((hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).pow_const 2).div
      ((measurable_fst.sub measurable_snd).pow_const 2).aemeasurable
  have hs : MeasurePreserving shear (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add_swap _ _
  obtain ⟨ho,ho'⟩ := osc_integral hi hr
  have he : (fun h => ∫ t, (density f ∘ shear) (h,t)) =
      (fun h => (2 * π)⁻¹ * ∫ r, osc f (h,r)) :=
    funext fun h => (increment_plancherel hi hf h).2
  have hg : Integrable (density f ∘ shear) (volume.prod volume) := by
    apply (integrable_prod_iff (hd.comp_quasiMeasurePreserving hs.quasiMeasurePreserving)).mpr
    constructor
    · exact Filter.Eventually.of_forall fun h => (increment_plancherel hi hf h).1
    · have hn (h t : ℝ) : ‖(density f ∘ shear) (h,t)‖ = (density f ∘ shear) (h,t) :=
        (Real.norm_eq_abs _).trans (abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      simp_rw [hn, he]
      exact ho.integral_prod_left.const_mul _
  refine ⟨(hs.integrable_comp hd).mp hg, ?_⟩
  have hswap : (∫ h, ∫ r, osc f (h,r)) = ∫ r, ∫ h, osc f (h,r) :=
    integral_integral_swap (f := fun h r => osc f (h,r)) ho
  change (∫ z, density f z ∂volume.prod volume) = _
  rw [← hs.integral_comp shear.measurableEmbedding (density f)]
  change (∫ z, (density f ∘ shear) z ∂volume.prod volume) = _
  rw [integral_prod _ hg, he, integral_const_mul, hswap, ho']
  field_simp

/-- The Fourier input has been proved and needs no external assumption. -/
theorem fourierFacts : FourierFacts := ⟨gagliardo_fourier⟩

end Gagliardo
/-- The spectral and line-trace conclusions without external analytic inputs. -/
theorem fourier_reduction {D : ℂ → Sym} {B : Set ℂ} {R l μ : ℝ}
    (hm : 0 < μ) (hl : 0 < l + μ)
    (ho : IsOpen B) (hB : B ⊆ Metric.ball 0 R) (hr : 0 ≤ R)
    (hxx : MemLp (fun x => (D x).xx) 2) (hxy : MemLp (fun x => (D x).xy) 2)
    (hyy : MemLp (fun x => (D x).yy) 2)
    (hs : ∀ᵐ x, x ∉ B → D x = ⟨0,0,0⟩) :
    SpectralData l μ (∫ x in B, W l μ (D x)) (modes D) (lines D) ∧
    ∀ᵐ a ∂angles, TraceData R (lines D a) :=
  fourier_bridge fourierFacts hm hl ho hB hr hxx hxy hyy hs

end Griffith.Planar
