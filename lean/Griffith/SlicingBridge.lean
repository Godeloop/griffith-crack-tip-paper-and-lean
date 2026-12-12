module

public import Griffith.Planar
public import Griffith.StrainBridge
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Longitudinal slices and the jump of the explicit opening field

The sole analytic input in this file is `SobolevSlices`. It concerns arbitrary
locally Sobolev fields and has no assumptions on reference data, projections
of cracks or comparison pairs. We use one-dimensional absolute continuity
and the actual angular limits of the explicit displacement to compute the
integral of the strain difference.
-/

@[expose] public noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace Griffith.Planar

/-- Component along the oriented line, whose tangent is q = (-sin a, cos a). -/
def longitudinal (a : ℝ) (z : ℂ) : ℝ := -sin a * z.re + cos a * z.im

/-- The parameter of the intersection of a line with the horizontal axis. -/
def crossing (a t : ℝ) := -(t * sin a) / cos a

theorem crossing_coords {a : ℝ} (hc : 0 < cos a) (t : ℝ) :
    coords a t (crossing a t) = (↑(t / cos a) : ℂ) := by
  apply Complex.ext <;> simp only [coords, crossing, Complex.ofReal_re, Complex.ofReal_im] <;> field_simp
  · linear_combination t * cos_sq_add_sin_sq a
  · ring

theorem coords_im_crossing {a : ℝ} (hc : 0 < cos a) (t s : ℝ) :
    (coords a t s).im = (s - crossing a t) * cos a := by
  simp only [coords, crossing]
  field_simp
  ring

theorem crossing_below {a t s : ℝ} (hc : 0 < cos a) (hs : s < crossing a t) :
    (coords a t s).im < 0 := by
  rw [coords_im_crossing hc]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hs) hc

theorem crossing_above {a t s : ℝ} (hc : 0 < cos a) (hs : crossing a t < s) :
    0 < (coords a t s).im := by
  rw [coords_im_crossing hc]
  exact mul_pos (sub_pos.mpr hs) hc

theorem regular_tip_line {a t s : ℝ} (hc : 0 < cos a) (hs : s ≠ crossing a t) :
    coords a t s ∉ slit := by
  rcases lt_or_gt_of_ne hs with h | h
  · exact fun hi => (crossing_below hc h).ne hi.1
  · exact fun hi => (crossing_above hc h).ne' hi.1

private theorem coords_cont_line (a t : ℝ) : Continuous (coords a t) := by
  have h : coords a t = fun s => ((t * cos a - s * sin a : ℝ) : ℂ) +
      ((t * sin a + s * cos a : ℝ) : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp only [coords, Complex.add_re, Complex.add_im, Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_add, add_zero]
  rw [h]
  fun_prop

/-- Value of the longitudinal component as a function of radius and polar angle. -/
def polarLong (l μ a r θ : ℝ) :=
  √(modulus l μ) / (4 * μ * √π) * √r * ((l+3*μ)/(l+μ) - cos θ) *
    (-sin a * cos (θ/2) + cos a * sin (θ/2))

theorem tipU_long (l μ a : ℝ) (z : ℂ) :
    longitudinal a (tipU l μ z) = polarLong l μ a ‖z‖ z.arg := by
  simp only [longitudinal, tipU, polarLong]
  ring

private theorem polarLong_cont (l μ a : ℝ) :
    Continuous (fun z : ℝ × ℝ => polarLong l μ a z.1 z.2) := by
  unfold polarLong
  fun_prop

/-- The value approached from above (+) or below (-), including for a crossing
of the positive real axis. The parameter x is the abscissa of the crossing. -/
def sideTrace (l μ a x ε : ℝ) :=
  polarLong l μ a |x| (ε * Real.arccos (x / |x|))

private theorem sideTrace_limit {l μ a x ε : ℝ} {f : ℝ → ℂ} {L : Filter ℝ}
    (hx : x ≠ 0) (hf : Tendsto f L (𝓝 (↑x : ℂ)))
    (ha : ∀ᶠ s in L, (f s).arg = ε * Real.arccos ((f s).re / ‖f s‖)) :
    Tendsto (fun s => longitudinal a (tipU l μ (f s))) L (𝓝 (sideTrace l μ a x ε)) := by
  have hn : Tendsto (fun s => ‖f s‖) L (𝓝 |x|) := by
    simpa [Real.norm_eq_abs] using hf.norm
  have hr : Tendsto (fun s => (f s).re) L (𝓝 x) := Complex.continuous_re.continuousAt.tendsto.comp hf
  have ht : Tendsto (fun s => (f s).arg) L (𝓝 (ε * Real.arccos (x / |x|))) :=
    (tendsto_const_nhds.mul (hr.div hn (abs_ne_zero.mpr hx)).arccos).congr' (ha.mono fun _ h => h.symm)
  simp only [tipU_long]
  exact (polarLong_cont l μ a).continuousAt.tendsto.comp (hn.prodMk_nhds ht)

theorem tipU_left_limit {l μ a t : ℝ} (hc : 0 < cos a) (ht : t ≠ 0) :
    Tendsto (fun s => longitudinal a (tipU l μ (coords a t s)))
      (𝓝[<] (crossing a t)) (𝓝 (sideTrace l μ a (t / cos a) (-1))) := by
  apply sideTrace_limit (div_ne_zero ht hc.ne')
  · rw [← crossing_coords hc t]
    exact tendsto_nhdsWithin_of_tendsto_nhds ((coords_cont_line a t).tendsto _)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Complex.arg_of_im_neg (crossing_below hc hs), neg_one_mul]

theorem tipU_right_limit {l μ a t : ℝ} (hc : 0 < cos a) (ht : t ≠ 0) :
    Tendsto (fun s => longitudinal a (tipU l μ (coords a t s)))
      (𝓝[>] (crossing a t)) (𝓝 (sideTrace l μ a (t / cos a) 1)) := by
  apply sideTrace_limit (div_ne_zero ht hc.ne')
  · rw [← crossing_coords hc t]
    exact tendsto_nhdsWithin_of_tendsto_nhds ((coords_cont_line a t).tendsto _)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Complex.arg_of_im_pos (crossing_above hc hs), one_mul]

private theorem opening_identity {l μ : ℝ} (hμ : 0 < μ) (hl : 0 < l + μ) :
    2 * (√(modulus l μ) / (4 * μ * √π)) * ((l+3*μ)/(l+μ)+1) =
      opening (modulus l μ) := by
  have hd : 0 < l+2*μ := by linarith
  have he := modulus_pos hμ hl
  have hp := Real.pi_pos
  unfold opening
  rw [Real.sqrt_mul hp.le]
  field_simp
  rw [Real.sq_sqrt he.le]
  unfold modulus
  field_simp
  ring

theorem tipU_longitudinal_jump {l μ a t : ℝ} (hμ : 0 < μ) (hl : 0 < l + μ)
    (hc : 0 < cos a) (ht : t ≠ 0) :
    sideTrace l μ a (t / cos a) 1 - sideTrace l μ a (t / cos a) (-1) =
      cos a * (opening (modulus l μ) * √(-t / cos a)) := by
  rw [neg_div]
  generalize hx : t / cos a = x
  have hne : x ≠ 0 := hx ▸ div_ne_zero ht hc.ne'
  rcases lt_or_gt_of_ne hne with h | h
  · have hr : x / (-x) = -1 := by rw [div_neg, div_self hne]
    simp only [sideTrace, abs_of_neg h, hr, Real.arccos_neg_one, one_mul, neg_one_mul,
      polarLong, Real.cos_pi, Real.cos_neg, neg_div, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_neg]
    rw [← opening_identity hμ hl]
    ring
  · simp [sideTrace, abs_of_pos h, div_self hne, Real.arccos_one,
      Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h.le)]

/-- The q component of the directional derivative along q, written in
terms of the given weak derivative columns, before symmetrization. -/
def longitudinalDerivative (v : Pair) (a : ℝ) (x : ℂ) :=
  longitudinal a ((-sin a) • v.dx x + cos a • v.dy x)

theorem derivative_is_qq {v : Pair} {x : ℂ} (hx : x ∉ v.crack) (a : ℝ) :
    longitudinalDerivative v a x = qq a (strain v x) := by
  simp only [longitudinalDerivative, longitudinal, Complex.add_re, Complex.add_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul, strain, ite_eq_right hx, qq]
  ring

/-- Standard conclusion of the ACL theorem with the longitudinal derivative
integrable up to finite interval ends. The extension can take different
values at a shared endpoint of adjacent intervals. No trace is prescribed. -/
structure SliceRepresentative (v : Pair) (a t : ℝ) (U : ℝ → ℝ) : Prop where
  agrees : ∀ᵐ s, coords a t s ∉ v.crack → U s = longitudinal a (v.u (coords a t s))
  cont : ∀ s, coords a t s ∉ v.crack → ContinuousAt U s
  derivative : ∀ᵐ s, coords a t s ∉ v.crack →
    HasDerivAt U (longitudinalDerivative v a (coords a t s)) s
  extension : ∀ b d : ℝ, b < d → (∀ s ∈ Ioo b d, coords a t s ∉ v.crack) →
    ∃ P : ℝ → ℝ, AbsolutelyContinuousOnInterval P b d ∧ EqOn P U (Ioo b d)

/-- The ordinary ACL conclusion on closed segments strictly inside the
open domain. Neither integrability up to the crack nor an endpoint trace is
included. All tests, derivative columns and excluded sets are arbitrary. -/
structure LocalACL (v : Pair) (a t : ℝ) (U : ℝ → ℝ) : Prop where
  agrees : ∀ᵐ s, coords a t s ∉ v.crack → U s = longitudinal a (v.u (coords a t s))
  derivative : ∀ᵐ s, coords a t s ∉ v.crack →
    HasDerivAt U (longitudinalDerivative v a (coords a t s)) s
  ac : ∀ b d : ℝ, (∀ s ∈ uIcc b d, coords a t s ∉ v.crack) →
    AbsolutelyContinuousOnInterval U b d

/-- Local H¹ functions are absolutely continuous on almost all parallel
lines, on compact intervals contained in the open domain. -/
def SobolevSlices : Prop :=
  ∀ (v : Pair), IsClosed v.crack → localSquare v.crack v.u →
    localSquare v.crack v.dx → localSquare v.crack v.dy →
    weak v.crack v.u v.dx 1 → weak v.crack v.u v.dy Complex.I →
    ∀ a : ℝ, ∀ᵐ t, ∃ U : ℝ → ℝ, LocalACL v a t U

def slicedStrain (v : Pair) (a t s : ℝ) := qq a (strain v (coords a t s))

theorem SliceRepresentative.hasDeriv {v : Pair} {a t : ℝ} {U : ℝ → ℝ}
    (h : SliceRepresentative v a t U) :
    ∀ᵐ s, coords a t s ∉ v.crack → HasDerivAt U (slicedStrain v a t s) s := by
  filter_upwards [h.derivative] with s hs
  intro hr
  simpa only [slicedStrain, derivative_is_qq hr] using hs hr

private theorem ae_ne_real (z : ℝ) : ∀ᵐ s : ℝ, s ≠ z := by
  simp [ae_iff]

/-- Endpoint form of the one-dimensional FTC, derived from Mathlib.
No value of the original Sobolev representative at an excluded endpoint
enters this formula. -/
theorem SliceRepresentative.ftc {v : Pair} {a t : ℝ} {U : ℝ → ℝ}
    (h : SliceRepresentative v a t U) {b d u w : ℝ} (hbd : b < d)
    (hr : ∀ s ∈ Ioo b d, coords a t s ∉ v.crack)
    (hu : Tendsto U (𝓝[>] b) (𝓝 u)) (hw : Tendsto U (𝓝[<] d) (𝓝 w)) :
    IntervalIntegrable (slicedStrain v a t) volume b d ∧
    (∫ s in b..d, slicedStrain v a t s) = w - u := by
  obtain ⟨P,hP,he⟩ := h.extension b d hbd hr
  have hc := hP.continuousOn
  rw [uIcc_of_le hbd.le] at hc
  have hb : P b = u := by
    have hp := hc b (left_mem_Icc.mpr hbd.le)
    have hm : Icc b d ∈ 𝓝[>] b := mem_of_superset (Ioo_mem_nhdsGT hbd) Ioo_subset_Icc_self
    exact tendsto_nhds_unique (hp.mono_of_mem_nhdsWithin hm).tendsto
      (hu.congr' (he.eventuallyEq_of_mem (Ioo_mem_nhdsGT hbd)).symm)
  have hd : P d = w := by
    have hp := hc d (right_mem_Icc.mpr hbd.le)
    have hm : Icc b d ∈ 𝓝[<] d := mem_of_superset (Ioo_mem_nhdsLT hbd) Ioo_subset_Icc_self
    exact tendsto_nhds_unique (hp.mono_of_mem_nhdsWithin hm).tendsto
      (hw.congr' (he.eventuallyEq_of_mem (Ioo_mem_nhdsLT hbd)).symm)
  have hder : ∀ᵐ s : ℝ, s ∈ uIoc b d → deriv P s = slicedStrain v a t s := by
    rw [uIoc_of_le hbd.le]
    filter_upwards [h.hasDeriv, ae_ne_real d] with s hs hn
    intro hm
    have hi : s ∈ Ioo b d := ⟨hm.1, hm.2.lt_of_ne hn⟩
    exact ((hs (hr s hi)).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hi))).deriv
  constructor
  · exact hP.intervalIntegrable_deriv.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr hder)
  · rw [← intervalIntegral.integral_congr_ae hder, hP.integral_deriv_eq_sub, hb, hd]

private theorem slice_preserving (a : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => coords a z.1 z.2) (volume.prod volume) volume := by
  have hm := (rotation (Circle.exp a)).measurePreserving.comp
    Complex.volume_preserving_equiv_real_prod.symm
  have he : (rotation (Circle.exp a) ∘ Complex.measurableEquivRealProd.symm) =
      (fun z : ℝ × ℝ => coords a z.1 z.2) := by
    funext z
    rw [Function.comp_apply, rotation_apply, Circle.coe_exp, Complex.measurableEquivRealProd_symm_apply]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, coords] <;> ring
  simpa only [he, Measure.volume_eq_prod] using hm

private theorem rotated_ae {P : ℂ → Prop} (hp : ∀ᵐ x : ℂ, P x) (a : ℝ) :
    ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, P (coords a t s) :=
  Measure.ae_ae_of_ae_prod ((slice_preserving a).quasiMeasurePreserving.ae hp)

/-- Finite elastic energy controls integrability of the longitudinal
derivative on each bounded interval, including intervals reaching a crack. -/
theorem Admissible.sliced_integrable {v : Pair} {l μ : ℝ}
    (hv : Admissible l μ v) (hμ : 0 < μ) (hl : 0 < l+μ) (a : ℝ) :
    ∀ᵐ t, ∀ b d : ℝ, IntervalIntegrable (slicedStrain v a t) volume b d := by
  let f := fun n : ℕ => (Metric.ball (0 : ℂ) (n : ℝ)).indicator
    (fun x => qq a (strain v x))
  have hall : ∀ᵐ t, ∀ n : ℕ, Integrable (fun s => f n (coords a t s)) := by
    apply ae_all_iff.mpr
    intro n
    let B := Metric.ball (0 : ℂ) (n : ℝ)
    have ho : IsOpen B := Metric.isOpen_ball
    have hb : Bornology.IsBounded B := Metric.isBounded_ball
    obtain ⟨hx,hy,hz⟩ := hv.strain_L2 hμ hl ho hb
    have : IsFiniteMeasure (volume.restrict B) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    have hi : Integrable (f n) := by
      apply (integrable_indicator_iff ho.measurableSet).mpr
      exact (((hx.integrable (by norm_num)).const_mul (sin a ^ 2)).sub
        ((hy.integrable (by norm_num)).const_mul (2 * cos a * sin a))).add
        ((hz.integrable (by norm_num)).const_mul (cos a ^ 2))
    exact ((slice_preserving a).integrable_comp_of_integrable hi).prod_right_ae
  filter_upwards [hall] with t ht
  intro b d
  obtain ⟨R,hR⟩ := ((isCompact_uIcc (a := b) (b := d)).image
    (coords_cont_line a t)).isBounded.subset_ball 0
  obtain ⟨n,hn⟩ := exists_nat_gt R
  apply intervalIntegrable_iff.mpr
  apply (ht n).integrableOn.congr_fun _ measurableSet_uIoc
  intro s hs
  have hx := Metric.ball_subset_ball hn.le (hR (mem_image_of_mem _ (uIoc_subset_uIcc hs)))
  exact indicator_of_mem hx _

/-- Extension to bounded open intervals uses a primitive constructed from
the actual strain. On every interior subinterval the ordinary FTC identifies
it with the chosen ACL representative. -/
theorem LocalACL.extend {v : Pair} {a t : ℝ} {U : ℝ → ℝ}
    (h : LocalACL v a t U) (hc : IsClosed v.crack)
    (hi : ∀ b d : ℝ, IntervalIntegrable (slicedStrain v a t) volume b d) :
    SliceRepresentative v a t U := by
  refine ⟨h.agrees, ?_, h.derivative, ?_⟩
  · intro s hs
    have ho := hc.isOpen_compl.preimage (coords_cont_line a t)
    obtain ⟨b,d,hsd,hmem,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
      (ho.mem_nhds (show s ∈ coords a t ⁻¹' v.crackᶜ from hs))
    have hac := h.ac b d (fun _ hr => hsub (by rwa [uIcc_of_le (hsd.1.trans hsd.2)] at hr))
    apply hac.continuousOn.continuousAt
    exact mem_of_superset hmem Icc_subset_uIcc
  · intro b d hbd hreg
    obtain ⟨c,hb,hd⟩ := exists_between hbd
    have hc' : c ∈ Ioo b d := ⟨hb,hd⟩
    have hac := (hi b d).absolutelyContinuousOnInterval_intervalIntegral
      (Icc_subset_uIcc (Ioo_subset_Icc_self hc'))
    have hconst : AbsolutelyContinuousOnInterval (fun _ => U c) b d :=
      (LipschitzWith.const (U c)).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨_,hac.add hconst,?_⟩
    intro s hs
    have hA := h.ac c s (fun _ hr => hreg _ (ordConnected_Ioo.uIcc_subset hc' hs hr))
    have hder : ∀ᵐ r, r ∈ uIoc c s → slicedStrain v a t r = deriv U r := by
      filter_upwards [h.derivative] with r hdr
      intro hmem
      have hregular := hreg r (ordConnected_Ioo.uIoc_subset hc' hs hmem)
      exact (derivative_is_qq hregular a).symm.trans (hdr hregular).deriv.symm
    change (∫ r in c..s, slicedStrain v a t r) + U c = U s
    rw [intervalIntegral.integral_congr_ae hder, hA.integral_deriv_eq_sub, sub_add_cancel]

theorem SobolevSlices.representatives {v : Pair} {l μ : ℝ}
    (hs : SobolevSlices) (hμ : 0 < μ) (hl : 0 < l+μ) (hv : Admissible l μ v) (a : ℝ) :
    ∀ᵐ t, ∃ U : ℝ → ℝ, SliceRepresentative v a t U := by
  filter_upwards [hs v hv.closed hv.squareU hv.squareX hv.squareY hv.weakX hv.weakY a,
    hv.sliced_integrable hμ hl a] with t hU hi
  obtain ⟨U,h⟩ := hU
  exact ⟨U,h.extend hv.closed hi⟩

private theorem parameter_bound (a t s : ℝ) : |s| ≤ ‖coords a t s‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [coords]
  have h : (t*cos a - s*sin a)*(t*cos a - s*sin a) +
      (t*sin a + s*cos a)*(t*sin a + s*cos a) = t^2 + s^2 := by
    linear_combination (t^2 + s^2) * cos_sq_add_sin_sq a
  rw [h]
  linarith [sq_nonneg t]

theorem Matches.slices_on_tails {v u : Pair} {B : Set ℂ} (hm : Matches v u B) (a : ℝ) :
    ∃ R : ℝ, ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, R < |s| → v.u (coords a t s) = u.u (coords a t s) := by
  obtain ⟨A,hA,_,_,hev⟩ := hm
  obtain ⟨R,hR⟩ := hA.isBounded.subset_ball 0
  refine ⟨R, ?_⟩
  have h := rotated_ae (ae_imp_of_ae_restrict hev) a
  filter_upwards [h] with t ht
  filter_upwards [ht] with s hs
  intro hlt
  apply hs
  intro hx
  have hb := hR hx
  rw [Metric.mem_ball, dist_zero_right] at hb
  exact (not_lt.mpr (parameter_bound a t s)) (hb.trans hlt)

private theorem line_off_crack {a t : ℝ} {v : Pair} (ht : t ∉ project a '' v.crack) :
    ∀ s, coords a t s ∉ v.crack := by
  intro s hs
  apply ht
  refine ⟨coords a t s, hs, ?_⟩
  simp only [project, coords]
  linear_combination t * cos_sq_add_sin_sq a

private theorem tip_long_cont {l μ a t s : ℝ} (hc : 0 < cos a) (hs : s ≠ crossing a t) :
    ContinuousAt (fun r => longitudinal a (tipU l μ (coords a t r))) s := by
  have hz : coords a t s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    rw [coords_im_crossing hc]
    exact mul_ne_zero (sub_ne_zero.mpr hs) hc.ne'
  simp only [tipU_long]
  have h := (coords_cont_line a t).continuousAt (x := s)
  exact (polarLong_cont l μ a).continuousAt.comp
    (h.norm.prodMk ((Complex.continuousAt_arg hz).comp h))

theorem SliceRepresentative.tip_values {l μ a t : ℝ} {U : ℝ → ℝ}
    (h : SliceRepresentative (tip l μ) a t U) (hc : 0 < cos a) :
    EqOn U (fun s => longitudinal a (tipU l μ (coords a t s))) {s | s ≠ crossing a t} := by
  have ho : IsOpen {s | s ≠ crossing a t} := isOpen_ne_fun continuous_id continuous_const
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ ho
  · intro s hs
    exact (h.cont s (regular_tip_line hc hs)).continuousWithinAt
  · intro s hs
    exact (tip_long_cont hc hs).continuousWithinAt
  · apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [h.agrees] with s hs
    exact fun hr => hs (regular_tip_line hc hr)

private def tails (R c : ℝ) : Set ℝ := {s | R < |s| ∧ s ≠ c}

private theorem tails_open (R c : ℝ) : IsOpen (tails R c) :=
  (isOpen_lt continuous_const continuous_id.abs).inter
    (isOpen_ne_fun continuous_id continuous_const)

private theorem equal_representatives {v u : Pair} {a t c R : ℝ} {V U : ℝ → ℝ}
    (hv : SliceRepresentative v a t V) (hu : SliceRepresentative u a t U)
    (hvr : ∀ s, coords a t s ∉ v.crack) (hur : ∀ s, s ≠ c → coords a t s ∉ u.crack)
    (hm : ∀ᵐ s : ℝ, R < |s| → v.u (coords a t s) = u.u (coords a t s)) :
    EqOn V U (tails R c) := by
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ (tails_open R c)
  · intro s _
    exact (hv.cont s (hvr s)).continuousWithinAt
  · intro s hs
    exact (hu.cont s (hur s hs.2)).continuousWithinAt
  · apply (ae_restrict_iff' (tails_open R c).measurableSet).mpr
    filter_upwards [hm, hv.agrees, hu.agrees] with s hm' hv' hu'
    intro hs
    rw [hv' (hvr s), hu' (hur s hs.2), hm' hs.1]

theorem lines_as_difference (v u : Pair) (a t : ℝ) :
    lines (delta v u) a t = ∫ s, slicedStrain v a t s - slicedStrain u a t s := by
  unfold lines
  congr 1
  funext s
  simp only [delta, slicedStrain, qq, diff]
  ring

/-- A clean line for v and a possible single crossing for u. At the crossing
the competitor is continuous, while the old field has one-sided traces L,Z.
Only the strain *difference* is integrated over the whole real line. -/
theorem single_crossing_formula {v u : Pair} {a t c R L Z : ℝ} {V U : ℝ → ℝ}
    (hv : SliceRepresentative v a t V) (hu : SliceRepresentative u a t U)
    (hvr : ∀ s, coords a t s ∉ v.crack) (hur : ∀ s, s ≠ c → coords a t s ∉ u.crack)
    (hm : ∀ᵐ s : ℝ, R < |s| → v.u (coords a t s) = u.u (coords a t s))
    (hL : Tendsto U (𝓝[<] c) (𝓝 L)) (hZ : Tendsto U (𝓝[>] c) (𝓝 Z)) :
    lines (delta v u) a t = Z - L := by
  have he := equal_representatives hv hu hvr hur hm
  let b := min c (-R) - 1
  let d := max c R + 1
  have hbc : b < c := by dsimp [b]; linarith [min_le_left c (-R)]
  have hcd : c < d := by dsimp [d]; linarith [le_max_left c R]
  have hb : b < -R := by dsimp [b]; linarith [min_le_right c (-R)]
  have hd : R < d := by dsimp [d]; linarith [le_max_right c R]
  have hbm : b ∈ tails R c := ⟨by linarith [neg_le_abs b], hbc.ne⟩
  have hdm : d ∈ tails R c := ⟨hd.trans_le (le_abs_self d), hcd.ne'⟩
  have hzero : ∀ᵐ s : ℝ, s ∉ Ioc b d →
      slicedStrain v a t s - slicedStrain u a t s = 0 := by
    filter_upwards [hv.hasDeriv, hu.hasDeriv] with s hvs hus
    intro hs
    have hsm : s ∈ tails R c := by
      by_cases h : s ≤ b
      · exact ⟨by linarith [neg_le_abs s], (h.trans_lt hbc).ne⟩
      have hh : d < s := not_le.mp fun h' => hs ⟨not_le.mp h,h'⟩
      exact ⟨(hd.trans hh).trans_le (le_abs_self s), (hcd.trans hh).ne'⟩
    have heq := he.eventuallyEq_of_mem ((tails_open R c).mem_nhds hsm)
    exact sub_eq_zero.mpr ((hvs (hvr s)).unique
      ((hus (hur s hsm.2)).congr_of_eventuallyEq heq))
  have hvb := (hv.cont b (hvr b)).tendsto
  have hvd := (hv.cont d (hvr d)).tendsto
  have hub := (hu.cont b (hur b hbc.ne)).tendsto
  have hud := (hu.cont d (hur d hcd.ne')).tendsto
  obtain ⟨hiv,hfv⟩ := hv.ftc (hbc.trans hcd) (fun s _ => hvr s)
    (tendsto_nhdsWithin_of_tendsto_nhds hvb) (tendsto_nhdsWithin_of_tendsto_nhds hvd)
  obtain ⟨hil,hfl⟩ := hu.ftc hbc (fun s hs => hur s hs.2.ne)
    (tendsto_nhdsWithin_of_tendsto_nhds hub) hL
  obtain ⟨hir,hfr⟩ := hu.ftc hcd (fun s hs => hur s hs.1.ne') hZ
    (tendsto_nhdsWithin_of_tendsto_nhds hud)
  rw [lines_as_difference, ← setIntegral_eq_integral_of_ae_compl_eq_zero hzero,
    ← intervalIntegral.integral_of_le (hbc.trans hcd).le,
    intervalIntegral.integral_sub hiv (hil.trans hir), hfv,
    ← intervalIntegral.integral_add_adjacent_intervals hil hir, hfl, hfr, he hbm, he hdm]
  ring

/-- The longitudinal slicing identity for every angle with positive cosine.
Only the offset t is subject to a measure-zero exception. -/
theorem slice_at_angle {l μ a : ℝ} {v : Pair} {B : Set ℂ}
    (hs : SobolevSlices) (hμ : 0 < μ) (hl : 0 < l + μ)
    (hv : Admissible l μ v) (hu : Admissible l μ (tip l μ)) (hm : Matches v (tip l μ) B)
    (hc : 0 < cos a) :
    ∀ᵐ t, t ∉ project a '' v.crack →
      lines (delta v (tip l μ)) a t = cos a * (opening (modulus l μ) * √(-t / cos a)) := by
  obtain ⟨R,he⟩ := hm.slices_on_tails a
  filter_upwards [hs.representatives hμ hl hv a, hs.representatives hμ hl hu a, he, ae_ne_real 0] with t hvs hus hm' ht
  intro hmiss
  obtain ⟨V,hV⟩ := hvs
  obtain ⟨U,hU⟩ := hus
  have hu' := hU.tip_values hc
  have hL : Tendsto U (𝓝[<] (crossing a t)) (𝓝 (sideTrace l μ a (t / cos a) (-1))) := by
    apply (tipU_left_limit hc ht).congr'
    apply hu'.symm.eventuallyEq_of_mem
    exact mem_of_superset self_mem_nhdsWithin (fun _ h => LT.lt.ne h)
  have hZ : Tendsto U (𝓝[>] (crossing a t)) (𝓝 (sideTrace l μ a (t / cos a) 1)) := by
    apply (tipU_right_limit hc ht).congr'
    apply hu'.symm.eventuallyEq_of_mem
    exact mem_of_superset self_mem_nhdsWithin (fun _ h => LT.lt.ne' h)
  rw [single_crossing_formula hV hU (line_off_crack hmiss)
    (fun s h => regular_tip_line hc h) hm' hL hZ, tipU_longitudinal_jump hμ hl hc ht]

/-- The exact `Reduction.slicing` field, deduced from the general Sobolev input. -/
theorem slicing_of_sobolev {l μ : ℝ} {v : Pair} {B : Set ℂ}
    (hs : SobolevSlices) (hμ : 0 < μ) (hl : 0 < l + μ)
    (hv : Admissible l μ v) (hu : Admissible l μ (tip l μ)) (hm : Matches v (tip l μ) B) :
    ∀ᵐ a ∂angles, ∀ᵐ t, t ∉ project a '' v.crack →
      lines (delta v (tip l μ)) a t = cos a * (opening (modulus l μ) * √(-t / cos a)) := by
  filter_upwards [ae_cos_pos] with a ha
  exact slice_at_angle hs hμ hl hv hu hm ha

end Griffith.Planar
