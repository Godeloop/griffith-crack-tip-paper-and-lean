module
public import Griffith.ScalarBridge
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# From half-plane identities to the scalar slit field

The two analytic principles below quantify over holomorphic functions on
the upper half-plane, all positive singular exponents and arbitrary real
amplitudes. They are stated as propositions. The explicit field is checked
against their hypotheses using the complex square root and its continuation
through the negative part of the boundary from above.
-/

@[expose] public noncomputable section
open MeasureTheory Real Filter Topology Set
namespace Griffith.ScalarBridge

/-- A holomorphic potential in the upper half-plane. Away from the origin
its restriction to the closed half-plane admits a local analytic extension.
Power bounds are only needed near the origin. -/
structure HalfPlanePotential (F : ℂ → ℂ) (a : ℝ) : Prop where
  positive : 0 < a
  interior : ∀ z : ℂ, 0 < z.im → AnalyticAt ℂ F z
  boundary : ∀ t : ℝ, t ≠ 0 → ∃ G : ℂ → ℂ, AnalyticAt ℂ G (↑t : ℂ) ∧
    ∀ᶠ z : ℂ in 𝓝 (↑t : ℂ), 0 ≤ z.im → G z = F z
  growth : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖z‖ ≤ 1 →
    ‖F z‖ ≤ C * ‖z‖ ^ a ∧ ‖deriv F z‖ ≤ C * ‖z‖ ^ (a-1)

/-- Odd reflection of the upper half-plane field, with an arbitrary choice
of zero values on the line. -/
def oddField (F : ℂ → ℂ) (b : ℝ) (z : Plane) : ℝ :=
  if 0 < z.2 then b * (F ⟨z.1,z.2⟩).im
  else if z.2 < 0 then -(b * (F ⟨z.1,-z.2⟩).im) else 0

def oddJump (F : ℂ → ℂ) (b t : ℝ) : ℝ :=
  b * (F t).im - (-(b * (F t).im))

/-- Half-plane Sobolev trace and distributional integration by parts.
We supply the local energy condition independently for the square root. -/
def HalfPlaneTrace : Prop :=
  ∀ (F : ℂ → ℂ) (a b : ℝ), HalfPlanePotential F a →
    LocallyIntegrable (fun z => ‖grad (oddField F b) z‖^2) volume →
    Broken (oddField F b) (grad (oddField F b)) (oddJump F b)

/-- A choice of continuation in the vertical variable. Its derivative
at each regular boundary point is independent of the continuation. -/
def VerticalExtension (F : ℂ → ℂ) (b : ℝ) (V : ℝ → ℝ → ℝ) : Prop :=
  (∀ t y : ℝ, 0 ≤ y → V t y = b * (F ⟨t,y⟩).im) ∧
  (∀ t : ℝ, t ≠ 0 → DifferentiableAt ℝ (V t) 0)

def normalData (V : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else deriv (V t) 0

/-- Green's first identity on the two half-planes for an odd harmonic
field with power growth at one exceptional boundary point. The inward
derivative on the upper side is paired with the jump of the arbitrary
compact test field. -/
def HalfPlaneGreen : Prop :=
  ∀ (F : ℂ → ℂ) (a b : ℝ), HalfPlanePotential F a →
    LocallyIntegrable (fun z => ‖grad (oddField F b) z‖^2) volume →
    ∀ V : ℝ → ℝ → ℝ, VerticalExtension F b V →
    ∀ (u : Plane → ℝ) (d : Plane → ℂ) (J : ℝ → ℝ), Broken u d J →
      (∃ M : ℝ, ∀ z ∉ box M, u z = 0 ∧ d z = 0) →
      Integrable (fun t => normalData V t * J t) →
      (∫ z, dot (grad (oddField F b)) d z) = -(∫ t, normalData V t * J t)


/-! ## Verification of the square-root potential -/

theorem sqrt_analytic {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.sqrt z :=
  Complex.differentiableOn_sqrt.analyticAt (Complex.isOpen_slitPlane.mem_nhds hz)

/-- The principal branch has a jump along the negative axis. Rotation
of the slit gives the analytic continuation from the upper side. -/
theorem sqrt_rotated {z : ℂ} (hx : z.re < 0) (hy : 0 ≤ z.im) :
    Complex.I * Complex.sqrt (-z) = Complex.sqrt z := by
  apply Complex.ext
  · rw [Complex.mul_re, Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
      Complex.sqrt,Complex.sqrt,Complex.cpow_inv_two_re]
    rcases hy.eq_or_lt with hy' | hy'
    · have hn : ‖z‖ = -z.re := by
        rw [Complex.norm_eq_sqrt_sq_add_sq,← hy',zero_pow (by decide), add_zero,
          Real.sqrt_sq_eq_abs, abs_of_neg hx]
      rw [Complex.cpow_inv_two_im_eq_sqrt (by simp [← hy']),norm_neg,Complex.neg_re,hn]
      simp
    · rw [Complex.cpow_inv_two_im_eq_neg_sqrt (by simp [hy']),norm_neg,Complex.neg_re,
        sub_neg_eq_add, neg_neg]
  · rw [Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,
      Complex.sqrt,Complex.sqrt,Complex.cpow_inv_two_im_eq_sqrt hy,
      Complex.cpow_inv_two_re,norm_neg,Complex.neg_re,← sub_eq_add_neg]

theorem sqrt_extension (t : ℝ) (ht : t ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (↑t : ℂ) ∧
      ∀ᶠ z : ℂ in 𝓝 (↑t : ℂ), 0 ≤ z.im → G z = Complex.sqrt z := by
  rcases lt_or_gt_of_ne ht with hl | hr
  · have ha : AnalyticAt ℂ Complex.sqrt (-(↑t : ℂ)) :=
      sqrt_analytic (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hl)))
    have hn : AnalyticAt ℂ (fun z : ℂ => -z) (↑t : ℂ) := analyticAt_id.neg
    refine ⟨(fun z => Complex.I * Complex.sqrt (-z)), analyticAt_const.mul (ha.comp hn), ?_⟩
    have h : ∀ᶠ z : ℂ in 𝓝 (↑t : ℂ), z.re < 0 :=
      Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hl)
    filter_upwards [h] with z hz
    exact sqrt_rotated hz
  · exact ⟨Complex.sqrt, sqrt_analytic (Complex.mem_slitPlane_iff.mpr (Or.inl hr)),
      Eventually.of_forall (fun _ _ => rfl)⟩

theorem sqrt_size (z : ℂ) : ‖Complex.sqrt z‖ = ‖z‖ ^ (1/2 : ℝ) := by
  simpa [Complex.sqrt, one_div] using Complex.norm_cpow_real z (1/2)

theorem sqrt_gradient {z : ℂ} (hz : 0 < z.im) :
    ‖deriv Complex.sqrt z‖ = ‖z‖ ^ ((1/2 : ℝ)-1) / 2 := by
  have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
  have h : (-1 / 2 : ℂ) = ↑((1/2 : ℝ)-1) := by push_cast; ring
  rw [Complex.deriv_sqrt hs, norm_div, h, Complex.norm_cpow_real, Complex.norm_ofNat]

theorem sqrt_potential : HalfPlanePotential Complex.sqrt (1/2) where
  positive := by norm_num
  interior z hz := sqrt_analytic (Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne'))
  boundary := sqrt_extension
  growth := by
    refine ⟨1, by norm_num, ?_⟩
    intro z hz _
    rw [sqrt_size, sqrt_gradient hz,one_mul,one_mul]
    exact ⟨le_rfl,half_le_self (Real.rpow_nonneg (norm_nonneg _) _)⟩


/-! ## Identification with the real-variable field in the comparison -/

theorem sqrt_branch (t y : ℝ) (hy : 0 ≤ y) :
    upperBranch t y = amplitude * (Complex.sqrt ⟨t,y⟩).im := by
  rw [Complex.sqrt,Complex.cpow_inv_two_im_eq_sqrt hy,Complex.norm_eq_sqrt_sq_add_sq]
  rcases hy.eq_or_lt with he | he
  · subst y
    rw [upper_trace]
    by_cases ht : t ≤ 0
    · simp only [zero_pow (show 2 ≠ 0 by decide),add_zero,Real.sqrt_sq_eq_abs,
        abs_of_nonpos ht, show (-t-t)/2 = -t by ring]
    · simp [Real.sqrt_sq_eq_abs,abs_of_pos (not_le.mp ht),
        Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (not_le.mp ht).le)]
  · rw [upper_agrees t he]
    simp [scalarTip,amplitude,he,not_lt.mpr he.le]

theorem vertical_differentiable (t : ℝ) (ht : t ≠ 0) :
    DifferentiableAt ℝ (upperBranch t) 0 := by
  have hroot : HasDerivAt (fun y : ℝ => √(t^2+y^2)) 0 0 := by
    have he : t^2 + (0 : ℝ)^2 ≠ 0 := by simp [ht]
    simpa using (((hasDerivAt_pow 2 (0:ℝ)).const_add (t^2)).sqrt he)
  unfold upperBranch
  rcases lt_or_gt_of_ne ht with ht'|ht'
  · have he : (√(t^2 + (0 : ℝ)^2) - t) / 2 ≠ 0 :=
      ne_of_gt (div_pos (sub_pos.mpr (ht'.trans_le (Real.sqrt_nonneg _))) (by norm_num))
    simp only [ite_eq_right (not_lt.mpr ht'.le)]
    exact ((((hroot.sub_const t).div_const 2).sqrt he).const_mul amplitude).differentiableAt
  · have he : 2 * (√(t^2+(0:ℝ)^2) + t) ≠ 0 := by positivity
    have hg := (((hroot.add_const t).const_mul 2).sqrt he)
    simp only [ite_eq_left ht']
    exact (((hasDerivAt_id' (0:ℝ)).div hg (by dsimp; positivity)).const_mul
      amplitude).differentiableAt

theorem sqrt_vertical : VerticalExtension Complex.sqrt amplitude upperBranch :=
  ⟨sqrt_branch,vertical_differentiable⟩

theorem sqrt_odd_field : oddField Complex.sqrt amplitude = scalarTip := by
  funext z
  rcases z with ⟨t,y⟩
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp only [oddField, ite_eq_right (not_lt.mpr hy.le), ite_eq_left hy]
    have h := neg_pos.mpr hy
    rw [← sqrt_branch t (-y) h.le, lower_agrees t h, neg_neg]
  · simp [oddField,scalarTip]
  · simp only [oddField,ite_eq_left hy]
    rw [← sqrt_branch t y hy.le, upper_agrees t hy]

theorem sqrt_odd_jump : oddJump Complex.sqrt amplitude =
    fun t => upperBranch t 0 - (-upperBranch t 0) := by
  funext t
  rw [sqrt_branch t 0 le_rfl,oddJump]
  rfl



/-! ## Real gradient bound for the displacement used in the comparison -/

def planarIm (F : ℂ → ℂ) (b : ℝ) (z : Plane) : ℝ := b * (F ⟨z.1,z.2⟩).im

theorem planarIm_norm {F : ℂ → ℂ} {x y : ℝ} (b : ℝ)
    (hd : DifferentiableAt ℂ F ⟨x,y⟩) :
    ‖grad (planarIm F b) (x,y)‖ = |b| * ‖deriv F ⟨x,y⟩‖ := by
  have hx : HasDerivAt (fun t : ℝ => (⟨t,y⟩ : ℂ)) 1 x :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hy : HasDerivAt (fun t : ℝ => (⟨x,t⟩ : ℂ)) Complex.I y :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))
  have hx' : (grad (planarIm F b) (x,y)).re = b * (deriv F ⟨x,y⟩).im := by
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd.hasDerivAt.comp x hx)).const_mul b
    rw [mul_one] at h
    exact h.deriv
  have hy' : (grad (planarIm F b) (x,y)).im = b * (deriv F ⟨x,y⟩).re := by
    have h := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hd.hasDerivAt.comp y hy)).const_mul b
    have he : Complex.imCLM (deriv F ⟨x,y⟩ * Complex.I) = (deriv F ⟨x,y⟩).re :=
      Complex.mul_I_im _
    rw [he] at h
    exact h.deriv
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,sq_abs,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,
    hx',hy']
  ring

theorem scalarTip_formula {t y : ℝ} (hy : y ≠ 0) :
    scalarTip (t,y) = planarIm Complex.sqrt amplitude (t,y) := by
  unfold planarIm
  rw [Complex.sqrt]
  rcases lt_or_gt_of_ne hy with hl|hr
  · rw [Complex.cpow_inv_two_im_eq_neg_sqrt hl,Complex.norm_eq_sqrt_sq_add_sq]
    simp [scalarTip,amplitude,hl]
  · rw [Complex.cpow_inv_two_im_eq_sqrt hr.le,Complex.norm_eq_sqrt_sq_add_sq]
    simp [scalarTip,amplitude,hr,not_lt.mpr hr.le]

theorem scalarTip_gradient_size {x y : ℝ} (hy : y ≠ 0) :
    ‖grad scalarTip (x,y)‖ = amplitude / (2 * √‖(⟨x,y⟩ : ℂ)‖) := by
  let z : ℂ := ⟨x,y⟩
  have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hy)
  have ex : (fun t => scalarTip (t,y)) = fun t => planarIm Complex.sqrt amplitude (t,y) :=
    funext (fun _ => scalarTip_formula hy)
  have ey : (fun t => scalarTip (x,t)) =ᶠ[𝓝 y] fun t => planarIm Complex.sqrt amplitude (x,t) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
      (show y ∈ ({0} : Set ℝ)ᶜ from hy)] with t ht
    exact scalarTip_formula ht
  have e : grad scalarTip (x,y) = grad (planarIm Complex.sqrt amplitude) (x,y) := by
    apply Complex.ext
    · exact congrArg (fun f => deriv f x) ex
    · exact ey.deriv_eq
  rw [e, planarIm_norm amplitude (Complex.differentiableAt_sqrt hs)]
  have hp : 0 ≤ amplitude := Real.sqrt_nonneg _
  change |amplitude| * ‖deriv Complex.sqrt z‖ = amplitude / (2 * √‖z‖)
  have he : (-1/2 : ℂ) = ↑(-(1/2 : ℝ)) := by push_cast; ring
  rw [Complex.deriv_sqrt hs, norm_div, he, Complex.norm_cpow_real, Complex.norm_ofNat,
    Real.rpow_neg (norm_nonneg _), ← Real.sqrt_eq_rpow,abs_of_nonneg hp]
  simp only [div_eq_mul_inv,mul_inv_rev]


theorem ae_off_axis : ∀ᵐ z : Plane, z.2 ≠ 0 := by
  rw [ae_iff]
  have he : {z : Plane | ¬ z.2 ≠ 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext z
    simp
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,mul_zero]

/-- Local integrability of the actual Dirichlet density, including at
the origin, without using the half-plane identities. -/
theorem scalarTip_local_energy : LocallyIntegrable (fun z => ‖grad scalarTip z‖^2) volume := by
  let _ : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hdim : Module.finrank ℝ Plane = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  have he : (fun z : Plane => (amplitude ^ 2 / 4) * ‖Complex.equivRealProdCLM.symm z‖⁻¹)
      =ᵐ[volume] fun z => ‖grad scalarTip z‖ ^ 2 := by
    filter_upwards [ae_off_axis] with z hz
    rcases z with ⟨x,y⟩
    change amplitude ^ 2 / 4 * ‖(⟨x,y⟩ : ℂ)‖⁻¹ = ‖grad scalarTip (x,y)‖^2
    rw [scalarTip_gradient_size hz,div_pow,mul_pow,Real.sq_sqrt (norm_nonneg _)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  apply locallyIntegrable_of_norm_le_rpow (C := amplitude^2/4) (α := 1)
    (by rw [hdim]; decide) (by rw [hdim]; norm_num)
  · filter_upwards [he,ae_off_axis] with z h hz
    rw [← h,Real.rpow_neg_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun e => hz (congrArg Prod.snd e))
    have hl : ‖z‖ ≤ ‖Complex.equivRealProdCLM.symm z‖ := by
      rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs]
      exact ⟨Complex.abs_re_le_norm (Complex.equivRealProdCLM.symm z),
        Complex.abs_im_le_norm (Complex.equivRealProdCLM.symm z)⟩
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hn hl) (by positivity)
  · have hm : Measurable (fun z : Plane => (amplitude ^ 2 / 4) *
        ‖Complex.equivRealProdCLM.symm z‖⁻¹) :=
      measurable_const.mul Complex.equivRealProdCLM.symm.continuous.measurable.norm.inv
    exact hm.aestronglyMeasurable.congr he

theorem tip_of_trace (trace : HalfPlaneTrace) : TipFacts := by
  have h := trace Complex.sqrt _ amplitude sqrt_potential
  rw [sqrt_odd_field,sqrt_odd_jump] at h
  exact h scalarTip_local_energy

theorem green_of_identity (green : HalfPlaneGreen) : GreenFormula := by
  have h := green Complex.sqrt _ amplitude sqrt_potential
  rw [sqrt_odd_field] at h
  exact h scalarTip_local_energy upperBranch sqrt_vertical


/-- The two half-plane inputs replace all field-specific regularity and
Green assumptions in the scalar route. -/
theorem scalar_of_half_plane (bd : BonnetDavid) (trace : HalfPlaneTrace)
    (green : HalfPlaneGreen) (extension : PoissonFacts) : ScalarEstimate :=
  scalar_of_classical bd (tip_of_trace trace) (green_of_identity green) extension

theorem cutoffs_of_half_plane (bd : BonnetDavid) (trace : HalfPlaneTrace)
    (green : HalfPlaneGreen) (extension : PoissonFacts) : CutoffInput cutoff :=
  cutoffs_of_classical bd (tip_of_trace trace) (green_of_identity green) extension

end Griffith.ScalarBridge
