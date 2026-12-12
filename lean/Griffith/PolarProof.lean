module

public import Griffith.TipCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differential identities for polar profiles on the slit plane

The branch of the complex logarithm fixes both the argument and its
orientation. Taking real and imaginary parts of its derivative gives
the radial and angular factors for an arbitrary C¹ angular profile.
-/

@[expose] public noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace Griffith.Planar

theorem mem_slitPlane_of_off_slit {x : ℂ} (hx : x ∉ slit) :
    x ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : x.im = 0
  · exact Or.inl (lt_of_not_ge (fun hn => hx ⟨h,hn⟩))
  · exact Or.inr h

private theorem arg_eq_im_log : Complex.arg = Complex.imCLM ∘ Complex.log := by
  funext x
  exact (Complex.log_im x).symm

theorem arg_smooth_off_slit {x : ℂ} (hx : x ∉ slit) :
    ContDiffAt ℝ 1 Complex.arg x := by
  have h := (Complex.contDiffAt_log (n := 1) (mem_slitPlane_of_off_slit hx)).restrict_scalars ℝ
  rw [arg_eq_im_log]
  exact Complex.imCLM.contDiff.contDiffAt.comp x h

theorem radial_smooth_off_slit {x : ℂ} (hx : x ∉ slit) :
    ContDiffAt ℝ 1 (fun y : ℂ => ‖y‖) x :=
  contDiffAt_norm ℝ (Complex.slitPlane_ne_zero (mem_slitPlane_of_off_slit hx))

theorem arg_partial (i : Bool) {x : ℂ} (hx : x ∉ slit) :
    fderiv ℝ Complex.arg x (ax i) = rot i x.arg / ‖x‖ := by
  have h := mem_slitPlane_of_off_slit hx
  have hn := Complex.slitPlane_ne_zero h
  have hd := (Complex.hasDerivAt_log h).hasFDerivAt.restrictScalars ℝ
  have hi := Complex.imCLM.hasFDerivAt.comp x hd
  rw [arg_eq_im_log, hi.fderiv]
  change (ax i * x⁻¹).im = rot i (Complex.log x).im / ‖x‖
  rw [Complex.log_im]
  cases i <;> simp only [ax, rot, Bool.false_eq_true, ↓reduceIte, one_mul,
    Complex.I_mul_im, Complex.inv_im, Complex.inv_re, Complex.normSq_eq_norm_sq,
    Complex.sin_arg, Complex.cos_arg hn] <;> ring

theorem radial_partial (i : Bool) {x : ℂ} (hx : x ∉ slit) :
    fderiv ℝ (fun y : ℂ => ‖y‖) x (ax i) = unit i x.arg := by
  have h := mem_slitPlane_of_off_slit hx
  have hn := Complex.slitPlane_ne_zero h
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hn
  have hd := (Complex.hasDerivAt_log h).hasFDerivAt.restrictScalars ℝ
  have hre := Complex.reCLM.hasFDerivAt.comp x hd
  have he := (Real.hasDerivAt_exp _).comp_hasFDerivAt x hre
  have hEq : (fun y : ℂ => ‖y‖) =ᶠ[𝓝 x] Real.exp ∘ (Complex.reCLM ∘ Complex.log) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds h] with y hy
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.log_re,
      Real.exp_log (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hy))]
  rw [(he.congr_of_eventuallyEq hEq).fderiv]
  change Real.exp (Complex.log x).re * (ax i * x⁻¹).re = unit i x.arg
  rw [Complex.log_re, Real.exp_log hr]
  cases i <;> simp only [ax, unit, Bool.false_eq_true, ↓reduceIte, one_mul,
    Complex.I_mul_re, Complex.inv_im, Complex.inv_re, Complex.normSq_eq_norm_sq,
    Complex.sin_arg, Complex.cos_arg hn] <;> field_simp

theorem half_smooth_off_slit (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) {x : ℂ} (hx : x ∉ slit) :
    ContDiffAt ℝ 1 (half g) x := by
  have hn := norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (mem_slitPlane_of_off_slit hx))
  exact ((radial_smooth_off_slit hx).sqrt hn).mul
    (hg.contDiffAt.comp x (arg_smooth_off_slit hx))

theorem smoothThree (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    ContDiffOn ℝ 1 (threeHalf g) slitᶜ := by
  intro x hx
  have hn := norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (mem_slitPlane_of_off_slit hx))
  have hr := radial_smooth_off_slit hx
  exact ((hr.mul (hr.sqrt hn)).mul
    (hg.contDiffAt.comp x (arg_smooth_off_slit hx))).contDiffWithinAt

theorem half_partial (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (i : Bool) (x : ℂ) (hx : x ∉ slit) :
    part i (half g) x = polarD (1/2) i g x.arg / √‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero (mem_slitPlane_of_off_slit hx))
  have hn := (radial_smooth_off_slit hx).differentiableAt one_ne_zero
  have ha := (arg_smooth_off_slit hx).differentiableAt one_ne_zero
  have hs := hn.hasFDerivAt.sqrt hr.ne'
  have hθ := ((hg.differentiable one_ne_zero x.arg).hasDerivAt).comp_hasFDerivAt x ha.hasFDerivAt
  have hd := hs.mul hθ
  change (fderiv ℝ ((fun y : ℂ => √‖y‖) * (g ∘ Complex.arg)) x) (ax i) = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply,
    smul_eq_mul, Function.comp_apply, arg_partial i hx, radial_partial i hx, polarD]
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

theorem threeHalf_partial (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (i : Bool) (x : ℂ) (hx : x ∉ slit) :
    part i (threeHalf g) x = half (polarD (3/2) i g) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr
    (Complex.slitPlane_ne_zero (mem_slitPlane_of_off_slit hx))
  have hn := (radial_smooth_off_slit hx).differentiableAt one_ne_zero
  have hh := (half_smooth_off_slit g hg hx).differentiableAt one_ne_zero
  have hd := hn.hasFDerivAt.mul hh.hasFDerivAt
  have heq : threeHalf g = (fun y : ℂ => ‖y‖) * half g := by
    funext y
    simp only [threeHalf, half, Pi.mul_apply, mul_assoc]
  have hp := half_partial g hg i x hx
  unfold part at hp ⊢
  rw [heq, hd.fderiv]
  simp only [add_apply, smul_apply,
    smul_eq_mul, radial_partial i hx, hp, polarD, half]
  field_simp
  rw [Real.sq_sqrt hr.le]
  ring

theorem half_vector_smooth (g h : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    {x : ℂ} (hx : x ∉ slit) :
    ContDiffAt ℝ 1 (fun y => (⟨half g y, half h y⟩ : ℂ)) x := by
  have hg' := Complex.ofRealCLM.contDiff.contDiffAt.comp x (half_smooth_off_slit g hg hx)
  have hh' := Complex.ofRealCLM.contDiff.contDiffAt.comp x (half_smooth_off_slit h hh hx)
  have heq : (fun y => (⟨half g y, half h y⟩ : ℂ)) =
      (fun y => Complex.ofRealCLM (half g y) + Complex.ofRealCLM (half h y) * Complex.I) := by
    funext y
    apply Complex.ext <;> simp
  rw [heq]
  exact hg'.add (hh'.mul contDiffAt_const)

theorem vector_partial (g h : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h)
    (i j : Bool) (x : ℂ) (hx : x ∉ slit) :
    symbol j (fderiv ℝ (fun y => (⟨half g y, half h y⟩ : ℂ)) x (ax i)) =
      part i (half (if j then h else g)) x := by
  have hd := ((half_vector_smooth g h hg hh hx).differentiableAt one_ne_zero).hasFDerivAt
  cases j
  · exact congrArg (fun L : ℂ →L[ℝ] ℝ => L (ax i))
      (Complex.reCLM.hasFDerivAt.comp x hd).fderiv.symm
  · exact congrArg (fun L : ℂ →L[ℝ] ℝ => L (ax i))
      (Complex.imCLM.hasFDerivAt.comp x hd).fderiv.symm

/-- The polar calculus used for the strain and Airy potential, proved from
the real and complex differentiation rules of Mathlib. -/
theorem polarRules : PolarRules :=
  ⟨half_partial, threeHalf_partial,
    fun g hg _ hx => (half_smooth_off_slit g hg hx).contDiffWithinAt, vector_partial⟩

end Griffith.Planar
