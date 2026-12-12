module

public import Griffith.LocalMinimum

/-!
# The first variation on a crack-free open region

A smooth vector perturbation enters the bulk energy as a quadratic
polynomial. Minimality for every real amplitude forces the linear
coefficient to vanish. The linear coefficient is the full mixed energy
with the normalization of the Griffith functional used here.
-/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace Griffith.Planar

/-- The weak equilibrium equation against arbitrary compactly supported
smooth vector test fields in the region Ω. -/
def WeakEquilibrium (l μ : ℝ) (v : Pair) (Ω : Set ℂ) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in tsupport φ, mix l μ (strain v x) (smoothStrain φ x)) = 0

private theorem linear_term_eq_zero {b q : ℝ} (hq : 0 ≤ q)
    (h : ∀ t : ℝ, t ≠ 0 → 0 ≤ t * b + t ^ 2 * q) : b = 0 := by
  by_contra hb
  have hp : 0 < q + 1 := by linarith
  have hi := h (-b / (q + 1)) (div_ne_zero (neg_ne_zero.mpr hb) hp.ne')
  have he : -b / (q + 1) * b + (-b / (q + 1)) ^ 2 * q = -(b ^ 2 / (q + 1) ^ 2) := by
    field_simp
    ring
  rw [he] at hi
  exact (neg_neg_of_pos (div_pos (sq_pos_of_ne_zero hb) (sq_pos_of_pos hp))) |>.not_ge hi

private theorem scaled_density (l μ t : ℝ) (s : Sym) (φ : ℂ → ℂ) (x : ℂ) :
    W l μ (addStrain s (smoothStrain (t • φ) x)) =
      W l μ s + t * mix l μ s (smoothStrain φ x) + t ^ 2 * W l μ (smoothStrain φ x) := by
  simp only [smoothStrain, fderiv_const_smul_field, Pi.smul_apply,
    smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  unfold W mix addStrain
  ring

private theorem smooth_energy_continuous {φ : ℂ → ℂ} (hd : ContDiff ℝ ∞ φ) (l μ : ℝ) :
    Continuous (fun x => W l μ (smoothStrain φ x)) := by
  have hx : Continuous (fun x => fderiv ℝ φ x 1) :=
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hy : Continuous (fun x => fderiv ℝ φ x Complex.I) :=
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hxx := Complex.continuous_re.comp hx
  have hxy := Complex.continuous_im.comp hx
  have hyx := Complex.continuous_re.comp hy
  have hyy := Complex.continuous_im.comp hy
  exact (((hxx.pow 2).add (continuous_const.mul
    (((hxy.add hyx).div_const 2).pow 2))).add (hyy.pow 2)).const_mul (2 * μ) |>.add
      (((hxx.add hyy).pow 2).const_mul l)

/-- The mixed term is integrable on the compact support. This also ensures
that the zero integral in the weak equation has its usual analytic meaning. -/
theorem mixed_variation_integrable {l μ : ℝ} {v : Pair} {φ : ℂ → ℂ}
    (hv : Admissible l μ v) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ v.crackᶜ) :
    IntegrableOn (fun x => mix l μ (strain v x) (smoothStrain φ x)) (tsupport φ) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℂ)
  have hi := (hv.finite _ Metric.isOpen_ball Metric.isBounded_ball).1.mono_set hR
  have hj := ((hv.vary hd hc hs).finite _ Metric.isOpen_ball Metric.isBounded_ball).1.mono_set hR
  have hq := (smooth_energy_continuous hd l μ).continuousOn.integrableOn_compact
    (μ := volume) hc.isCompact
  apply ((hj.sub hi).sub hq).congr_fun _ hc.isCompact.measurableSet
  intro x hx
  simp only [Pi.sub_apply, stored, strain_vary φ (hs hx), W, addStrain, mix]
  ring

theorem first_variation {l μ : ℝ} {v : Pair} {Ω : Set ℂ}
    (hm : 0 < μ) (hl : 0 < l + μ) (hv : Admissible l μ v)
    (hΩ : Ω ⊆ v.crackᶜ) (h : LocalMinimum l μ v Ω) :
    WeakEquilibrium l μ v Ω := by
  intro φ hd hc hs
  have hq : Integrable (fun x => W l μ (smoothStrain φ x)) (volume.restrict (tsupport φ)) :=
    (smooth_energy_continuous hd l μ).continuousOn.integrableOn_compact hc.isCompact
  have hn : 0 ≤ ∫ x in tsupport φ, W l μ (smoothStrain φ x) := by
    apply integral_nonneg
    intro x
    exact le_trans (by positivity) (W_coercive l μ (smoothStrain φ x))
  apply linear_term_eq_zero hn
  intro t ht
  have htsp : tsupport (t • φ) = tsupport φ :=
    congrArg closure (Function.support_const_smul_of_ne_zero t φ ht)
  have hcp : HasCompactSupport (t • φ) := by
    change IsCompact (tsupport (t • φ))
    rw [htsp]
    exact hc.isCompact
  have hmin := h (t • φ) (hd.const_smul t) hcp (htsp.symm ▸ hs)
  have hmixed : Integrable (fun x => mix l μ (strain v x) (smoothStrain φ x))
      (volume.restrict (tsupport φ)) :=
    mixed_variation_integrable hv hd hc (hs.trans hΩ)
  obtain ⟨R,hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℂ)
  have hi : Integrable (fun x => W l μ (strain v x)) (volume.restrict (tsupport φ)) :=
    (hv.finite _ Metric.isOpen_ball Metric.isBounded_ball).1.mono_set hR
  have hj : Integrable (fun x => W l μ (strain v x) + t * mix l μ (strain v x) (smoothStrain φ x))
      (volume.restrict (tsupport φ)) := hi.add (hmixed.const_mul t)
  simp_rw [htsp, scaled_density] at hmin
  rw [integral_add hj (hq.const_mul _), integral_add hi (hmixed.const_mul _),
    integral_const_mul, integral_const_mul] at hmin
  linarith only [hmin]

end Griffith.Planar
