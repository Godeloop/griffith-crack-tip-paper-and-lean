module
public import Griffith.Pairing
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Local Sobolev regularity and finite energy of the explicit displacement. -/

@[expose] public noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped Classical ContDiff
namespace Griffith.Planar

/-- Integration by parts against tests supported in an open set. -/
def ClassicalWeak : Prop :=
  ∀ (K : Set ℂ) (f : ℂ → ℂ), IsClosed K → ContDiffOn ℝ 1 f Kᶜ →
    ∀ b : ℂ, weak K f (fun x => fderiv ℝ f x b) b

theorem local_continuous_square {f : ℂ → ℂ} {K : Set ℂ}
    (hc : ContinuousOn f Kᶜ) : localSquare K f := by
  intro A ha hi
  have hf := hc.mono hi
  apply (memLp_two_iff_integrable_sq_norm (hf.aestronglyMeasurable ha.measurableSet)).mpr
  exact (hf.norm.pow 2).integrableOn_compact ha

theorem tip_C1 (cal : PolarRules) (l μ : ℝ) : ContDiffOn ℝ 1 (tipU l μ) slitᶜ := by
  have he : tipU l μ = (half (profile l μ false) • (fun _ => (1:ℂ))) +
      (half (profile l μ true) • (fun _ => Complex.I)) := by
    rw [tip_eq]
    funext x
    apply Complex.ext <;> simp
  rw [he]
  exact ((cal.smooth _ (profile_smooth _ _ _)).smul contDiffOn_const).add
    ((cal.smooth _ (profile_smooth _ _ _)).smul contDiffOn_const)

def angularStrain (l μ t : ℝ) : Sym :=
  let b := stressCoeff (modulus l μ) / (2*μ)
  ⟨b*V l μ false false t, (b*V l μ false true t + b*V l μ true false t)/2,
    b*V l μ true true t⟩

theorem tip_stored (cal : PolarRules) (l μ : ℝ) (x : ℂ) (hx : x ∉ slit) :
    stored l μ (tip l μ) x = W l μ (angularStrain l μ x.arg) * ‖x‖⁻¹ := by
  have ha := tip_partial cal l μ x hx false false
  have hb := tip_partial cal l μ x hx false true
  have hc := tip_partial cal l μ x hx true false
  have hd := tip_partial cal l μ x hx true true
  simp only [symbol, ax, Bool.false_eq_true, ↓reduceIte] at ha hb hc hd
  simp only [stored, W, strain, tip, hx, ↓reduceIte, ha,hb,hc,hd,angularStrain]
  rw [← add_div, div_right_comm _ (√‖x‖) 2, ← add_div]
  simp only [div_pow,Real.sq_sqrt (norm_nonneg _)]
  ring

theorem tip_finite (cal : PolarRules) (l μ R : ℝ) :
    IntegrableOn (stored l μ (tip l μ)) (Metric.ball 0 R) := by
  let f := fun t => W l μ (angularStrain l μ t)
  have hc : Continuous f := by
    unfold f W angularStrain V unit rot
    simp
    fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn hc.continuousOn
  have hs : stored l μ (tip l μ) =ᵐ[volume] fun x : ℂ => f x.arg * ‖x‖⁻¹ :=
    off_slit.mono fun x hx => tip_stored cal l μ x hx
  refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := M) ?_ ?_ ?_ ?_
  · simp [Complex.finrank_real_complex]
  · norm_num [Complex.finrank_real_complex]
  · filter_upwards [ae_restrict_of_ae hs] with x hx
    rw [hx, norm_mul,Real.rpow_neg_one]
    simpa using mul_le_mul_of_nonneg_right
      (hM x.arg ⟨(Complex.neg_pi_lt_arg x).le, Complex.arg_le_pi x⟩)
      (inv_nonneg.mpr (norm_nonneg x))
  · exact ((hc.measurable.comp Complex.measurable_arg).mul
      (measurable_norm.inv)).aestronglyMeasurable.congr hs.symm

theorem tip_admissible (cal : PolarRules) (ibp : ClassicalWeak)
    (hs : ∀ R : ℝ, 0 ≤ R → length (slit ∩ Metric.closedBall 0 R) = ENNReal.ofReal R)
    (l μ : ℝ) : Admissible l μ (tip l μ) := by
  have hc := tip_C1 cal l μ
  have hd := hc.continuousOn_fderiv_of_isOpen slit_closed.isOpen_compl le_rfl
  refine ⟨slit_closed, local_continuous_square hc.continuousOn,
    local_continuous_square (hd.clm_apply continuousOn_const),
    local_continuous_square (hd.clm_apply continuousOn_const),
    ibp _ _ slit_closed hc _, ibp _ _ slit_closed hc _, ?_⟩
  intro B _ hb
  obtain ⟨r,hr⟩ := hb.subset_ball 0
  have ht : B ⊆ Metric.closedBall 0 (max r 0) :=
    hr.trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (le_max_left _ _)))
  refine ⟨(tip_finite cal l μ r).mono_set hr, ?_⟩
  change length (slit ∩ B) ≠ ⊤
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (inter_subset_inter_right slit ht))
  rw [hs _ (le_max_right _ _)]
  exact ENNReal.ofReal_lt_top

end Griffith.Planar
