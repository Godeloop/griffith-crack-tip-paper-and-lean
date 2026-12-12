module
public import Griffith.WeakAiry
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Absolute convergence of the stress pairing, including the tip singularity. -/

@[expose] public noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped Classical ContDiff
namespace Griffith.Planar

theorem off_slit : ∀ᵐ x : ℂ, x ∉ slit := by
  have hn : (volume.prod volume) ((univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  have he := Complex.volume_preserving_equiv_real_prod.preimage_null hn
  apply ae_iff.mpr
  apply measure_mono_null _ he
  intro x hx
  exact ⟨mem_univ _, (not_not.mp hx).1⟩

theorem halfPowerLp (R : ℝ) :
    MemLp (fun x : ℂ => (√‖x‖)⁻¹) 2 (volume.restrict (Metric.ball 0 R)) := by
  have hm : Measurable (fun x : ℂ => (√‖x‖)⁻¹) := by fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  simp_rw [inv_pow, Real.sq_sqrt (norm_nonneg _)]
  refine integrableOn_ball_of_norm_le_rpow (α := 1) (C := 1) ?_ ?_ ?_ ?_
  · simp [Complex.finrank_real_complex]
  · norm_num [Complex.finrank_real_complex]
  · filter_upwards with x
    simp [Real.rpow_neg_one]
  · exact (show Measurable (fun x : ℂ => ‖x‖⁻¹) by fun_prop).aestronglyMeasurable

def size (d : Sym) := ‖d.xx‖ + 2*‖d.xy‖ + ‖d.yy‖
theorem qqBound (a : ℝ) (d : Sym) : |qq a d| ≤ size d := by
  have h (b : ℝ) (hb : |b| ≤ 1) (x : ℝ) : |b^2 * x| ≤ |x| := by
    rw [abs_mul, sq, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) hb).trans hb)
  have hm : |2*cos a*sin a*d.xy| ≤ 2*|d.xy| := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one a)).trans
      (mul_le_of_le_one_right (by positivity) (abs_cos_le_one a))
  simp only [qq, size, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (h _ (abs_sin_le_one _) _) hm))
    (h _ (abs_cos_le_one _) _))

def fluxKernel (D : ℂ → Sym) (x : ℂ) (a : ℝ) := ker a x * qq a (D x)

theorem flux_integrable {D : ℂ → Sym} {B : Set ℂ} {R : ℝ}
    (cal : PolarRules) (w : WeakRules)
    (hxx : MemLp (fun x => (D x).xx) 2) (hxy : MemLp (fun x => (D x).xy) 2)
    (hyy : MemLp (fun x => (D x).yy) 2)
    (hB : B ⊆ Metric.ball 0 R) (hs : ∀ᵐ x, x ∉ B → D x = ⟨0,0,0⟩) :
    Integrable (Function.uncurry (fluxKernel D)) (volume.prod angles) := by
  have hsize : MemLp (fun x => size (D x)) 2 :=
    (hxx.norm.add (hxy.norm.const_mul 2)).add hyy.norm
  have hm : AEStronglyMeasurable (Function.uncurry (fluxKernel D)) (volume.prod angles) := by
    have ka : Measurable (fun z : ℂ × ℝ => ker z.2 z.1) := by
      unfold ker project
      fun_prop
    apply ka.aestronglyMeasurable.mul
    have sa : Measurable (fun z : ℂ × ℝ => sin z.2 ^ 2) := by fun_prop
    have ca : Measurable (fun z : ℂ × ℝ => cos z.2 ^ 2) := by fun_prop
    have ta : Measurable (fun z : ℂ × ℝ => 2*cos z.2 * sin z.2) := by fun_prop
    exact ((sa.aestronglyMeasurable.mul hxx.aestronglyMeasurable.comp_fst).sub
      (ta.aestronglyMeasurable.mul hxy.aestronglyMeasurable.comp_fst)).add
      (ca.aestronglyMeasurable.mul hyy.aestronglyMeasurable.comp_fst)
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [off_slit, contractions cal w] with x hx he
    exact (he hx (D x)).1
  have hi : IntegrableOn (fun x : ℂ => π * (√‖x‖)⁻¹ * size (D x)) (Metric.ball 0 R) :=
    ((halfPowerLp R).const_mul π).integrable_mul (hsize.restrict _)
  apply (hi.integrable_indicator measurableSet_ball).mono' hm.norm.integral_prod_right'
  filter_upwards [off_slit,kernel_mass cal w,contractions cal w,hs] with x hx hk hf h0
  change ‖∫ a, ‖ker a x * qq a (D x)‖ ∂angles‖ ≤ _
  by_cases h : x ∈ Metric.ball (0:ℂ) R
  · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hn : 0 ≤ size (D x) := by unfold size; positivity
    apply le_trans (b := ∫ a, ker a x * size (D x) ∂angles)
    · apply integral_mono (hf hx (D x)).1.norm ((hk hx).1.mul_const _)
      intro a
      have hp : 0 ≤ ker a x := by unfold ker; positivity
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (qqBound _ _) hp
    rw [integral_mul_const, (hk hx).2, div_eq_mul_inv]
    gcongr
    exact mul_le_of_le_one_right pi_pos.le (cos_le_one _)
  · rw [indicator_of_notMem h]
    simp [h0 (fun he => h (hB he)), qq]

end Griffith.Planar
