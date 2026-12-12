module
public import Griffith.TipAdmissible
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff Classical
namespace Griffith.Planar

private theorem ibp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {S : Set ℂ} {f : ℂ → F} {φ : ℂ → ℝ}
    (ho : IsOpen S) (hf : ContDiffOn ℝ 1 f S)
    (ht : Test φ) (hs : tsupport φ ⊆ S) (b : ℂ) :
    (∫ x, fderiv ℝ φ x b • f x) = -(∫ x, φ x • fderiv ℝ f x b) := by
  obtain ⟨hφ,hc⟩ := ht
  have fd := hf.continuousOn_fderiv_of_isOpen ho le_rfl
  have h1 : Integrable (fun x => fderiv ℝ φ x b • f x) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
    · exact (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.smul
        (hf.continuousOn.mono hs)).integrableOn_compact hc
    · intro x hx
      by_contra hn
      apply hx
      simp [fderiv_of_notMem_tsupport ℝ hn]
  have h2 : Integrable (fun x => φ x • fderiv ℝ f x b) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
    · exact (hφ.continuous.continuousOn.smul
        ((fd.mono hs).clm_apply continuousOn_const)).integrableOn_compact hc
    · intro x hx
      by_contra hn
      exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, zero_smul])
  have h3 : Integrable (fun x => φ x • f x) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
    · exact (hφ.continuous.continuousOn.smul
        (hf.continuousOn.mono hs)).integrableOn_compact hc
    · intro x hx
      by_contra hn
      exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, zero_smul])
  have e := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h1 h2 h3
    (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => (hf.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (hs hx)))
  rw [e,neg_neg]

theorem weak_of_classical : ClassicalWeak := by
  intro K f hk hf b φ hφ hc hs
  have h1 : ∀ x ∉ Kᶜ, fderiv ℝ φ x b • f x = 0 := by
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx)]
    simp
  have h2 : ∀ x ∉ Kᶜ, φ x • fderiv ℝ f x b = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2]
  exact ibp hk.isOpen_compl hf ⟨hφ,hc⟩ hs b

theorem part_test {φ : ℂ → ℝ} (h : Test φ) (i : Bool) :
    Test (part i φ) ∧ tsupport (part i φ) ⊆ tsupport φ := by
  have hs : tsupport (part i φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro x hx
    by_contra hn
    apply hx
    simp [part,fderiv_of_notMem_tsupport ℝ hn]
  exact ⟨⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    h.2.isCompact.of_isClosed_subset (isClosed_tsupport _) hs⟩,hs⟩

theorem identify_weak (i j : Bool) (f g h : ℂ → ℝ) (S : Set ℂ) (k : ℝ)
    (ho : IsOpen S) (hw : W2 i j (fun x => k*f x) g)
    (hf : ContDiffOn ℝ 1 f S) (hh : ContDiffOn ℝ 1 h S)
    (he : ∀ x ∈ S, part i f x = h x) : ∀ᵐ x, x ∈ S → g x = k * part j h x := by
  have hc : ContinuousOn (fun x => k * part j h x) S := continuousOn_const.mul
    ((hh.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const)
  have hg := hw.2.1.locallyIntegrableOn S
  have hq := hc.locallyIntegrableOn (μ := volume) ho.measurableSet
  have hz : ∀ᵐ x, x ∈ S → (g - fun x => k * part j h x) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.sub hq)
    intro φ hφ hs ht
    have htest : Test φ := ⟨hφ,hs⟩
    have aux {u : ℂ → ℝ} (hu : LocallyIntegrableOn u S volume) :
        Integrable (fun x => φ x * u x) := by
      rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
      · exact (hu.integrableOn_compact_subset ht hs).continuousOn_mul
          hφ.continuous.continuousOn hs
      · intro x hx
        by_contra hn
        exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hn, zero_mul])
    simp only [Pi.sub_apply, smul_eq_mul,mul_sub]
    rw [integral_sub (aux hg) (aux hq),sub_eq_zero]
    have e₁ : (∫ x, part i (part j φ) x * f x) = -(∫ x, part j φ x * part i f x) :=
      ibp ho hf (part_test htest j).1 ((part_test htest j).2.trans ht) (ax i)
    have e₂ : (∫ x, part j φ x * h x) = -(∫ x, φ x * part j h x) :=
      ibp ho hh htest ht (ax j)
    have e₃ : (fun x => part j φ x * part i f x) = (fun x => part j φ x * h x) := by
      funext x
      by_cases hx : x ∈ S
      · rw [he x hx]
      · have hn : x ∉ tsupport (part j φ) := fun hy => hx (ht ((part_test htest j).2 hy))
        rw [image_eq_zero_of_notMem_tsupport hn,zero_mul,zero_mul]
    simp_rw [mul_comm (φ _) (g _), mul_left_comm (φ _) k]
    rw [← hw.2.2 φ htest]
    simp_rw [mul_assoc k, mul_comm (f _) (part _ _ _)]
    rw [integral_const_mul, integral_const_mul,e₁,e₃,e₂,neg_neg]
  filter_upwards [hz] with x hx hs
  exact sub_eq_zero.mp (hx hs)
end Griffith.Planar
