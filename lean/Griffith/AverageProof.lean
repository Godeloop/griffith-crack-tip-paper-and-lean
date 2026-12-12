module
public import Griffith.DistributionProof
public import Griffith.FourierBridge

/-! Commutation of weak second derivatives with integration over directions. -/
@[expose] public noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff Classical
namespace Griffith.Planar

variable {F : ℝ → ℂ → ℝ}

private theorem family_ball (hf : localFamily F)
    (hl : ∀ᵐ a ∂angles, LocallyIntegrable (F a) volume) {R : ℝ} (hR : 0 < R) :
    Integrable (Function.uncurry F) (angles.prod (volume.restrict (Metric.ball 0 R))) := by
  obtain ⟨M,hM⟩ := hf.2 R hR
  have hme : AEStronglyMeasurable (Function.uncurry F)
      (angles.prod (volume.restrict (Metric.ball 0 R))) := hf.1.aestronglyMeasurable
  rw [integrable_prod_iff hme]
  constructor
  · filter_upwards [hl] with a ha
    exact (ha.integrableOn_isCompact (isCompact_closedBall 0 R)).mono_set
      Metric.ball_subset_closedBall
  · apply (integrable_const M).mono' hme.norm.integral_prod_right'
    filter_upwards [hM] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs] using ha

private theorem family_average (hf : localFamily F)
    (hl : ∀ᵐ a ∂angles, LocallyIntegrable (F a) volume) :
    (∀ᵐ x, Integrable (fun a => F a x) angles) ∧
    LocallyIntegrable (fun x => ∫ a, F a x ∂angles) volume := by
  constructor
  · have h : ∀ᵐ x : ℂ, ∀ n : ℕ, x ∈ Metric.ball 0 ((n:ℝ)+1) →
        Integrable (fun a => F a x) angles := by
      rw [ae_all_iff]
      intro n
      exact ae_imp_of_ae_restrict (family_ball hf hl (R := (n:ℝ)+1) (by positivity)).prod_left_ae
    filter_upwards [h] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact hx n (by rw [Metric.mem_ball,dist_zero_right]; linarith)
  · rw [locallyIntegrable_iff]
    intro K hk
    obtain ⟨R,hR⟩ := hk.isBounded.subset_ball 0
    have hi : IntegrableOn (fun x => ∫ a, F a x ∂angles) (Metric.ball 0 (max R 1)) :=
      (family_ball hf hl (lt_of_lt_of_le one_pos (le_max_right R 1))).integral_prod_right
    exact hi.mono_set (hR.trans (Metric.ball_subset_ball (le_max_left _ _)))

private theorem test_average (hf : localFamily F)
    (hl : ∀ᵐ a ∂angles, LocallyIntegrable (F a) volume)
    {φ : ℂ → ℝ} (ht : Test φ) :
    (∫ x, (∫ a, F a x ∂angles) * φ x) =
    ∫ a, (∫ x, F a x * φ x) ∂angles := by
  obtain ⟨r,hr⟩ := ht.2.isCompact.isBounded.subset_ball 0
  obtain ⟨M,hM⟩ := ht.2.isCompact.exists_bound_of_continuousOn ht.1.continuous.continuousOn
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hb : tsupport φ ⊆ Metric.ball 0 R := hr.trans (Metric.ball_subset_ball (le_max_left _ _))
  have hz (g : ℂ → ℝ) : (∫ x, g x * φ x) = ∫ x in Metric.ball 0 R, g x * φ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hb x) hx), mul_zero]).symm
  have h : Integrable (Function.uncurry (fun a x => F a x * φ x))
      (angles.prod (volume.restrict (Metric.ball 0 R))) := by
    apply ((family_ball hf hl hR).norm.mul_const |M|).mono'
    · exact (hf.1.mul (ht.1.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    filter_upwards with z
    simp only [Function.uncurry,norm_mul]
    by_cases hx : z.2 ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_left ((hM z.2 hx).trans (le_abs_self M)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero,mul_zero]
      positivity
  rw [hz]
  simp_rw [hz (F _)]
  simpa only [integral_mul_const] using (integral_integral_swap h).symm

theorem weak_average (i j : Bool) (f g : ℝ → ℂ → ℝ)
    (hf : localFamily f) (hg : localFamily g)
    (hw : ∀ᵐ a ∂angles, W2 i j (f a) (g a)) :
    (∀ᵐ x, Integrable (fun a => g a x) angles) ∧
    W2 i j (fun x => ∫ a, f a x ∂angles) (fun x => ∫ a, g a x ∂angles) := by
  have lf := hw.mono (fun _ h => h.1)
  have lg := hw.mono (fun _ h => h.2.1)
  obtain ⟨ha,hl⟩ := family_average hg lg
  refine ⟨ha,(family_average hf lf).2,hl,?_⟩
  intro φ hφ
  rw [test_average hf lf (part_test (part_test hφ j).1 i).1,test_average hg lg hφ]
  exact integral_congr_ae (hw.mono fun _ h => h.2.2 _ hφ)

/-- Uniform local L¹ control by the length of the containing chord. -/
theorem chord_bound (f : ℝ → ℝ) (hl : LocallyIntegrable f volume)
    (a b R : ℝ) (hR : 0 < R) :
    (∫ x in Metric.ball (0:ℂ) R, |b * f (project a x)|) ≤
      |b| * (2*R * ∫ t in Icc (-R) R, |f t|) := by
  let I := Icc (-R) R
  let F := I.indicator (fun t => |f t|)
  let G := I.indicator (fun _ => (1:ℝ))
  have hi : Integrable F := by
    simp only [F, ← Real.norm_eq_abs]
    exact IntegrableOn.integrable_indicator (s := I) (hl.integrableOn_isCompact isCompact_Icc).norm measurableSet_Icc
  have hg : Integrable G :=
    ((continuousOn_const : ContinuousOn (fun _ : ℝ => (1:ℝ)) I).integrableOn_compact
      isCompact_Icc).integrable_indicator measurableSet_Icc
  have hf0 (x : ℝ) : 0 ≤ F x := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hg0 (x : ℝ) : 0 ≤ G x := indicator_nonneg (fun _ _ => zero_le_one) _
  rw [← integral_indicator measurableSet_ball,
    ← (frame_preserving a).integral_comp (frame a).measurableEmbedding]
  change (∫ z : ℝ × ℝ, _ ∂volume.prod volume) ≤ _
  apply le_trans (b := ∫ z : ℝ × ℝ, |b| * (F z.1 * G z.2) ∂volume.prod volume)
  · refine integral_mono_of_nonneg ?_ ((hi.mul_prod hg).const_mul |b|) ?_
    · filter_upwards with z
      exact indicator_nonneg (fun _ _ => abs_nonneg _) _
    filter_upwards with z
    simp only [frame_apply]
    by_cases hz : coords a z.1 z.2 ∈ Metric.ball (0:ℂ) R
    · rw [indicator_of_mem hz, project_coords, abs_mul]
      rw [Metric.mem_ball,dist_zero_right] at hz
      have hq := coords_norm_sq a z.1 z.2
      have ht : z.1 ∈ I := abs_le.mp (abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg z.2, norm_nonneg (coords a z.1 z.2)]) hR.le)
      have hs : z.2 ∈ I := abs_le.mp (abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg z.1, norm_nonneg (coords a z.1 z.2)]) hR.le)
      simp only [F,G,indicator_of_mem ht,indicator_of_mem hs,mul_one,le_refl]
    rw [indicator_of_notMem hz]
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (hf0 _) (hg0 _))
  rw [integral_const_mul,integral_prod_mul]
  have e : (∫ x, G x) = 2*R := by
    unfold G I
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by linarith : -R ≤ R),smul_eq_mul]
    ring
  rw [e, mul_comm (∫ x, F x)]
  unfold F I
  rw [integral_indicator measurableSet_Icc]
end Griffith.Planar
