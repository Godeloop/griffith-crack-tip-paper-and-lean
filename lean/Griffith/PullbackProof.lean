module
public import Griffith.ReductionProof
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff Classical
namespace Griffith.Planar

/-! The weak chain rule for a coordinate projection, proved by rotating
compact test functions and integrating first along the transverse lines. -/

private def normal (a : ℝ) : ℂ := ⟨cos a,sin a⟩
private def tangent (a : ℝ) : ℂ := ⟨-sin a,cos a⟩
private def ds (v : ℂ) (φ : ℂ → ℝ) (x : ℂ) := fderiv ℝ φ x v

private theorem coords_eq (a t s : ℝ) :
    coords a t s = t • normal a + s • tangent a := by
  apply Complex.ext <;> simp [normal,tangent,coords]; ring

private theorem ds_test {φ : ℂ → ℝ} (h : Test φ) (v : ℂ) :
    Test (ds v φ) := by
  refine ⟨(h.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,?_⟩
  apply HasCompactSupport.intro h.2.isCompact
  intro x hx
  simp [ds,fderiv_of_notMem_tsupport ℝ hx]

private theorem ds_swap {φ : ℂ → ℝ} (ht : Test φ) (u v : ℂ) :
    ds u (ds v φ) = ds v (ds u φ) := by
  funext x
  have h : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (ht.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he (w b : ℂ) : ds w (ds b φ) x = fderiv ℝ (fderiv ℝ φ) x w b := by
    unfold ds
    rw [fderiv_clm_apply h (differentiableAt_const b)]
    simp
  rw [he,he]
  exact (ht.1.contDiffAt.isSymmSndFDerivAt (by simp)) u v

private theorem ds_resolve (i : Bool) (a : ℝ) (φ : ℂ → ℝ) (x : ℂ) :
    part i φ x = unit i a * ds (normal a) φ x + rot i a * ds (tangent a) φ x := by
  have e : ax i = unit i a • normal a + rot i a • tangent a := by
    cases i <;> apply Complex.ext <;> simp only [ax,unit,rot,normal,tangent,Bool.false_eq_true,↓reduceIte,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]
    all_goals nlinarith [cos_sq_add_sin_sq a]
  simp only [part,e,ds,map_add,map_smul,smul_eq_mul]

private theorem test_slice {φ : ℂ → ℝ} (ht : Test φ) (a : ℝ) :
    (∀ s : ℝ, Test (fun t => φ (coords a t s))) ∧
    (∀ t : ℝ, Test (fun s => φ (coords a t s))) := by
  obtain ⟨R,hR⟩ := ht.2.isCompact.isBounded.subset_ball (0:ℂ)
  have hb (t s : ℝ) (h : coords a t s ∈ tsupport φ) :
      t ∈ Icc (-R) R ∧ s ∈ Icc (-R) R := by
    have h' := hR h
    rw [Metric.mem_ball,dist_zero_right] at h'
    have hn := norm_nonneg (coords a t s)
    have he := coords_norm_sq a t s
    exact ⟨abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) (by linarith)),
      abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg t]) (by linarith))⟩
  constructor
  · intro s
    constructor
    · apply ht.1.comp (f := fun t => coords a t s)
      simp_rw [coords_eq]
      fun_prop
    · exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
        (fun t hn => image_eq_zero_of_notMem_tsupport (fun h => hn (hb t s h).1))
  · intro t
    constructor
    · apply ht.1.comp (f := fun s => coords a t s)
      simp_rw [coords_eq]
      fun_prop
    · exact HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
        (fun s hn => image_eq_zero_of_notMem_tsupport (fun h => hn (hb t s h).2))

private theorem normal_deriv {φ : ℂ → ℝ} (ht : Test φ) (a s : ℝ) :
    deriv (fun t => φ (coords a t s)) = fun t => ds (normal a) φ (coords a t s) := by
  funext t
  have h : HasDerivAt (fun r => coords a r s) (normal a) t := by
    simp_rw [coords_eq]
    simpa using ((hasDerivAt_id' t).smul_const (normal a)).add_const (s • tangent a)
  exact (((ht.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h).deriv

private theorem tangent_zero {φ : ℂ → ℝ} (ht : Test φ) (a t : ℝ) :
    (∫ s, ds (tangent a) φ (coords a t s)) = 0 := by
  have hd (s : ℝ) : HasDerivAt (fun r => φ (coords a t r))
      (ds (tangent a) φ (coords a t s)) s := by
    have h : HasDerivAt (fun r => coords a t r) (tangent a) s := by
      simp_rw [coords_eq]
      simpa using ((hasDerivAt_id' s).smul_const (tangent a)).const_add (t • normal a)
    exact ((ht.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h
  have h₁ := (test_slice ht a).2 t
  have h₂ := (test_slice (ds_test ht (tangent a)) a).2 t
  have hi := h₁.1.continuous.integrable_of_hasCompactSupport (μ := volume) h₁.2
  have hi' := h₂.1.continuous.integrable_of_hasCompactSupport (μ := volume) h₂.2
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun _ : ℝ => (1:ℝ)) (u' := fun _ => (0:ℝ))
    (fun s _ => hasDerivAt_const s _) (fun s _ => hd s)
    (hi'.const_mul 1) (by change Integrable (fun r => 0 * φ (coords a t r)); simp) (hi.const_mul 1)
  simpa using he


private theorem project_local {f : ℝ → ℝ} (hl : LocallyIntegrable f volume) (a : ℝ) :
    LocallyIntegrable (fun x => f (project a x)) volume := by
  rw [locallyIntegrable_iff]
  intro K hk
  obtain ⟨R,hR,hs⟩ := hk.isBounded.subset_ball_lt 0 (0:ℂ)
  let I := Icc (-R) R
  apply ((frame_preserving a).restrict_preimage hk.measurableSet).integrable_comp_emb
    (frame a).measurableEmbedding |>.mp
  have hi : IntegrableOn f I := hl.integrableOn_isCompact isCompact_Icc
  have hh : IntegrableOn (fun _ : ℝ => (1:ℝ)) I :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hz : IntegrableOn (fun z : ℝ × ℝ => f z.1) (I ×ˢ I) (volume.prod volume) := by
    unfold IntegrableOn
    rw [← Measure.prod_restrict]
    simpa only [mul_one] using (Integrable.mul_prod hi hh)
  simp only [Function.comp_def,frame_apply,project_coords]
  apply hz.mono_set
  rintro ⟨t,s⟩ h
  have h' := hs h
  rw [Metric.mem_ball,dist_zero_right,frame_apply] at h'
  change ‖coords a t s‖ < R at h'
  have hn := norm_nonneg (coords a t s)
  have e := coords_norm_sq a t s
  exact ⟨abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) hR.le),
    abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg t]) hR.le)⟩

private theorem test_int {f : ℝ → ℝ} (hl : LocallyIntegrable f volume)
    {φ : ℂ → ℝ} (ht : Test φ) (a : ℝ) :
    Integrable (fun x => f (project a x) * φ x) := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ)]
  · exact ((project_local hl a).integrableOn_isCompact ht.2.isCompact).mul_continuousOn
      ht.1.continuous.continuousOn ht.2.isCompact
  · intro x hx
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])

private theorem test_along {f : ℝ → ℝ} (hl : LocallyIntegrable f volume)
    {φ : ℂ → ℝ} (ht : Test φ) (a : ℝ) :
    (∫ x, f (project a x) * φ x) = ∫ s : ℝ, ∫ t : ℝ, f t * φ (coords a t s) := by
  let F := fun x => f (project a x) * φ x
  have hi : Integrable (F ∘ frame a) (volume.prod volume) :=
    (frame_preserving a).integrable_comp_of_integrable (test_int hl ht a)
  rw [← (frame_preserving a).integral_comp (frame a).measurableEmbedding F]
  change (∫ z, (F ∘ frame a) z ∂volume.prod volume) = _
  rw [integral_prod_symm _ hi]
  simp only [Function.comp_apply,F,frame_apply,project_coords]

private theorem test_transverse {f : ℝ → ℝ} (hl : LocallyIntegrable f volume)
    {φ : ℂ → ℝ} (ht : Test φ) (a : ℝ) :
    (∫ x, f (project a x) * ds (tangent a) φ x) = 0 := by
  let F := fun x => f (project a x) * ds (tangent a) φ x
  have hi : Integrable (F ∘ frame a) (volume.prod volume) :=
    (frame_preserving a).integrable_comp_of_integrable (test_int hl (ds_test ht _) a)
  rw [← (frame_preserving a).integral_comp (frame a).measurableEmbedding F]
  change (∫ z, (F ∘ frame a) z ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  simp only [Function.comp_apply,F,frame_apply,project_coords,integral_const_mul,
    tangent_zero ht,mul_zero,integral_zero]


private theorem axis_test {f : ℝ → ℝ} (hl : LocallyIntegrable f volume)
    {φ : ℂ → ℝ} (ht : Test φ) (a : ℝ) (i : Bool) :
    (∫ x, f (project a x) * part i φ x) =
      unit i a * (∫ x, f (project a x) * ds (normal a) φ x) := by
  have e (x : ℂ) : f (project a x) * part i φ x =
      unit i a * (f (project a x) * ds (normal a) φ x) +
      rot i a * (f (project a x) * ds (tangent a) φ x) := by
    rw [ds_resolve i a]; ring
  simp_rw [e]
  rw [integral_add ((test_int hl (ds_test ht (normal a)) a).const_mul _)
    ((test_int hl (ds_test ht (tangent a)) a).const_mul _),
    integral_const_mul,integral_const_mul,test_transverse hl ht,mul_zero,add_zero]

private theorem twice_normal {f g : ℝ → ℝ} (hw : W2line f g)
    {φ : ℂ → ℝ} (ht : Test φ) (a : ℝ) :
    (∫ x, f (project a x) * ds (normal a) (ds (normal a) φ) x) =
    ∫ x, g (project a x) * φ x := by
  rw [test_along hw.1 (ds_test (ds_test ht _) _) a, test_along hw.2.1 ht a]
  apply integral_congr_ae
  filter_upwards with s
  have h := hw.2.2 _ ((test_slice ht a).1 s)
  rw [normal_deriv ht, normal_deriv (ds_test ht _)] at h
  exact h

theorem pullback_rule : LinearPullback := by
  intro f g hw a i j b
  have scale (F : ℂ → ℝ) (h : LocallyIntegrable F volume) (c : ℝ) :
      LocallyIntegrable (fun x => c * F x) volume := by
    rw [locallyIntegrable_iff]
    intro K hk
    exact (h.integrableOn_isCompact hk).const_mul c
  have ht := scale _ (project_local hw.2.1 a) (unit i a * unit j a)
  refine ⟨scale _ (project_local hw.1 a) b, scale _ ht b, ?_⟩
  intro φ hφ
  simp_rw [mul_assoc b, mul_assoc (unit i a * unit j a), integral_const_mul]
  rw [axis_test hw.1 (part_test hφ j).1 a i]
  have he : ds (normal a) (part j φ) = part j (ds (normal a) φ) :=
    ds_swap hφ _ _
  rw [he, axis_test hw.1 (ds_test hφ _) a j, twice_normal hw hφ]
  ring
end Griffith.Planar
