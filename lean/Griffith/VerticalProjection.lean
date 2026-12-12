module
public import Griffith.GeometryBridge

/-!
# Vertical projection at equality

The ordinary projection estimate is almost everywhere in the direction,
so it cannot be specialized to a vertical direction. At equality the
exceptional part is length-null, and the area formula is valid vertically.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Griffith.Planar

private theorem exterior_height {v : Pair} {l μ : ℝ} {B : Set ℂ}
    (hm : Matches v (tip l μ) B) :
    Complex.im '' v.crack ⊆ (Complex.im '' (v.crack ∩ B)) ∪ {0} := by
  obtain ⟨A,_,hA,he,_⟩ := hm
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ B
  · exact Or.inl ⟨x, ⟨hx,h⟩,rfl⟩
  · have hg : x ∈ v.crack \ A := ⟨hx,fun ha => h (hA ha)⟩
    rw [he] at hg
    exact Or.inr hg.1.1

/-- Compact agreement with the slit ensures that the vertical projection
of the full competitor crack is closed even though the crack is unbounded. -/
theorem vertical_closed {v : Pair} {l μ : ℝ} {B : Set ℂ}
    (hv : IsClosed v.crack) (hm : Matches v (tip l μ) B) :
    IsClosed (Complex.im '' v.crack) := by
  obtain ⟨A,ha,_,he,hu⟩ := hm
  have h : Matches v (tip l μ) A := ⟨A,ha,Subset.rfl,he,hu⟩
  have hsub := exterior_height h
  have hk := ((ha.inter_left hv).image Complex.continuous_im).isClosed
  have hin : Complex.im '' (v.crack ∩ A) ⊆ Complex.im '' v.crack := image_mono inter_subset_left
  by_cases hz : (0 : ℝ) ∈ Complex.im '' v.crack
  · rw [Subset.antisymm hsub (union_subset hin (singleton_subset_iff.mpr hz))]
    exact hk.union isClosed_singleton
  · have heq : Complex.im '' v.crack = Complex.im '' (v.crack ∩ A) := by
      refine Subset.antisymm ?_ hin
      intro t ht
      rcases hsub ht with h' | h'
      · exact h'
      · exact (hz ((show t = 0 from h') ▸ ht)).elim
    rwa [heq]

private theorem vertical_from_area {E T : Set ℂ} {τ : ℂ → ℝ}
    (he : IsCompact E) (hf : length E ≠ ⊤)
    (ha : (∫⁻ t, fiberCount T (π / 2) t) =
      ∫⁻ x in T, ENNReal.ofReal |cos (π / 2 - τ x)| ∂length)
    (hn : length.real (E \ T) = 0) (hh : ∀ᵐ x ∂length.restrict T, |cos (τ x)| = 1) :
    volume (Complex.im '' E) = 0 := by
  have hnull : length (E \ T) = 0 := (ENNReal.toReal_eq_zero_iff _).mp hn |>.resolve_right
    (((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hf)).ne)
  have hproj : project (π/2) = Complex.im := by
    funext x
    simp [project]
  have hv : volume (project (π/2) '' (E \ T)) = 0 := by
    have h := Complex.imCLM.lipschitzWith.hausdorffMeasure_image_le
      (show (0 : ℝ) ≤ 1 by norm_num) (E \ T)
    rw [hausdorffMeasure_real, ← length, hnull, mul_zero] at h
    rw [hproj]
    exact le_antisymm h bot_le
  have hzero : (fun x => ENNReal.ofReal |cos (π/2 - τ x)|) =ᵐ[length.restrict T]
      (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [hh] with x hx
    have hs := Real.sin_sq_add_cos_sq (τ x)
    rw [← sq_abs (cos _), hx] at hs
    have hsin : sin (τ x) = 0 := by nlinarith
    simp [cos_pi_div_two_sub, hsin]
  rw [lintegral_congr_ae hzero, lintegral_zero] at ha
  have hm : MeasurableSet (project (π/2) '' E) := by
    rw [hproj]
    exact (he.image Complex.continuous_im).measurableSet
  have h := image_measure_le hm hv
  rw [ha, hproj] at h
  exact le_antisymm h bot_le
private theorem projection_and_vertical (facts : GeometryFacts) {E T : Set ℂ}
    (he : IsCompact E) (hf : length E ≠ ⊤)
    (ht : T ⊆ E) (hm : MeasurableSet T) (hc : CoveredByCurves T)
    (hp : PurelyUnrectifiable (E \ T)) :
    ∃ τ : ℂ → ℝ, Measurable τ ∧
      (length.real (E \ T) = 0 → (∀ᵐ x ∂length.restrict T, |cos (τ x)| = 1) →
        volume (Complex.im '' E) = 0) ∧
      ∀ᵐ a ∂angles, volume.real (project a '' E) ≤ projected (length.restrict T) τ a := by
  have hT : length T ≠ ⊤ := ((measure_mono ht).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  have hN : length (E \ T) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  have hn := facts.besicovitch_federer _ (he.measurableSet.diff hm) hN hp
  obtain ⟨τ,hτ,harea⟩ := facts.area _ hm hT hc
  refine ⟨τ,hτ,vertical_from_area he hf (harea (π/2)),?_⟩
  filter_upwards [hn] with a ha
  have hcont : Continuous (project a) :=
    (continuous_const.mul Complex.continuous_re).add
    (continuous_const.mul Complex.continuous_im)
  have hle := image_measure_le (he.image hcont).measurableSet ha
  let _ : IsFiniteMeasure (length.restrict T) := isFiniteMeasure_restrict.mpr hT
  have hi : Integrable (fun x => |cos (a - τ x)|) (length.restrict T) := by
    apply (integrable_const (1 : ℝ)).mono'
    · simp_rw [← Real.norm_eq_abs]
      exact ((measurable_const.sub hτ).cos.norm).aestronglyMeasurable
    · filter_upwards with x
      simpa [Real.norm_eq_abs] using abs_cos_le_one (a - τ x)
  have hnn : 0 ≤ᵐ[length.restrict T] (fun x => |cos (a - τ x)|) :=
    Filter.Eventually.of_forall fun _ => abs_nonneg _
  rw [harea, ← ofReal_integral_eq_lintegral_ofReal hi hnn] at hle
  have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)] at hle'

/-- A choice of geometric data for which the equality conditions imply
a null vertical projection of the entire crack, including its exterior. -/
theorem geometry_with_vertical {v : Pair} {l μ : ℝ} {B : Set ℂ} (facts : GeometryFacts)
    (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hm : Matches v (tip l μ) B) :
    ∃ R T τ, GeometryData v B R T τ ∧
      (length.real (diskPart v R \ T) = 0 → (∀ᵐ x ∂length.restrict T, |cos (τ x)| = 1) →
        volume (Complex.im '' v.crack) = 0) := by
  obtain ⟨R, hr, hB⟩ := hb.subset_ball_lt 0 (0 : ℂ)
  have he : IsCompact (diskPart v R) := (isCompact_closedBall _ _).inter_left hv.closed
  have hf : length (diskPart v R) ≠ ⊤ := by
    have hbig := (hv.finite (Metric.ball 0 (R + 1)) Metric.isOpen_ball Metric.isBounded_ball).2
    have hsub : diskPart v R ⊆ v.crack ∩ Metric.ball 0 (R + 1) :=
      inter_subset_inter_right _ (Metric.closedBall_subset_ball (by linarith))
    exact ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr hbig)).ne
  obtain ⟨T,ht,htm,hcov,hpure⟩ := split_finite_crack he.measurableSet hf
  obtain ⟨τ,hτ,hvert,hproj⟩ := projection_and_vertical facts he hf ht htm hcov hpure
  have hfin : IsFiniteMeasure (length.restrict T) :=
    isFiniteMeasure_restrict.mpr ((measure_mono ht).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  refine ⟨R, T, τ, ⟨hB, ht, hfin, surface_change hv.closed hm ho hB hr.le hf ht htm,
    hr.le, hτ, hproj⟩, ?_⟩
  intro hlen hhor
  have hsub : v.crack ∩ B ⊆ diskPart v R :=
    inter_subset_inter_right _ (hB.trans Metric.ball_subset_closedBall)
  have hcut := measure_mono_null (image_mono (f := Complex.im) hsub) (hvert hlen hhor)
  exact measure_mono_null (exterior_height hm) (measure_union_null hcut (measure_singleton _))

end Griffith.Planar

