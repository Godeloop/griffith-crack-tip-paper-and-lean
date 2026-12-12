module

public import Griffith.Planar

/-!
# Geometric reduction for a finite crack in a closed disk

The countable Lipschitz covering and purely unrectifiable remainder are
constructed by maximizing covered length. The projection theorem and the
rectifiable area formula with multiplicities are explicit geometric inputs.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set
open scoped ENNReal NNReal
namespace Griffith.Planar

/-- The reference crack in the disk is an isometric image of a real segment. -/
theorem slit_length (R : ℝ) (_hR : 0 ≤ R) :
    length (slit ∩ Metric.closedBall 0 R) = ENNReal.ofReal R := by
  have he : slit ∩ Metric.closedBall 0 R = Complex.ofReal '' Icc (-R) 0 := by
    ext x
    constructor
    · rintro ⟨⟨hi, hre⟩, hx⟩
      have h : (x.re : ℂ) = x := by apply Complex.ext <;> simp [hi]
      refine ⟨x.re, ⟨?_, hre⟩, h⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← h, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos hre] at hx
      linarith
    · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
      refine ⟨⟨rfl, ht'⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos ht']
      linarith
  rw [he, length, Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc, show (0 : ℝ) - -R = R by ring]

/-- A bounded Lipschitz curve, including all compact portions of every
globally Lipschitz parametrization of the line. -/
def CurvePiece (S : Set ℂ) : Prop :=
  ∃ (f : ℝ → ℂ) (K : ℝ≥0) (r : ℝ), LipschitzWith K f ∧ S = f '' Icc (-r) r

theorem CurvePiece.compact {S : Set ℂ} (h : CurvePiece S) : IsCompact S := by
  obtain ⟨_,_,_,hf,rfl⟩ := h
  exact isCompact_Icc.image hf.continuous

/-- Countably covered by Lipschitz curves, with no exceptional set needed. -/
def CoveredByCurves (T : Set ℂ) : Prop :=
  ∃ U : Set (Set ℂ), U.Countable ∧ (∀ S ∈ U, CurvePiece S) ∧ T ⊆ ⋃₀ U

def PurelyUnrectifiable (N : Set ℂ) : Prop :=
  ∀ S : Set ℂ, CurvePiece S → length (N ∩ S) = 0

private theorem covered_empty : CoveredByCurves ∅ :=
  ⟨∅, countable_empty, by simp, empty_subset _⟩

private theorem CoveredByCurves.iUnion {T : ℕ → Set ℂ}
    (h : ∀ i, CoveredByCurves (T i)) : CoveredByCurves (⋃ i, T i) := by
  unfold CoveredByCurves at h
  choose U hU hC hT using h
  refine ⟨⋃ i, U i, countable_iUnion hU, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    exact hC i S hi
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨S, hS, hxs⟩ := mem_sUnion.mp (hT i hi)
    exact mem_sUnion.mpr ⟨S, mem_iUnion.mpr ⟨i,hS⟩, hxs⟩

private theorem CoveredByCurves.insert_piece {T S : Set ℂ}
    (h : CoveredByCurves T) (hS : CurvePiece S) {Z : Set ℂ} (hZ : Z ⊆ S) :
    CoveredByCurves (T ∪ Z) := by
  obtain ⟨U,hU,hC,hT⟩ := h
  refine ⟨insert S U, hU.insert _, ?_, ?_⟩
  · rintro s (rfl | hs)
    · exact hS
    · exact hC s hs
  · rw [sUnion_insert]
    exact union_subset (hT.trans subset_union_right) (hZ.trans subset_union_left)

/-- Construct the two parts using only countable subadditivity, additivity,
and a maximizing sequence in the finite interval of possible lengths. -/
theorem split_finite_crack {E : Set ℂ} (he : MeasurableSet E) (hf : length E ≠ ⊤) :
    ∃ T : Set ℂ, T ⊆ E ∧ MeasurableSet T ∧ CoveredByCurves T ∧ PurelyUnrectifiable (E \ T) := by
  let M := {r : ℝ | ∃ S : Set ℂ, S ⊆ E ∧ MeasurableSet S ∧ CoveredByCurves S ∧ length.real S = r}
  have hne : M.Nonempty := ⟨_, ∅, empty_subset _, MeasurableSet.empty, covered_empty, rfl⟩
  have hb : BddAbove M := by
    refine ⟨length.real E, ?_⟩
    rintro r ⟨S,hS,_,_,rfl⟩
    exact measureReal_mono hS hf
  obtain ⟨u,_,hu,hm⟩ := exists_seq_tendsto_sSup hne hb
  change ∀ n, ∃ S : Set ℂ, S ⊆ E ∧ MeasurableSet S ∧ CoveredByCurves S ∧ length.real S = u n at hm
  choose V hV hmV hcV hv using hm
  let T := ⋃ n, V n
  have hT : T ⊆ E := iUnion_subset hV
  have hmT : MeasurableSet T := MeasurableSet.iUnion hmV
  have hcT : CoveredByCurves T := CoveredByCurves.iUnion hcV
  have hfT : length T ≠ ⊤ := (measure_mono hT).trans_lt (lt_top_iff_ne_top.mpr hf) |>.ne
  have hmax : sSup M ≤ length.real T := by
    apply le_of_tendsto hu
    filter_upwards with n
    rw [← hv]
    exact measureReal_mono (subset_iUnion V n) hfT
  refine ⟨T, hT, hmT, hcT, ?_⟩
  intro S hS
  let Z := (E \ T) ∩ S
  have hZ : Z ⊆ E := fun _ h => h.1.1
  have hmZ : MeasurableSet Z := (he.diff hmT).inter hS.compact.measurableSet
  have hfZ : length Z ≠ ⊤ := (measure_mono hZ).trans_lt (lt_top_iff_ne_top.mpr hf) |>.ne
  have hd : Disjoint T Z := disjoint_left.mpr fun _ ht hz => hz.1.2 ht
  have hmem : length.real (T ∪ Z) ∈ M :=
    ⟨_, union_subset hT hZ, hmT.union hmZ, hcT.insert_piece hS inter_subset_right, rfl⟩
  have hle := (le_csSup hb hmem).trans hmax
  rw [measureReal_union hd hmZ hfT hfZ] at hle
  have hz : length.real Z = 0 := by linarith [measureReal_nonneg (μ := length) (s := Z)]
  exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right hfZ

/-- The extended count retains infinite fibers, even when the image is null. -/
def fiberCount (T : Set ℂ) (a t : ℝ) : ℝ≥0∞ :=
  ENat.toENNReal {x | x ∈ T ∧ project a x = t}.encard

/-- Two general results on finite-length Borel sets in the plane. The area
formula is required for all directions, with a common measurable tangent
angle. The purely unrectifiable projection conclusion holds almost everywhere. -/
structure GeometryFacts : Prop where
  besicovitch_federer : ∀ N : Set ℂ, MeasurableSet N → length N ≠ ⊤ →
    PurelyUnrectifiable N → ∀ᵐ a ∂angles, volume (project a '' N) = 0
  area : ∀ T : Set ℂ, MeasurableSet T → length T ≠ ⊤ → CoveredByCurves T →
    ∃ τ : ℂ → ℝ, Measurable τ ∧ ∀ a : ℝ,
      (∫⁻ t, fiberCount T a t) = ∫⁻ x in T, ENNReal.ofReal |cos (a - τ x)| ∂length

theorem image_measure_le {E T : Set ℂ} {a : ℝ} (h : MeasurableSet (project a '' E))
    (hn : volume (project a '' (E \ T)) = 0) :
    volume (project a '' E) ≤ ∫⁻ t, fiberCount T a t := by
  have hne : ∀ᵐ t : ℝ, t ∉ project a '' (E \ T) := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hn
  rw [← lintegral_indicator_one h]
  apply lintegral_mono_ae
  filter_upwards [hne] with t ht
  by_cases hmem : t ∈ project a '' E
  · rw [indicator_of_mem hmem]
    obtain ⟨x, hx, rfl⟩ := hmem
    have hxT : x ∈ T := by
      by_contra hnt
      exact ht ⟨x, ⟨hx,hnt⟩, rfl⟩
    change 1 ≤ ENat.toENNReal {z | z ∈ T ∧ project a z = project a x}.encard
    rw [← ENat.toENNReal_one]
    exact ENat.toENNReal_mono (one_le_encard_iff_nonempty.mpr ⟨x,hxT,rfl⟩)
  · rw [indicator_of_notMem hmem]
    exact zero_le

/-- The length bound uses only the projected union, without requiring
injectivity of the projection or separation of connected components. -/
theorem projection_estimate (facts : GeometryFacts) {E T : Set ℂ}
    (he : IsCompact E) (hf : length E ≠ ⊤)
    (ht : T ⊆ E) (hm : MeasurableSet T) (hc : CoveredByCurves T)
    (hp : PurelyUnrectifiable (E \ T)) :
    ∃ τ : ℂ → ℝ, Measurable τ ∧
      ∀ᵐ a ∂angles, volume.real (project a '' E) ≤ projected (length.restrict T) τ a := by
  have hT : length T ≠ ⊤ := ((measure_mono ht).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  have hN : length (E \ T) ≠ ⊤ :=
    ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  have hn := facts.besicovitch_federer _ (he.measurableSet.diff hm) hN hp
  obtain ⟨τ,hτ,harea⟩ := facts.area _ hm hT hc
  refine ⟨τ,hτ,?_⟩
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

/-- Outside the testing domain the competitor and reference crack coincide.
Subtracting the common length in the disk gives the exact signed surface term. -/
theorem surface_change {v : Pair} {l μ R : ℝ} {B T : Set ℂ}
    (hv : IsClosed v.crack) (hm : Matches v (tip l μ) B)
    (ho : IsOpen B) (hb : B ⊆ Metric.ball 0 R) (hr : 0 ≤ R)
    (hf : length (diskPart v R) ≠ ⊤)
    (ht : T ⊆ diskPart v R) (htm : MeasurableSet T) :
    length.real (v.crack ∩ B) - length.real (slit ∩ B) =
      length.real T + length.real (diskPart v R \ T) - R := by
  have hcl : IsClosed slit :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re continuous_const)
  have hsub : B ⊆ Metric.closedBall 0 R := hb.trans Metric.ball_subset_closedBall
  have hslit := slit_length R hr
  have hslit' : length (slit ∩ Metric.closedBall 0 R) ≠ ⊤ := by
    rw [hslit]; exact ENNReal.ofReal_ne_top
  have hslitR : length.real (slit ∩ Metric.closedBall 0 R) = R := by
    rw [measureReal_def, hslit, ENNReal.toReal_ofReal hr]
  have hdiff : diskPart v R \ (v.crack ∩ B) =
      (slit ∩ Metric.closedBall 0 R) \ (slit ∩ B) := by
    obtain ⟨A, _, hA, hmatch, _⟩ := hm
    ext x
    by_cases hx : x ∈ B
    · constructor <;> rintro ⟨⟨h,_⟩, hn⟩ <;> exact (hn ⟨h,hx⟩).elim
    have hna : x ∉ A := fun h => hx (hA h)
    have he : x ∈ v.crack \ A ↔ x ∈ slit \ A := by rw [hmatch]; rfl
    simp only [mem_sdiff, hna, not_false_eq_true, and_true] at he
    simp [diskPart, hx, he]
  have he := congrArg length.real hdiff
  rw [measureReal_sdiff (show v.crack ∩ B ⊆ diskPart v R from inter_subset_inter_right _ hsub)
        (hv.measurableSet.inter ho.measurableSet) hf,
    measureReal_sdiff (inter_subset_inter_right slit hsub)
        (hcl.measurableSet.inter ho.measurableSet) hslit', hslitR] at he
  rw [measureReal_sdiff ht htm hf]
  linarith only [he]

/-- Geometric components of the planar reduction. -/
structure GeometryData (v : Pair) (B : Set ℂ) (R : ℝ)
    (T : Set ℂ) (τ : ℂ → ℝ) : Prop where
  encloses : B ⊆ Metric.ball 0 R
  part : T ⊆ diskPart v R
  finite : IsFiniteMeasure (length.restrict T)
  surface : length.real (v.crack ∩ B) - length.real (slit ∩ B) =
      length.real T + length.real (diskPart v R \ T) - R
  radius : 0 ≤ R
  tangent : Measurable τ
  projection : ∀ᵐ a ∂angles, volume.real (projections v R a) ≤ projected (length.restrict T) τ a

theorem geometry_bridge {v : Pair} {l μ : ℝ} {B : Set ℂ} (facts : GeometryFacts)
    (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hm : Matches v (tip l μ) B) :
    ∃ R T τ, GeometryData v B R T τ := by
  obtain ⟨R, hr, hB⟩ := hb.subset_ball_lt 0 (0 : ℂ)
  have he : IsCompact (diskPart v R) := (isCompact_closedBall _ _).inter_left hv.closed
  have hf : length (diskPart v R) ≠ ⊤ := by
    have hbig := (hv.finite (Metric.ball 0 (R + 1)) Metric.isOpen_ball Metric.isBounded_ball).2
    have hsub : diskPart v R ⊆ v.crack ∩ Metric.ball 0 (R + 1) :=
      inter_subset_inter_right _ (Metric.closedBall_subset_ball (by linarith))
    exact ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr hbig)).ne
  obtain ⟨T,ht,htm,hcov,hpure⟩ := split_finite_crack he.measurableSet hf
  obtain ⟨τ,hτ,hproj⟩ := projection_estimate facts he hf ht htm hcov hpure
  have hfin : IsFiniteMeasure (length.restrict T) :=
    isFiniteMeasure_restrict.mpr ((measure_mono ht).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  exact ⟨R, T, τ, hB, ht, hfin, surface_change hv.closed hm ho hB hr.le hf ht htm,
    hr.le, hτ, hproj⟩

end Griffith.Planar
