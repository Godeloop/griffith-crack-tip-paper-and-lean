module
public import Griffith.Equality
public import Griffith.OpenComparison

/-! Removing the common bulk and surface energies at equality. -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Griffith.Planar

theorem open_from_classical
    (bd : Griffith.ScalarBridge.BonnetDavid) (trace : Griffith.ScalarBridge.HalfPlaneTrace)
    (green : Griffith.ScalarBridge.HalfPlaneGreen) (extension : Griffith.ScalarBridge.PoissonFacts)
    (acl : SobolevSlices) (geom : GeometryFacts) : OpenConjecture :=
  (conjecture_iff_open acl).mp (conjecture_from_classical bd trace green extension acl geom)

/-- Only the projection is needed to discard the competitor crack in area. -/
theorem off_crack_of_projection {K : Set ℂ} (hz : volume (Complex.im '' K) = 0) :
    ∀ᵐ x : ℂ, x ∉ K := by
  have hn : (volume.prod volume) ((univ : Set ℝ) ×ˢ (Complex.im '' K)) = 0 := by
    rw [Measure.prod_prod, hz, mul_zero]
  have he := Complex.volume_preserving_equiv_real_prod.preimage_null hn
  apply ae_iff.mpr
  apply measure_mono_null _ he
  intro x hx
  exact ⟨mem_univ _, mem_image_of_mem _ (not_not.mp hx)⟩

theorem same_bulk {v u : Pair} {l μ : ℝ}
    (hv : Admissible l μ v) (hu : Admissible l μ u)
    (he : v.u =ᵐ[volume] u.u) (hn : ∀ᵐ x : ℂ, x ∉ v.crack)
    (huv : u.crack ⊆ v.crack) :
    stored l μ v =ᵐ[volume] stored l μ u := by
  have hsub : v.crackᶜ ⊆ u.crackᶜ := compl_subset_compl.mpr huv
  have he' : v.u =ᵐ[volume.restrict v.crackᶜ] u.u := ae_restrict_of_ae he
  have hdx := weak_locality hv.weakX hu.weakX (hv.squareX.locallyIntegrable hv.closed)
    ((hu.squareX.locallyIntegrable hu.closed).mono_set hsub)
    hv.closed.isOpen_compl Subset.rfl hsub he'
  have hdy := weak_locality hv.weakY hu.weakY (hv.squareY.locallyIntegrable hv.closed)
    ((hu.squareY.locallyIntegrable hu.closed).mono_set hsub)
    hv.closed.isOpen_compl Subset.rfl hsub he'
  filter_upwards [hn,hdx,hdy] with x hx dx dy
  simp [stored, strain, hx, show x ∉ u.crack from hsub hx, dx hx, dy hx]

theorem residual_length_zero {v u : Pair} {l μ : ℝ} {B : Set ℂ}
    (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hu : Admissible l μ u)
    (hk : v.crack \ B = u.crack \ B)
    (hz : volume (Complex.im '' v.crack) = 0) (hd : v.u =ᵐ[volume] u.u)
    (huv : u.crack ⊆ v.crack) (he : energy l μ v B = energy l μ u B) :
    length (v.crack \ u.crack) = 0 := by
  have hint := integral_congr_ae (μ := volume.restrict B)
    (ae_restrict_of_ae (same_bulk hv hu hd (off_crack_of_projection hz) huv))
  unfold energy at he
  rw [hint] at he
  have hl := add_left_cancel he
  have hs : v.crack \ u.crack = (v.crack ∩ B) \ (u.crack ∩ B) := by
    ext x
    have hc : x ∈ v.crack \ B ↔ x ∈ u.crack \ B := by rw [hk]
    simp only [mem_sdiff, mem_inter_iff] at hc ⊢
    tauto
  have hf := (hv.finite B ho hb).2
  rw [hs]
  apply (ENNReal.toReal_eq_zero_iff _).mp ?_ |>.resolve_right
    (measure_ne_top_of_subset sdiff_subset hf)
  change length.real _ = 0
  rw [measureReal_sdiff (inter_subset_inter_left B huv)
    (hu.closed.measurableSet.inter ho.measurableSet) hf, hl, sub_self]


theorem energy_eq_of_same_pair {v : Pair} {l μ : ℝ}
    (hv : Admissible l μ v) (heq : v.u =ᵐ[volume] tipU l μ)
    (hsub : slit ⊆ v.crack) (hn : length (v.crack \ slit) = 0) (B : Set ℂ) :
    energy l μ v B = energy l μ (tip l μ) B := by
  have hi := Complex.imCLM.lipschitzWith.hausdorffMeasure_image_le
    (show (0 : ℝ) ≤ 1 by norm_num) (v.crack \ slit)
  rw [hausdorffMeasure_real, ← length, hn, mul_zero] at hi
  have hz : volume (Complex.im '' (v.crack \ slit)) = 0 := le_antisymm hi bot_le
  have hoff : ∀ᵐ x, x ∉ v.crack := by
    filter_upwards [off_slit,off_crack_of_projection hz] with x hx hy
    exact fun h => hy ⟨h,hx⟩
  have hb := same_bulk hv (reference_admissible l μ) heq hoff hsub
  have he : length (v.crack ∩ B) = length (slit ∩ B) := by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_left B hsub))
    have hs : v.crack ∩ B ⊆ slit ∩ B ∪ (v.crack \ slit) := by
      intro x hx
      by_cases hh : x ∈ slit
      · exact Or.inl ⟨hh,hx.2⟩
      · exact Or.inr ⟨hx.1,hh⟩
    exact (measure_mono hs).trans ((measure_union_le _ _).trans (by rw [hn, add_zero]))
  unfold energy
  rw [integral_congr_ae (μ := volume.restrict B) (ae_restrict_of_ae hb)]
  exact congrArg (fun r => _ + ENNReal.toReal r) he

/-- A closed support without zero-length pieces has no spurious points. -/
def Reduced (K : Set ℂ) : Prop :=
  ∀ x ∈ K, ∀ r : ℝ, 0 < r → 0 < length (K ∩ Metric.ball x r)

theorem reduced_eq_slit {K : Set ℂ} (hr : Reduced K) (hs : slit ⊆ K)
    (hn : length (K \ slit) = 0) : K = slit := by
  refine Subset.antisymm ?_ hs
  intro x hx
  by_contra h
  obtain ⟨r, hp, hb⟩ := Metric.isOpen_iff.mp slit_closed.isOpen_compl x h
  have hs' : K ∩ Metric.ball x r ⊆ K \ slit := fun _ hz => ⟨hz.1, hb hz.2⟩
  exact (hr x hx r hp).ne' (measure_mono_null hs' hn)

end Griffith.Planar
