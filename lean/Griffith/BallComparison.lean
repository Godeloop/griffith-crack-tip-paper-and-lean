module

public import Griffith.Planar
public import Griffith.StrainBridge

/-!
# Comparison under exterior agreement on the complement of an open ball

The change may reach the sphere from inside. Equality of crack sets is
required on the sphere itself. The displacement is prescribed only almost
everywhere outside the open ball. Comparing in a larger ball and cancelling
the common exterior energy gives the open-ball formulation.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace Griffith.Planar

/-- Agreement off an open ball, with no interior buffer. -/
def BallMinimality (l μ : ℝ) : Prop :=
  Admissible l μ (tip l μ) ∧
  ∀ (c : ℂ) (r : ℝ) (v : Pair), Admissible l μ v →
    v.crack \ Metric.ball c r = slit \ Metric.ball c r →
    v.u =ᵐ[volume.restrict (Metric.ball c r)ᶜ] tipU l μ →
    energy l μ (tip l μ) (Metric.ball c r) ≤ energy l μ v (Metric.ball c r)

def BallConjecture : Prop := ∀ l μ : ℝ, 0 < μ → 0 < l+μ → BallMinimality l μ

private theorem agree_beyond {K L B C : Set ℂ} (he : K \ B = L \ B) (h : B ⊆ C) :
    K \ C = L \ C := by
  ext x
  by_cases hx : x ∈ C
  · simp [hx]
  have hB : x ∉ B := mt (@h x) hx
  have hh : x ∈ K \ B ↔ x ∈ L \ B := by rw [he]
  simpa [hx,hB] using hh

private theorem split_energy {v : Pair} {l μ : ℝ} {B C : Set ℂ}
    (hv : Admissible l μ v) (hB : IsOpen B) (hC : IsOpen C) (hc : Bornology.IsBounded C)
    (hs : B ⊆ C) :
    energy l μ v C = energy l μ v B + energy l μ v (C \ B) := by
  obtain ⟨hi,hf⟩ := hv.finite C hC hc
  have hm := hC.measurableSet.diff hB.measurableSet
  have hbulk : (∫ x in C, stored l μ v x) =
      (∫ x in B, stored l μ v x) + ∫ x in C \ B, stored l μ v x := by
    rw [← setIntegral_union disjoint_sdiff_right hm (hi.mono_set hs) (hi.mono_set sdiff_subset),
      union_sdiff_cancel hs]
  have hfin (A : Set ℂ) (h : A ⊆ C) : length (v.crack ∩ A) ≠ ⊤ :=
    ((measure_mono (inter_subset_inter_right _ h)).trans_lt (lt_top_iff_ne_top.mpr hf)).ne
  have hd : Disjoint (v.crack ∩ B) (v.crack ∩ (C \ B)) :=
    disjoint_sdiff_right.mono inter_subset_right inter_subset_right
  have hsurf : length.real (v.crack ∩ C) =
      length.real (v.crack ∩ B) + length.real (v.crack ∩ (C \ B)) := by
    rw [← measureReal_union hd (hv.closed.measurableSet.inter hm)
      (hfin _ hs) (hfin _ sdiff_subset), ← inter_union_distrib_left, union_sdiff_cancel hs]
  unfold energy
  rw [hbulk,hsurf]
  ring

/-- Exact cancellation, including the length of any common crack on ∂B.
The difference of strains is needed only almost everywhere. -/
theorem cancel_exterior {v u : Pair} {l μ : ℝ} {B C : Set ℂ}
    (hv : Admissible l μ v) (hu : Admissible l μ u)
    (hB : IsOpen B) (hC : IsOpen C) (hc : Bornology.IsBounded C) (hs : B ⊆ C)
    (hk : v.crack \ B = u.crack \ B)
    (hd : ∀ᵐ x, x ∉ B → delta v u x = ⟨0,0,0⟩) :
    energy l μ v C - energy l μ u C = energy l μ v B - energy l μ u B := by
  have hsurf : v.crack ∩ (C \ B) = u.crack ∩ (C \ B) := by
    ext x
    have he : x ∈ v.crack \ B ↔ x ∈ u.crack \ B := by rw [hk]
    simp only [mem_inter_iff, Set.mem_sdiff] at he ⊢
    exact ⟨fun h => ⟨(he.mp ⟨h.1,h.2.2⟩).1,h.2⟩, fun h => ⟨(he.mpr ⟨h.1,h.2.2⟩).1,h.2⟩⟩
  have hbulk : (∫ x in C \ B, stored l μ v x) = ∫ x in C \ B, stored l μ u x := by
    apply setIntegral_congr_ae (hC.measurableSet.diff hB.measurableSet)
    filter_upwards [hd] with x hx
    intro h
    apply sub_eq_zero.mp
    unfold stored
    rw [expand]
    have hzero := hx h.2
    unfold delta at hzero
    simp [hzero, W, mix]
  have he : energy l μ v (C \ B) = energy l μ u (C \ B) := by
    unfold energy
    rw [hsurf,hbulk]
  rw [split_energy hv hB hC hc hs, split_energy hu hB hC hc hs, he]
  ring

/-- For balls, agreement off the closed ball implies equality of strains
off the open ball almost everywhere since spheres have zero planar volume. -/
theorem ball_delta_outside {v u : Pair} {l μ r : ℝ} {c : ℂ}
    (hv : Admissible l μ v) (hu : Admissible l μ u)
    (hm : Matches v u (Metric.closedBall c r)) :
    ∀ᵐ x, x ∉ Metric.ball c r → delta v u x = ⟨0,0,0⟩ := by
  have hn : ∀ᵐ x : ℂ, x ∉ Metric.sphere c r := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using Measure.addHaar_sphere volume c r
  filter_upwards [hn,hm.delta_outside hv hu] with x hx hd
  intro h
  apply hd
  intro hc
  apply hx
  rw [← Metric.closedBall_sdiff_ball]
  exact ⟨hc,h⟩

theorem GlobalMinimality.toBall {l μ : ℝ} (h : GlobalMinimality l μ) :
    BallMinimality l μ := by
  refine ⟨h.1,?_⟩
  intro c r v hv hk he
  let A := Metric.closedBall c r
  let C := Metric.ball c (r+1)
  have hBA : Metric.ball c r ⊆ A := Metric.ball_subset_closedBall
  have hAC : A ⊆ C := Metric.closedBall_subset_ball (by linarith)
  have hmk : v.crack \ A = (tip l μ).crack \ A := agree_beyond hk hBA
  have hmu : v.u =ᵐ[volume.restrict Aᶜ] (tip l μ).u :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hBA) he
  have hA : Matches v (tip l μ) A := ⟨A,isCompact_closedBall _ _,Subset.rfl,hmk,hmu⟩
  have hC : Matches v (tip l μ) C := ⟨A,isCompact_closedBall _ _,hAC,hmk,hmu⟩
  have hlarge := h.2 v C Metric.isOpen_ball Metric.isBounded_ball hv hC
  apply sub_nonneg.mp
  rw [← cancel_exterior hv h.1 Metric.isOpen_ball Metric.isOpen_ball Metric.isBounded_ball
    (hBA.trans hAC) hk (ball_delta_outside hv h.1 hA)]
  exact sub_nonneg.mpr hlarge

theorem ball_comparison (h : Conjecture) {l μ : ℝ} (hμ : 0 < μ) (hl : 0 < l+μ)
    (c : ℂ) (r : ℝ) {v : Pair} (hv : Admissible l μ v)
    (hk : v.crack \ Metric.ball c r = slit \ Metric.ball c r)
    (he : v.u =ᵐ[volume.restrict (Metric.ball c r)ᶜ] tipU l μ) :
    energy l μ (tip l μ) (Metric.ball c r) ≤ energy l μ v (Metric.ball c r) :=
  (h l μ hμ hl).toBall.2 c r v hv hk he

theorem BallMinimality.toGlobal {l μ : ℝ} (h : BallMinimality l μ) :
    GlobalMinimality l μ := by
  refine ⟨h.1,?_⟩
  intro v B ho hb hv hm
  obtain ⟨R,hR⟩ := hb.subset_ball (0:ℂ)
  have hd := hm.delta_outside hv h.1
  obtain ⟨A,_,hA,hk,he⟩ := hm
  have houter := h.2 0 R v hv (agree_beyond hk (hA.trans hR))
    (ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr (hA.trans hR)) he)
  apply sub_nonneg.mp
  rw [← cancel_exterior hv h.1 ho Metric.isOpen_ball Metric.isBounded_ball hR
    (agree_beyond hk hA) hd]
  exact sub_nonneg.mpr houter

theorem conjecture_iff_ball : Conjecture ↔ BallConjecture :=
  ⟨fun h l μ hm hl => (h l μ hm hl).toBall,
    fun h l μ hm hl => (h l μ hm hl).toGlobal⟩

end Griffith.Planar
