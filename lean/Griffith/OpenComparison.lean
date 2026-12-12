module

public import Griffith.BallComparison
public import Griffith.SlicingBridge
public import Griffith.LineLocality

/-!
# Comparison on bounded open sets under mere exterior agreement

The boundary may have positive area. On the entire complement, including the
boundary, three fixed directions recover the symmetric strain from its
longitudinal contractions. The common crack is cancelled as a set there.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Real
namespace Griffith.Planar

/-- The exterior condition includes equality of crack sets on the boundary,
and almost-everywhere equality of displacements on the full complement. -/
def OpenMinimality (l μ : ℝ) : Prop :=
  Admissible l μ (tip l μ) ∧
  ∀ (v : Pair) (B : Set ℂ), IsOpen B → Bornology.IsBounded B →
    Admissible l μ v → v.crack \ B = slit \ B →
    v.u =ᵐ[volume.restrict Bᶜ] tipU l μ →
    energy l μ (tip l μ) B ≤ energy l μ v B

def OpenConjecture : Prop := ∀ l μ : ℝ, 0 < μ → 0 < l+μ → OpenMinimality l μ

/-- The two coordinate directions determine the diagonal entries.
The bisector then determines the shear strain. -/
theorem zero_of_three_directions {D : Sym}
    (h₀ : qq 0 D = 0) (h₂ : qq (π/2) D = 0) (h₄ : qq (π/4) D = 0) :
    D = ⟨0,0,0⟩ := by
  obtain ⟨x,y,z⟩ := D
  simp [qq] at h₀ h₂
  subst x
  subst z
  have hp : 0 < √(2:ℝ) := by positivity
  simp [qq,Real.sin_pi_div_four,Real.cos_pi_div_four, hp.ne'] at h₄
  rw [h₄]

/-- No regularity or zero-area hypothesis on the boundary of B is needed. -/
theorem open_delta_outside (acl : SobolevSlices) {v u : Pair} {l μ : ℝ} {B : Set ℂ}
    (hv : Admissible l μ v) (hu : Admissible l μ u) (ho : IsOpen B)
    (hk : v.crack \ B = u.crack \ B) (he : v.u =ᵐ[volume.restrict Bᶜ] u.u) :
    ∀ᵐ x, x ∉ B → delta v u x = ⟨0,0,0⟩ := by
  have hq := qq_outside acl hv hu ho hk he
  filter_upwards [hq 0,hq (π/2),hq (π/4)] with x h₀ h₂ h₄
  intro hx
  exact zero_of_three_directions (h₀ hx) (h₂ hx) (h₄ hx)

theorem GlobalMinimality.toOpen {l μ : ℝ} (h : GlobalMinimality l μ)
    (acl : SobolevSlices) : OpenMinimality l μ := by
  refine ⟨h.1,?_⟩
  intro v B ho hb hv hk he
  obtain ⟨R,hR⟩ := hb.subset_ball (0:ℂ)
  have hd := open_delta_outside acl hv h.1 ho hk he
  have hk' : v.crack \ Metric.ball 0 R = slit \ Metric.ball 0 R := by
    ext x
    by_cases hx : x ∈ Metric.ball (0:ℂ) R
    · simp [hx]
    have hB : x ∉ B := mt (@hR x) hx
    have heq : x ∈ v.crack \ B ↔ x ∈ slit \ B := by rw [hk]
    simpa [hx,hB] using heq
  have hlarge := h.toBall.2 0 R v hv hk'
    (ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hR) he)
  apply sub_nonneg.mp
  rw [← cancel_exterior hv h.1 ho Metric.isOpen_ball Metric.isBounded_ball hR hk hd]
  exact sub_nonneg.mpr hlarge

theorem open_comparison (acl : SobolevSlices) (h : Conjecture)
    {l μ : ℝ} (hμ : 0 < μ) (hl : 0 < l+μ) {B : Set ℂ} {v : Pair}
    (hv : Admissible l μ v) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hk : v.crack \ B = slit \ B)
    (he : v.u =ᵐ[volume.restrict Bᶜ] tipU l μ) :
    energy l μ (tip l μ) B ≤ energy l μ v B :=
  ((h l μ hμ hl).toOpen acl).2 v B ho hb hv hk he

theorem OpenMinimality.toBall {l μ : ℝ} (h : OpenMinimality l μ) :
    BallMinimality l μ :=
  ⟨h.1, fun c r v => h.2 v (Metric.ball c r) Metric.isOpen_ball Metric.isBounded_ball⟩

theorem conjecture_iff_open (acl : SobolevSlices) : Conjecture ↔ OpenConjecture :=
  ⟨fun h l μ hm hl => (h l μ hm hl).toOpen acl,
    fun h l μ hm hl => (h l μ hm hl).toBall.toGlobal⟩

end Griffith.Planar
