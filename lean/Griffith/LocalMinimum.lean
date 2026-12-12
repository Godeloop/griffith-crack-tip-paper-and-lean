module

public import Griffith.BallComparison
public import Griffith.DistributionProof

/-!
# Local elasticity of an equality competitor

A compactly supported smooth displacement variation leaves the crack fixed.
The global comparison on a larger ball, followed by exact cancellation,
yields the classical local minimum property on any crack-free region.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace Griffith.Planar

def addStrain (s d : Sym) : Sym := ⟨s.xx + d.xx, s.xy + d.xy, s.yy + d.yy⟩

def smoothStrain (φ : ℂ → ℂ) (x : ℂ) : Sym :=
  ⟨(fderiv ℝ φ x 1).re, ((fderiv ℝ φ x 1).im + (fderiv ℝ φ x Complex.I).re)/2,
    (fderiv ℝ φ x Complex.I).im⟩

/-- The usual local minimum inequality against all smooth compact variations.
There is no surface term since the crack stays fixed. -/
def LocalMinimum (l μ : ℝ) (v : Pair) (Ω : Set ℂ) : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    (∫ x in tsupport φ, W l μ (strain v x)) ≤
      ∫ x in tsupport φ, W l μ (addStrain (strain v x) (smoothStrain φ x))

/-- Add a smooth displacement without changing the crack. -/
def vary (v : Pair) (φ : ℂ → ℂ) : Pair :=
  ⟨v.crack, v.u + φ, v.dx + (fun x => fderiv ℝ φ x 1),
    v.dy + (fun x => fderiv ℝ φ x Complex.I)⟩

theorem strain_vary {v : Pair} {x : ℂ} (φ : ℂ → ℂ) (hx : x ∉ v.crack) :
    strain (vary v φ) x = addStrain (strain v x) (smoothStrain φ x) := by
  have hx' : x ∉ (vary v φ).crack := hx
  simp only [strain, ite_eq_right hx, ite_eq_right hx']
  simp only [vary, Pi.add_apply, Complex.add_re,
    Complex.add_im, addStrain, smoothStrain]
  congr 1
  ring

theorem stored_vary_outside (v : Pair) (l μ : ℝ) {φ : ℂ → ℂ} {x : ℂ}
    (hx : x ∉ tsupport φ) :
    stored l μ (vary v φ) x = stored l μ v x := by
  by_cases h : x ∈ v.crack
  · have h' : x ∈ (vary v φ).crack := h
    simp only [stored,strain,ite_eq_left h,ite_eq_left h']
  · rw [stored,strain_vary φ h,stored]
    simp [smoothStrain,addStrain,fderiv_of_notMem_tsupport ℝ hx]

private theorem test_integrable {K : Set ℂ} {u : ℂ → ℂ} {ψ : ℂ → ℝ}
    (hu : localSquare K u) (hc : IsClosed K)
    (hψ : Continuous ψ) (hcmp : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Kᶜ) :
    IntegrableOn (fun x => ψ x • u x) Kᶜ := by
  have hi := (hu.locallyIntegrable hc).integrableOn_compact_subset hs hcmp
  apply Integrable.integrableOn
  apply (hi.continuousOn_smul hψ.continuousOn hcmp).integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]

private theorem weak_add {K : Set ℂ} {f g d e : ℂ → ℂ} {b : ℂ}
    (hc : IsClosed K) (hf : localSquare K f) (hg : localSquare K g)
    (hd : localSquare K d) (he : localSquare K e)
    (hw : weak K f d b) (hw' : weak K g e b) :
    weak K (f + g) (d + e) b := by
  intro ψ hψ hcmp hs
  have hcont : Continuous (fun x => fderiv ℝ ψ x b) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hts := (tsupport_fderiv_apply_subset (f := ψ) ℝ b).trans hs
  have hcp := hcmp.fderiv_apply ℝ b
  simp only [Pi.add_apply, smul_add]
  rw [integral_add (test_integrable hf hc hcont hcp hts) (test_integrable hg hc hcont hcp hts),
    integral_add (test_integrable hd hc hψ.continuous hcmp hs)
      (test_integrable he hc hψ.continuous hcmp hs),
    hw ψ hψ hcmp hs, hw' ψ hψ hcmp hs, neg_add]

private theorem compact_bulk (l μ : ℝ) {w : Pair} {A : Set ℂ}
    (hdx : localSquare w.crack w.dx) (hdy : localSquare w.crack w.dy)
    (hc : IsCompact A) (hs : A ⊆ w.crackᶜ) :
    IntegrableOn (stored l μ w) A := by
  have hre {f : ℂ → ℂ} (h : MemLp f 2 (volume.restrict A)) :
      MemLp (fun x => (f x).re) 2 (volume.restrict A) :=
    h.mono (Complex.continuous_re.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun x => Complex.abs_re_le_norm (f x))
  have him {f : ℂ → ℂ} (h : MemLp f 2 (volume.restrict A)) :
      MemLp (fun x => (f x).im) 2 (volume.restrict A) :=
    h.mono (Complex.continuous_im.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun x => Complex.abs_im_le_norm (f x))
  have hx := hdx A hc hs
  have hy := hdy A hc hs
  have hm : MemLp (fun x => ((w.dx x).im + (w.dy x).re)/2) 2 (volume.restrict A) := by
    simpa only [div_eq_mul_inv, Pi.add_apply] using
      ((him hx).add (hre hy)).mul_const (2:ℝ)⁻¹
  have hxx := hre hx
  have hyy := him hy
  have hi : IntegrableOn (fun x => W l μ
      ⟨(w.dx x).re, ((w.dx x).im + (w.dy x).re)/2, (w.dy x).im⟩) A :=
    (((hxx.integrable_sq.add (hm.integrable_sq.const_mul 2)).add
      hyy.integrable_sq).const_mul (2*μ)).add ((hxx.add hyy).integrable_sq.const_mul l)
  apply hi.congr_fun _ hc.measurableSet
  intro x hx
  have hn : x ∉ w.crack := hs hx
  simp only [stored,strain,ite_eq_right hn]

theorem Admissible.vary {v : Pair} {l μ : ℝ} {φ : ℂ → ℂ}
    (hv : Admissible l μ v) (hf : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ v.crackᶜ) :
    Admissible l μ (Planar.vary v φ) := by
  have hu : localSquare v.crack φ := local_continuous_square hf.continuous.continuousOn
  have hd (b : ℂ) : localSquare v.crack (fun x => fderiv ℝ φ x b) :=
    local_continuous_square ((hf.continuous_fderiv (by simp)).clm_apply
      continuous_const).continuousOn
  have hw := weak_of_classical v.crack φ hv.closed ((hf.of_le (by simp)).contDiffOn)
  have hu' : localSquare v.crack (v.u + φ) :=
    fun A hA ht => (hv.squareU A hA ht).add (hu A hA ht)
  have hx' : localSquare v.crack (Planar.vary v φ).dx :=
    fun A hA ht => (hv.squareX A hA ht).add (hd 1 A hA ht)
  have hy' : localSquare v.crack (Planar.vary v φ).dy :=
    fun A hA ht => (hv.squareY A hA ht).add (hd Complex.I A hA ht)
  refine ⟨hv.closed,hu',hx',hy',
    weak_add hv.closed hv.squareU hu hv.squareX (hd 1) hv.weakX (hw 1),
    weak_add hv.closed hv.squareU hu hv.squareY (hd Complex.I) hv.weakY (hw Complex.I),?_⟩
  intro B ho hb
  obtain ⟨hi,hlen⟩ := hv.finite B ho hb
  refine ⟨?_,hlen⟩
  have hin := compact_bulk l μ (w := Planar.vary v φ) hx' hy' hc hs
  have hout : IntegrableOn (stored l μ (Planar.vary v φ)) (B \ tsupport φ) :=
    (hi.mono_set sdiff_subset).congr_fun
      (fun x h => (stored_vary_outside v l μ h.2).symm)
      (ho.measurableSet.diff hc.isCompact.measurableSet)
  simpa only [inter_union_sdiff] using (hin.mono_set (inter_subset_right (s := B))).union hout

private theorem enlarge_change {K L A D : Set ℂ}
    (he : K \ A = L \ A) (ha : A ⊆ D) : K \ D = L \ D := by
  ext x
  by_cases hx : x ∈ D
  · simp [hx]
  have hA : x ∉ A := mt (@ha x) hx
  have h : x ∈ K \ A ↔ x ∈ L \ A := by rw [he]
  simpa [hx,hA] using h

/-- The union of the original compact change and the support of the
variation fits inside the enlarged comparison region. -/
theorem Matches.vary {v u : Pair} {B C : Set ℂ} {φ : ℂ → ℂ}
    (hmatch : Matches v u B) (hc : HasCompactSupport φ)
    (hB : B ⊆ C) (hs : tsupport φ ⊆ C) :
    Matches (Planar.vary v φ) u C := by
  obtain ⟨A,hA,hAB,hk,he⟩ := hmatch
  have hcmp := hA.union hc.isCompact
  refine ⟨A ∪ tsupport φ,hcmp,union_subset (hAB.trans hB) hs,
    enlarge_change hk subset_union_left,?_⟩
  apply (ae_restrict_iff' hcmp.measurableSet.compl).mpr
  filter_upwards [ae_imp_of_ae_restrict he] with x hx
  intro h
  have ha : x ∉ A := fun h' => h (Or.inl h')
  have hφ : x ∉ tsupport φ := fun h' => h (Or.inr h')
  change v.u x + φ x = u.u x
  rw [image_eq_zero_of_notMem_tsupport hφ,add_zero,hx ha]

private theorem cancel_variation {v : Pair} {l μ : ℝ} {φ : ℂ → ℂ} {C : Set ℂ}
    (hv : Admissible l μ v) (hw : Admissible l μ (vary v φ))
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ v.crackᶜ)
    (ho : IsOpen C) (hb : Bornology.IsBounded C) (hsub : tsupport φ ⊆ C)
    (hle : energy l μ v C ≤ energy l μ (vary v φ) C) :
    (∫ x in tsupport φ, W l μ (strain v x)) ≤
      ∫ x in tsupport φ, W l μ (addStrain (strain v x) (smoothStrain φ x)) := by
  have hD := ho.measurableSet.diff hc.isCompact.measurableSet
  have hsplit {u : Pair} (hu : Admissible l μ u) :
      (∫ x in C, stored l μ u x) =
      (∫ x in tsupport φ, stored l μ u x) + ∫ x in C \ tsupport φ, stored l μ u x := by
    have hi := (hu.finite C ho hb).1
    rw [← setIntegral_union disjoint_sdiff_right hD (hi.mono_set hsub)
      (hi.mono_set sdiff_subset), union_sdiff_cancel hsub]
  have hext : (∫ x in C \ tsupport φ, stored l μ (vary v φ) x) =
      ∫ x in C \ tsupport φ, stored l μ v x :=
    setIntegral_congr_fun hD (fun _ hx => stored_vary_outside _ _ _ hx.2)
  have hint : (∫ x in tsupport φ, stored l μ (vary v φ) x) =
      ∫ x in tsupport φ, W l μ (addStrain (strain v x) (smoothStrain φ x)) :=
    setIntegral_congr_fun hc.isCompact.measurableSet
      (fun _ hx => congrArg (W l μ) (strain_vary φ (hs hx)))
  have hk : (vary v φ).crack = v.crack := rfl
  rw [energy,energy,hk,hsplit hv,hsplit hw,hext,hint] at hle
  exact le_of_add_le_add_right (le_of_add_le_add_right hle)

/-- Equality with the globally minimizing reference makes the competitor
locally minimizing against every smooth displacement perturbation in the
crack complement. Its support need not be inside the original test set. -/
theorem local_minimum (h : Conjecture) {l μ : ℝ} {v : Pair} {B Ω : Set ℂ}
    (hm : 0 < μ) (hl : 0 < l+μ) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hv : Admissible l μ v) (hmatch : Matches v (tip l μ) B)
    (he : energy l μ v B = energy l μ (tip l μ) B) (hΩ : Ω ⊆ v.crackᶜ) :
    LocalMinimum l μ v Ω := by
  intro φ hφ hc hφΩ
  have hs := hφΩ.trans hΩ
  have hw := hv.vary hφ hc hs
  obtain ⟨R,hR⟩ := (hb.union hc.isCompact.isBounded).subset_ball (0:ℂ)
  let C := Metric.ball (0:ℂ) R
  have hB : B ⊆ C := subset_union_left.trans hR
  have ht : tsupport φ ⊆ C := subset_union_right.trans hR
  have htip := h l μ hm hl
  have hle := htip.2 (vary v φ) C Metric.isOpen_ball Metric.isBounded_ball hw
    (hmatch.vary hc hB ht)
  have hk : v.crack \ B = (tip l μ).crack \ B := by
    obtain ⟨A,_,hA,hk,_⟩ := hmatch
    exact enlarge_change hk hA
  have hsame := cancel_exterior hv htip.1 ho Metric.isOpen_ball Metric.isBounded_ball hB
    hk (hmatch.delta_outside hv htip.1)
  rw [he,sub_self,sub_eq_zero] at hsame
  exact cancel_variation hv hw hc hs Metric.isOpen_ball Metric.isBounded_ball ht
    (hsame.le.trans hle)

end Griffith.Planar
