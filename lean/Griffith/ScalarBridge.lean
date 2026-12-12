module
public import Griffith.Planar
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The scalar bridge from the crack-tip theorem to the signed comparison

We work in real coordinates, using squares for localization and Euclidean
Hausdorff length for the crack. The four analytic propositions at the interface
are hypotheses, not declarations of theorems. None involves the sought
one-dimensional inequality or the geometry of a projected elastic competitor.

* `BonnetDavid` is the scalar global minimum principle from Bonnet and David,
  Astérisque 274 (2001), pp. 1–3, (1.2)–(1.6) and (1.13)–(1.15), applied
  to compact changes of the half-line. Square localization is obtained by
  enclosing the square in a disk and cancelling the common exterior energy.
* `TipFacts` and `GreenFormula` concern the two branches of the explicit
  scalar slit field. We compute the jump and normal derivative in this file.
* `PoissonFacts` concerns only the uncut extension of compact trace data.
  The strong convergence of the cutoffs is proved in `cutoff_convergence`.

The final theorem `scalar_of_classical` accepts these four propositions as
explicit arguments. It does not prove the underlying analytic theorems.
-/

@[expose] public noncomputable section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace Griffith.ScalarBridge

abbrev Plane := ℝ × ℝ

/-- The product norm is used for the localization square only. -/
def box (M : ℝ) : Set Plane := Metric.closedBall 0 M

def axis (P : Set ℝ) : Set Plane := P ×ˢ ({0} : Set ℝ)

def surface (K : Set Plane) (M : ℝ) : ENNReal :=
  Planar.length (Complex.equivRealProd.symm '' (K ∩ box M))

theorem mem_box {z : Plane} {M : ℝ} : z ∈ box M ↔ ‖z‖ ≤ M := by
  rw [box, Metric.mem_closedBall, dist_zero_right]

theorem norm_axis (x : ℝ) : ‖(x, (0 : ℝ))‖ = |x| := by
  simp [Prod.norm_def, Real.norm_eq_abs]

/-- The scalar crack is an actual subset of the plane, measured without
multiplicity. An arbitrary closed subset of the axis may be used. -/
theorem surface_axis (P : Set ℝ) (M : ℝ) :
    surface (axis P) M = volume (P ∩ Icc (-M) M) := by
  have e : Complex.equivRealProd.symm '' (axis P ∩ box M) =
      Complex.ofReal '' (P ∩ Icc (-M) M) := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩, ⟨⟨hx,hy⟩, hz⟩, rfl⟩
      change y = 0 at hy
      subst y
      rw [mem_box, norm_axis, abs_le] at hz
      exact ⟨x, ⟨hx,hz⟩, by simp⟩
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      refine ⟨(x,0), ⟨⟨hx,rfl⟩, ?_⟩, by simp⟩
      rw [mem_box, norm_axis, abs_le]
      exact hx'
  rw [surface, e, Planar.length, Complex.isometry_ofReal.hausdorffMeasure_image
    (Or.inl (by norm_num : (0:ℝ) ≤ 1)), hausdorffMeasure_real]

theorem surface_axis_finite (P : Set ℝ) (M : ℝ) : surface (axis P) M ≠ ⊤ := by
  rw [surface_axis]
  exact ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne

/-- Excess computed on a larger square coincides with the signed excess on
the original interval, including the case of a shortened reference slit. -/
theorem signed_surface {P : Set ℝ} {R M : ℝ} (hR : 0 ≤ R) (hM : R ≤ M)
    (hout : ∀ t, t ∉ Icc (-R) R → (t ∈ P ↔ t ≤ 0)) :
    (surface (axis P) M).toReal - (surface (axis (Iic 0)) M).toReal = excess R P := by
  have e : P ∩ Icc (-M) M = (P ∩ Icc (-R) R) ∪ Ico (-M) (-R) := by
    ext t
    constructor
    · rintro ⟨hp, hl, hr⟩
      by_cases ht : t ∈ Icc (-R) R
      · exact Or.inl ⟨hp, ht⟩
      · have hn := (hout t ht).mp hp
        exact Or.inr ⟨hl, lt_of_not_ge fun he => ht ⟨he,hn.trans hR⟩⟩
    · rintro (⟨hp, hl, hr⟩ | ⟨hl,hr⟩)
      · exact ⟨hp, (neg_le_neg hM).trans hl, hr.trans hM⟩
      · refine ⟨(hout t (fun he => (not_le.mpr hr) he.1)).mpr (by linarith), hl, ?_⟩
        linarith
  have e0 : Iic (0:ℝ) ∩ Icc (-M) M = Icc (-M) 0 := by
    ext t
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans (hR.trans hM)⟩⟩
  have hd : Disjoint (P ∩ Icc (-R) R) (Ico (-M) (-R)) :=
    Set.disjoint_left.mpr fun _ ht hu => (not_le.mpr hu.2) ht.2.1
  rw [surface_axis, surface_axis, e, e0]
  change volume.real _ - volume.real _ = _
  rw [measureReal_union hd measurableSet_Ico
    ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top).ne
    ((measure_mono Ico_subset_Icc_self).trans_lt measure_Icc_lt_top).ne,
    Real.volume_real_Ico_of_le (neg_le_neg hM), Real.volume_real_Icc_of_le (by linarith), excess]
  ring

/-- Smooth radial cutoff, identically one on the Euclidean disk of radius
n+1 and zero outside radius √2 (n+1). -/
def cutoff (n : ℕ) (z : Plane) : ℝ :=
  Real.smoothTransition (2 - (z.1^2 + z.2^2) / ((n : ℝ) + 1)^2)

def outer (n : ℕ) : ℝ := 2 * ((n:ℝ) + 1)

theorem cutoff_one {n : ℕ} {t : ℝ} (ht : |t| ≤ (n : ℝ)) : cutoff n (t,0) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  change 1 ≤ 2 - (t^2 + (0:ℝ)^2) / ((n:ℝ) + 1)^2
  have h : t^2 ≤ ((n:ℝ)+1)^2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have he := (div_le_one (by positivity : (0:ℝ) < ((n:ℝ)+1)^2)).mpr
    (show t^2 + (0:ℝ)^2 ≤ ((n:ℝ)+1)^2 by simpa using h)
  linarith

theorem cutoff_zero {n : ℕ} {z : Plane} (hz : outer n ≤ ‖z‖) : cutoff n z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  apply (le_div_iff₀ (by positivity : (0:ℝ) < ((n:ℝ)+1)^2)).mpr
  rw [outer, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz
  rcases le_max_iff.mp hz with h|h
  · have he := pow_le_pow_left₀ (by positivity) h 2
    rw [sq_abs] at he
    nlinarith [sq_nonneg z.2]
  · have he := pow_le_pow_left₀ (by positivity) h 2
    rw [sq_abs] at he
    nlinarith [sq_nonneg z.1]

theorem grad_cutoff_zero {n : ℕ} {z : Plane} (hz : z ∉ box (outer n)) (w : Plane → ℝ) :
    grad (cutoff n * w) z = 0 := by
  have hn := lt_of_not_ge (mt mem_box.mpr hz)
  have he : cutoff n * w =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hn)] with x hx
    rw [Pi.mul_apply, cutoff_zero (le_of_lt hx), zero_mul]
  have hx : Tendsto (fun x => (x,z.2)) (𝓝 z.1) (𝓝 z) :=
    (Continuous.prodMk_left z.2).continuousAt
  have hy : Tendsto (fun y => (z.1,y)) (𝓝 z.2) (𝓝 z) :=
    (Continuous.prodMk_right z.1).continuousAt
  apply Complex.ext
  · exact ((he.comp_tendsto hx).deriv_eq).trans (deriv_const _ _)
  · exact ((he.comp_tendsto hy).deriv_eq).trans (deriv_const _ _)

/-! ## The distributional gluing step -/

/-- Weak differentiation tested in an arbitrary constant direction. -/
def flux (u : Plane → ℝ) (d : Plane → ℂ) (φ : Plane → ℝ) (b : Plane) (z : Plane) : ℝ :=
  u z * (fderiv ℝ φ z b) + φ z * (b.1 * (d z).re + b.2 * (d z).im)

/-- The classical one-sided Sobolev identity, summed over the two half-planes.
J is the upper trace minus the lower trace. The jump is specified through
a distribution identity, so no pointwise trace values are required. -/
structure Broken (u : Plane → ℝ) (d : Plane → ℂ) (J : ℝ → ℝ) : Prop where
  squareU : ∀ M, MemLp u 2 (volume.restrict (box M))
  squareD : ∀ M, MemLp d 2 (volume.restrict (box M))
  weak : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ b : Plane,
    Integrable (flux u d φ b) ∧ Integrable (fun t => φ (t,0) * J t) ∧
    (∫ z, flux u d φ b z) = -b.2 * ∫ t, φ (t,0) * J t

/-- A scalar competitor with a specified distributional gradient off K.
We only need competitors which are locally square integrable even across K. -/
structure Competitor (K : Set Plane) (u : Plane → ℝ) (d : Plane → ℂ) : Prop where
  closed : IsClosed K
  finite : ∀ M, surface K M ≠ ⊤
  squareU : ∀ M, MemLp u 2 (volume.restrict (box M))
  squareD : ∀ M, MemLp d 2 (volume.restrict (box M))
  weak : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Kᶜ →
    ∀ b : Plane, (∫ z, flux u d φ b z) = 0

/-- Superposing broken functions cancels the weak boundary term wherever
the combined jump vanishes. This permits arbitrary disconnected P. -/
theorem glue {u v : Plane → ℝ} {d e : Plane → ℂ} {J L : ℝ → ℝ} {P : Set ℝ}
    (hu : Broken u d J) (hv : Broken v e L) (hp : IsClosed P)
    (hj : ∀ᵐ t, t ∉ P → J t + L t = 0) :
    Competitor (axis P) (u + v) (d + e) := by
  refine ⟨hp.prod isClosed_singleton, surface_axis_finite P,
    fun M => (hu.squareU M).add (hv.squareU M),
    fun M => (hu.squareD M).add (hv.squareD M), ?_⟩
  intro φ hφ hs ht b
  obtain ⟨hi, hj₁, he⟩ := hu.weak φ hφ hs b
  obtain ⟨hi', hj₂, he'⟩ := hv.weak φ hφ hs b
  have hf : flux (u+v) (d+e) φ b = fun z => flux u d φ b z + flux v e φ b z := by
    funext z
    simp only [flux, Pi.add_apply, Complex.add_re, Complex.add_im]
    ring
  have hz : (∫ t, φ (t,0) * J t + φ (t,0) * L t) = 0 := by
    calc
      _ = ∫ _t : ℝ, (0:ℝ) := by
        apply integral_congr_ae
        filter_upwards [hj] with t hjt
        rw [← mul_add]
        by_cases hm : t ∈ P
        · have h : φ (t,0) = 0 := by
            by_contra h
            have hx : (t,0) ∈ tsupport φ := subset_closure (show (t,0) ∈ Function.support φ from h)
            exact ht hx ⟨hm,rfl⟩
          rw [h, zero_mul]
        · rw [hjt hm, mul_zero]
      _ = 0 := integral_zero _ _
  rw [integral_add hj₁ hj₂] at hz
  rw [hf, integral_add hi hi', he, he', ← mul_add, hz, mul_zero]

def amplitude : ℝ := √(2 / π)

def loadJump (h : ℝ → ℝ) (t : ℝ) : ℝ := 2 * amplitude * h t

def rootJump : ℝ → ℝ := loadJump (fun t => √(-t))

def test (n : ℕ) (h : ℝ → ℝ) : Plane → ℝ := cutoff n * poisson h

def trial (n : ℕ) (h : ℝ → ℝ) : Plane → ℝ := scalarTip + test n h

def trialD (n : ℕ) (h : ℝ → ℝ) : Plane → ℂ := grad scalarTip + grad (test n h)

def bulk (d : Plane → ℂ) (M : ℝ) : ℝ := ∫ z in box M, ‖d z‖ ^ 2

def scalarEnergy (K : Set Plane) (d : Plane → ℂ) (M : ℝ) : ℝ :=
  bulk d M + (surface K M).toReal

/-- The Bonnet–David theorem in the unit surface and unit Dirichlet convention,
restricted to competitors with local L² displacement across the crack.
The comparison is on a square containing the compact change. The original
slit has connected complement, so its separation test is vacuous. -/
def BonnetDavid : Prop :=
  ∀ (K : Set Plane) (u : Plane → ℝ) (d : Plane → ℂ) (M : ℝ), 0 < M →
    Competitor K u d →
    (∀ z : Plane, M ≤ ‖z‖ →
      (z ∈ K ↔ z ∈ axis (Iic 0)) ∧ u z = scalarTip z) →
    scalarEnergy (axis (Iic 0)) (grad scalarTip) M ≤ scalarEnergy K d M

/-- Smooth continuation of the upper branch across every non-tip point.
On the positive ray rationalization avoids differentiating √(y²) at zero. -/
def upperBranch (t y : ℝ) : ℝ :=
  if 0 < t then amplitude * (y / √(2 * (√(t^2 + y^2) + t)))
  else amplitude * √((√(t^2 + y^2) - t) / 2)

theorem upper_agrees (t : ℝ) {y : ℝ} (hy : 0 < y) :
    upperBranch t y = scalarTip (t,y) := by
  simp only [upperBranch, scalarTip, ite_eq_right (not_lt.mpr hy.le), ite_eq_left hy, mul_one, amplitude]
  split_ifs with ht
  · congr 1
    have h : 0 < 2 * (√(t^2+y^2)+t) := by positivity
    have hh : (√(t^2+y^2)-t)/2 = y^2/(2*(√(t^2+y^2)+t)) := by
      rw [eq_div_iff h.ne']
      nlinarith [Real.sq_sqrt (show 0 ≤ t^2+y^2 by positivity)]
    rw [hh,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hy.le]
  · rfl

theorem lower_agrees (t : ℝ) {y : ℝ} (hy : 0 < y) :
    -upperBranch t y = scalarTip (t,-y) := by
  rw [upper_agrees t hy]
  simp [scalarTip,hy,not_lt.mpr hy.le]

theorem upper_trace (t : ℝ) : upperBranch t 0 = amplitude * √(-t) := by
  unfold upperBranch
  split_ifs with ht
  · simp [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht.le)]
  · rw [show (0:ℝ)^2 = 0 by norm_num, add_zero,Real.sqrt_sq_eq_abs,abs_of_nonpos (not_lt.mp ht),
      show (-t - t)/2 = -t by ring]

/-- Inward normal derivative of the upper branch. The value at the tip
is immaterial to the boundary integral and is set to zero. -/
def inward (t : ℝ) : ℝ := if t = 0 then 0 else deriv (upperBranch t) 0

theorem inward_value (t : ℝ) : inward t = (amplitude / 2) / √t := by
  by_cases ht : t = 0
  · simp [inward,ht]
  rw [inward, ite_eq_right ht]
  have hroot : HasDerivAt (fun y : ℝ => √(t^2+y^2)) 0 0 := by
    have he : t^2 + (0 : ℝ)^2 ≠ 0 := by simp [ht]
    simpa using (((hasDerivAt_pow 2 (0:ℝ)).const_add (t^2)).sqrt he)
  rcases lt_or_gt_of_ne ht with ht'|ht'
  · have he : (√(t^2 + (0 : ℝ)^2) - t) / 2 ≠ 0 := by
      exact ne_of_gt (div_pos (sub_pos.mpr (ht'.trans_le (Real.sqrt_nonneg _))) (by norm_num))
    have hh := ((((hroot.sub_const t).div_const 2).sqrt he).const_mul amplitude).deriv
    unfold upperBranch
    simp only [ite_eq_right (not_lt.mpr ht'.le),Real.sqrt_eq_zero_of_nonpos ht'.le, div_zero]
    simpa only [zero_div,mul_zero] using hh
  · have he : 2 * (√(t^2+(0:ℝ)^2) + t) ≠ 0 := by positivity
    have hg := (((hroot.add_const t).const_mul 2).sqrt he)
    have hv := ((hasDerivAt_id' (0:ℝ)).div hg (by dsimp; positivity)).const_mul amplitude
    have heq : √(2 * (√(t^2+(0:ℝ)^2)+t)) = 2 * √t := by
      rw [show (0:ℝ)^2 = 0 by norm_num,add_zero,Real.sqrt_sq ht'.le,
        show 2 * (t+t) = (2:ℝ)^2 * t by ring,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    have hh : deriv (upperBranch t) 0 = amplitude *
        ((1 * √(2 * (√(t^2+(0:ℝ)^2)+t)) - 0 * (2 * 0 / (2 * √(2 * (√(t^2+(0:ℝ)^2)+t))))) /
          (√(2 * (√(t^2+(0:ℝ)^2)+t)))^2) := by
      unfold upperBranch
      simp only [ite_eq_left ht']
      exact hv.deriv
    rw [hh,heq]
    have hs := Real.sqrt_pos_of_pos ht'
    field_simp
    ring

theorem normal_pairing (J : ℝ → ℝ) :
    (∫ t, inward t * J t) = (amplitude / 2) * pairing J := by
  rw [pairing,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  rw [inward_value]
  ring

/-- Real scalar product of gradient fields. -/
def dot (d e : Plane → ℂ) (z : Plane) : ℝ :=
  (d z).re * (e z).re + (d z).im * (e z).im

theorem dot_integrable {M : ℝ} {d e : Plane → ℂ}
    (hd : MemLp d 2 (volume.restrict (box M))) (he : MemLp e 2 (volume.restrict (box M)))
    (hs : ∀ z ∉ box M, e z = 0) :
    Integrable (dot d e) := by
  have hr (f : Plane → ℂ) (h : MemLp f 2 (volume.restrict (box M))) :
      MemLp (fun z => (f z).re) 2 (volume.restrict (box M)) :=
    h.mono (Complex.continuous_re.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun z => Complex.abs_re_le_norm (f z))
  have hi (f : Plane → ℂ) (h : MemLp f 2 (volume.restrict (box M))) :
      MemLp (fun z => (f z).im) 2 (volume.restrict (box M)) :=
    h.mono (Complex.continuous_im.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (ae_of_all _ fun z => Complex.abs_im_le_norm (f z))
  have h : IntegrableOn (dot d e) (box M) :=
    ((hr d hd).integrable_mul (hr e he)).add ((hi d hd).integrable_mul (hi e he))
  apply h.integrable_of_forall_notMem_eq_zero
  intro z hz
  simp [dot,hs z hz]

/-- Scalar regularity and the half-plane integration by parts formula for
the traces of the upper and lower continuations. -/
def TipFacts : Prop :=
  Broken scalarTip (grad scalarTip) (fun t => upperBranch t 0 - (-upperBranch t 0))

theorem Broken.congr_jump {u : Plane → ℝ} {d : Plane → ℂ} {J L : ℝ → ℝ}
    (hu : Broken u d J) (he : J =ᵐ[volume] L) : Broken u d L := by
  refine ⟨hu.squareU, hu.squareD, ?_⟩
  intro φ hφ hs b
  obtain ⟨hi,hj,h⟩ := hu.weak φ hφ hs b
  have hh : (fun t => φ (t,0) * J t) =ᵐ[volume] fun t => φ (t,0) * L t := by
    filter_upwards [he] with t ht
    rw [ht]
  exact ⟨hi, hj.congr hh, h.trans (congrArg (fun x => -b.2 * x) (integral_congr_ae hh))⟩

theorem tip_jump (tip : TipFacts) : Broken scalarTip (grad scalarTip) rootJump := by
  apply Broken.congr_jump tip
  apply ae_of_all
  intro t
  change upperBranch t 0 - (-upperBranch t 0) = 2 * amplitude * √(-t)
  rw [upper_trace]
  ring

/-- Green's first identity with the normal derivative of the upper branch.
The lower continuation is its odd reflection, so its outward derivative is
the opposite of the upper outward derivative. -/
def GreenFormula : Prop :=
  ∀ (u : Plane → ℝ) (d : Plane → ℂ) (J : ℝ → ℝ), Broken u d J →
    (∃ M : ℝ, ∀ z ∉ box M, u z = 0 ∧ d z = 0) →
    Integrable (fun t => inward t * J t) →
    (∫ z, dot (grad scalarTip) d z) = -(∫ t, inward t * J t)

/-- Intermediate conclusion of the cutoff convergence argument. The
proof below derives this statement from uncut Poisson data. -/
def PoissonCutoffData : Prop :=
  ∀ (R : ℝ) (h : ℝ → ℝ), 0 ≤ R → TraceData R h →
    ∃ (G : GradientSpace) (Gn : ℕ → GradientSpace),
      (⇑G =ᵐ[volume] grad (poisson h)) ∧
      (∀ n, ⇑(Gn n) =ᵐ[volume] grad (test n h)) ∧
      Tendsto Gn atTop (𝓝 G) ∧
      ‖G‖ ^ 2 = 2 * amplitude ^ 2 * halfEnergy h ∧
      ∀ n, Broken (test n h) (grad (test n h)) (fun t => cutoff n (t,0) * loadJump h t)

theorem full_jump {n : ℕ} {R : ℝ} {h : ℝ → ℝ}
    (hn : R ≤ n) (hd : TraceData R h)
    (ht : Broken (test n h) (grad (test n h)) (fun t => cutoff n (t,0) * loadJump h t)) :
    Broken (test n h) (grad (test n h)) (loadJump h) := by
  apply ht.congr_jump
  filter_upwards [hd.support] with t ht'
  by_cases hs : t ∈ Icc (-R) R
  · rw [cutoff_one ((abs_le.mpr hs).trans hn), one_mul]
  · simp [loadJump,ht' hs]

theorem test_zero {n : ℕ} (h : ℝ → ℝ) (z : Plane) (hz : z ∉ box (outer n)) :
    test n h z = 0 ∧ grad (test n h) z = 0 := by
  refine ⟨?_,grad_cutoff_zero hz (poisson h)⟩
  rw [test, Pi.mul_apply, cutoff_zero (lt_of_not_ge (mt mem_box.mpr hz)).le, zero_mul]

theorem trial_competitor {P : Set ℝ} {h : ℝ → ℝ} {n : ℕ} (tip : TipFacts)
    (hp : IsClosed P) (hz : ∀ᵐ t, t ∉ P → √(-t) + h t = 0)
    (ht : Broken (test n h) (grad (test n h)) (loadJump h)) :
    Competitor (axis P) (trial n h) (trialD n h) := by
  apply glue (tip_jump tip) ht hp
  filter_upwards [hz] with t ht' hm
  unfold rootJump loadJump
  rw [← mul_add, ht' hm, mul_zero]

theorem trial_matches {P : Set ℝ} {h : ℝ → ℝ} {R : ℝ} {n : ℕ} (hn : R ≤ n)
    (hout : ∀ t, t ∉ Icc (-R) R → (t ∈ P ↔ t ≤ 0))
    (z : Plane) (hz : outer n ≤ ‖z‖) :
    (z ∈ axis P ↔ z ∈ axis (Iic 0)) ∧ trial n h z = scalarTip z := by
  refine ⟨?_, by rw [trial, Pi.add_apply, test, Pi.mul_apply, cutoff_zero hz, zero_mul, add_zero]⟩
  rcases z with ⟨x,y⟩
  by_cases hy : y = 0
  · subst y
    rw [norm_axis, outer] at hz
    have hx : x ∉ Icc (-R) R := fun he => by
      have hl := abs_le.mpr he
      linarith
    simp [axis,hout x hx]
  · simp [axis,hy]

/-- The load is obtained by applying Green's formula to the jump, then
multiplying the mixed integral by the factor two from polarization. -/
theorem mixed_integral (tip : TipFacts) (green : GreenFormula) {n : ℕ} {R : ℝ} {h : ℝ → ℝ}
    (hd : TraceData R h) (ht : Broken (test n h) (grad (test n h)) (loadJump h)) :
    Integrable (interaction (test n h)) ∧
    (∫ z, interaction (test n h) z) = -2 * amplitude ^ 2 * pairing h := by
  have hi : Integrable (fun t => loadJump h t / √t) := (hd.mul (2 * amplitude)).kernel
  have hj : Integrable (fun t => inward t * loadJump h t) := by
    have e : (fun t => inward t * loadJump h t) =
        (fun t => (amplitude / 2) * (loadJump h t / √t)) := by
      funext t
      rw [inward_value]
      ring
    rw [e]
    exact hi.const_mul _
  have he := green _ _ _ ht ⟨outer n, test_zero h⟩ hj
  have hg := dot_integrable (tip.squareD (outer n)) (ht.squareD (outer n))
    (fun z hz => (test_zero h z hz).2)
  refine ⟨hg.const_mul 2, ?_⟩
  change (∫ z, 2 * dot (grad scalarTip) (grad (test n h)) z) = _
  rw [integral_const_mul, he,normal_pairing]
  unfold loadJump
  rw [pairing_mul]
  ring

theorem integral_sq_of_gradient {G : GradientSpace} {d : Plane → ℂ}
    (he : ⇑G =ᵐ[volume] d) : (∫ z, ‖d z‖ ^ 2) = ‖G‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq G, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [real_inner_self_eq_norm_sq, hz]

theorem bulk_expansion {n : ℕ} {h : ℝ → ℝ} {G : GradientSpace}
    (tip : TipFacts) (hG : ⇑G =ᵐ[volume] grad (test n h)) (hi : Integrable (interaction (test n h))) :
    bulk (trialD n h) (outer n) =
      bulk (grad scalarTip) (outer n) + ‖G‖ ^ 2 + (∫ z, interaction (test n h) z) := by
  have hb := (tip.squareD (outer n)).norm.integrable_sq
  have hw := ((memLp_congr_ae hG).mp (Lp.memLp G)).norm.integrable_sq
  have he : (fun z => ‖trialD n h z‖ ^ 2) = fun z =>
      (‖grad scalarTip z‖ ^ 2 + ‖grad (test n h) z‖ ^ 2) + interaction (test n h) z := by
    funext z
    simp only [trialD, Pi.add_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, interaction]
    ring
  have hw' : ∀ z ∉ box (outer n), ‖grad (test n h) z‖ ^ 2 = (0:ℝ) := by
    intro z hz
    simp [(test_zero h z hz).2]
  have hi' : ∀ z ∉ box (outer n), interaction (test n h) z = 0 := by
    intro z hz
    simp [interaction, (test_zero h z hz).2]
  have hsum : IntegrableOn (fun z => ‖grad scalarTip z‖ ^ 2 + ‖grad (test n h) z‖ ^ 2)
      (box (outer n)) := hb.add hw.integrableOn
  unfold bulk
  rw [he, integral_add hsum hi.integrableOn,
    integral_add hb hw.integrableOn, setIntegral_eq_integral_of_forall_compl_eq_zero hw',
    setIntegral_eq_integral_of_forall_compl_eq_zero hi', integral_sq_of_gradient hG]

/-- Actual finite-radius comparison, obtained by invoking scalar minimality
on the constructed pair. No sign condition on the projected length change
and no smoothness or connectedness assumption on P is used. -/
theorem finite_comparison (bd : BonnetDavid) (tip : TipFacts)
    {P : Set ℝ} {R : ℝ} {h : ℝ → ℝ} {n : ℕ} {G : GradientSpace}
    (hR : 0 ≤ R) (hn : R ≤ n) (hp : IsClosed P)
    (hout : ∀ t, t ∉ Icc (-R) R → (t ∈ P ↔ t ≤ 0))
    (hz : ∀ᵐ t, t ∉ P → √(-t) + h t = 0)
    (ht : Broken (test n h) (grad (test n h)) (loadJump h))
    (hG : ⇑G =ᵐ[volume] grad (test n h)) (hi : Integrable (interaction (test n h))) :
    0 ≤ ‖G‖ ^ 2 + (∫ z, interaction (test n h) z) + excess R P := by
  have ho : 0 < outer n := by unfold outer; positivity
  have hm : R ≤ outer n := by unfold outer; linarith
  have hbd := bd _ _ _ _ ho (trial_competitor tip hp hz ht) (trial_matches hn hout)
  unfold scalarEnergy at hbd
  rw [bulk_expansion tip hG hi] at hbd
  linarith only [hbd, signed_surface hR hm hout]

/-! ## Strong cutoff convergence in the Dirichlet norm -/

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (cutoff n) := by
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).div_const _))

theorem cutoff_compact (n : ℕ) : HasCompactSupport (cutoff n) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (outer n))
    fun _ hz => cutoff_zero (lt_of_not_ge (mt mem_box.mpr hz)).le

theorem cutoff_eventual (z : Plane) : ∀ᶠ n in atTop, cutoff n z = 1 := by
  have hev : ∀ᶠ n : ℕ in atTop, z.1^2 + z.2^2 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hev] with n hn
  apply Real.smoothTransition.one_of_one_le
  have h : (z.1^2 + z.2^2)/((n:ℝ)+1)^2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem one_partial (n : ℕ) (x y : ℝ) :
    deriv (fun t => cutoff n (t,y)) x =
      deriv Real.smoothTransition (2 - (x^2+y^2)/((n:ℝ)+1)^2) * (-(2*x/((n:ℝ)+1)^2)) := by
  have hg : HasDerivAt (fun t => 2 - (t^2+y^2)/((n:ℝ)+1)^2) (-(2*x/((n:ℝ)+1)^2)) x := by
    simpa using ((((hasDerivAt_pow 2 x).add_const (y^2)).div_const (((n:ℝ)+1)^2)).const_sub 2)
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
  exact ((hd _).hasDerivAt.comp x hg).deriv

theorem partial_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc (-6:ℝ) 2, ‖deriv Real.smoothTransition t‖ ≤ C)
    {n : ℕ} {x y : ℝ} (hx : |x| ≤ outer n) (hy : |y| ≤ outer n) :
    |deriv (fun t => cutoff n (t,y)) x| ≤ 4 * C / ((n:ℝ)+1) := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hi : 2 - (x^2+y^2)/((n:ℝ)+1)^2 ∈ Icc (-6:ℝ) 2 := by
    have he : (x^2+y^2)/((n:ℝ)+1)^2 ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [sq_abs,outer] at hx' hy'
      linarith
    exact ⟨by linarith, sub_le_self _ (by positivity)⟩
  rw [one_partial, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < ((n:ℝ)+1)^2)]
  have hb' := hb _ hi
  rw [Real.norm_eq_abs] at hb'
  calc
    _ ≤ C * (2 * outer n / ((n:ℝ)+1)^2) := by
      gcongr
    _ = _ := by unfold outer; field_simp; ring

theorem gradient_bound : ∃ C : ℝ, ∀ (n : ℕ) (z : Plane), z ∈ box (outer n) →
    ‖grad (cutoff n) z‖ ≤ C / ((n:ℝ)+1) := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)
  obtain ⟨C,hb⟩ := (isCompact_Icc (a := (-6:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC := (norm_nonneg _).trans (hb 0 ⟨by norm_num,by norm_num⟩)
  refine ⟨8*C, ?_⟩
  rintro n ⟨x,y⟩ hz
  rw [mem_box,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hz
  have hflip : (fun t => cutoff n (x,t)) = (fun t => cutoff n (t,x)) := by
    funext t
    simp only [cutoff,add_comm (x^2)]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |deriv (fun t => cutoff n (t,y)) x| + |deriv (fun t => cutoff n (x,t)) y| ≤ _
  rw [hflip]
  exact (add_le_add (partial_bound hC hb hz.1 hz.2) (partial_bound hC hb hz.2 hz.1)).trans
    (by ring_nf; exact le_rfl)

/-! ## Multiplication of a broken Sobolev field by the cutoff -/

theorem partial_x {u : Plane → ℝ} {z : Plane} (hd : DifferentiableAt ℝ u z) :
    (grad u z).re = fderiv ℝ u z (1,0) :=
  (hd.hasFDerivAt.comp_hasDerivAt z.1 ((hasDerivAt_id' z.1).prodMk
    (hasDerivAt_const z.1 z.2))).deriv

theorem partial_y {u : Plane → ℝ} {z : Plane} (hd : DifferentiableAt ℝ u z) :
    (grad u z).im = fderiv ℝ u z (0,1) :=
  (hd.hasFDerivAt.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk
    (hasDerivAt_id' z.2))).deriv

theorem grad_product {u v : Plane → ℝ} {z : Plane}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    grad (u*v) z = u z • grad v z + v z • grad u z := by
  apply Complex.ext
  · rw [partial_x (hu.mul hv),fderiv_mul hu hv,Complex.add_re,Complex.smul_re,
      Complex.smul_re,partial_x hu,partial_x hv]
    rfl
  · rw [partial_y (hu.mul hv),fderiv_mul hu hv,Complex.add_im,Complex.smul_im,
      Complex.smul_im,partial_y hu,partial_y hv]
    rfl

theorem deriv_in_direction {u : Plane → ℝ} {z : Plane}
    (hu : DifferentiableAt ℝ u z) (b : Plane) :
    fderiv ℝ u z b = b.1 * (grad u z).re + b.2 * (grad u z).im := by
  have hb : b = b.1 • ((1,0) : Plane) + b.2 • ((0,1) : Plane) := by
    ext <;> simp
  rw [partial_x hu, partial_y hu]
  conv_lhs => arg 2; rw [hb]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem grad_cutoff_continuous (n : ℕ) : Continuous (grad (cutoff n)) := by
  have hf := (cutoff_smooth n).continuous_fderiv (by simp)
  have hd := (cutoff_smooth n).differentiable (by simp)
  have he : grad (cutoff n) = Complex.equivRealProdCLM.symm ∘
      (fun z => (fderiv ℝ (cutoff n) z (1,0), fderiv ℝ (cutoff n) z (0,1))) := by
    funext z
    exact Complex.ext (partial_x (hd z)) (partial_y (hd z))
  rw [he]
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((hf.clm_apply continuous_const).prodMk (hf.clm_apply continuous_const))

theorem grad_cutoff_compact (n : ℕ) : HasCompactSupport (grad (cutoff n)) := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 (outer n))
  intro z hz
  simpa using grad_cutoff_zero (n:=n) hz 1

theorem broken_product {u : Plane → ℝ} {J : ℝ → ℝ}
    (hu : Broken u (grad u) J) (hd : ∀ᵐ z, DifferentiableAt ℝ u z) (n : ℕ) :
    Broken (cutoff n * u) (grad (cutoff n * u)) (fun t => cutoff n (t,0) * J t) := by
  have hs := cutoff_smooth n
  have hc := hs.differentiable (by simp)
  have hc' : MemLp (cutoff n) ⊤ volume := hs.continuous.memLp_of_hasCompactSupport (cutoff_compact n)
  have hg : MemLp (grad (cutoff n)) ⊤ volume :=
    (grad_cutoff_continuous n).memLp_of_hasCompactSupport (grad_cutoff_compact n)
  refine ⟨fun M => (hc'.restrict (box M)).smul (hu.squareU M), ?_, ?_⟩
  · intro M
    have he : grad (cutoff n * u) =ᵐ[volume] cutoff n • grad u + u • grad (cutoff n) := by
      filter_upwards [hd] with z hz
      exact grad_product (hc z) hz
    apply (memLp_congr_ae (ae_restrict_of_ae he)).mpr
    exact ((hc'.restrict (box M)).smul (hu.squareD M)).add
      ((hu.squareU M).smul (hg.restrict (box M)))
  · intro φ hφ hφ' b
    obtain ⟨hi,hj,hw⟩ := hu.weak (cutoff n * φ) (hs.mul hφ) hφ'.mul_left b
    have he : flux (cutoff n * u) (grad (cutoff n * u)) φ b =ᵐ[volume]
        flux u (grad u) (cutoff n * φ) b := by
      filter_upwards [hd] with z hz
      have hf := hφ.differentiable (by simp) z
      simp only [flux,grad_product (hc z) hz, fderiv_mul (hc z) hf, Pi.mul_apply,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        add_apply, smul_apply, smul_eq_mul,
        deriv_in_direction (hc z)]
      ring
    have he' : (fun t => φ (t,0) * (cutoff n (t,0) * J t)) =
        fun t => (cutoff n * φ) (t,0) * J t := by
      funext t
      rw [Pi.mul_apply]
      ring
    rw [he']
    exact ⟨hi.congr he.symm,hj,(integral_congr_ae he).trans hw⟩

theorem box_growth {M A : ℝ} {u : Plane → ℝ} (hM : 0 < M)
    (hi : IntegrableOn (fun z => u z ^ 2) (box M))
    (h : ∀ y, Integrable (fun x => u (x,y) ^ 2) ∧ (∫ x, u (x,y) ^ 2) ≤ A) :
    (∫ z in box M, u z ^ 2) ≤ (2 * A) * M := by
  have e : box M = Icc (-M) M ×ˢ Icc (-M) M := by
    ext z
    rw [mem_box,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    rfl
  rw [IntegrableOn,e,Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  rw [e,Measure.volume_eq_prod,← Measure.prod_restrict, integral_prod_symm _ hi]
  calc
    _ ≤ ∫ _y in Icc (-M) M, A := by
      apply integral_mono hi.integral_prod_right (integrableOn_const measure_Icc_lt_top.ne)
      intro y
      exact (setIntegral_le_integral (h y).1 (ae_of_all _ fun _ => sq_nonneg _)).trans (h y).2
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
      ring

def mainError (d : Plane → ℂ) (n : ℕ) (z : Plane) : ℝ :=
  ‖cutoff n z • d z - d z‖ ^ 2

theorem mainError_bound (d : Plane → ℂ) (n : ℕ) (z : Plane) :
    ‖mainError d n z‖ ≤ ‖d z‖ ^ 2 := by
  have hc : |cutoff n z - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [show 0 ≤ cutoff n z from Real.smoothTransition.nonneg _],
      by linarith [show cutoff n z ≤ 1 from Real.smoothTransition.le_one _]⟩
  have he : cutoff n z • d z - d z = (cutoff n z - 1) • d z := by
    rw [sub_smul, one_smul]
  rw [mainError,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),he,norm_smul,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hc) _

theorem mainError_integrable {d : Plane → ℂ} (hd : MemLp d 2 volume) (n : ℕ) :
    Integrable (mainError d n) := by
  have hm := ((cutoff_smooth n).continuous.aestronglyMeasurable.smul
    hd.aestronglyMeasurable).sub hd.aestronglyMeasurable
  have hm' : AEStronglyMeasurable (mainError d n) volume := by
    unfold mainError
    simp only [pow_two]
    exact hm.norm.mul hm.norm
  exact hd.norm.integrable_sq.mono' hm' (ae_of_all _ (mainError_bound d n))

theorem mainError_limit {d : Plane → ℂ} (hd : MemLp d 2 volume) :
    Tendsto (fun n => ∫ z, mainError d n z) atTop (𝓝 0) := by
  have ht : ∀ᵐ z : Plane, Tendsto (fun n => mainError d n z) atTop (𝓝 (0:ℝ)) := by
    apply ae_of_all
    intro z
    apply tendsto_const_nhds.congr'
    filter_upwards [cutoff_eventual z] with n hn
    simp [mainError,hn]
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ => 0)
    (F := mainError d) (fun z => ‖d z‖^2)
    (fun n => (mainError_integrable hd n).aestronglyMeasurable)
    hd.norm.integrable_sq (fun n => ae_of_all _ (mainError_bound d n)) ht

theorem test_memLp {n : ℕ} {h : ℝ → ℝ} {J : ℝ → ℝ} (ht : Broken (test n h) (grad (test n h)) J) :
    MemLp (grad (test n h)) 2 volume := by
  have hs : Function.support (grad (test n h)) ⊆ box (outer n) := by
    intro z hz
    by_contra he
    exact hz (test_zero h z he).2
  have hi := (memLp_indicator_iff_restrict
    (show MeasurableSet (box (outer n)) from measurableSet_closedBall).nullMeasurableSet).mpr
      (ht.squareD (outer n))
  rwa [indicator_eq_self.mpr hs] at hi

/-- The term involving ∇χₙ costs at most a constant divided by n+1.
The only growth assumption is a linear bound on local L² mass, as follows
from the horizontal L² contraction estimate for the Poisson extension. -/
theorem cutoff_cost {h : ℝ → ℝ} {C A : ℝ} {n : ℕ}
    (hd : MemLp (grad (poisson h)) 2 volume)
    (hC : ∀ z ∈ box (outer n), ‖grad (cutoff n) z‖ ≤ C / ((n:ℝ)+1))
    (hv : IntegrableOn (fun z => poisson h z ^ 2) (box (outer n)))
    (hA : (∫ z in box (outer n), poisson h z ^ 2) ≤ A * outer n)
    (hprod : ∀ᵐ z, grad (test n h) z =
      cutoff n z • grad (poisson h) z + poisson h z • grad (cutoff n) z) :
    (∫ z, ‖grad (test n h) z - grad (poisson h) z‖ ^ 2) ≤
      2 * (∫ z, mainError (grad (poisson h)) n z) + (4*C^2*A)/((n:ℝ)+1) := by
  let d := grad (poisson h)
  let q := (box (outer n)).indicator (fun z => poisson h z ^ 2)
  let L := C / ((n:ℝ)+1)
  have hq : Integrable q := hv.integrable_indicator measurableSet_closedBall
  have he : (∫ z, q z) ≤ A * outer n := by
    unfold q
    rwa [integral_indicator (show MeasurableSet (box (outer n)) from measurableSet_closedBall)]
  have h1 := (mainError_integrable hd n).const_mul 2
  have h2 := hq.const_mul (2 * L^2)
  calc
    _ ≤ ∫ z, 2 * mainError d n z + 2 * L^2 * q z := by
      apply integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (h1.add h2)
      filter_upwards [hprod] with z hz
      change ‖grad (test n h) z - d z‖ ^ 2 ≤ 2 * mainError d n z + 2 * L^2 * q z
      by_cases hm : z ∈ box (outer n)
      · have hq' : q z = poisson h z ^ 2 := indicator_of_mem hm _
        have hs : grad (test n h) z - d z =
            (cutoff n z • d z - d z) + poisson h z • grad (cutoff n) z := by
          rw [hz]; unfold d; abel
        rw [hs, hq', mainError]
        have hgrad := pow_le_pow_left₀ (norm_nonneg _) (hC z hm) 2
        have hsmul : ‖poisson h z • grad (cutoff n) z‖^2 ≤ L^2 * poisson h z^2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right hgrad (sq_nonneg _)
        apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        nlinarith [sq_nonneg (‖cutoff n z • d z - d z‖ - ‖poisson h z • grad (cutoff n) z‖)]
      · have hq' : q z = 0 := indicator_of_notMem hm _
        have hc := cutoff_zero (lt_of_not_ge (mt mem_box.mpr hm)).le
        rw [(test_zero h z hm).2,hq',mainError,hc,zero_smul]
        nlinarith [sq_nonneg ‖(0:ℂ) - d z‖]
    _ = 2 * (∫ z, mainError d n z) + 2 * L^2 * (∫ z, q z) := by
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ z, mainError d n z) + 2 * L^2 * (A * outer n) := by
      gcongr
    _ = _ := by
      unfold d L outer
      have hh : (0:ℝ) < (n:ℝ)+1 := by positivity
      field_simp
      ring

theorem cutoff_convergence {h : ℝ → ℝ} {A : ℝ} {G : GradientSpace} {Gn : ℕ → GradientSpace}
    (hG : ⇑G =ᵐ[volume] grad (poisson h)) (hGn : ∀ n, ⇑(Gn n) =ᵐ[volume] grad (test n h))
    (hv : ∀ M : ℝ, 0 < M → IntegrableOn (fun z => poisson h z ^ 2) (box M) ∧
      (∫ z in box M, poisson h z ^ 2) ≤ A * M)
    (hprod : ∀ n, ∀ᵐ z, grad (test n h) z =
      cutoff n z • grad (poisson h) z + poisson h z • grad (cutoff n) z) :
    Tendsto Gn atTop (𝓝 G) := by
  have hd := (memLp_congr_ae hG).mp (Lp.memLp G)
  obtain ⟨C,hC⟩ := gradient_bound
  have hmain := (mainError_limit hd).const_mul 2
  have htail : Tendsto (fun n : ℕ => (4*C^2*A)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hbound := hmain.add htail
  rw [mul_zero,add_zero] at hbound
  have hsq : Tendsto (fun n => ‖Gn n - G‖ ^ 2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun n => sq_nonneg _)
    intro n
    have he : ⇑(Gn n - G) =ᵐ[volume] fun z => grad (test n h) z - grad (poisson h) z := by
      filter_upwards [Lp.coeFn_sub (Gn n) G, hG, hGn n] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    obtain ⟨hi,hj⟩ := hv (outer n) (by unfold outer; positivity)
    exact (integral_sq_of_gradient he).symm.le.trans (cutoff_cost hd (hC n) hi hj (hprod n))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt

/-- Inputs for the *uncut* Poisson extension only. They express the standard
odd trace, a.e. classical differentiability, finite Dirichlet energy with
the trace normalization, and horizontal L² contraction of the Poisson kernel.
The factor b² arises because the trace of our upper extension is b h. -/
def PoissonFacts : Prop :=
  ∀ (R : ℝ) (h : ℝ → ℝ), 0 ≤ R → TraceData R h →
    Broken (poisson h) (grad (poisson h)) (loadJump h) ∧
    (∀ᵐ z, DifferentiableAt ℝ (poisson h) z) ∧
    MemLp (grad (poisson h)) 2 volume ∧
    (∫ z, ‖grad (poisson h) z‖ ^ 2) = 2 * amplitude ^ 2 * halfEnergy h ∧
    ∀ y, Integrable (fun x => poisson h (x,y) ^ 2) ∧
      (∫ x, poisson h (x,y) ^ 2) ≤ amplitude ^ 2 * ∫ t, h t ^ 2

theorem poisson_cutoffs (p : PoissonFacts) : PoissonCutoffData := by
  intro R h hR hd
  obtain ⟨hu,hder,hgrad,henergy,hcontract⟩ := p R h hR hd
  have hb := broken_product hu hder
  have hgrad' : ∀ n, MemLp (grad (test n h)) 2 volume :=
    fun n => test_memLp (hb n)
  refine ⟨hgrad.toLp _,fun n => (hgrad' n).toLp _,hgrad.coeFn_toLp,
    fun n => (hgrad' n).coeFn_toLp, ?_,
    (integral_sq_of_gradient hgrad.coeFn_toLp).symm.trans henergy,hb⟩
  apply cutoff_convergence (A := 2 * (amplitude ^ 2 * ∫ t, h t ^ 2)) (h := h)
    hgrad.coeFn_toLp (fun n => (hgrad' n).coeFn_toLp)
  · intro M hM
    have hi := (hu.squareU M).integrable_sq
    exact ⟨hi,box_growth hM hi hcontract⟩
  · intro n
    filter_upwards [hder] with z hz
    exact grad_product ((cutoff_smooth n).differentiable (by simp) z) hz

theorem cutoffs_of_classical (bd : BonnetDavid) (tip : TipFacts)
    (green : GreenFormula) (poissonFacts : PoissonFacts) : CutoffInput cutoff := by
  intro R P h hR hp hout hd hz
  obtain ⟨G,Gn,hG,hGn,hlim,hsq,hbroken⟩ := poisson_cutoffs poissonFacts R h hR hd
  refine ⟨G,Gn,hG,hGn,hlim,hsq,?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, R ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)
  filter_upwards [hev] with n hn
  have ht := full_jump hn hd (hbroken n)
  obtain ⟨hi,he⟩ := mixed_integral tip green hd ht
  exact ⟨hi,he,finite_comparison bd tip hR hn hp hout hz ht (hGn n) hi⟩

theorem scalar_of_classical (bd : BonnetDavid) (tip : TipFacts)
    (green : GreenFormula) (poissonFacts : PoissonFacts) : ScalarEstimate :=
  scalar_of_cutoffs (cutoffs_of_classical bd tip green poissonFacts)

end Griffith.ScalarBridge
