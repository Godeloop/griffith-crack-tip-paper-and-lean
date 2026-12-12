module
public import Griffith.ScalarLimit
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Planar statement and reduction to the integral estimates

Both position and displacement use the Euclidean plane ℂ over ℝ. The two columns
of the weak gradient are part of the data, so values on a slit never enter the
Sobolev test condition. Neither the planar statement nor the analytic inputs
are introduced as axioms.
-/

@[expose] public noncomputable section
open MeasureTheory Set Real
open scoped Classical ContDiff
namespace Griffith.Planar

def length : Measure ℂ := Measure.hausdorffMeasure 1

structure Pair where
  crack : Set ℂ
  u : ℂ → ℂ
  dx : ℂ → ℂ
  dy : ℂ → ℂ

/-- Local square integrability on the open complement of a closed set. -/
def localSquare (K : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ A : Set ℂ, IsCompact A → A ⊆ Kᶜ → MemLp f 2 (volume.restrict A)

/-- Componentwise distributional differentiation, encoded in one complex integral. -/
def weak (K : Set ℂ) (u d : ℂ → ℂ) (b : ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Kᶜ →
    (∫ x in Kᶜ, (fderiv ℝ φ x b) • u x) = -(∫ x in Kᶜ, φ x • d x)

structure Sym where
  xx : ℝ
  xy : ℝ
  yy : ℝ

def strain (v : Pair) (x : ℂ) : Sym :=
  if x ∈ v.crack then ⟨0,0,0⟩ else
    ⟨(v.dx x).re, ((v.dx x).im + (v.dy x).re)/2, (v.dy x).im⟩

def W (l μ : ℝ) (s : Sym) : ℝ :=
  2*μ*(s.xx^2 + 2*s.xy^2 + s.yy^2) + l*(s.xx + s.yy)^2

def mix (l μ : ℝ) (s d : Sym) : ℝ :=
  4*μ*(s.xx*d.xx + 2*s.xy*d.xy + s.yy*d.yy) + 2*l*(s.xx+s.yy)*(d.xx+d.yy)

def diff (s t : Sym) : Sym := ⟨s.xx - t.xx, s.xy - t.xy, s.yy - t.yy⟩

theorem expand (l μ : ℝ) (s t : Sym) :
    W l μ s - W l μ t = W l μ (diff s t) + mix l μ t (diff s t) := by
  unfold W mix diff
  ring

def stored (l μ : ℝ) (v : Pair) (x : ℂ) : ℝ := W l μ (strain v x)

def energy (l μ : ℝ) (v : Pair) (B : Set ℂ) : ℝ :=
  (∫ x in B, stored l μ v x) + length.real (v.crack ∩ B)

/-- Real-valued energies are used only on sets with finite integrals and lengths. -/
structure Admissible (l μ : ℝ) (v : Pair) : Prop where
  closed : IsClosed v.crack
  squareU : localSquare v.crack v.u
  squareX : localSquare v.crack v.dx
  squareY : localSquare v.crack v.dy
  weakX : weak v.crack v.u v.dx 1
  weakY : weak v.crack v.u v.dy Complex.I
  finite : ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
    IntegrableOn (stored l μ v) B ∧ length (v.crack ∩ B) ≠ ⊤

def slit : Set ℂ := {z | z.im = 0 ∧ z.re ≤ 0}

def tipU (l μ : ℝ) (z : ℂ) : ℂ :=
  let t := z.arg
  let k := (l+3*μ)/(l+μ)
  let a := √(modulus l μ) / (4*μ*√π) * √‖z‖ * (k - cos t)
  ⟨a * cos (t/2), a * sin (t/2)⟩

def tip (l μ : ℝ) : Pair :=
  ⟨slit, tipU l μ, fun z => fderiv ℝ (tipU l μ) z 1,
    fun z => fderiv ℝ (tipU l μ) z Complex.I⟩

def Matches (v u : Pair) (B : Set ℂ) : Prop :=
  ∃ A : Set ℂ, IsCompact A ∧ A ⊆ B ∧ v.crack \ A = u.crack \ A ∧
    v.u =ᵐ[volume.restrict Aᶜ] u.u

/-- The target proposition includes admissibility of the explicit reference pair.
It contains no assumptions on Fourier transforms, projections or scalar comparisons. -/
def GlobalMinimality (l μ : ℝ) : Prop :=
  Admissible l μ (tip l μ) ∧
  ∀ (v : Pair) (B : Set ℂ), IsOpen B → Bornology.IsBounded B →
    Admissible l μ v → Matches v (tip l μ) B →
    energy l μ (tip l μ) B ≤ energy l μ v B

def Conjecture : Prop := ∀ l μ : ℝ, 0 < μ → 0 < l + μ → GlobalMinimality l μ

/-- Rigidity up to zero-length additions, included as a separate proof goal. -/
def Rigidity (l μ : ℝ) : Prop :=
  ∀ (v : Pair) (B : Set ℂ), IsOpen B → Bornology.IsBounded B →
    Admissible l μ v → Matches v (tip l μ) B →
    energy l μ (tip l μ) B = energy l μ v B →
    v.u =ᵐ[volume] tipU l μ ∧ slit ⊆ v.crack ∧ length (v.crack \ slit) = 0

/-! The data below are fixed by the pair, except for the enclosing ball and
the geometric decomposition. Length and mixed energy are computed independently. -/

def delta (v u : Pair) (x : ℂ) : Sym := diff (strain v x) (strain u x)
def project (a : ℝ) (x : ℂ) : ℝ := cos a * x.re + sin a * x.im
def diskPart (v : Pair) (R : ℝ) : Set ℂ := v.crack ∩ Metric.closedBall 0 R
def projections (v : Pair) (R a : ℝ) : Set ℝ := project a '' diskPart v R


theorem project_bound (x : ℂ) (a : ℝ) : |project a x| ≤ ‖x‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg x)
  rw [Complex.sq_norm, Complex.normSq_apply]
  unfold project
  have h : (cos a*x.re + sin a*x.im)^2 + (sin a*x.re - cos a*x.im)^2 =
      x.re*x.re+x.im*x.im := by
    linear_combination (x.re*x.re+x.im*x.im) * Real.cos_sq_add_sin_sq a
  linarith only [h, sq_nonneg (sin a*x.re - cos a*x.im)]

theorem projections_compact {v : Pair} (hv : IsClosed v.crack) (R a : ℝ) :
    IsCompact (projections v R a) := by
  have hc : Continuous (project a) := by
    unfold project
    exact (continuous_const.mul Complex.continuous_re).add
      (continuous_const.mul Complex.continuous_im)
  exact ((isCompact_closedBall (0 : ℂ) R).inter_left hv).image hc

theorem projections_inside (v : Pair) (R a : ℝ) : projections v R a ⊆ Icc (-R) R := by
  rintro _ ⟨x,⟨_,hx⟩,rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  exact abs_le.mp ((project_bound x a).trans hx)

/-- Exact projection of the entire crack, with the exterior ray included.
The open ball in the containment hypothesis ensures that the endpoint is kept. -/
theorem project_crack {v : Pair} {l μ R a : ℝ} {B : Set ℂ}
    (hm : Matches v (tip l μ) B) (hb : B ⊆ Metric.ball 0 R)
    (hr : 0 ≤ R) (ha : 0 < cos a) :
    project a '' v.crack = silhouette R (cos a) (projections v R a) := by
  obtain ⟨A, _, hA, he, _⟩ := hm
  have ext (x : ℂ) (hx : R ≤ ‖x‖) : x ∈ v.crack ↔ x ∈ slit := by
    have hn : x ∉ A := by
      intro h
      have hm' := hb (hA h)
      rw [Metric.mem_ball, dist_zero_right] at hm'
      exact (not_lt.mpr hx) hm'
    have he' : x ∈ v.crack \ A ↔ x ∈ slit \ A := by rw [he]; rfl
    simpa [hn] using he'
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h : ‖x‖ ≤ R
    · exact Or.inr ⟨x, ⟨hx, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
    have hn := (not_le.mp h).le
    obtain ⟨hi,hr'⟩ := (ext x hn).mp hx
    have heq : (↑x.re : ℂ) = x := by apply Complex.ext <;> simp [hi]
    have hnorm : ‖x‖ = -x.re := by
      calc
        ‖x‖ = ‖(↑x.re : ℂ)‖ := congrArg norm heq.symm
        _ = -x.re := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hr']
    rw [hnorm] at hn
    left
    change project a x ≤ -(R * cos a)
    unfold project
    rw [hi, mul_zero, add_zero]
    nlinarith [mul_le_mul_of_nonneg_left hn ha.le]
  · rintro (ht|⟨x,hx,rfl⟩)
    · change t ≤ -(R * cos a) at ht
      have hu : t / cos a ≤ -R := (div_le_iff₀ ha).mpr (by linarith)
      have hz : t / cos a ≤ 0 := by linarith
      have hn : R ≤ ‖(↑(t / cos a) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hz]
        linarith
      refine ⟨↑(t / cos a), (ext _ hn).mpr ⟨rfl,hz⟩, ?_⟩
      simp only [project, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
      field_simp
    · exact ⟨x,hx.1,rfl⟩

def coords (a t s : ℝ) : ℂ := ⟨t*cos a - s*sin a, t*sin a + s*cos a⟩

def pp (a : ℝ) (d : Sym) : ℝ :=
  cos a^2*d.xx + 2*cos a*sin a*d.xy + sin a^2*d.yy
def pq (a : ℝ) (d : Sym) : ℝ :=
  cos a*sin a*(d.yy-d.xx) + (cos a^2-sin a^2)*d.xy
def qq (a : ℝ) (d : Sym) : ℝ :=
  sin a^2*d.xx - 2*cos a*sin a*d.xy + cos a^2*d.yy

def lines (D : ℂ → Sym) (a t : ℝ) : ℝ :=
  ∫ s : ℝ, qq a (D (coords a t s))

def transform (e : ℝ → Sym → ℝ) (D : ℂ → Sym) (z : ℝ × ℝ) : ℂ :=
  ∫ x : ℂ, Complex.exp (-Complex.I * ↑(z.2 * project z.1 x)) * ↑(e z.1 (D x))

def modes (D : ℂ → Sym) : Modes := ⟨transform pp D, transform pq D, transform qq D⟩

def quadratic (l μ : ℝ) (v u : Pair) (B : Set ℂ) : ℝ :=
  ∫ x in B, W l μ (delta v u x)

def interactionTerm (l μ : ℝ) (v u : Pair) (B : Set ℂ) : ℝ :=
  ∫ x in B, mix l μ (strain u x) (delta v u x)

theorem expand_integral {l μ : ℝ} {v u : Pair} {B : Set ℂ}
    (hv : IntegrableOn (stored l μ v) B)
    (hu : IntegrableOn (stored l μ u) B)
    (hq : IntegrableOn (fun x => W l μ (delta v u x)) B) :
    energy l μ v B - energy l μ u B =
    quadratic l μ v u B + interactionTerm l μ v u B +
      (length.real (v.crack ∩ B) - length.real (u.crack ∩ B)) := by
  have h : (fun x => mix l μ (strain u x) (delta v u x)) =
      (fun x => stored l μ v x - stored l μ u x - W l μ (delta v u x)) := by
    funext x
    unfold stored delta
    rw [expand]
    ring
  unfold energy quadratic interactionTerm
  have hh : IntegrableOn (fun x => stored l μ v x - stored l μ u x) B := hv.sub hu
  rw [h, integral_sub hh hq, integral_sub hv hu]
  ring

/-- The missing geometric and analytic results, specialized to the *actual*
projections, line transforms, energies, and Fourier modes above. T represents
the rectifiable part of the competitor in the disk, τ its tangent angle. -/
structure Reduction (l μ : ℝ) (v : Pair) (B : Set ℂ) (R : ℝ)
    (T : Set ℂ) (τ : ℂ → ℝ) : Prop where
  encloses : B ⊆ Metric.ball 0 R
  part : T ⊆ diskPart v R
  finite : IsFiniteMeasure (length.restrict T)
  integrable : IntegrableOn (fun x => W l μ (delta v (tip l μ) x)) B
  surface : length.real (v.crack ∩ B) - length.real (slit ∩ B) =
      length.real T + length.real (diskPart v R \ T) - R
  radius : 0 ≤ R
  tangent : Measurable τ
  spectral : SpectralData l μ (quadratic l μ v (tip l μ) B)
    (modes (delta v (tip l μ))) (lines (delta v (tip l μ)))
  projection : ∀ᵐ a ∂angles, volume.real (projections v R a) ≤ projected (length.restrict T) τ a
  trace : ∀ᵐ a ∂angles, TraceData R (lines (delta v (tip l μ)) a)
  slicing : ∀ᵐ a ∂angles, ∀ᵐ t, t ∉ project a '' v.crack →
    lines (delta v (tip l μ)) a t = cos a * (opening (modulus l μ) * √(-t / cos a))
  mixed_integrable : Integrable
    (fun a => √(cos a) * pairing (lines (delta v (tip l μ)) a)) angles
  mixed : interactionTerm l μ v (tip l μ) B = 4 * stressCoeff (modulus l μ) / π *
    ∫ a, √(cos a) * pairing (lines (delta v (tip l μ)) a) ∂angles

theorem Reduction.toModeData {v : Pair} {l μ R : ℝ} {B T : Set ℂ} {τ : ℂ → ℝ}
    (d : Reduction l μ v B R T τ) (hc : IsClosed v.crack)
    (hm : Matches v (tip l μ) B) :
    ModeData (length.restrict T) τ (projections v R) (lines (delta v (tip l μ)))
      l μ R (quadratic l μ v (tip l μ) B) (interactionTerm l μ v (tip l μ) B)
      (length.real (diskPart v R \ T)) (modes (delta v (tip l μ))) := by
  refine ⟨d.spectral, d.radius, measureReal_nonneg, d.tangent, ?_, d.mixed_integrable, d.mixed⟩
  filter_upwards [ae_cos_pos, d.projection, d.trace, d.slicing] with a ha hp ht hl
  rw [project_crack hm d.encloses d.radius ha] at hl
  exact ⟨projections_compact hc R a, projections_inside v R a, hp, ht, hl⟩

theorem energy_change {l μ R : ℝ} {v : Pair} {B T : Set ℂ} {τ : ℂ → ℝ}
    (hu : Admissible l μ (tip l μ)) (hv : Admissible l μ v)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (d : Reduction l μ v B R T τ) :
    energy l μ v B - energy l μ (tip l μ) B =
    energyChange (length.restrict T) R (quadratic l μ v (tip l μ) B)
      (interactionTerm l μ v (tip l μ) B) (length.real (diskPart v R \ T)) := by
  rw [expand_integral (hv.finite B ho hb).1 (hu.finite B ho hb).1 d.integrable,
    energyChange, measureReal_restrict_apply_univ]
  exact congrArg (fun r => quadratic l μ v (tip l μ) B +
    interactionTerm l μ v (tip l μ) B + r) d.surface

/-- Theorem 1.2 under the explicit scalar, analytic, and geometric inputs. -/
theorem quantitative_pair {l μ R : ℝ} {v : Pair} {B T : Set ℂ} {τ : ℂ → ℝ}
    (hs : ScalarEstimate) (hu : Admissible l μ (tip l μ)) (hv : Admissible l μ v)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hm : Matches v (tip l μ) B)
    (d : Reduction l μ v B R T τ) :
    remainder (modulus l μ) (quadratic l μ v (tip l μ) B) (lines (delta v (tip l μ))) +
      length.real (diskPart v R \ T) + (∫ x in T, 1 - weight (τ x) ∂length) ≤
      energy l μ v B - energy l μ (tip l μ) B := by
  let _ := d.finite
  rw [energy_change hu hv ho hb d]
  exact quantitative_comparison hs (d.toModeData hv.closed hm).comparison

/-- Necessary conditions before the unique-continuation argument of Section 5.2. -/
theorem necessary_of_equality {l μ R : ℝ} {v : Pair} {B T : Set ℂ} {τ : ℂ → ℝ}
    (hs : ScalarEstimate) (hu : Admissible l μ (tip l μ)) (hv : Admissible l μ v)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hm : Matches v (tip l μ) B)
    (d : Reduction l μ v B R T τ)
    (he : energy l μ v B = energy l μ (tip l μ) B) :
    let m := modes (delta v (tip l μ))
    length.real (diskPart v R \ T) = 0 ∧ (∀ᵐ x ∂length.restrict T, |cos (τ x)| = 1) ∧
    (∀ᵐ z ∂freq, m.pq z = 0 ∧ normalTraction l μ (m.pp z) (m.qq z) = 0) := by
  let _ := d.finite
  apply (comparison_from_modes hs (d.toModeData hv.closed hm)).2
  rw [← energy_change hu hv ho hb d, he, sub_self]

/-- The two analytic inputs are still needed even for this single pair. -/
theorem compare_pair {l μ R : ℝ} {v : Pair} {B T : Set ℂ} {τ : ℂ → ℝ}
    (hs : ScalarEstimate) (hu : Admissible l μ (tip l μ)) (hv : Admissible l μ v)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hm : Matches v (tip l μ) B)
    (d : Reduction l μ v B R T τ) :
    energy l μ (tip l μ) B ≤ energy l μ v B := by
  let _ := d.finite
  apply sub_nonneg.mp
  rw [energy_change hu hv ho hb d]
  exact (comparison_from_modes hs (d.toModeData hv.closed hm)).1

def AnalyticInput (l μ : ℝ) : Prop :=
  ∀ (v : Pair) (B : Set ℂ), IsOpen B → Bornology.IsBounded B →
    Admissible l μ v → Matches v (tip l μ) B →
    ∃ R T τ, Reduction l μ v B R T τ

theorem minimality_of_inputs {l μ : ℝ} (hs : ScalarEstimate)
    (hu : Admissible l μ (tip l μ)) (hd : AnalyticInput l μ) :
    GlobalMinimality l μ := by
  refine ⟨hu, ?_⟩
  intro v B ho hb hv hm
  obtain ⟨_,_,_,d⟩ := hd v B ho hb hv hm
  exact compare_pair hs hu hv ho hb hm d

theorem conjecture_of_inputs
    (hs : ScalarEstimate)
    (hu : ∀ l μ : ℝ, 0 < μ → 0 < l + μ → Admissible l μ (tip l μ))
    (hd : ∀ l μ : ℝ, 0 < μ → 0 < l + μ → AnalyticInput l μ) :
    Conjecture := by
  intro l μ hm hl
  exact minimality_of_inputs hs (hu l μ hm hl) (hd l μ hm hl)

end Griffith.Planar
