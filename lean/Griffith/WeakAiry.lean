module
public import Griffith.TipCalculus

/-! Weak differentiation of the Airy representation.
Weak derivatives are tested against all smooth compactly supported functions.
The formulas comparing them to classical ones are used off the closed slit.
-/
@[expose] public noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped Classical ContDiff
namespace Griffith.Planar

def Test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → ℝ) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

def W2line (f g : ℝ → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : ℝ → ℝ, Test φ → (∫ t, f t * deriv (deriv φ) t) = ∫ t, g t * φ t

def W2 (i j : Bool) (f g : ℂ → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : ℂ → ℝ, Test φ → (∫ x, f x * part i (part j φ) x) = ∫ x, g x * φ x

def localFamily (f : ℝ → ℂ → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧ ∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ᵐ a ∂angles,
    (∫ x in Metric.ball (0:ℂ) R, |f a x|) ≤ M

/-- Intermediate distribution lemmas for the Airy calculation. The top-level
theorem supplies these from the separate analysis modules. -/
structure WeakRules : Prop where
  smoothThree : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → ContDiffOn ℝ 1 (threeHalf g) slitᶜ
  power : W2line (fun t => (√t)^3) (fun t => 3/4*(√t)⁻¹)
  pullback : ∀ (f g : ℝ → ℝ), W2line f g → ∀ (a : ℝ) (i j : Bool) (b : ℝ),
    W2 i j (fun x => b * f (project a x))
      (fun x => b * (unit i a * unit j a * g (project a x)))
  chord : ∀ f : ℝ → ℝ, LocallyIntegrable f volume → ∀ (a b R : ℝ), 0 < R →
    (∫ x in Metric.ball (0:ℂ) R, |b * f (project a x)|) ≤
      |b| * (2*R * ∫ t in Icc (-R) R, |f t|)
  average : ∀ (i j : Bool) (f g : ℝ → ℂ → ℝ), localFamily f → localFamily g →
    (∀ᵐ a ∂angles, W2 i j (f a) (g a)) →
    (∀ᵐ x, Integrable (fun a => g a x) angles) ∧
    W2 i j (fun x => ∫ a, f a x ∂angles) (fun x => ∫ a, g a x ∂angles)
  identify : ∀ (i j : Bool) (f g h : ℂ → ℝ) (S : Set ℂ) (k : ℝ), IsOpen S →
    W2 i j (fun x => k * f x) g → ContDiffOn ℝ 1 f S → ContDiffOn ℝ 1 h S →
    (∀ x ∈ S, part i f x = h x) → ∀ᵐ x, x ∈ S → g x = k * part j h x

def ker (a : ℝ) (x : ℂ) : ℝ := √(cos a) / √(project a x)
def component (i j : Bool) (a : ℝ) (x : ℂ) := ker a x * (unit i a * unit j a)
def source (a : ℝ) (x : ℂ) : ℝ := √(cos a)*(√(project a x))^3

theorem slit_closed : IsClosed slit := by
  exact (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re continuous_const)

theorem source_integral (x : ℂ) :
    (∫ a, source a x ∂angles) = π/2 * threeHalf pot x := by
  have hp (a : ℝ) : ‖x‖ * cos (x.arg-a) = project a x := by
    rw [cos_sub, mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg,
      Complex.norm_mul_sin_arg]
    unfold project
    ring
  have hc (y : ℝ) : (√y)^3 = √y * y := by
    rcases le_total 0 y with h | h
    · rw [pow_succ, sq_sqrt h, mul_comm]
    · rw [sqrt_eq_zero_of_nonpos h]; norm_num
  have hh := airy_potential ‖x‖ x.arg (norm_nonneg _)
    ⟨(Complex.neg_pi_lt_arg x).le, Complex.arg_le_pi x⟩
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo] at hh
  simp_rw [hp, mul_assoc] at hh
  unfold angles source threeHalf pot
  simp_rw [hc, mul_assoc]
  exact hh

theorem unit_bound (i : Bool) (a : ℝ) : |unit i a| ≤ 1 := by
  cases i
  · exact abs_cos_le_one a
  · exact abs_sin_le_one a

theorem kernel_weight (a : ℝ) : |√(cos a)| ≤ 1 := by
  rw [abs_of_nonneg (sqrt_nonneg _)]
  exact (sqrt_le_iff.mpr ⟨by norm_num, by simpa using cos_le_one a⟩)

theorem project_meas : Measurable (fun z : ℝ × ℂ => project z.1 z.2) := by
  unfold project
  fun_prop

theorem component_family (w : WeakRules) (i j : Bool) :
    localFamily (fun a x => (3/4) * component i j a x) := by
  have hf := w.power.2.1
  constructor
  · unfold Function.uncurry component ker unit project
    cases i <;> cases j <;> simp <;> fun_prop
  intro R hr
  refine ⟨2*R * ∫ t in Icc (-R) R, |3/4*(√t)⁻¹|, ?_⟩
  filter_upwards with a
  let b := √(cos a) * (unit i a * unit j a)
  have hb : |b| ≤ 1 := by
    simp only [b, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (kernel_weight a)).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (unit_bound i a)).trans (unit_bound j a))
  have he : (fun x => (3:ℝ)/4 * component i j a x) =
      (fun x => b * (3/4*(√(project a x))⁻¹)) := by
    funext x
    unfold b component ker
    ring
  simp_rw [congrFun he]
  apply (w.chord _ hf a b R hr).trans
  exact mul_le_of_le_one_left (by positivity) hb

theorem source_family (w : WeakRules) : localFamily source := by
  have hf := w.power.1
  constructor
  · unfold Function.uncurry source project
    fun_prop
  intro R hr
  refine ⟨2*R * ∫ t in Icc (-R) R, |(√t)^3|, ?_⟩
  filter_upwards with a
  exact (w.chord _ hf a (√(cos a)) R hr).trans
    (mul_le_of_le_one_left (by positivity) (kernel_weight a))

theorem weak_airy (w : WeakRules) (i j : Bool) :
    (∀ᵐ x, Integrable (fun a => (3/4) * component i j a x) angles) ∧
    W2 i j (fun x => π/2 * threeHalf pot x)
      (fun x => ∫ a, (3/4) * component i j a x ∂angles) := by
  have hf := w.power
  simp_rw [← source_integral]
  apply w.average i j _ _ (source_family w) (component_family w i j)
  filter_upwards with a
  have e : (fun x => (3:ℝ)/4 * component i j a x) =
      (fun x => √(cos a) * (unit i a * unit j a * (3/4*(√(project a x))⁻¹))) := by
    funext x
    unfold component ker
    ring
  rw [e]
  exact w.pullback _ _ hf a i j _

theorem component_ae (cal : PolarRules) (w : WeakRules) (i j : Bool) :
    ∀ᵐ x, x ∉ slit →
    Integrable (fun a => component i j a x) angles ∧
    (∫ a, component i j a x ∂angles) = (2*π/3) * H j i x := by
  obtain ⟨hi, hw⟩ := weak_airy w i j
  have hp : ContDiff ℝ 1 pot := by unfold pot; fun_prop
  have hg : ContDiff ℝ 1 (gradPot i) := by
    unfold gradPot unit
    cases i <;> simp <;> fun_prop
  have he := w.identify i j (threeHalf pot) _ (half (gradPot i)) slitᶜ (π/2)
    slit_closed.isOpen_compl hw (w.smoothThree pot hp) (cal.smooth _ hg)
    (fun x hx => by rw [cal.second _ hp _ x hx, gradient_pot])
  filter_upwards [hi,he] with x hx he' h
  have h' := he' h
  rw [integral_const_mul, cal.first _ hg _ x h] at h'
  constructor
  · simpa only [← mul_assoc, show (4:ℝ)/3*(3/4) = 1 by norm_num, one_mul] using
      hx.const_mul ((4:ℝ)/3)
  · unfold H
    linarith only [h']

/-- All directions contract with the same symmetric test matrix d. -/
theorem contractions (cal : PolarRules) (w : WeakRules) :
    ∀ᵐ x, x ∉ slit → ∀ d : Sym,
    Integrable (fun a => ker a x * qq a d) angles ∧
    (∫ a, ker a x * qq a d ∂angles) =
      (2*π/3)*(H true true x*d.xx - 2*H true false x*d.xy + H false false x*d.yy) := by
  filter_upwards [component_ae cal w true true,component_ae cal w false true,
    component_ae cal w false false] with x ht hm hf hx d
  obtain ⟨it,et⟩ := ht hx
  obtain ⟨im,em⟩ := hm hx
  obtain ⟨if',ef⟩ := hf hx
  have e : (fun a => ker a x * qq a d) =
      (fun a => component true true a x * d.xx - component false true a x * (2*d.xy) +
        component false false a x * d.yy) := by
    funext a
    simp [component,unit,qq]
    ring
  rw [e]
  have h₁ := it.mul_const d.xx
  have h₂ := im.mul_const (2*d.xy)
  have h₃ := if'.mul_const d.yy
  have hs : Integrable (fun a => component true true a x * d.xx -
      component false true a x * (2*d.xy)) angles := h₁.sub h₂
  refine ⟨hs.add h₃,?_⟩
  rw [integral_add hs h₃, integral_sub h₁ h₂, integral_mul_const, integral_mul_const,
    integral_mul_const, et, em, ef]
  ring

theorem kernel_mass (cal : PolarRules) (w : WeakRules) :
    ∀ᵐ x, x ∉ slit → Integrable (fun a => ker a x) angles ∧
    (∫ a, ker a x ∂angles) = π * cos (x.arg/2) / √‖x‖ := by
  filter_upwards [contractions cal w] with x hx h
  have hu (a : ℝ) : qq a ⟨1,0,1⟩ = 1 := by
    simp [qq]
  have e := hx h ⟨1,0,1⟩
  simp only [hu, mul_one, mul_zero, sub_zero, add_comm (H true true x), h_trace] at e
  exact ⟨e.1,e.2.trans (by ring)⟩

/-- Stress representation in duality with every symmetric tensor, pointwise a.e. -/
theorem stress_kernel (cal : PolarRules) (w : WeakRules) {l μ : ℝ}
    (hm : 0 < μ) (hl : 0 < l+μ) :
    ∀ᵐ x, x ∉ slit → ∀ d : Sym, mix l μ (strain (tip l μ) x) d =
      4 * stressCoeff (modulus l μ) / π * ∫ a, ker a x * qq a d ∂angles := by
  filter_upwards [contractions cal w] with x hx h d
  rw [airy_mix cal hm hl x h, (hx h d).2]
  field_simp

end Griffith.Planar
