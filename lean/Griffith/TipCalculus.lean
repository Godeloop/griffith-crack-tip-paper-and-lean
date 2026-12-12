module
public import Griffith.Planar
public import Griffith.Ridge

@[expose] public noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped Classical ContDiff
namespace Griffith.Planar

/-- Coordinate zero is the real direction and coordinate one the imaginary one. -/
def ax (i : Bool) : ℂ := if i then Complex.I else 1
def unit (i : Bool) (t : ℝ) := if i then sin t else cos t
def rot (i : Bool) (t : ℝ) := if i then cos t else -sin t
def symbol (i : Bool) (x : ℂ) := if i then x.im else x.re
def half (g : ℝ → ℝ) (x : ℂ) := √‖x‖ * g x.arg
def threeHalf (g : ℝ → ℝ) (x : ℂ) := ‖x‖ * √‖x‖ * g x.arg
def part (i : Bool) (f : ℂ → ℝ) (x : ℂ) := fderiv ℝ f x (ax i)
def polarD (k : ℝ) (i : Bool) (g : ℝ → ℝ) (t : ℝ) :=
  k * unit i t * g t + rot i t * deriv g t

/-- Polar chain rule for arbitrary smooth angular profiles, on the branch of arg.
These formulas encode the ordinary polar coordinate change for first derivatives. -/
structure PolarRules : Prop where
  first : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → ∀ (i : Bool) (x : ℂ), x ∉ slit →
    part i (half g) x = polarD (1/2) i g x.arg / √‖x‖
  second : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → ∀ (i : Bool) (x : ℂ), x ∉ slit →
    part i (threeHalf g) x = half (polarD (3/2) i g) x
  smooth : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → ContDiffOn ℝ 1 (half g) slitᶜ
  vector : ∀ (g h : ℝ → ℝ), ContDiff ℝ 1 g → ContDiff ℝ 1 h →
    ∀ (i j : Bool) (x : ℂ), x ∉ slit →
    symbol j (fderiv ℝ (fun y => (⟨half g y, half h y⟩ : ℂ)) x (ax i)) =
      part i (half (if j then h else g)) x

def profile (l μ : ℝ) (j : Bool) (t : ℝ) :=
  stressCoeff (modulus l μ) / (2*μ) * ((l+3*μ)/(l+μ) - cos t) * unit j (t/2)
def pot (t : ℝ) := cos (t/2)^3
def gradPot (j : Bool) (t : ℝ) := 3/2 * cos (t/2)^2 * unit j (t/2)
def H (i j : Bool) (x : ℂ) : ℝ := polarD (1/2) i (gradPot j) x.arg / √‖x‖

theorem profile_smooth (l μ : ℝ) (j : Bool) : ContDiff ℝ 1 (profile l μ j) := by
  unfold profile unit
  cases j <;> simp <;> fun_prop

theorem tip_eq (l μ : ℝ) :
    tipU l μ = fun x => ⟨half (profile l μ false) x, half (profile l μ true) x⟩ := by
  funext x
  apply Complex.ext <;> simp [tipU, half, profile, unit, stressCoeff] <;> ring

theorem gradient_pot (i : Bool) : polarD (3/2) i pot = gradPot i := by
  funext t
  have ht := (hasDerivAt_id' t).div_const 2
  have hd : deriv pot t = 3 * cos (t/2)^2 * (-sin (t/2)*(1/2)) := by
    unfold pot
    exact (ht.cos.pow 3).deriv.trans (by norm_num)
  have ec : cos t = 2*cos (t/2)^2-1 := by
    simpa only [show 2*(t/2) = t by ring] using Real.cos_two_mul (t/2)
  have es : sin t = 2*sin (t/2)*cos (t/2) := by
    simpa only [show 2*(t/2) = t by ring] using Real.sin_two_mul (t/2)
  cases i <;> simp [polarD, hd, gradPot, unit, rot, pot, ec, es]
  · linear_combination 3 * cos (t/2)^3 * Real.cos_sq_add_sin_sq (t/2)
  · ring

theorem modDeriv (i : Bool) (t : ℝ) :
    HasDerivAt (fun y => unit i (y/2)) (rot i (t/2) / 2) t := by
  have ht := (hasDerivAt_id' t).div_const 2
  cases i
  · simpa [unit, rot, div_eq_mul_inv] using ht.cos
  · simpa [unit, rot, div_eq_mul_inv] using ht.sin

theorem dProfile (l μ : ℝ) (j : Bool) (t : ℝ) :
    deriv (profile l μ j) t = stressCoeff (modulus l μ) / (2*μ) *
    (sin t * unit j (t/2) + ((l+3*μ)/(l+μ)-cos t) * (rot j (t/2)/2)) := by
  have h := (((hasDerivAt_cos t).const_sub ((l+3*μ)/(l+μ))).const_mul
    (stressCoeff (modulus l μ) / (2*μ))).mul (modDeriv j t)
  exact h.deriv.trans (by ring)

theorem dGradPot (j : Bool) (t : ℝ) :
    deriv (gradPot j) t = 3/2 * (-cos (t/2)*sin (t/2)*unit j (t/2)
      + cos (t/2)^2 * (rot j (t/2)/2)) := by
  have h := ((((hasDerivAt_id' t).div_const 2).cos.pow 2).const_mul
    (3/2 : ℝ)).mul (modDeriv j t)
  exact h.deriv.trans (by norm_num; ring)

def V (l μ : ℝ) (i j : Bool) (t : ℝ) :=
  unit i t / 2 * ((l+3*μ)/(l+μ)-cos t) * unit j (t/2) +
  rot i t * (sin t * unit j (t/2) + ((l+3*μ)/(l+μ)-cos t) * (rot j (t/2)/2))

theorem tip_partial (cal : PolarRules) (l μ : ℝ) (x : ℂ) (hx : x ∉ slit) (i j : Bool) :
    symbol j (fderiv ℝ (tipU l μ) x (ax i)) =
    stressCoeff (modulus l μ) / (2*μ) * V l μ i j x.arg / √‖x‖ := by
  rw [tip_eq, cal.vector _ _ (profile_smooth _ _ _) (profile_smooth _ _ _) i j x hx]
  have h : (if j then profile l μ true else profile l μ false) = profile l μ j := by
    cases j <;> rfl
  rw [h, cal.first _ (profile_smooth _ _ _) _ _ hx]
  unfold polarD
  rw [dProfile]
  unfold profile V
  ring

set_option maxHeartbeats 1800000 in
private theorem cofactor_calc {l μ : ℝ} (hl : 0 < l+μ) (t : ℝ) :
    let tr := V l μ false false t + V l μ true true t
    2*μ*V l μ false false t + l*tr - 2*μ*(4/3)*polarD (1/2) true (gradPot true) t = 0 ∧
    μ*(V l μ false true t + V l μ true false t) + 2*μ*(4/3)*polarD (1/2) true (gradPot false) t = 0 ∧
    2*μ*V l μ true true t + l*tr - 2*μ*(4/3)*polarD (1/2) false (gradPot false) t = 0 := by
  have ec : cos t = 2*cos (t/2)^2-1 := by
    simpa only [show 2*(t/2) = t by ring] using Real.cos_two_mul (t/2)
  have es : sin t = 2*sin (t/2)*cos (t/2) := by
    simpa only [show 2*(t/2) = t by ring] using Real.sin_two_mul (t/2)
  have h := Real.cos_sq_add_sin_sq (t/2)
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals
    simp only [V, polarD, dGradPot, gradPot, unit, rot, Bool.false_eq_true, ↓reduceIte, ec, es]
    generalize cos (t/2) = c, sin (t/2) = s at *
    field_simp
    ring_nf
    simp only [show s^2 = 1-c^2 by linarith, show s^3 = s*(1-c^2) by rw [pow_succ, show s^2 = 1-c^2 by linarith]; ring]
    ring

theorem h_trace (x : ℂ) :
    H false false x + H true true x = 3/2 * cos (x.arg/2) / √‖x‖ := by
  have ec : cos x.arg = 2*cos (x.arg/2)^2-1 := by
    simpa only [show 2*(x.arg/2) = x.arg by ring] using Real.cos_two_mul (x.arg/2)
  have es : sin x.arg = 2*sin (x.arg/2)*cos (x.arg/2) := by
    simpa only [show 2*(x.arg/2) = x.arg by ring] using Real.sin_two_mul (x.arg/2)
  unfold H
  rw [← add_div]
  congr 1
  simp only [polarD, dGradPot, gradPot, unit, rot, Bool.false_eq_true, ↓reduceIte, ec, es]
  linear_combination 3*cos (x.arg/2)*(2*cos (x.arg/2)^2+1)/2 * Real.cos_sq_add_sin_sq (x.arg/2)


set_option maxHeartbeats 850000 in
theorem airy_mix (cal : PolarRules) {l μ : ℝ} (hm : 0 < μ) (hl : 0 < l+μ)
    (x : ℂ) (hx : x ∉ slit) (d : Sym) :
    mix l μ (strain (tip l μ) x) d = 2 * (4/3) * stressCoeff (modulus l μ) *
      (H true true x * d.xx - 2 * H true false x * d.xy + H false false x * d.yy) := by
  have ha := tip_partial cal l μ x hx false false
  have hb := tip_partial cal l μ x hx false true
  have hc := tip_partial cal l μ x hx true false
  have hd := tip_partial cal l μ x hx true true
  simp only [symbol, ax, Bool.false_eq_true, ↓reduceIte] at ha hb hc hd
  simp only [mix, strain, tip, hx, ↓reduceIte, ha,hb,hc,hd,H]
  obtain ⟨h₁,h₂,h₃⟩ := cofactor_calc hl x.arg
  generalize stressCoeff (modulus l μ) = M
  have hm' : M / (2*μ) * (2*μ) = M := div_mul_cancel₀ _ (by positivity)
  linear_combination 2 * (M / (2*μ)) / √‖x‖ * d.xx * h₁ +
    4 * (M / (2*μ)) / √‖x‖ * d.xy * h₂ +
    2 * (M / (2*μ)) / √‖x‖ * d.yy * h₃ +
    2 * (4/3) * (polarD (1/2) true (gradPot true) x.arg / √‖x‖ * d.xx -
      2 * polarD (1/2) true (gradPot false) x.arg / √‖x‖ * d.xy +
      polarD (1/2) false (gradPot false) x.arg / √‖x‖ * d.yy) * hm'
end Griffith.Planar
