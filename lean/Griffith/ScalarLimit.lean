module

public import Griffith.Modes

/-!
# Passage to the scalar estimate from cutoff tests

The gradient is encoded by a complex number with its two Cartesian
derivatives as real and imaginary parts. Its L² norm is the Dirichlet norm.
The Poisson extension, the scalar tip and the mixed term are explicit.
-/

@[expose] public noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Griffith

def scalarTip (z : ℝ × ℝ) : ℝ :=
  √(2 / π) * (if z.2 < 0 then -1 else if 0 < z.2 then 1 else 0) * √((√(z.1 ^ 2 + z.2 ^ 2) - z.1) / 2)

/-- Odd extension off the real axis. Values on the axis play no role in L². -/
def poisson (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  √(2 / π) / π * ∫ t, z.2 / ((z.1 - t) ^ 2 + z.2 ^ 2) * h t

def grad (w : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℂ :=
  ⟨deriv (fun x => w (x, z.2)) z.1, deriv (fun y => w (z.1, y)) z.2⟩

def interaction (w : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  2 * ((grad scalarTip z).re * (grad w z).re + (grad scalarTip z).im * (grad w z).im)

abbrev GradientSpace := Lp ℂ 2 (volume : Measure (ℝ × ℝ))

/-- The hypotheses to verify for a family of smooth cutoffs. These include
scalar minimality for the cutoff tests, the boundary pairing, the Dirichlet
identity for the Poisson extension, and strong convergence of the gradients. -/
def CutoffInput (χ : ℕ → ℝ × ℝ → ℝ) : Prop :=
  ∀ (R : ℝ) (P : Set ℝ) (h : ℝ → ℝ), 0 ≤ R → IsClosed P →
    (∀ t, t ∉ Icc (-R) R → (t ∈ P ↔ t ≤ 0)) →
    TraceData R h → (∀ᵐ t, t ∉ P → √(-t) + h t = 0) →
    ∃ (G : GradientSpace) (Gn : ℕ → GradientSpace),
      (⇑G =ᵐ[volume] grad (poisson h)) ∧
      (∀ n, ⇑(Gn n) =ᵐ[volume] grad (χ n * poisson h)) ∧
      Tendsto Gn atTop (𝓝 G) ∧
      ‖G‖ ^ 2 = 2 * √(2 / π) ^ 2 * halfEnergy h ∧
      ∀ᶠ n in atTop, Integrable (interaction (χ n * poisson h)) ∧
        (∫ z, interaction (χ n * poisson h) z) = -2 * √(2 / π) ^ 2 * pairing h ∧
        0 ≤ ‖Gn n‖ ^ 2 + (∫ z, interaction (χ n * poisson h) z) + excess R P

theorem scalar_of_cutoffs {χ : ℕ → ℝ × ℝ → ℝ} (hc : CutoffInput χ) :
    ScalarEstimate := by
  intro R P h hR hp hout hd hz
  obtain ⟨G, Gn, _, _, hconv, hq, htests⟩ := hc R P h hR hp hout hd hz
  have hi : 0 ≤ ‖G‖ ^ 2 + (-2 * √(2 / π) ^ 2 * pairing h) + excess R P := by
    apply ge_of_tendsto (((hconv.norm.pow 2).add_const _).add_const _)
    filter_upwards [htests] with n hn
    exact hn.2.1 ▸ hn.2.2
  rw [hq, Real.sq_sqrt (by positivity : 0 ≤ 2 / π)] at hi
  have hlim := mul_nonneg (show 0 ≤ π / 4 by positivity) hi
  have he : π / 4 * (2 * (2 / π) * halfEnergy h + -2 * (2 / π) * pairing h +
      excess R P) = halfEnergy h - pairing h + π / 4 * excess R P := by
    field_simp
    ring
  rw [he] at hlim
  linarith only [hlim]

theorem comparison_from_cutoffs {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {τ : X → ℝ} {S : ℝ → Set ℝ}
    {F : ℝ → ℝ → ℝ} {l μ R A L U : ℝ} {m : Modes} {χ : ℕ → ℝ × ℝ → ℝ}
    (hc : CutoffInput χ) (d : ModeData ν τ S F l μ R A L U m) :
    remainder (modulus l μ) A F + U + (∫ x, 1 - weight (τ x) ∂ν) ≤
      energyChange ν R A L U ∧ 0 ≤ energyChange ν R A L U := by
  have hs := scalar_of_cutoffs hc
  exact ⟨quantitative_comparison hs d.comparison, energy_nonneg hs d.comparison⟩

end Griffith
