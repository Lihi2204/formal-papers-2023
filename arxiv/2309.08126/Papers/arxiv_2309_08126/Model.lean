module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Stochastic SIR Epidemic Model with Media Effects: Definitions and Basic Identities

This module defines the parameter structure, invariant state-space domains, deterministic and
stochastic basic reproduction numbers, auxiliary Lyapunov and threshold functions, and the
continuous-time Itô stochastic differential equation system for the stochastic SIR model with
exponential media effects.

## Main declarations

* `Papers.arxiv_2309_08126.StochasticSIRParams`: positive epidemiological and noise parameters
  `Λ, μ, β, γ, α, σ > 0`.
* `Papers.arxiv_2309_08126.positiveOctant`, `Papers.arxiv_2309_08126.gammaBox`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.invariantSimplex`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.reducedDomainQ`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.reducedDomainQ0`: state-space domains
  `ℝ₊³`, `Γ_k`, `Γ`, `Γ'`, and `Γ'₀`.
* `Papers.arxiv_2309_08126.StochasticSIRParams.deterministicR0`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.stochasticR0`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.stochasticR0_lt_one_of_large_noise`:
  basic reproduction numbers `R₀ᴰ` and `R₀ˢ` and the large-noise threshold implication.
* `Papers.arxiv_2309_08126.lyapunovV`, `Papers.arxiv_2309_08126.StochasticSIRParams.driftLogI`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.quadG`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.reducedH`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.reducedTildeF`,
  `Papers.arxiv_2309_08126.StochasticSIRParams.diagR`, `Papers.arxiv_2309_08126.timeAvg`.
* `Papers.arxiv_2309_08126.IsStochasticSIRSolution`: strong continuous Itô process solution
  predicate for the stochastic SIR model with media effects.

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`):
  * Equations `\label{deterministic}` and `\label{main}`: `StochasticSIRParams` and
    `IsStochasticSIRSolution`.
  * Section 2.1: `positiveOctant`, `gammaBox`, `lyapunovV`, `invariantSimplex`.
  * Section 2.2: `stochasticR0`, `driftLogI`, `quadG`, and the remark following
    `\label{thm-extinct2}`.
  * Section 2.3: `reducedTildeF`, `reducedH`,
    `reducedDomainQ`, `reducedDomainQ0`, `diagR`, and `timeAvg`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2309_08126

/-- Positive parameter tuple `(Λ, μ, β, γ, α, σ)` for the stochastic SIR model with media
effects: recruitment rate `Λ > 0`, natural death rate `μ > 0`, baseline transmission rate `β > 0`,
recovery rate `γ > 0`, media-effect sensitivity `α > 0`, and environmental noise intensity
`σ > 0`. -/
@[ext]
structure StochasticSIRParams where
  /-- Constant recruitment rate into the susceptible class (`Λ > 0`). -/
  Λ : ℝ
  /-- Natural mortality rate (`μ > 0`). -/
  μ : ℝ
  /-- Baseline disease transmission coefficient (`β > 0`). -/
  β : ℝ
  /-- Recovery rate of infected individuals (`γ > 0`). -/
  γ : ℝ
  /-- Exponential media-effect damping coefficient (`α > 0`). -/
  α : ℝ
  /-- Environmental white-noise intensity on transmission (`σ > 0`). -/
  σ : ℝ
  /-- Positivity of `Λ`. -/
  hΛ : 0 < Λ
  /-- Positivity of `μ`. -/
  hμ : 0 < μ
  /-- Positivity of `β`. -/
  hβ : 0 < β
  /-- Positivity of `γ`. -/
  hγ : 0 < γ
  /-- Positivity of `α`. -/
  hα : 0 < α
  /-- Positivity of `σ`. -/
  hσ : 0 < σ

/-- The positive octant `ℝ₊³ = {(x, y, z) ∈ ℝ³ | x > 0, y > 0, z > 0}`. -/
def positiveOctant : Set (ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2}

/-- Membership characterization for `positiveOctant`. -/
@[simp, grind =]
theorem mem_positiveOctant_iff {x : ℝ × ℝ × ℝ} :
    x ∈ positiveOctant ↔ 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 :=
  Iff.rfl

/-- Truncated positive box `Γ_k = {(x, y, z) ∈ ℝ₊³ | 1 / k < x, y, z < k}`. -/
def gammaBox (k : ℕ) : Set (ℝ × ℝ × ℝ) :=
  {x | (1 : ℝ) / k < x.1 ∧ x.1 < k ∧
       (1 : ℝ) / k < x.2.1 ∧ x.2.1 < k ∧
       (1 : ℝ) / k < x.2.2 ∧ x.2.2 < k}

/-- Membership characterization for `gammaBox`. -/
@[simp, grind =]
theorem mem_gammaBox_iff {k : ℕ} {x : ℝ × ℝ × ℝ} :
    x ∈ gammaBox k ↔
      (1 : ℝ) / k < x.1 ∧ x.1 < k ∧
      (1 : ℝ) / k < x.2.1 ∧ x.2.1 < k ∧
      (1 : ℝ) / k < x.2.2 ∧ x.2.2 < k :=
  Iff.rfl

/-- Every point of `gammaBox k` (`k ≥ 1`) lies in `positiveOctant`. -/
theorem gammaBox_subset_positiveOctant {k : ℕ} (hk : 1 ≤ k) :
    gammaBox k ⊆ positiveOctant := by
  intro x hx
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  refine ⟨lt_trans (div_pos zero_lt_one hkpos) hx.1,
    lt_trans (div_pos zero_lt_one hkpos) hx.2.2.1,
    lt_trans (div_pos zero_lt_one hkpos) hx.2.2.2.2.1⟩

/-- Reciprocal Lyapunov function `V(S, I, R) = 1 / S + 1 / I + 1 / R` on `ℝ₊³`. -/
def lyapunovV (x y z : ℝ) : ℝ :=
  1 / x + 1 / y + 1 / z

/-- Unapplied definitional equality for `lyapunovV`. -/
theorem lyapunovV_def : lyapunovV = fun x y z ↦ 1 / x + 1 / y + 1 / z :=
  rfl

/-- Pointwise evaluation of `lyapunovV`. -/
@[simp, grind =]
theorem lyapunovV_apply (x y z : ℝ) : lyapunovV x y z = 1 / x + 1 / y + 1 / z :=
  rfl

/-- Positivity of `lyapunovV` on `positiveOctant`. -/
theorem lyapunovV_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < lyapunovV x y z := by
  rw [lyapunovV_apply]
  positivity

/-- Time average `⟨y(t)⟩ = (1 / t) ∫_{(0, t]} y(s) ds` for a real-valued path `y : ℝ → ℝ`. -/
def timeAvg (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / t) * ∫ s in Set.Ioc 0 t, y s

/-- Unapplied definitional equality for `timeAvg`. -/
theorem timeAvg_def : timeAvg = fun y t ↦ (1 / t) * ∫ s in Set.Ioc 0 t, y s :=
  rfl

/-- Pointwise evaluation of `timeAvg`. -/
@[simp, grind =]
theorem timeAvg_apply (y : ℝ → ℝ) (t : ℝ) :
    timeAvg y t = (1 / t) * ∫ s in Set.Ioc 0 t, y s :=
  rfl

namespace StochasticSIRParams

variable (p : StochasticSIRParams)

/-- Positivity of the carrying-capacity ratio `Λ / μ`. -/
theorem div_pos_carrying : 0 < p.Λ / p.μ :=
  div_pos p.hΛ p.hμ

/-- Positivity of `μ + γ`. -/
theorem add_pos_rates : 0 < p.μ + p.γ :=
  add_pos p.hμ p.hγ

/-- Positively invariant simplex `Γ = {(x, y, z) ∈ ℝ₊³ | x + y + z < Λ / μ}`. -/
def invariantSimplex : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ positiveOctant ∧ x.1 + x.2.1 + x.2.2 < p.Λ / p.μ}

/-- Membership characterization for `invariantSimplex`. -/
@[simp, grind =]
theorem mem_invariantSimplex_iff {x : ℝ × ℝ × ℝ} :
    x ∈ p.invariantSimplex ↔ (0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2) ∧ x.1 + x.2.1 + x.2.2 < p.Λ / p.μ :=
  Iff.rfl

/-- Transformed invariant domain `Γ' = {(x, y, z) ∈ ℝ₊³ | y + z < x < Λ / μ}` for
`(Q, I, R) = (Λ / μ - S, I, R)`. -/
def reducedDomainQ : Set (ℝ × ℝ × ℝ) :=
  {x | x ∈ positiveOctant ∧ x.2.1 + x.2.2 < x.1 ∧ x.1 < p.Λ / p.μ}

/-- Membership characterization for `reducedDomainQ`. -/
@[simp, grind =]
theorem mem_reducedDomainQ_iff {x : ℝ × ℝ × ℝ} :
    x ∈ p.reducedDomainQ ↔
      (0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2) ∧ x.2.1 + x.2.2 < x.1 ∧ x.1 < p.Λ / p.μ :=
  Iff.rfl

/-- Two-dimensional reduced domain `Γ'₀ = {(x, y) ∈ ℝ₊² | y < x < Λ / μ}` for `(Q, I)`. -/
def reducedDomainQ0 : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < p.Λ / p.μ}

/-- Membership characterization for `reducedDomainQ0`. -/
@[simp, grind =]
theorem mem_reducedDomainQ0_iff {x : ℝ × ℝ} :
    x ∈ p.reducedDomainQ0 ↔ 0 < x.1 ∧ 0 < x.2 ∧ x.2 < x.1 ∧ x.1 < p.Λ / p.μ :=
  Iff.rfl

/-- Projection from `Γ'` to `Γ'₀`. -/
theorem fst_snd_mem_reducedDomainQ0 {x : ℝ × ℝ × ℝ} (hx : x ∈ p.reducedDomainQ) :
    (x.1, x.2.1) ∈ p.reducedDomainQ0 :=
  ⟨hx.1.1, hx.1.2.1, by linarith [hx.2.1, hx.1.2.2], hx.2.2⟩

/-- Coordinate transformation `(S, I, R) ↦ (Λ / μ - S, I, R)` maps `Γ` into `Γ'`. -/
theorem sub_carrying_mem_reducedDomainQ {x : ℝ × ℝ × ℝ} (hx : x ∈ p.invariantSimplex) :
    (p.Λ / p.μ - x.1, x.2.1, x.2.2) ∈ p.reducedDomainQ := by
  refine ⟨⟨?_, hx.1.2.1, hx.1.2.2⟩, ?_, ?_⟩
  · linarith [hx.1.2.1, hx.1.2.2, hx.2]
  · linarith [hx.2]
  · linarith [hx.1.1]

/-- Deterministic basic reproduction number `R₀ᴰ = Λ β / (μ (μ + γ))`. -/
def deterministicR0 : ℝ :=
  p.Λ * p.β / (p.μ * (p.μ + p.γ))

/-- Unapplied definitional equality for `deterministicR0`. -/
theorem deterministicR0_def :
    p.deterministicR0 = p.Λ * p.β / (p.μ * (p.μ + p.γ)) :=
  rfl

/-- Positivity of `deterministicR0`. -/
theorem deterministicR0_pos : 0 < p.deterministicR0 := by
  rw [deterministicR0_def]
  exact div_pos (mul_pos p.hΛ p.hβ) (mul_pos p.hμ p.add_pos_rates)

/-- Stochastic basic reproduction number
`R₀ˢ = β Λ / (μ (μ + γ)) - σ² Λ² / (2 μ² (μ + γ))`. -/
def stochasticR0 : ℝ :=
  p.β * p.Λ / (p.μ * (p.μ + p.γ)) - p.σ ^ 2 * p.Λ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ))

/-- Unapplied definitional equality for `stochasticR0`. -/
theorem stochasticR0_def :
    p.stochasticR0 =
      p.β * p.Λ / (p.μ * (p.μ + p.γ)) - p.σ ^ 2 * p.Λ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ)) :=
  rfl

/-- Environmental noise strictly reduces the stochastic basic reproduction number below `R₀ᴰ`. -/
theorem stochasticR0_lt_deterministicR0 : p.stochasticR0 < p.deterministicR0 := by
  rw [stochasticR0_def, deterministicR0_def]
  have hnoise : 0 < p.σ ^ 2 * p.Λ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ)) :=
    div_pos (mul_pos (sq_pos_of_pos p.hσ) (sq_pos_of_pos p.hΛ))
      (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos p.hμ)) p.add_pos_rates)
  have hcomm : p.β * p.Λ / (p.μ * (p.μ + p.γ)) = p.Λ * p.β / (p.μ * (p.μ + p.γ)) := by ring
  linarith

/-- Large noise `σ² > β² / (2 (μ + γ))` automatically forces `R₀ˢ < 1` (Remark 1 in Section 2.2). -/
theorem stochasticR0_lt_one_of_large_noise (h : p.σ ^ 2 > p.β ^ 2 / (2 * (p.μ + p.γ))) :
    p.stochasticR0 < 1 := by
  have hμ : p.μ ≠ 0 := p.hμ.ne'
  have hrates : p.μ + p.γ ≠ 0 := p.add_pos_rates.ne'
  have hden2 : 0 < 2 * p.μ ^ 2 * (p.μ + p.γ) :=
    mul_pos (mul_pos zero_lt_two (sq_pos_of_pos p.hμ)) p.add_pos_rates
  have hden3 : 0 < 2 * (p.μ + p.γ) := mul_pos zero_lt_two p.add_pos_rates
  have hsig : p.β ^ 2 < p.σ ^ 2 * (2 * (p.μ + p.γ)) := (div_lt_iff₀ hden3).mp h
  have hsub : p.stochasticR0 <
      p.β * p.Λ / (p.μ * (p.μ + p.γ)) -
        p.β ^ 2 * p.Λ ^ 2 / (4 * p.μ ^ 2 * (p.μ + p.γ) ^ 2) := by
    rw [stochasticR0_def]
    have hnum : p.β ^ 2 * p.Λ ^ 2 / (2 * (p.μ + p.γ)) < p.σ ^ 2 * p.Λ ^ 2 := by
      rw [div_lt_iff₀ hden3]
      nlinarith [sq_pos_of_pos p.hΛ]
    have hfrac : p.β ^ 2 * p.Λ ^ 2 / (4 * p.μ ^ 2 * (p.μ + p.γ) ^ 2) <
        p.σ ^ 2 * p.Λ ^ 2 / (2 * p.μ ^ 2 * (p.μ + p.γ)) := by
      have hrew : p.β ^ 2 * p.Λ ^ 2 / (4 * p.μ ^ 2 * (p.μ + p.γ) ^ 2) =
          (p.β ^ 2 * p.Λ ^ 2 / (2 * (p.μ + p.γ))) / (2 * p.μ ^ 2 * (p.μ + p.γ)) := by
        field_simp; ring
      rw [hrew]
      exact div_lt_div_of_pos_right hnum hden2
    linarith
  have hsq : p.β * p.Λ / (p.μ * (p.μ + p.γ)) -
      p.β ^ 2 * p.Λ ^ 2 / (4 * p.μ ^ 2 * (p.μ + p.γ) ^ 2) ≤ 1 := by
    have hid : 1 - (p.β * p.Λ / (p.μ * (p.μ + p.γ)) -
        p.β ^ 2 * p.Λ ^ 2 / (4 * p.μ ^ 2 * (p.μ + p.γ) ^ 2)) =
        (1 - p.β * p.Λ / (2 * p.μ * (p.μ + p.γ))) ^ 2 := by
      field_simp; ring
    nlinarith [sq_nonneg (1 - p.β * p.Λ / (2 * p.μ * (p.μ + p.γ)))]
  linarith

/-- Drift function `f(S, I) = β e^{-α I} S - (μ + γ) - (1 / 2) σ² e^{-2 α I} S²` appearing in
Itô's formula for `ln I(t)`. -/
def driftLogI (s i : ℝ) : ℝ :=
  p.β * Real.exp (-p.α * i) * s - (p.μ + p.γ) -
    (1 / 2) * p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2

/-- Pointwise evaluation of `driftLogI`. -/
@[simp, grind =]
theorem driftLogI_apply (s i : ℝ) :
    p.driftLogI s i =
      p.β * Real.exp (-p.α * i) * s - (p.μ + p.γ) -
        (1 / 2) * p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2 :=
  rfl

/-- Concave quadratic polynomial `g(x) = -(1 / 2) σ² x² + β x - μ - γ`. -/
def quadG (x : ℝ) : ℝ :=
  -(1 / 2) * p.σ ^ 2 * x ^ 2 + p.β * x - p.μ - p.γ

/-- Pointwise evaluation of `quadG`. -/
@[simp, grind =]
theorem quadG_apply (x : ℝ) :
    p.quadG x = -(1 / 2) * p.σ ^ 2 * x ^ 2 + p.β * x - p.μ - p.γ :=
  rfl

/-- Effective transmission factor `h(x, y) = (Λ / μ - x) e^{-α y}` on `Γ'₀`. -/
def reducedH (x y : ℝ) : ℝ :=
  (p.Λ / p.μ - x) * Real.exp (-p.α * y)

/-- Pointwise evaluation of `reducedH`. -/
@[simp, grind =]
theorem reducedH_apply (x y : ℝ) :
    p.reducedH x y = (p.Λ / p.μ - x) * Real.exp (-p.α * y) :=
  rfl

/-- Reduced drift function `f̃(Q, I) = g(h(Q, I))`. -/
def reducedTildeF (q i : ℝ) : ℝ :=
  p.quadG (p.reducedH q i)

/-- Pointwise evaluation of `reducedTildeF`. -/
@[simp, grind =]
theorem reducedTildeF_apply (q i : ℝ) :
    p.reducedTildeF q i = p.quadG (p.reducedH q i) :=
  rfl

/-- Diagonal profile `r(x) = h(x, x) = (Λ / μ - x) e^{-α x}`. -/
def diagR (x : ℝ) : ℝ :=
  p.reducedH x x

/-- Pointwise evaluation of `diagR`. -/
@[simp, grind =]
theorem diagR_apply (x : ℝ) :
    p.diagR x = (p.Λ / p.μ - x) * Real.exp (-p.α * x) :=
  rfl

/-- Factorization `f(S, I) = g(e^{-α I} S)`. -/
theorem driftLogI_eq_quadG (s i : ℝ) :
    p.driftLogI s i = p.quadG (Real.exp (-p.α * i) * s) := by
  rw [driftLogI_apply, quadG_apply]
  have hexp : (Real.exp (-p.α * i)) ^ 2 = Real.exp (-2 * p.α * i) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    p.β * Real.exp (-p.α * i) * s - (p.μ + p.γ) -
        (1 / 2) * p.σ ^ 2 * Real.exp (-2 * p.α * i) * s ^ 2
      = -(1 / 2) * p.σ ^ 2 * ((Real.exp (-p.α * i)) ^ 2 * s ^ 2) +
          p.β * (Real.exp (-p.α * i) * s) - p.μ - p.γ := by
        rw [hexp]; ring
    _ = -(1 / 2) * p.σ ^ 2 * (Real.exp (-p.α * i) * s) ^ 2 +
          p.β * (Real.exp (-p.α * i) * s) - p.μ - p.γ := by ring

/-- Reduced relation `f(Λ / μ - Q, I) = f̃(Q, I)`. -/
theorem driftLogI_sub_carrying_eq_reducedTildeF (q i : ℝ) :
    p.driftLogI (p.Λ / p.μ - q) i = p.reducedTildeF q i := by
  rw [driftLogI_eq_quadG, reducedTildeF_apply, reducedH_apply]
  ring_nf

/-- Value of `g` at the carrying capacity `Λ / μ`: `g(Λ / μ) = (μ + γ) (R₀ˢ - 1)`. -/
theorem quadG_carrying :
    p.quadG (p.Λ / p.μ) = (p.μ + p.γ) * (p.stochasticR0 - 1) := by
  rw [quadG_apply, stochasticR0_def]
  have hμ : p.μ ≠ 0 := p.hμ.ne'
  have hrates : p.μ + p.γ ≠ 0 := p.add_pos_rates.ne'
  field_simp
  ring

/-- Global maximum value of `g` at `x₀ = β / σ²`: `g(β / σ²) = β² / (2 σ²) - μ - γ`. -/
theorem quadG_vertex :
    p.quadG (p.β / p.σ ^ 2) = p.β ^ 2 / (2 * p.σ ^ 2) - p.μ - p.γ := by
  rw [quadG_apply]
  have hσ : p.σ ≠ 0 := p.hσ.ne'
  field_simp
  ring

end StochasticSIRParams

/-- Strong continuous-time Itô process solution predicate for the stochastic SIR model with media
effects driven by a filtered Brownian motion `B`:
* `dS = (Λ - β e^{-α I} S I - μ S) dt - σ e^{-α I} S I dB(t)`,
* `dI = (β e^{-α I} S I - (μ + γ) I) dt + σ e^{-α I} S I dB(t)`,
* `dR = (γ I - μ R) dt`,
with `P`-almost-sure initial condition `(S(0), I(0), R(0)) = (S₀, I₀, R₀)`. -/
def IsStochasticSIRSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (p : StochasticSIRParams) (S₀ I₀ R₀ : ℝ) (S I R : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, S 0 ω = S₀ ∧ I 0 ω = I₀ ∧ R 0 ω = R₀) ∧
  IsItoProcess ℱ B P S
    (fun t ω ↦ p.Λ - p.β * Real.exp (-p.α * I t ω) * S t ω * I t ω - p.μ * S t ω)
    (fun t ω ↦ -p.σ * Real.exp (-p.α * I t ω) * S t ω * I t ω) ∧
  IsItoProcess ℱ B P I
    (fun t ω ↦ p.β * Real.exp (-p.α * I t ω) * S t ω * I t ω - (p.μ + p.γ) * I t ω)
    (fun t ω ↦ p.σ * Real.exp (-p.α * I t ω) * S t ω * I t ω) ∧
  IsItoProcess ℱ B P R
    (fun t ω ↦ p.γ * I t ω - p.μ * R t ω)
    0

/-- Definitional `↔` characterization of `IsStochasticSIRSolution`. -/
@[simp, grind =]
theorem isStochasticSIRSolution_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {p : StochasticSIRParams} {S₀ I₀ R₀ : ℝ} {S I R : ℝ≥0 → Ω → ℝ} :
    IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R ↔
      (∀ᵐ ω ∂P, S 0 ω = S₀ ∧ I 0 ω = I₀ ∧ R 0 ω = R₀) ∧
      IsItoProcess ℱ B P S
        (fun t ω ↦ p.Λ - p.β * Real.exp (-p.α * I t ω) * S t ω * I t ω - p.μ * S t ω)
        (fun t ω ↦ -p.σ * Real.exp (-p.α * I t ω) * S t ω * I t ω) ∧
      IsItoProcess ℱ B P I
        (fun t ω ↦ p.β * Real.exp (-p.α * I t ω) * S t ω * I t ω - (p.μ + p.γ) * I t ω)
        (fun t ω ↦ p.σ * Real.exp (-p.α * I t ω) * S t ω * I t ω) ∧
      IsItoProcess ℱ B P R
        (fun t ω ↦ p.γ * I t ω - p.μ * R t ω)
        0 :=
  Iff.rfl

end Papers.arxiv_2309_08126

end
