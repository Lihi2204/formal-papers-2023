module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Muneer, Tobias Schikarski, Lukas
   Pflug, "Exact Method of Moments for multi-dimensional population balance equations",
   arXiv:2304.10761, https://arxiv.org/abs/2304.10761v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10761.RadialStructure

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Discrete eMoM Time-Stepping Scheme and Characteristic Density Reconstruction

Lean 4 formalization (under standard Lean axioms) of Sections 4 and 5 (Equations (11)–(20) and
Algorithm 1) of Adeel Muneer, Tobias Schikarski, and Lukas Pflug, *Exact Method of Moments for
multi-dimensional population balance equations* (`main.tex`,
`arXiv:2304.10761v1`).

## Main declarations

- **Signed discrete summation, time grids, and quadrature (Sections 4–5, Eq. (11), line 278)**:
  - `Papers.arxiv_2304_10761.signedSum`, `Papers.arxiv_2304_10761.signedSum_def`,
    `Papers.arxiv_2304_10761.signedSum_apply`, `Papers.arxiv_2304_10761.signedSum_self`,
    `Papers.arxiv_2304_10761.signedSum_of_le`, `Papers.arxiv_2304_10761.signedSum_of_gt`,
    `Papers.arxiv_2304_10761.signedSum_step`, `Papers.arxiv_2304_10761.signedSum_neg_swap`,
    `Papers.arxiv_2304_10761.signedSum_add_adjacent`.
  - `Papers.arxiv_2304_10761.timeStep`, `Papers.arxiv_2304_10761.timeStep_def`,
    `Papers.arxiv_2304_10761.timeStep_apply`, `Papers.arxiv_2304_10761.signedSum_timeStep`.
  - `Papers.arxiv_2304_10761.quadratureIntegral`,
    `Papers.arxiv_2304_10761.quadratureIntegral_def`,
    `Papers.arxiv_2304_10761.quadratureIntegral_apply`.
- **Two-index discrete characteristic flow (Section 4 line 196 & Section 5 Eqs. (17)–(18))**:
  - `Papers.arxiv_2304_10761.discreteGrowthInc`,
    `Papers.arxiv_2304_10761.discreteGrowthInc_def`,
    `Papers.arxiv_2304_10761.discreteGrowthInc_apply`.
  - `Papers.arxiv_2304_10761.discreteRadiusBase`,
    `Papers.arxiv_2304_10761.discreteRadiusBase_def`,
    `Papers.arxiv_2304_10761.discreteRadiusBase_apply`,
    `Papers.arxiv_2304_10761.discreteRadiusBase_self`.
  - `Papers.arxiv_2304_10761.discreteCharRadius`,
    `Papers.arxiv_2304_10761.discreteCharRadius_def`,
    `Papers.arxiv_2304_10761.discreteCharRadius_apply`,
    `Papers.arxiv_2304_10761.discreteCharRadius_self`,
    `Papers.arxiv_2304_10761.discreteCharRadius_step`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_eq_discreteCharRadius_of_piecewiseConst`.
  - `Papers.arxiv_2304_10761.discreteCharFraction`,
    `Papers.arxiv_2304_10761.discreteCharFraction_def`,
    `Papers.arxiv_2304_10761.discreteCharFraction_apply`,
    `Papers.arxiv_2304_10761.discreteCharFraction_self`,
    `Papers.arxiv_2304_10761.discreteCharFraction_step`.
  - `Papers.arxiv_2304_10761.discreteCharFlow`,
    `Papers.arxiv_2304_10761.discreteCharFlow_def`,
    `Papers.arxiv_2304_10761.discreteCharFlow_apply_zero`,
    `Papers.arxiv_2304_10761.discreteCharFlow_apply_one`,
    `Papers.arxiv_2304_10761.discreteCharFlow_self`,
    `Papers.arxiv_2304_10761.discreteCharFlow_step`,
    `Papers.arxiv_2304_10761.discreteCharFlow_comp`,
    `Papers.arxiv_2304_10761.discreteCharFraction_mem_Icc`,
    `Papers.arxiv_2304_10761.discreteCharFlow_mem_shapeDomain`.
- **Algorithm 1 time-stepping scheme & benchmark setup (Section 4, lines 199–235)**:
  - `Papers.arxiv_2304_10761.discreteConcFromChars`,
    `Papers.arxiv_2304_10761.emomInitState`,
    `Papers.arxiv_2304_10761.emomStepState`,
    `Papers.arxiv_2304_10761.emomScheme`,
    `Papers.arxiv_2304_10761.emomScheme_char_eq_discreteCharFlow`,
    `Papers.arxiv_2304_10761.emomScheme_isDiscreteConcentrationFixedPoint`,
    `Papers.arxiv_2304_10761.emomScheme_mem_shapeDomain`,
    `Papers.arxiv_2304_10761.emomScheme_two_step_witness`,
    `Papers.arxiv_2304_10761.benchmarkInitialDensity`,
    `Papers.arxiv_2304_10761.benchmarkInitialDensity_nonneg`,
    `Papers.arxiv_2304_10761.continuous_benchmarkInitialDensity`.
- **Discrete PBE density reconstruction (Section 5, Eqs. (19)–(20), lines 281–292)**:
  - `Papers.arxiv_2304_10761.discreteJacobianExp`,
    `Papers.arxiv_2304_10761.discretePbeDensityBackward`,
    `Papers.arxiv_2304_10761.discretePbeDensityForward`,
    `Papers.arxiv_2304_10761.discretePbeDensityBackward_zero`,
    `Papers.arxiv_2304_10761.discretePbeDensityForward_zero`,
    `Papers.arxiv_2304_10761.discretePbeDensityForward_eq_backward`,
    `Papers.arxiv_2304_10761.discretePbeDensityBackward_eq_charDensity_of_zero_growth`.

## Source correspondence

- `main.tex` (`arXiv:2304.10761v1`):
  - Section 4, quadrature Eq. (11), Algorithm 1 (, lines 189–225), and numerical
    refinement benchmark initial datum (lines 229–235):
    `Papers.arxiv_2304_10761.timeStep`, `Papers.arxiv_2304_10761.quadratureIntegral`,
    `Papers.arxiv_2304_10761.discreteConcFromChars`, `Papers.arxiv_2304_10761.emomInitState`,
    `Papers.arxiv_2304_10761.emomStepState`, `Papers.arxiv_2304_10761.emomScheme`,
    `Papers.arxiv_2304_10761.emomScheme_char_eq_discreteCharFlow`,
    `Papers.arxiv_2304_10761.emomScheme_isDiscreteConcentrationFixedPoint`,
    `Papers.arxiv_2304_10761.emomScheme_mem_shapeDomain`,
    `Papers.arxiv_2304_10761.emomScheme_two_step_witness`,
    `Papers.arxiv_2304_10761.benchmarkInitialDensity`.
  - Section 5, discrete characteristics Eqs. (17)–(18) (lines 261–278) and discrete PBE density
    formulas Eqs. (19)–(20) (lines 281–292):
    `Papers.arxiv_2304_10761.signedSum`, `Papers.arxiv_2304_10761.discreteGrowthInc`,
    `Papers.arxiv_2304_10761.discreteRadiusBase`, `Papers.arxiv_2304_10761.discreteCharRadius`,
    `Papers.arxiv_2304_10761.coprecipCharRadius_eq_discreteCharRadius_of_piecewiseConst`,
    `Papers.arxiv_2304_10761.discreteCharFraction`,
    `Papers.arxiv_2304_10761.discreteCharFlow`, `Papers.arxiv_2304_10761.discreteCharFlow_comp`,
    `Papers.arxiv_2304_10761.discreteCharFlow_mem_shapeDomain`,
    `Papers.arxiv_2304_10761.discreteJacobianExp`,
    `Papers.arxiv_2304_10761.discretePbeDensityBackward`,
    `Papers.arxiv_2304_10761.discretePbeDensityForward`,
    `Papers.arxiv_2304_10761.discretePbeDensityForward_eq_backward`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_10761

open Filter Function MeasureTheory Set
open scoped Interval Topology

/-! ### Signed Discrete Summation, Time Grids, and Quadrature -/

section DiscreteGridAndQuadrature

/-- Signed discrete summation `∑_{ℓ=k}^{i-1} a ℓ` following Section 5 (line 278): equals
`∑ ℓ ∈ Finset.Ico k i, a ℓ` when `k ≤ i` and `-∑ ℓ ∈ Finset.Ico i k, a ℓ` when `k > i`. -/
def signedSum (a : ℕ → ℝ) (k i : ℕ) : ℝ :=
  if k ≤ i then ∑ ℓ ∈ Finset.Ico k i, a ℓ else -∑ ℓ ∈ Finset.Ico i k, a ℓ

/-- Definitional equality unfolding `signedSum`. -/
theorem signedSum_def (a : ℕ → ℝ) (k i : ℕ) :
    signedSum a k i =
      if k ≤ i then ∑ ℓ ∈ Finset.Ico k i, a ℓ else -∑ ℓ ∈ Finset.Ico i k, a ℓ := rfl

/-- Pointwise evaluation formula for `signedSum`. -/
@[simp, grind =]
theorem signedSum_apply (a : ℕ → ℝ) (k i : ℕ) :
    signedSum a k i =
      if k ≤ i then ∑ ℓ ∈ Finset.Ico k i, a ℓ else -∑ ℓ ∈ Finset.Ico i k, a ℓ := rfl

/-- Empty signed sum `signedSum a k k = 0`. -/
theorem signedSum_self (a : ℕ → ℝ) (k : ℕ) :
    signedSum a k k = 0 := by
  simp [signedSum_apply]

/-- Evaluation of `signedSum` when `k ≤ i`. -/
theorem signedSum_of_le (a : ℕ → ℝ) {k i : ℕ} (h : k ≤ i) :
    signedSum a k i = ∑ ℓ ∈ Finset.Ico k i, a ℓ := by
  simp [signedSum_apply, h]

/-- Evaluation of `signedSum` when `i < k`. -/
theorem signedSum_of_gt (a : ℕ → ℝ) {k i : ℕ} (h : i < k) :
    signedSum a k i = -∑ ℓ ∈ Finset.Ico i k, a ℓ := by
  simp [signedSum_apply, not_le.mpr h]

/-- Single-step evaluation `signedSum a k (k + 1) = a k`. -/
theorem signedSum_step (a : ℕ → ℝ) (k : ℕ) :
    signedSum a k (k + 1) = a k := by
  rw [signedSum_of_le a (Nat.le_succ k), Nat.Ico_succ_singleton, Finset.sum_singleton]

/-- Antisymmetry under swapping endpoints: `signedSum a i k = -signedSum a k i`. -/
theorem signedSum_neg_swap (a : ℕ → ℝ) (k i : ℕ) :
    signedSum a i k = -signedSum a k i := by
  rcases lt_trichotomy k i with hki | rfl | hik
  · rw [signedSum_of_le a hki.le, signedSum_of_gt a hki]
  · simp
  · rw [signedSum_of_gt a hik, signedSum_of_le a hik.le, neg_neg]

/-- **Chasles / adjacent-interval additivity** for `signedSum`:
`signedSum a k m + signedSum a m i = signedSum a k i` for all `k, m, i : ℕ`. -/
theorem signedSum_add_adjacent (a : ℕ → ℝ) (k m i : ℕ) :
    signedSum a k m + signedSum a m i = signedSum a k i := by
  rcases le_or_gt k m with hkm | hmk <;> rcases le_or_gt m i with hmi | him
  · rw [signedSum_of_le a hkm, signedSum_of_le a hmi,
      signedSum_of_le a (hkm.trans hmi), Finset.sum_Ico_consecutive a hkm hmi]
  · rcases le_or_gt k i with hki | hik
    · rw [signedSum_of_le a hkm, signedSum_of_gt a him, signedSum_of_le a hki,
        ← Finset.sum_Ico_consecutive a hki him.le]
      ring
    · rw [signedSum_of_le a hkm, signedSum_of_gt a him, signedSum_of_gt a hik,
        ← Finset.sum_Ico_consecutive a hik.le hkm]
      ring
  · rcases le_or_gt k i with hki | hik
    · rw [signedSum_of_gt a hmk, signedSum_of_le a hmi, signedSum_of_le a hki,
        ← Finset.sum_Ico_consecutive a hmk.le hki]
      ring
    · rw [signedSum_of_gt a hmk, signedSum_of_le a hmi, signedSum_of_gt a hik,
        ← Finset.sum_Ico_consecutive a hmi hik.le]
      ring
  · rw [signedSum_of_gt a hmk, signedSum_of_gt a him,
      signedSum_of_gt a (him.trans hmk), ← Finset.sum_Ico_consecutive a him.le hmk.le]
    ring

/-- Forward time-step size `δ_k = t_{k+1} - t_k` (Section 4, line 196). -/
def timeStep (tGrid : ℕ → ℝ) (k : ℕ) : ℝ :=
  tGrid (k + 1) - tGrid k

/-- Definitional equality unfolding `timeStep`. -/
theorem timeStep_def (tGrid : ℕ → ℝ) (k : ℕ) :
    timeStep tGrid k = tGrid (k + 1) - tGrid k := rfl

/-- Pointwise evaluation formula for `timeStep`. -/
@[simp, grind =]
theorem timeStep_apply (tGrid : ℕ → ℝ) (k : ℕ) :
    timeStep tGrid k = tGrid (k + 1) - tGrid k := rfl

/-- Nonnegativity of `timeStep` on a monotone time grid. -/
theorem timeStep_nonneg_of_monotone {tGrid : ℕ → ℝ} (ht : Monotone tGrid) (k : ℕ) :
    0 ≤ timeStep tGrid k :=
  sub_nonneg.mpr (ht (Nat.le_succ k))

/-- Telescoping identity `signedSum (timeStep tGrid) k i = tGrid i - tGrid k`. -/
theorem signedSum_timeStep (tGrid : ℕ → ℝ) (k i : ℕ) :
    signedSum (timeStep tGrid) k i = tGrid i - tGrid k := by
  have hle : ∀ a b : ℕ, a ≤ b → ∑ ℓ ∈ Finset.Ico a b, timeStep tGrid ℓ = tGrid b - tGrid a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m ham ih =>
      rw [Finset.sum_Ico_succ_top ham, ih, timeStep_apply]
      ring
  by_cases h : k ≤ i
  · rw [signedSum_of_le _ h, hle k i h]
  · have hgt : i < k := not_le.mp h
    rw [signedSum_of_gt _ hgt, hle i k hgt.le]
    ring

/-- Spatial quadrature sum `∑_{ℓ=0}^{N-1} g(x_ℓ) ω_ℓ` approximating `∫_{𝒳} g(x) dx`
(Section 4, Eq. (11), lines 192–194). -/
def quadratureIntegral {d : ℕ} (xQuad : ℕ → EuclideanSpace ℝ (Fin d))
    (wQuad : ℕ → ℝ) (N : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range N, g (xQuad ℓ) * wQuad ℓ

/-- Definitional equality unfolding `quadratureIntegral`. -/
theorem quadratureIntegral_def {d : ℕ} (xQuad : ℕ → EuclideanSpace ℝ (Fin d))
    (wQuad : ℕ → ℝ) (N : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    quadratureIntegral xQuad wQuad N g = ∑ ℓ ∈ Finset.range N, g (xQuad ℓ) * wQuad ℓ := rfl

/-- Pointwise evaluation formula for `quadratureIntegral`. -/
@[simp, grind =]
theorem quadratureIntegral_apply {d : ℕ} (xQuad : ℕ → EuclideanSpace ℝ (Fin d))
    (wQuad : ℕ → ℝ) (N : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    quadratureIntegral xQuad wQuad N g = ∑ ℓ ∈ Finset.range N, g (xQuad ℓ) * wQuad ℓ := rfl

end DiscreteGridAndQuadrature

/-! ### Two-Index Discrete Characteristic Flow (Section 4 line 196 & Section 5 Eqs. (17)–(18)) -/

section DiscreteCharacteristics

/-- Discrete total growth increment `G_ℓ := (G₁(C_{1,ℓ}) + G₂(C_{2,ℓ})) (t_{ℓ+1} - t_ℓ)`
(Section 5, line 275). -/
def discreteGrowthInc (G₁ G₂ : ℝ → ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (ℓ : ℕ) : ℝ :=
  (G₁ (C ℓ 0) + G₂ (C ℓ 1)) * timeStep tGrid ℓ

/-- Definitional equality unfolding `discreteGrowthInc`. -/
theorem discreteGrowthInc_def (G₁ G₂ : ℝ → ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (ℓ : ℕ) :
    discreteGrowthInc G₁ G₂ tGrid C ℓ = (G₁ (C ℓ 0) + G₂ (C ℓ 1)) * timeStep tGrid ℓ := rfl

/-- Pointwise evaluation formula for `discreteGrowthInc`. -/
@[simp, grind =]
theorem discreteGrowthInc_apply (G₁ G₂ : ℝ → ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (ℓ : ℕ) :
    discreteGrowthInc G₁ G₂ tGrid C ℓ = (G₁ (C ℓ 0) + G₂ (C ℓ 1)) * timeStep tGrid ℓ := rfl

/-- Transformed discrete radial power base
`x₁ ^ (1 - n) + (1 - n) * signedSum (discreteGrowthInc G₁ G₂ tGrid C) k i`
appearing inside Eq. (17). -/
def discreteRadiusBase (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x₁ : ℝ) (i : ℕ) : ℝ :=
  x₁ ^ (1 - n) + (1 - n) * signedSum (discreteGrowthInc G₁ G₂ tGrid C) k i

/-- Definitional equality unfolding `discreteRadiusBase`. -/
theorem discreteRadiusBase_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x₁ : ℝ) (i : ℕ) :
    discreteRadiusBase G₁ G₂ n tGrid C k x₁ i =
      x₁ ^ (1 - n) + (1 - n) * signedSum (discreteGrowthInc G₁ G₂ tGrid C) k i := rfl

/-- Pointwise evaluation formula for `discreteRadiusBase`. -/
@[simp, grind =]
theorem discreteRadiusBase_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x₁ : ℝ) (i : ℕ) :
    discreteRadiusBase G₁ G₂ n tGrid C k x₁ i =
      x₁ ^ (1 - n) + (1 - n) * signedSum (discreteGrowthInc G₁ G₂ tGrid C) k i := rfl

/-- At `i = k`, `discreteRadiusBase` reduces to `x₁ ^ (1 - n)`. -/
theorem discreteRadiusBase_self (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x₁ : ℝ) :
    discreteRadiusBase G₁ G₂ n tGrid C k x₁ k = x₁ ^ (1 - n) := by
  simp [discreteRadiusBase_apply]

/-- Discrete radial characteristic `ξ̂₁^C(k, x, i)` (Section 5, Eq. (17), lines 263–266). -/
def discreteCharRadius (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℝ :=
  (discreteRadiusBase G₁ G₂ n tGrid C k (x 0) i) ^ (1 / (1 - n))

/-- Definitional equality unfolding `discreteCharRadius`. -/
theorem discreteCharRadius_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    discreteCharRadius G₁ G₂ n tGrid C k x i =
      (discreteRadiusBase G₁ G₂ n tGrid C k (x 0) i) ^ (1 / (1 - n)) := rfl

/-- Pointwise evaluation formula for `discreteCharRadius`. -/
@[simp, grind =]
theorem discreteCharRadius_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    discreteCharRadius G₁ G₂ n tGrid C k x i =
      (discreteRadiusBase G₁ G₂ n tGrid C k (x 0) i) ^ (1 / (1 - n)) := rfl

/-- Initial identity `discreteCharRadius G₁ G₂ n tGrid C k x k = x 0` for `0 < x 0` and `n ≠ 1`. -/
theorem discreteCharRadius_self {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    discreteCharRadius G₁ G₂ n tGrid C k x k = x 0 := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  rw [discreteCharRadius_apply, discreteRadiusBase_self, ← Real.rpow_mul hx0.le,
    mul_one_div_cancel h1n, Real.rpow_one]

/-- Power cancellation `(discreteCharRadius ... i) ^ (1 - n) = discreteRadiusBase ... i` when
`discreteRadiusBase` is positive and `n ≠ 1`. -/
theorem discreteCharRadius_rpow_one_sub {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1)
    {tGrid : ℕ → ℝ} {C : ℕ → Fin 2 → ℝ} {k i : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hbase : 0 < discreteRadiusBase G₁ G₂ n tGrid C k (x 0) i) :
    (discreteCharRadius G₁ G₂ n tGrid C k x i) ^ (1 - n) =
      discreteRadiusBase G₁ G₂ n tGrid C k (x 0) i := by
  have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
  rw [discreteCharRadius_apply, ← Real.rpow_mul hbase.le, one_div_mul_cancel h1n, Real.rpow_one]

/-- Single-step formula for `discreteCharRadius G₁ G₂ n tGrid C k x (k + 1)`
(Section 4, Algorithm 1, line 217). -/
theorem discreteCharRadius_step (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    discreteCharRadius G₁ G₂ n tGrid C k x (k + 1) =
      ((x 0) ^ (1 - n) +
        (1 - n) * timeStep tGrid k * (G₁ (C k 0) + G₂ (C k 1))) ^ (1 / (1 - n)) := by
  simp only [discreteCharRadius_apply, discreteRadiusBase_apply, signedSum_step,
    discreteGrowthInc_apply]
  congr 1
  ring

/-- **Exact radial agreement on piecewise-constant concentrations**:
when `c(s) = C ℓ` on `[tGrid ℓ, tGrid (ℓ + 1))` for `ℓ < N` and `tGrid` is monotone, the
analytical radial characteristic `coprecipCharRadius G₁ G₂ n c (tGrid k) x (tGrid i)` equals
`discreteCharRadius G₁ G₂ n tGrid C k x i` for all `k ≤ i ≤ N`. -/
theorem coprecipCharRadius_eq_discreteCharRadius_of_piecewiseConst
    {G₁ G₂ : ℝ → ℝ} (n : ℝ) {tGrid : ℕ → ℝ} (ht : Monotone tGrid)
    {c : ℝ → Fin 2 → ℝ} {C : ℕ → Fin 2 → ℝ} {N : ℕ}
    (hc_pw : ∀ ℓ < N, ∀ s ∈ Ico (tGrid ℓ) (tGrid (ℓ + 1)), c s = C ℓ)
    (x : EuclideanSpace ℝ (Fin 2)) {k i : ℕ} (hki : k ≤ i) (hiN : i ≤ N) :
    coprecipCharRadius G₁ G₂ n c (tGrid k) x (tGrid i) =
      discreteCharRadius G₁ G₂ n tGrid C k x i := by
  have hint_step : ∀ ℓ < N,
      (∫ s in tGrid ℓ..tGrid (ℓ + 1), (G₁ (c s 0) + G₂ (c s 1))) =
        discreteGrowthInc G₁ G₂ tGrid C ℓ := by
    intro ℓ hℓ
    have hcongr : EqOn (fun s ↦ G₁ (c s 0) + G₂ (c s 1))
        (fun _ ↦ G₁ (C ℓ 0) + G₂ (C ℓ 1)) (Ioo (tGrid ℓ) (tGrid (ℓ + 1))) := by
      intro s hs
      dsimp only
      rw [hc_pw ℓ hℓ s ⟨hs.1.le, hs.2⟩]
    rw [intervalIntegral.integral_of_le (ht (Nat.le_succ ℓ)),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      MeasureTheory.setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (ht (Nat.le_succ ℓ)),
      discreteGrowthInc_apply, timeStep_apply]
    ring
  have hint_eq :
      (∫ s in tGrid k..tGrid i, (G₁ (c s 0) + G₂ (c s 1))) =
        signedSum (discreteGrowthInc G₁ G₂ tGrid C) k i := by
    rw [signedSum_of_le _ hki]
    induction i, hki using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      have hmN : m < N := Nat.lt_of_succ_le hiN
      have hcongr_m : EqOn (fun s ↦ G₁ (c s 0) + G₂ (c s 1))
          (fun _ ↦ G₁ (C m 0) + G₂ (C m 1)) (Ioo (tGrid m) (tGrid (m + 1))) := by
        intro s hs
        dsimp only
        rw [hc_pw m hmN s ⟨hs.1.le, hs.2⟩]
      have hint_m : IntervalIntegrable (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) volume
          (tGrid m) (tGrid (m + 1)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (ht (Nat.le_succ m))]
        exact (MeasureTheory.integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
          hcongr_m.symm measurableSet_Ioo
      have hint_km : IntervalIntegrable (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) volume
          (tGrid k) (tGrid m) := by
        clear ih hcongr_m hint_m
        revert hmN
        induction m, hkm using Nat.le_induction with
        | base => intro _; exact IntervalIntegrable.refl
        | succ r hkr ihr =>
          intro hr1N
          have hrN : r < N := Nat.lt_of_succ_lt hr1N
          have hcr : EqOn (fun s ↦ G₁ (c s 0) + G₂ (c s 1))
              (fun _ ↦ G₁ (C r 0) + G₂ (C r 1)) (Ioo (tGrid r) (tGrid (r + 1))) := by
            intro s hs
            dsimp only
            rw [hc_pw r hrN s ⟨hs.1.le, hs.2⟩]
          have hri : IntervalIntegrable (fun s ↦ G₁ (c s 0) + G₂ (c s 1)) volume
              (tGrid r) (tGrid (r + 1)) := by
            rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (ht (Nat.le_succ r))]
            exact (MeasureTheory.integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
              hcr.symm measurableSet_Ioo
          exact (ihr hrN hrN).trans hri
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_km hint_m,
        ih hmN.le, hint_step m hmN, Finset.sum_Ico_succ_top hkm]
  rw [coprecipCharRadius_apply, coprecipRadiusBase_apply, hint_eq,
    discreteCharRadius_apply, discreteRadiusBase_apply]

/-- Discrete volume-fraction characteristic `ξ̂₂^C(k, x, i)` (Section 5, Eq. (18), lines 267–278).
-/
def discreteCharFraction (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) : ℝ :=
  3 * signedSum (fun ℓ ↦
    (G₁ (C ℓ 0) * timeStep tGrid ℓ / (discreteCharRadius G₁ G₂ n tGrid C k x ℓ) ^ (1 - n)) *
      Real.exp (-3 * signedSum (fun j ↦
        discreteGrowthInc G₁ G₂ tGrid C j / (discreteCharRadius G₁ G₂ n tGrid C k x j) ^ (1 - n))
        ℓ i)) k i +
  x 1 * Real.exp (-3 * signedSum (fun ℓ ↦
    discreteGrowthInc G₁ G₂ tGrid C ℓ / (discreteCharRadius G₁ G₂ n tGrid C k x ℓ) ^ (1 - n)) k i)

/-- Definitional equality unfolding `discreteCharFraction`. -/
theorem discreteCharFraction_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    discreteCharFraction G₁ G₂ n tGrid C k x i =
      3 * signedSum (fun ℓ ↦
        (G₁ (C ℓ 0) * timeStep tGrid ℓ / (discreteCharRadius G₁ G₂ n tGrid C k x ℓ) ^ (1 - n)) *
          Real.exp (-3 * signedSum (fun j ↦
            discreteGrowthInc G₁ G₂ tGrid C j /
              (discreteCharRadius G₁ G₂ n tGrid C k x j) ^ (1 - n)) ℓ i)) k i +
      x 1 * Real.exp (-3 * signedSum (fun ℓ ↦
        discreteGrowthInc G₁ G₂ tGrid C ℓ /
          (discreteCharRadius G₁ G₂ n tGrid C k x ℓ) ^ (1 - n)) k i) := rfl

/-- Pointwise evaluation formula for `discreteCharFraction`. -/
@[simp, grind =]
theorem discreteCharFraction_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    discreteCharFraction G₁ G₂ n tGrid C k x i =
      3 * signedSum (fun ℓ ↦
        (G₁ (C ℓ 0) * timeStep tGrid ℓ / (discreteCharRadius G₁ G₂ n tGrid C k x ℓ) ^ (1 - n)) *
          Real.exp (-3 * signedSum (fun j ↦
            discreteGrowthInc G₁ G₂ tGrid C j /
              (discreteCharRadius G₁ G₂ n tGrid C k x j) ^ (1 - n)) ℓ i)) k i +
      x 1 * Real.exp (-3 * signedSum (fun ℓ ↦
        discreteGrowthInc G₁ G₂ tGrid C ℓ /
          (discreteCharRadius G₁ G₂ n tGrid C k x ℓ) ^ (1 - n)) k i) := rfl

/-- Initial identity `discreteCharFraction G₁ G₂ n tGrid C k x k = x 1`. -/
theorem discreteCharFraction_self (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    discreteCharFraction G₁ G₂ n tGrid C k x k = x 1 := by
  simp [discreteCharFraction_apply]

/-- Single-step formula for `discreteCharFraction G₁ G₂ n tGrid C k x (k + 1)`
(Section 4, Algorithm 1, line 218). -/
theorem discreteCharFraction_step {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    discreteCharFraction G₁ G₂ n tGrid C k x (k + 1) =
      (3 * (G₁ (C k 0) * timeStep tGrid k / (x 0) ^ (1 - n)) + x 1) *
        Real.exp (-3 * ((G₁ (C k 0) + G₂ (C k 1)) * timeStep tGrid k / (x 0) ^ (1 - n))) := by
  simp only [discreteCharFraction_apply, signedSum_step, discreteCharRadius_self hn tGrid C k hx0,
    discreteGrowthInc_apply]
  ring

/-- Two-dimensional two-index discrete characteristic flow `ξ̂^C(k, x, i)`
(Section 4 line 196 & Section 5 Eqs. (17)–(18)). -/
def discreteCharFlow (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[discreteCharRadius G₁ G₂ n tGrid C k x i, discreteCharFraction G₁ G₂ n tGrid C k x i]

/-- Definitional equality unfolding `discreteCharFlow`. -/
theorem discreteCharFlow_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    discreteCharFlow G₁ G₂ n tGrid C k x i =
      !₂[discreteCharRadius G₁ G₂ n tGrid C k x i, discreteCharFraction G₁ G₂ n tGrid C k x i] :=
  rfl

/-- First (radius) coordinate of `discreteCharFlow`. -/
@[simp, grind =]
theorem discreteCharFlow_apply_zero (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    discreteCharFlow G₁ G₂ n tGrid C k x i 0 = discreteCharRadius G₁ G₂ n tGrid C k x i := rfl

/-- Second (composition) coordinate of `discreteCharFlow`. -/
@[simp, grind =]
theorem discreteCharFlow_apply_one (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    discreteCharFlow G₁ G₂ n tGrid C k x i 1 = discreteCharFraction G₁ G₂ n tGrid C k x i := rfl

/-- Initial identity `discreteCharFlow G₁ G₂ n tGrid C k x k = x` for `0 < x 0` and `n ≠ 1`. -/
@[simp]
theorem discreteCharFlow_self {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    discreteCharFlow G₁ G₂ n tGrid C k x k = x := by
  ext j
  fin_cases j
  · exact discreteCharRadius_self hn tGrid C k hx0
  · exact discreteCharFraction_self G₁ G₂ n tGrid C k x

/-- Single-step formula for `discreteCharFlow G₁ G₂ n tGrid C k x (k + 1)` matching Algorithm 1
(Section 4, lines 216–218). -/
theorem discreteCharFlow_step {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    discreteCharFlow G₁ G₂ n tGrid C k x (k + 1) =
      !₂[((x 0) ^ (1 - n) +
            (1 - n) * timeStep tGrid k * (G₁ (C k 0) + G₂ (C k 1))) ^ (1 / (1 - n)),
         (3 * (G₁ (C k 0) * timeStep tGrid k / (x 0) ^ (1 - n)) + x 1) *
            Real.exp (-3 * ((G₁ (C k 0) + G₂ (C k 1)) * timeStep tGrid k / (x 0) ^ (1 - n)))] := by
  ext j
  fin_cases j
  · exact discreteCharRadius_step G₁ G₂ n tGrid C k x
  · exact discreteCharFraction_step hn tGrid C k hx0

/-- **Exact discrete semigroup / cocycle property** of `discreteCharFlow`
(Section 4, line 196):
`discreteCharFlow G₁ G₂ n tGrid C m (discreteCharFlow G₁ G₂ n tGrid C k x m) i =`
`discreteCharFlow G₁ G₂ n tGrid C k x i` for all `k, m, i : ℕ` whenever `n ≠ 1` and
`0 < discreteRadiusBase G₁ G₂ n tGrid C k (x 0) m`. -/
theorem discreteCharFlow_comp {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) {k m i : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hbase_km : 0 < discreteRadiusBase G₁ G₂ n tGrid C k (x 0) m) :
    discreteCharFlow G₁ G₂ n tGrid C m (discreteCharFlow G₁ G₂ n tGrid C k x m) i =
      discreteCharFlow G₁ G₂ n tGrid C k x i := by
  have hbase_eq : ∀ η : ℕ,
      discreteRadiusBase G₁ G₂ n tGrid C m (discreteCharRadius G₁ G₂ n tGrid C k x m) η =
        discreteRadiusBase G₁ G₂ n tGrid C k (x 0) η := by
    intro η
    rw [discreteRadiusBase_apply, discreteCharRadius_rpow_one_sub hn hbase_km,
      discreteRadiusBase_apply, discreteRadiusBase_apply, add_assoc, ← mul_add,
      signedSum_add_adjacent (discreteGrowthInc G₁ G₂ tGrid C) k m η]
  have hrad_eq : ∀ η : ℕ,
      discreteCharRadius G₁ G₂ n tGrid C m (discreteCharFlow G₁ G₂ n tGrid C k x m) η =
        discreteCharRadius G₁ G₂ n tGrid C k x η := by
    intro η
    rw [discreteCharRadius_apply, discreteCharFlow_apply_zero, hbase_eq η,
      discreteCharRadius_apply]
  let A : ℕ → ℝ := fun η ↦
    discreteGrowthInc G₁ G₂ tGrid C η / (discreteCharRadius G₁ G₂ n tGrid C k x η) ^ (1 - n)
  let B : ℕ → ℝ := fun ℓ ↦
    G₁ (C ℓ 0) * timeStep tGrid ℓ / (discreteCharRadius G₁ G₂ n tGrid C k x ℓ) ^ (1 - n)
  ext j
  fin_cases j
  · exact hrad_eq i
  · change discreteCharFlow G₁ G₂ n tGrid C m (discreteCharFlow G₁ G₂ n tGrid C k x m) i 1 =
      discreteCharFlow G₁ G₂ n tGrid C k x i 1
    rw [discreteCharFlow_apply_one, discreteCharFraction_apply]
    simp only [hrad_eq]
    change 3 * signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ i)) m i +
        (3 * signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ m)) k m +
          x 1 * Real.exp (-3 * signedSum A k m)) *
          Real.exp (-3 * signedSum A m i) =
      3 * signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ i)) k i +
        x 1 * Real.exp (-3 * signedSum A k i)
    have hexp_kmi :
        Real.exp (-3 * signedSum A k m) * Real.exp (-3 * signedSum A m i) =
          Real.exp (-3 * signedSum A k i) := by
      rw [← Real.exp_add]
      congr 1
      have hadd := signedSum_add_adjacent A k m i
      linarith
    have hsum_mul :
        signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ m)) k m *
            Real.exp (-3 * signedSum A m i) =
          signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ i)) k m := by
      have hterm : ∀ ℓ : ℕ,
          (B ℓ * Real.exp (-3 * signedSum A ℓ m)) * Real.exp (-3 * signedSum A m i) =
            B ℓ * Real.exp (-3 * signedSum A ℓ i) := by
        intro ℓ
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        have hadd := signedSum_add_adjacent A ℓ m i
        linarith
      by_cases h : k ≤ m
      · rw [signedSum_of_le _ h, signedSum_of_le _ h, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ
      · have hgt : m < k := not_le.mp h
        rw [signedSum_of_gt _ hgt, signedSum_of_gt _ hgt, neg_mul, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun ℓ _ ↦ hterm ℓ
    calc 3 * signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ i)) m i +
            (3 * signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ m)) k m +
              x 1 * Real.exp (-3 * signedSum A k m)) *
              Real.exp (-3 * signedSum A m i)
      _ = 3 * (signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ i)) k m +
            signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ i)) m i) +
            x 1 * (Real.exp (-3 * signedSum A k m) * Real.exp (-3 * signedSum A m i)) := by
          rw [add_mul, mul_assoc 3, hsum_mul]; ring
      _ = 3 * signedSum (fun ℓ ↦ B ℓ * Real.exp (-3 * signedSum A ℓ i)) k i +
            x 1 * Real.exp (-3 * signedSum A k i) := by
          rw [signedSum_add_adjacent, hexp_kmi]

/-- **Forward invariance of the composition interval `[0, 1]`** under `discreteCharFraction`:
for `k ≤ i`, `n < 1`, monotone `tGrid`, nonnegative `G₁, G₂`, `0 < x 0`, and `x 1 ∈ [0, 1]`,
`discreteCharFraction G₁ G₂ n tGrid C k x i ∈ [0, 1]`. -/
theorem discreteCharFraction_mem_Icc {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n < 1)
    {tGrid : ℕ → ℝ} (ht : Monotone tGrid) (C : ℕ → Fin 2 → ℝ)
    {k i : ℕ} (hki : k ≤ i)
    (hG₁_nn : ∀ ℓ ∈ Finset.Ico k i, 0 ≤ G₁ (C ℓ 0))
    (hG₂_nn : ∀ ℓ ∈ Finset.Ico k i, 0 ≤ G₂ (C ℓ 1))
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) (hx1_0 : 0 ≤ x 1) (hx1_1 : x 1 ≤ 1) :
    discreteCharFraction G₁ G₂ n tGrid C k x i ∈ Icc 0 1 := by
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  have hr_pos : ∀ ℓ ∈ Finset.Ico k i, 0 < discreteCharRadius G₁ G₂ n tGrid C k x ℓ := by
    intro ℓ hℓ
    rw [Finset.mem_Ico] at hℓ
    apply Real.rpow_pos_of_pos
    rw [discreteRadiusBase_apply, signedSum_of_le _ hℓ.1]
    have hp : 0 < (x 0) ^ (1 - n) := Real.rpow_pos_of_pos hx0 _
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico k ℓ, discreteGrowthInc G₁ G₂ tGrid C m := by
      refine Finset.sum_nonneg fun m hm ↦ ?_
      rw [Finset.mem_Ico] at hm
      have hm' : m ∈ Finset.Ico k i := Finset.mem_Ico.mpr ⟨hm.1, hm.2.trans hℓ.2⟩
      exact mul_nonneg (add_nonneg (hG₁_nn m hm') (hG₂_nn m hm')) (timeStep_nonneg_of_monotone ht m)
    positivity
  let A : ℕ → ℝ := fun η ↦
    discreteGrowthInc G₁ G₂ tGrid C η / (discreteCharRadius G₁ G₂ n tGrid C k x η) ^ (1 - n)
  let B : ℕ → ℝ := fun ℓ ↦
    G₁ (C ℓ 0) * timeStep tGrid ℓ / (discreteCharRadius G₁ G₂ n tGrid C k x ℓ) ^ (1 - n)
  have hA_nn : ∀ ℓ ∈ Finset.Ico k i, 0 ≤ A ℓ := by
    intro ℓ hℓ
    dsimp only [A]
    refine div_nonneg ?_ (Real.rpow_nonneg (hr_pos ℓ hℓ).le _)
    exact mul_nonneg (add_nonneg (hG₁_nn ℓ hℓ) (hG₂_nn ℓ hℓ)) (timeStep_nonneg_of_monotone ht ℓ)
  have hB_nn : ∀ ℓ ∈ Finset.Ico k i, 0 ≤ B ℓ := by
    intro ℓ hℓ
    dsimp only [B]
    refine div_nonneg ?_ (Real.rpow_nonneg (hr_pos ℓ hℓ).le _)
    exact mul_nonneg (hG₁_nn ℓ hℓ) (timeStep_nonneg_of_monotone ht ℓ)
  have hBA : ∀ ℓ ∈ Finset.Ico k i, B ℓ ≤ A ℓ := by
    intro ℓ hℓ
    dsimp only [B, A, discreteGrowthInc_apply]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (hr_pos ℓ hℓ).le _)
    exact mul_le_mul_of_nonneg_right (by linarith [hG₂_nn ℓ hℓ]) (timeStep_nonneg_of_monotone ht ℓ)
  rw [discreteCharFraction_apply, signedSum_of_le _ hki]
  have hlow : 0 ≤
      3 * ∑ ℓ ∈ Finset.Ico k i, B ℓ * Real.exp (-3 * signedSum A ℓ i) +
        x 1 * Real.exp (-3 * signedSum A k i) := by
    have hs_nn : 0 ≤ ∑ ℓ ∈ Finset.Ico k i, B ℓ * Real.exp (-3 * signedSum A ℓ i) :=
      Finset.sum_nonneg fun ℓ hℓ ↦ mul_nonneg (hB_nn ℓ hℓ) (Real.exp_nonneg _)
    exact add_nonneg (mul_nonneg (by norm_num) hs_nn) (mul_nonneg hx1_0 (Real.exp_nonneg _))
  have hup_dom :
      3 * ∑ ℓ ∈ Finset.Ico k i, B ℓ * Real.exp (-3 * signedSum A ℓ i) +
          x 1 * Real.exp (-3 * signedSum A k i) ≤
        ∑ ℓ ∈ Finset.Ico k i, (3 * A ℓ) * Real.exp (-3 * signedSum A ℓ i) +
          Real.exp (-3 * signedSum A k i) := by
    have hs_le :
        3 * ∑ ℓ ∈ Finset.Ico k i, B ℓ * Real.exp (-3 * signedSum A ℓ i) ≤
          ∑ ℓ ∈ Finset.Ico k i, (3 * A ℓ) * Real.exp (-3 * signedSum A ℓ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hBA ℓ hℓ) (Real.exp_nonneg _)) (by norm_num)
    have hx_le : x 1 * Real.exp (-3 * signedSum A k i) ≤ Real.exp (-3 * signedSum A k i) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hx1_1 (Real.exp_nonneg _)
    linarith
  have htele : ∀ m : ℕ, k ≤ m → m ≤ i →
      ∑ ℓ ∈ Finset.Ico k m, (3 * A ℓ) * Real.exp (-3 * signedSum A ℓ i) +
        Real.exp (-3 * signedSum A k i) ≤ Real.exp (-3 * signedSum A m i) := by
    intro m hkm hmi
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ r hkr ih =>
      rw [Finset.sum_Ico_succ_top hkr]
      have ihr := ih (Nat.le_of_succ_le hmi)
      have hr_mem : r ∈ Finset.Ico k i := Finset.mem_Ico.mpr ⟨hkr, hmi⟩
      have hAr : 0 ≤ 3 * A r := mul_nonneg (by norm_num) (hA_nn r hr_mem)
      have hexp_step :
          Real.exp (-3 * signedSum A r i) =
            Real.exp (-3 * A r) * Real.exp (-3 * signedSum A (r + 1) i) := by
        rw [← Real.exp_add]
        congr 1
        have hadd := signedSum_add_adjacent A r (r + 1) i
        rw [signedSum_step] at hadd
        linarith
      have h1u : (3 * A r + 1) * Real.exp (-3 * A r) ≤ 1 := by
        have hadd1 := Real.add_one_le_exp (3 * A r)
        have hmul := mul_le_mul_of_nonneg_right hadd1 (Real.exp_nonneg (-3 * A r))
        have h0 : 3 * A r + -3 * A r = 0 := by ring
        rw [← Real.exp_add, h0, Real.exp_zero] at hmul
        exact hmul
      calc ∑ ℓ ∈ Finset.Ico k r, (3 * A ℓ) * Real.exp (-3 * signedSum A ℓ i) +
              3 * A r * Real.exp (-3 * signedSum A r i) +
              Real.exp (-3 * signedSum A k i)
        _ = (∑ ℓ ∈ Finset.Ico k r, (3 * A ℓ) * Real.exp (-3 * signedSum A ℓ i) +
              Real.exp (-3 * signedSum A k i)) +
              3 * A r * Real.exp (-3 * signedSum A r i) := by ring
        _ ≤ Real.exp (-3 * signedSum A r i) + 3 * A r * Real.exp (-3 * signedSum A r i) := by
            linarith
        _ = ((3 * A r + 1) * Real.exp (-3 * A r)) * Real.exp (-3 * signedSum A (r + 1) i) := by
            rw [hexp_step]; ring
        _ ≤ 1 * Real.exp (-3 * signedSum A (r + 1) i) :=
            mul_le_mul_of_nonneg_right h1u (Real.exp_nonneg _)
        _ = Real.exp (-3 * signedSum A (r + 1) i) := one_mul _
  have hup_i := htele i hki le_rfl
  rw [signedSum_self, mul_zero, Real.exp_zero] at hup_i
  exact ⟨hlow, hup_dom.trans hup_i⟩

/-- **Forward invariance of `coprecipShapeDomain xₙ`** under `discreteCharFlow`. -/
theorem discreteCharFlow_mem_shapeDomain {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n < 1)
    {tGrid : ℕ → ℝ} (ht : Monotone tGrid) (C : ℕ → Fin 2 → ℝ)
    {xₙ : ℝ} (hxₙ : 0 < xₙ) {k i : ℕ} (hki : k ≤ i)
    (hG₁_nn : ∀ ℓ ∈ Finset.Ico k i, 0 ≤ G₁ (C ℓ 0))
    (hG₂_nn : ∀ ℓ ∈ Finset.Ico k i, 0 ≤ G₂ (C ℓ 1))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ coprecipShapeDomain xₙ) :
    discreteCharFlow G₁ G₂ n tGrid C k x i ∈ coprecipShapeDomain xₙ := by
  obtain ⟨hx0, hx1_0, hx1_1⟩ := mem_coprecipShapeDomain_iff.mp hx
  have hx0_pos : 0 < x 0 := hxₙ.trans_le hx0
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  have hbase_ge : (x 0) ^ (1 - n) ≤ discreteRadiusBase G₁ G₂ n tGrid C k (x 0) i := by
    rw [discreteRadiusBase_apply, signedSum_of_le _ hki]
    have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Ico k i, discreteGrowthInc G₁ G₂ tGrid C ℓ :=
      Finset.sum_nonneg fun ℓ hℓ ↦
        mul_nonneg (add_nonneg (hG₁_nn ℓ hℓ) (hG₂_nn ℓ hℓ)) (timeStep_nonneg_of_monotone ht ℓ)
    linarith [mul_nonneg h1n.le hsum_nn]
  have hrad_ge : x 0 ≤ discreteCharRadius G₁ G₂ n tGrid C k x i := by
    calc x 0 = ((x 0) ^ (1 - n)) ^ (1 / (1 - n)) := by
          rw [← Real.rpow_mul hx0_pos.le, mul_one_div_cancel h1n.ne', Real.rpow_one]
      _ ≤ (discreteRadiusBase G₁ G₂ n tGrid C k (x 0) i) ^ (1 / (1 - n)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hx0_pos.le _) hbase_ge (by positivity)
      _ = discreteCharRadius G₁ G₂ n tGrid C k x i := rfl
  have hfrac := discreteCharFraction_mem_Icc hn ht C hki hG₁_nn hG₂_nn hx0_pos hx1_0 hx1_1
  exact mem_coprecipShapeDomain_iff.mpr ⟨hx0.trans hrad_ge, hfrac.1, hfrac.2⟩

end DiscreteCharacteristics

/-! ### Algorithm 1: Numerical Time-Stepping Scheme (Section 4, lines 199–235) -/

section AlgorithmOne

/-- Discrete concentration evaluation at time node `k` from particle characteristic positions
`ξ : ℕ → EuclideanSpace ℝ (Fin 2)` via quadrature (Section 4, Algorithm 1, lines 208–210 &
220–222). -/
def discreteConcFromChars (reactorVol : ℝ) (speciesDensity : Fin 2 → ℝ)
    (precipMass : ℝ → Fin 2 → ℝ) (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (xQuad : ℕ → EuclideanSpace ℝ (Fin 2))
    (wQuad : ℕ → ℝ) (N_x : ℕ) (tGrid : ℕ → ℝ) (k : ℕ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  !₂[(1 / reactorVol) * precipMass (tGrid k) 0 -
       (speciesDensity 0 / reactorVol) *
         ∑ ℓ ∈ Finset.range N_x, componentVol 0 (ξ ℓ) * q₀ (xQuad ℓ) * wQuad ℓ,
     (1 / reactorVol) * precipMass (tGrid k) 1 -
       (speciesDensity 1 / reactorVol) *
         ∑ ℓ ∈ Finset.range N_x, componentVol 1 (ξ ℓ) * q₀ (xQuad ℓ) * wQuad ℓ]

/-- Evaluation of `discreteConcFromChars` at species index `i : Fin 2`. -/
@[simp, grind =]
theorem discreteConcFromChars_apply (reactorVol : ℝ) (speciesDensity : Fin 2 → ℝ)
    (precipMass : ℝ → Fin 2 → ℝ) (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (xQuad : ℕ → EuclideanSpace ℝ (Fin 2))
    (wQuad : ℕ → ℝ) (N_x : ℕ) (tGrid : ℕ → ℝ) (k : ℕ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    discreteConcFromChars reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
        tGrid k ξ i =
      (1 / reactorVol) * precipMass (tGrid k) i -
        (speciesDensity i / reactorVol) *
          ∑ ℓ ∈ Finset.range N_x, componentVol i (ξ ℓ) * q₀ (xQuad ℓ) * wQuad ℓ := by
  fin_cases i <;> rfl

/-- Initialization state `(ξ̃(·, 0), C_{·, 0})` of Algorithm 1 (Section 4, lines 203–210). -/
def emomInitState (reactorVol : ℝ) (speciesDensity : Fin 2 → ℝ)
    (precipMass : ℝ → Fin 2 → ℝ) (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (xQuad : ℕ → EuclideanSpace ℝ (Fin 2))
    (wQuad : ℕ → ℝ) (N_x : ℕ) (tGrid : ℕ → ℝ) :
    (ℕ → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → ℝ) :=
  (xQuad, discreteConcFromChars reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad
    N_x tGrid 0 xQuad)

/-- Single time-step update `(ξ̃_k, C_k) ↦ (ξ̃_{k+1}, C_{k+1})` of Algorithm 1
(Section 4, lines 214–223). -/
def emomStepState (G₁ G₂ : ℝ → ℝ) (n : ℝ) (reactorVol : ℝ) (speciesDensity : Fin 2 → ℝ)
    (precipMass : ℝ → Fin 2 → ℝ) (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (xQuad : ℕ → EuclideanSpace ℝ (Fin 2))
    (wQuad : ℕ → ℝ) (N_x : ℕ) (tGrid : ℕ → ℝ) (k : ℕ)
    (st : (ℕ → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → ℝ)) :
    (ℕ → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → ℝ) :=
  let ξNext : ℕ → EuclideanSpace ℝ (Fin 2) := fun ℓ ↦
    discreteCharFlow G₁ G₂ n tGrid (fun _ ↦ st.2) k (st.1 ℓ) (k + 1)
  (ξNext, discreteConcFromChars reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad
    N_x tGrid (k + 1) ξNext)

/-- Full recursive trajectory `k ↦ (ξ̃(·, k), C_{·, k})` generated by Algorithm 1
(Section 4, lines 199–224). -/
def emomScheme (G₁ G₂ : ℝ → ℝ) (n : ℝ) (reactorVol : ℝ) (speciesDensity : Fin 2 → ℝ)
    (precipMass : ℝ → Fin 2 → ℝ) (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (xQuad : ℕ → EuclideanSpace ℝ (Fin 2))
    (wQuad : ℕ → ℝ) (N_x : ℕ) (tGrid : ℕ → ℝ) :
    ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) × (Fin 2 → ℝ)
  | 0 => emomInitState reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x tGrid
  | k + 1 =>
    emomStepState G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
      tGrid k (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad
        N_x tGrid k)

/-- Initial characteristic positions of `emomScheme` equal `xQuad`. -/
@[simp]
theorem emomScheme_char_zero (G₁ G₂ : ℝ → ℝ) (n : ℝ) (reactorVol : ℝ)
    (speciesDensity : Fin 2 → ℝ) (precipMass : ℝ → Fin 2 → ℝ)
    (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xQuad : ℕ → EuclideanSpace ℝ (Fin 2)) (wQuad : ℕ → ℝ) (N_x : ℕ) (tGrid : ℕ → ℝ) :
    (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
      tGrid 0).1 = xQuad := rfl

/-- Initial concentrations of `emomScheme` satisfy the quadrature mass balance at `tGrid 0`. -/
@[simp]
theorem emomScheme_conc_zero (G₁ G₂ : ℝ → ℝ) (n : ℝ) (reactorVol : ℝ)
    (speciesDensity : Fin 2 → ℝ) (precipMass : ℝ → Fin 2 → ℝ)
    (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xQuad : ℕ → EuclideanSpace ℝ (Fin 2)) (wQuad : ℕ → ℝ) (N_x : ℕ) (tGrid : ℕ → ℝ) :
    (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
      tGrid 0).2 =
      discreteConcFromChars reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
        tGrid 0 xQuad := rfl

/-- **Exact identification of Algorithm 1 characteristics with `discreteCharFlow`**
(Section 4, line 196, `ξ̃^c(ℓ, k) = ξ̂^C(1, x_ℓ, k)`):
if `n < 1`, `tGrid` is monotone, `xQuad ℓ 0 > 0`, and the concentrations computed by `emomScheme`
yield nonnegative growth rates `G₁, G₂ ≥ 0`, then for every step `k : ℕ`,
`(emomScheme ... k).1 ℓ =`
`discreteCharFlow G₁ G₂ n tGrid (fun m ↦ (emomScheme ... m).2) 0 (xQuad ℓ) k`. -/
theorem emomScheme_char_eq_discreteCharFlow
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n < 1) (reactorVol : ℝ) (speciesDensity : Fin 2 → ℝ)
    (precipMass : ℝ → Fin 2 → ℝ) (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (xQuad : ℕ → EuclideanSpace ℝ (Fin 2))
    (wQuad : ℕ → ℝ) (N_x : ℕ) {tGrid : ℕ → ℝ} (ht : Monotone tGrid)
    {ℓ : ℕ} (hx0 : 0 < xQuad ℓ 0)
    (hG₁_nn : ∀ m : ℕ, 0 ≤ G₁ ((emomScheme G₁ G₂ n reactorVol speciesDensity precipMass
      componentVol q₀ xQuad wQuad N_x tGrid m).2 0))
    (hG₂_nn : ∀ m : ℕ, 0 ≤ G₂ ((emomScheme G₁ G₂ n reactorVol speciesDensity precipMass
      componentVol q₀ xQuad wQuad N_x tGrid m).2 1)) (k : ℕ) :
    (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
      tGrid k).1 ℓ =
      discreteCharFlow G₁ G₂ n tGrid
        (fun m ↦ (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad
          wQuad N_x tGrid m).2) 0 (xQuad ℓ) k := by
  let C : ℕ → Fin 2 → ℝ := fun m ↦
    (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
      tGrid m).2
  have h1n : 0 < 1 - n := sub_pos.mpr hn
  induction k with
  | zero =>
    rw [emomScheme_char_zero, discreteCharFlow_self hn.ne tGrid C 0 hx0]
  | succ m ih =>
    change discreteCharFlow G₁ G₂ n tGrid (fun _ ↦ C m) m
        ((emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
          tGrid m).1 ℓ) (m + 1) =
      discreteCharFlow G₁ G₂ n tGrid C 0 (xQuad ℓ) (m + 1)
    rw [ih]
    have hbase_m : 0 < discreteRadiusBase G₁ G₂ n tGrid C 0 (xQuad ℓ 0) m := by
      rw [discreteRadiusBase_apply, signedSum_of_le _ (Nat.zero_le m)]
      have hp : 0 < (xQuad ℓ 0) ^ (1 - n) := Real.rpow_pos_of_pos hx0 _
      have hs : 0 ≤ ∑ r ∈ Finset.Ico 0 m, discreteGrowthInc G₁ G₂ tGrid C r :=
        Finset.sum_nonneg fun r _ ↦
          mul_nonneg (add_nonneg (hG₁_nn r) (hG₂_nn r)) (timeStep_nonneg_of_monotone ht r)
      positivity
    have hstep_congr :
        discreteCharFlow G₁ G₂ n tGrid (fun _ ↦ C m) m
            (discreteCharFlow G₁ G₂ n tGrid C 0 (xQuad ℓ) m) (m + 1) =
          discreteCharFlow G₁ G₂ n tGrid C m
            (discreteCharFlow G₁ G₂ n tGrid C 0 (xQuad ℓ) m) (m + 1) := by
      have hrm_pos : 0 < discreteCharRadius G₁ G₂ n tGrid C 0 (xQuad ℓ) m :=
        Real.rpow_pos_of_pos hbase_m _
      rw [discreteCharFlow_step hn.ne tGrid (fun _ ↦ C m) m hrm_pos,
        discreteCharFlow_step hn.ne tGrid C m hrm_pos]
    rw [hstep_congr, discreteCharFlow_comp hn.ne tGrid C hbase_m]

/-- **Discrete concentration fixed-point property of Algorithm 1**:
the concentration sequence `C k` computed by `emomScheme` satisfies the quadrature discrete
concentration fixed-point equation at every time step `k`. -/
theorem emomScheme_isDiscreteConcentrationFixedPoint
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n < 1) (reactorVol : ℝ) (speciesDensity : Fin 2 → ℝ)
    (precipMass : ℝ → Fin 2 → ℝ) (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (xQuad : ℕ → EuclideanSpace ℝ (Fin 2))
    (wQuad : ℕ → ℝ) (N_x : ℕ) {tGrid : ℕ → ℝ} (ht : Monotone tGrid)
    (hx0 : ∀ ℓ ∈ Finset.range N_x, 0 < xQuad ℓ 0)
    (hG₁_nn : ∀ m : ℕ, 0 ≤ G₁ ((emomScheme G₁ G₂ n reactorVol speciesDensity precipMass
      componentVol q₀ xQuad wQuad N_x tGrid m).2 0))
    (hG₂_nn : ∀ m : ℕ, 0 ≤ G₂ ((emomScheme G₁ G₂ n reactorVol speciesDensity precipMass
      componentVol q₀ xQuad wQuad N_x tGrid m).2 1)) (k : ℕ) (i : Fin 2) :
    let C : ℕ → Fin 2 → ℝ := fun m ↦
      (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
        tGrid m).2
    C k i = (1 / reactorVol) * precipMass (tGrid k) i -
      (speciesDensity i / reactorVol) *
        ∑ ℓ ∈ Finset.range N_x,
          componentVol i (discreteCharFlow G₁ G₂ n tGrid C 0 (xQuad ℓ) k) *
            q₀ (xQuad ℓ) * wQuad ℓ := by
  intro C
  have hchar : ∀ ℓ ∈ Finset.range N_x,
      (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
        tGrid k).1 ℓ =
        discreteCharFlow G₁ G₂ n tGrid C 0 (xQuad ℓ) k := fun ℓ hℓ ↦
    emomScheme_char_eq_discreteCharFlow hn reactorVol speciesDensity precipMass componentVol q₀
      xQuad wQuad N_x ht (hx0 ℓ hℓ) hG₁_nn hG₂_nn k
  cases k with
  | zero =>
    change discreteConcFromChars reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad
      N_x tGrid 0 xQuad i = _
    rw [discreteConcFromChars_apply]
    congr 2
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [← hchar ℓ hℓ, emomScheme_char_zero]
  | succ m =>
    change discreteConcFromChars reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad
      N_x tGrid (m + 1) _ i = _
    rw [discreteConcFromChars_apply]
    congr 2
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    change componentVol i
        ((emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
          tGrid (m + 1)).1 ℓ) * q₀ (xQuad ℓ) * wQuad ℓ = _
    rw [hchar ℓ hℓ]

/-- **Shape-domain invariance along Algorithm 1**: if `xQuad ℓ ∈ coprecipShapeDomain xₙ` with
`xₙ > 0`, `n < 1`, `tGrid` is monotone, and `G₁, G₂ ≥ 0`, then every discrete characteristic
particle `(emomScheme ... k).1 ℓ` remains in `coprecipShapeDomain xₙ` for all `k`. -/
theorem emomScheme_mem_shapeDomain
    {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n < 1) (reactorVol : ℝ) (speciesDensity : Fin 2 → ℝ)
    (precipMass : ℝ → Fin 2 → ℝ) (componentVol : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (xQuad : ℕ → EuclideanSpace ℝ (Fin 2))
    (wQuad : ℕ → ℝ) (N_x : ℕ) {tGrid : ℕ → ℝ} (ht : Monotone tGrid)
    {xₙ : ℝ} (hxₙ : 0 < xₙ) {ℓ : ℕ} (hxℓ : xQuad ℓ ∈ coprecipShapeDomain xₙ)
    (hG₁_nn : ∀ m : ℕ, 0 ≤ G₁ ((emomScheme G₁ G₂ n reactorVol speciesDensity precipMass
      componentVol q₀ xQuad wQuad N_x tGrid m).2 0))
    (hG₂_nn : ∀ m : ℕ, 0 ≤ G₂ ((emomScheme G₁ G₂ n reactorVol speciesDensity precipMass
      componentVol q₀ xQuad wQuad N_x tGrid m).2 1)) (k : ℕ) :
    (emomScheme G₁ G₂ n reactorVol speciesDensity precipMass componentVol q₀ xQuad wQuad N_x
      tGrid k).1 ℓ ∈ coprecipShapeDomain xₙ := by
  have hx0 : 0 < xQuad ℓ 0 := hxₙ.trans_le (mem_coprecipShapeDomain_iff.mp hxℓ).1
  rw [emomScheme_char_eq_discreteCharFlow hn reactorVol speciesDensity precipMass componentVol q₀
    xQuad wQuad N_x ht hx0 hG₁_nn hG₂_nn k]
  exact discreteCharFlow_mem_shapeDomain hn ht _ hxₙ (Nat.zero_le k)
    (fun m _ ↦ hG₁_nn m) (fun m _ ↦ hG₂_nn m) hxℓ

/-- **Concrete two-step execution witness for Algorithm 1** on size-independent growth (`n = 0`),
`G₁(c) = c`, `G₂(c) = 2 * c`, single quadrature node `xQuad 0 = !₂[1, 1 / 2]` with weight `1`,
and uniform time step `tGrid k = k`. -/
theorem emomScheme_two_step_witness :
    let G₁ : ℝ → ℝ := fun c ↦ c
    let G₂ : ℝ → ℝ := fun c ↦ 2 * c
    let xQuad : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 1 / 2]
    let wQuad : ℕ → ℝ := fun _ ↦ 1
    let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let precipMass : ℝ → Fin 2 → ℝ := fun _ _ ↦ 2
    let st := emomScheme G₁ G₂ 0 1 (fun _ ↦ 1) precipMass coprecipComponentVol q₀ xQuad wQuad 1
      (fun k ↦ (k : ℝ))
    (st 0).2 0 = 2 - (2 / 3) * Real.pi ∧
      (st 1).1 0 0 = 1 + 3 * (2 - (2 / 3) * Real.pi) := by
  intro G₁ G₂ xQuad wQuad q₀ precipMass st
  have hc0 : (st 0).2 0 = 2 - (2 / 3) * Real.pi := by
    change discreteConcFromChars 1 (fun _ ↦ 1) precipMass coprecipComponentVol q₀ xQuad wQuad 1
      (fun k ↦ (k : ℝ)) 0 xQuad 0 = _
    rw [discreteConcFromChars_apply]
    simp only [Finset.range_one, Finset.sum_singleton, xQuad, wQuad, q₀, precipMass,
      coprecipComponentVol_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  have hc1 : (st 0).2 1 = 2 - (2 / 3) * Real.pi := by
    change discreteConcFromChars 1 (fun _ ↦ 1) precipMass coprecipComponentVol q₀ xQuad wQuad 1
      (fun k ↦ (k : ℝ)) 0 xQuad 1 = _
    rw [discreteConcFromChars_apply]
    simp only [Finset.range_one, Finset.sum_singleton, xQuad, wQuad, q₀, precipMass,
      coprecipComponentVol_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    ring
  refine ⟨hc0, ?_⟩
  change (discreteCharFlow G₁ G₂ 0 (fun k ↦ (k : ℝ)) (fun _ ↦ (st 0).2) 0 (xQuad 0) 1) 0 = _
  rw [discreteCharFlow_apply_zero, discreteCharRadius_step]
  simp only [xQuad, G₁, G₂, Matrix.cons_val_zero, timeStep_apply, Nat.cast_zero,
    sub_zero, one_mul, div_one, Real.rpow_one, hc0, hc1]
  ring

/-- Numerical refinement benchmark initial particle number density from Section 4 (line 234):
`q₀(x) = max{1 - (x₁ - 0.1)^2 * 0.05^{-2} + (x₂ - 0.75)^2 * 0.25^{-2}, 0}^2`. -/
def benchmarkInitialDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (max (1 - (x 0 - 0.1) ^ 2 * (0.05 : ℝ)⁻¹ ^ 2 + (x 1 - 0.75) ^ 2 * (0.25 : ℝ)⁻¹ ^ 2) 0) ^ 2

/-- Definitional equality unfolding `benchmarkInitialDensity`. -/
theorem benchmarkInitialDensity_def (x : EuclideanSpace ℝ (Fin 2)) :
    benchmarkInitialDensity x =
      (max (1 - (x 0 - 0.1) ^ 2 * (0.05 : ℝ)⁻¹ ^ 2 +
        (x 1 - 0.75) ^ 2 * (0.25 : ℝ)⁻¹ ^ 2) 0) ^ 2 := rfl

/-- Nonnegativity of `benchmarkInitialDensity`. -/
theorem benchmarkInitialDensity_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ benchmarkInitialDensity x :=
  sq_nonneg _

/-- Continuity of `benchmarkInitialDensity` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_benchmarkInitialDensity : Continuous benchmarkInitialDensity := by
  unfold benchmarkInitialDensity
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact (((continuous_const.sub ((h0.sub continuous_const).pow 2 |>.mul continuous_const)).add
    ((h1.sub continuous_const).pow 2 |>.mul continuous_const)).max continuous_const).pow 2

end AlgorithmOne

/-! ### Discrete PBE Density Reconstruction (Section 5, Eqs. (19)–(20), lines 281–292) -/

section DiscretePbeDensity

/-- Discrete Jacobian exponential factor `Ψ_{i,k}(x)` (Section 5, line 291):
`exp(3 * ∑_{ℓ=0}^{k-1} ((G₁(C_{1,ℓ}) + G₂(C_{2,ℓ})) (t_{ℓ+1} - t_ℓ)) / ξ̂₁^C(i, x, ℓ)^{1-n})`. -/
def discreteJacobianExp (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) : ℝ :=
  Real.exp (3 * ∑ ℓ ∈ Finset.range k,
    discreteGrowthInc G₁ G₂ tGrid C ℓ / (discreteCharRadius G₁ G₂ n tGrid C i x ℓ) ^ (1 - n))

/-- Definitional equality unfolding `discreteJacobianExp`. -/
theorem discreteJacobianExp_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    discreteJacobianExp G₁ G₂ n tGrid C i x k =
      Real.exp (3 * ∑ ℓ ∈ Finset.range k,
        discreteGrowthInc G₁ G₂ tGrid C ℓ /
          (discreteCharRadius G₁ G₂ n tGrid C i x ℓ) ^ (1 - n)) := rfl

/-- Pointwise evaluation formula for `discreteJacobianExp`. -/
@[simp, grind =]
theorem discreteJacobianExp_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    discreteJacobianExp G₁ G₂ n tGrid C i x k =
      Real.exp (3 * ∑ ℓ ∈ Finset.range k,
        discreteGrowthInc G₁ G₂ tGrid C ℓ /
          (discreteCharRadius G₁ G₂ n tGrid C i x ℓ) ^ (1 - n)) := rfl

/-- At `k = 0`, `discreteJacobianExp` equals `1`. -/
theorem discreteJacobianExp_zero (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (i : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    discreteJacobianExp G₁ G₂ n tGrid C i x 0 = 1 := by
  simp [discreteJacobianExp_apply]

/-- Discrete backward-characteristic PBE density approximation at `(t_k, x)`
(Section 5, Eq. (19), lines 283–284):
`q₀(ξ̂^C(k, x, 0)) * (ξ̂₁^C(k, x, 0) / x₁)^n * Ψ_{k,k}(x)`. -/
def discretePbeDensityBackward (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q₀ (discreteCharFlow G₁ G₂ n tGrid C k x 0) *
    (discreteCharRadius G₁ G₂ n tGrid C k x 0 / x 0) ^ n *
    discreteJacobianExp G₁ G₂ n tGrid C k x k

/-- Definitional equality unfolding `discretePbeDensityBackward`. -/
theorem discretePbeDensityBackward_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    discretePbeDensityBackward G₁ G₂ n tGrid C q₀ k x =
      q₀ (discreteCharFlow G₁ G₂ n tGrid C k x 0) *
        (discreteCharRadius G₁ G₂ n tGrid C k x 0 / x 0) ^ n *
        discreteJacobianExp G₁ G₂ n tGrid C k x k := rfl

/-- Pointwise evaluation formula for `discretePbeDensityBackward`. -/
@[simp, grind =]
theorem discretePbeDensityBackward_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    discretePbeDensityBackward G₁ G₂ n tGrid C q₀ k x =
      q₀ (discreteCharFlow G₁ G₂ n tGrid C k x 0) *
        (discreteCharRadius G₁ G₂ n tGrid C k x 0 / x 0) ^ n *
        discreteJacobianExp G₁ G₂ n tGrid C k x k := rfl

/-- Discrete forward-characteristic PBE density approximation at `(t_k, ξ̂^C(0, x, k))`
(Section 5, Eq. (20), lines 285–286):
`q₀(x) * (x₁ / ξ̂₁^C(0, x, k))^n * Ψ_{0,k}(x)`. -/
def discretePbeDensityForward (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  q₀ x *
    (x 0 / discreteCharRadius G₁ G₂ n tGrid C 0 x k) ^ n *
    discreteJacobianExp G₁ G₂ n tGrid C 0 x k

/-- Definitional equality unfolding `discretePbeDensityForward`. -/
theorem discretePbeDensityForward_def (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    discretePbeDensityForward G₁ G₂ n tGrid C q₀ k x =
      q₀ x *
        (x 0 / discreteCharRadius G₁ G₂ n tGrid C 0 x k) ^ n *
        discreteJacobianExp G₁ G₂ n tGrid C 0 x k := rfl

/-- Pointwise evaluation formula for `discretePbeDensityForward`. -/
@[simp, grind =]
theorem discretePbeDensityForward_apply (G₁ G₂ : ℝ → ℝ) (n : ℝ) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    discretePbeDensityForward G₁ G₂ n tGrid C q₀ k x =
      q₀ x *
        (x 0 / discreteCharRadius G₁ G₂ n tGrid C 0 x k) ^ n *
        discreteJacobianExp G₁ G₂ n tGrid C 0 x k := rfl

/-- At `k = 0`, `discretePbeDensityBackward` recovers `q₀ x` for `0 < x 0` and `n ≠ 1`. -/
theorem discretePbeDensityBackward_zero {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    discretePbeDensityBackward G₁ G₂ n tGrid C q₀ 0 x = q₀ x := by
  rw [discretePbeDensityBackward_apply, discreteCharFlow_self hn tGrid C 0 hx0,
    discreteCharRadius_self hn tGrid C 0 hx0, div_self hx0.ne', Real.one_rpow,
    discreteJacobianExp_zero, mul_one, mul_one]

/-- At `k = 0`, `discretePbeDensityForward` recovers `q₀ x` for `0 < x 0` and `n ≠ 1`. -/
theorem discretePbeDensityForward_zero {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1) (tGrid : ℕ → ℝ)
    (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    discretePbeDensityForward G₁ G₂ n tGrid C q₀ 0 x = q₀ x := by
  rw [discretePbeDensityForward_apply, discreteCharRadius_self hn tGrid C 0 hx0,
    div_self hx0.ne', Real.one_rpow, discreteJacobianExp_zero, mul_one, mul_one]

/-- **Exact consistency between forward and backward discrete PBE density approximations**
(Section 5, Eqs. (19)–(20)): when `0 < discreteRadiusBase G₁ G₂ n tGrid C 0 (x 0) k`,
`discretePbeDensityBackward G₁ G₂ n tGrid C q₀ k (discreteCharFlow G₁ G₂ n tGrid C 0 x k) =`
`discretePbeDensityForward G₁ G₂ n tGrid C q₀ k x`. -/
theorem discretePbeDensityForward_eq_backward {G₁ G₂ : ℝ → ℝ} {n : ℝ} (hn : n ≠ 1)
    (tGrid : ℕ → ℝ) (C : ℕ → Fin 2 → ℝ) (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    {k : ℕ} {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0)
    (hbase_0k : 0 < discreteRadiusBase G₁ G₂ n tGrid C 0 (x 0) k) :
    discretePbeDensityBackward G₁ G₂ n tGrid C q₀ k (discreteCharFlow G₁ G₂ n tGrid C 0 x k) =
      discretePbeDensityForward G₁ G₂ n tGrid C q₀ k x := by
  have hcomp_0 :
      discreteCharFlow G₁ G₂ n tGrid C k (discreteCharFlow G₁ G₂ n tGrid C 0 x k) 0 = x := by
    rw [discreteCharFlow_comp hn tGrid C hbase_0k, discreteCharFlow_self hn tGrid C 0 hx0]
  have hrad_comp : ∀ ℓ : ℕ,
      discreteCharRadius G₁ G₂ n tGrid C k (discreteCharFlow G₁ G₂ n tGrid C 0 x k) ℓ =
        discreteCharRadius G₁ G₂ n tGrid C 0 x ℓ := by
    intro ℓ
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (discreteCharFlow_comp hn tGrid C (i := ℓ) hbase_0k)
    simpa only [discreteCharFlow_apply_zero] using hc
  rw [discretePbeDensityBackward_apply, discretePbeDensityForward_apply, hcomp_0,
    discreteCharFlow_apply_zero, hrad_comp 0, discreteCharRadius_self hn tGrid C 0 hx0]
  congr 1
  simp only [discreteJacobianExp_apply, hrad_comp]

/-- When `G₁ = 0` and `G₂ = 0`, `discretePbeDensityBackward` agrees identically with the continuous
pullback density `TauCeti.PDE.charDensity q₀ (coprecipCharFlow G₁ G₂ n c)` on `x 0 > 0`. -/
theorem discretePbeDensityBackward_eq_charDensity_of_zero_growth
    {n : ℝ} (hn : n ≠ 1) (tGrid : ℕ → ℝ) (C : ℕ → Fin 2 → ℝ) (c : ℝ → Fin 2 → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx0 : 0 < x 0) :
    discretePbeDensityBackward (fun _ ↦ 0) (fun _ ↦ 0) n tGrid C q₀ k x =
      TauCeti.PDE.charDensity q₀ (coprecipCharFlow (fun _ ↦ 0) (fun _ ↦ 0) n c)
        (tGrid k) x := by
  have hdisc_rad : ∀ ℓ : ℕ,
      discreteCharRadius (fun _ ↦ 0) (fun _ ↦ 0) n tGrid C k x ℓ = x 0 := by
    intro ℓ
    have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
    have hsum0 : signedSum (discreteGrowthInc (fun _ ↦ 0) (fun _ ↦ 0) tGrid C) k ℓ = 0 := by
      by_cases h : k ≤ ℓ <;> simp [signedSum_apply, h, discreteGrowthInc_apply]
    rw [discreteCharRadius_apply, discreteRadiusBase_apply, hsum0, mul_zero, add_zero,
      ← Real.rpow_mul hx0.le, mul_one_div_cancel h1n, Real.rpow_one]
  have hdisc_flow :
      discreteCharFlow (fun _ ↦ 0) (fun _ ↦ 0) n tGrid C k x 0 = x := by
    ext j
    fin_cases j
    · exact hdisc_rad 0
    · simp [discreteCharFlow_apply_one, discreteCharFraction_apply, discreteGrowthInc_apply]
  have hcont_base : ∀ ω : ℝ,
      coprecipRadiusBase (fun _ ↦ 0) (fun _ ↦ 0) n c (tGrid k) (x 0) ω = (x 0) ^ (1 - n) := by
    intro ω
    simp [coprecipRadiusBase_apply]
  have hcont_rad : ∀ ω : ℝ,
      coprecipCharRadius (fun _ ↦ 0) (fun _ ↦ 0) n c (tGrid k) x ω = x 0 := by
    intro ω
    have h1n : 1 - n ≠ 0 := sub_ne_zero.mpr hn.symm
    rw [coprecipCharRadius_apply, hcont_base ω, ← Real.rpow_mul hx0.le,
      mul_one_div_cancel h1n, Real.rpow_one]
  have hcont_flow :
      coprecipCharFlow (fun _ ↦ 0) (fun _ ↦ 0) n c (tGrid k) x 0 = x := by
    ext j
    fin_cases j
    · exact hcont_rad 0
    · simp [coprecipCharFlow_apply_one, coprecipCharFraction_apply]
  have hdet :
      (fderiv ℝ (fun y ↦ coprecipCharFlow (fun _ ↦ 0) (fun _ ↦ 0) n c (tGrid k) y 0)
        x).det = 1 := by
    rw [det_fderiv_coprecipCharFlow_eq_rpow hn continuous_const continuous_const hx0
      (fun ω _ ↦ by rw [hcont_base ω]; exact Real.rpow_pos_of_pos hx0 _),
      hcont_rad 0, div_self hx0.ne', Real.one_rpow]
  rw [discretePbeDensityBackward_apply, hdisc_flow, hdisc_rad 0, div_self hx0.ne', Real.one_rpow,
    TauCeti.PDE.charDensity_apply, hcont_flow, hdet]
  simp [discreteJacobianExp_apply, discreteGrowthInc_apply]

end DiscretePbeDensity

end Papers.arxiv_2304_10761
