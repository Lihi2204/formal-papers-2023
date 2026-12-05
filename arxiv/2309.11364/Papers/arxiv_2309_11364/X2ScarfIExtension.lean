module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne,
   "Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
   background", arXiv:2309.11364 (rat-ext-PDM-1-copie.tex; Phys. Scr. 98 (2023) 125264),
   https://arxiv.org/abs/2309.11364.
   Original paper copyright (c) 2023 C. Quesne, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import Papers.arxiv_2309_11364.ScarfI

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# `X₂`-Jacobi Rational Extensions of the Scarf I Quantum Well (`arXiv:2309.11364`, Section 3)

Formalizes the three families (Types I, II, III) of rationally extended Scarf I Schrödinger
potentials on `(-π/2, π/2)` associated with `X₂`-Jacobi exceptional orthogonal polynomials from
Section 3, eqs. (3.11)–(3.14), of C. Quesne, *Rational extensions of an oscillator-shaped quantum
well potential in a position-dependent mass background* (`arXiv:2309.11364`,
`rat-ext-PDM-1-copie.tex`):
the rational terms `scarfIX2Num1*`, `scarfIX2Num2*`, `scarfIX2Denom*`, `scarfIX2Rat*`, and
`scarfIX2Potential*`, strict positivity of all three denominators on `ℝ`, exact Darboux seed
eigenfunctions and `darbouxPotential` identities, normalized eigenfunctions `scarfIX2Wave*`
(including the Type III ground state at `n = -2` and excited states `1 ≤ n`), isospectral
Schrödinger eigenvalue equations, `C^2` regularity, Dirichlet boundary vanishing at `±π/2`, exact
`L²(-π/2, π/2)` orthonormality via integration by parts, and the concrete `(A, B) = (7/2, 3/2)`
benchmark witness.

## Main declarations

* Potentials & denominators: `scarfIX2Num1*`, `scarfIX2Num2*`, `scarfIX2Denom*`, `scarfIX2Rat*`,
  `scarfIX2Potential*` (`* ∈ {I, II, III}`), `scarfIX2DenomI_pos`, `scarfIX2DenomII_pos`,
  `scarfIX2DenomIII_pos`.
* Darboux seeds & potential identities: `scarfIX2Seed*`, `scarfIX2Seed*_pos`,
  `contDiffAt_scarfIX2Seed*`, `schrodingerOp_scarfIX2Seed*`, `darbouxPotential_scarfIX2Seed*`.
* Eigenfunctions, spectrum & `L²` orthonormality: `scarfIEnergyZ`, `scarfIX2GroundUnnormIII`,
  `scarfIX2GroundNormIII`, `scarfIX2Wave*`, `schrodingerOp_scarfIX2Wave*`,
  `contDiffAt_scarfIX2Wave*`, `tendsto_scarfIX2Wave*_pi_div_two`,
  `tendsto_scarfIX2Wave*_neg_pi_div_two`, `integrableOn_scarfIX2Wave*_mul`,
  `integral_scarfIX2Wave*_mul_Ioo`, `scarfIX2_benchmark_witness`.

## Source correspondence

* `rat-ext-PDM-1-copie.tex`, Section 3, eqs. (3.11)–(3.14):
  - Eq. (3.11): `scarfIX2RatI`, `scarfIX2RatII`, `scarfIX2RatIII`, `scarfIX2Potential*`.
  - Eq. (3.12) (Type I, `1 < B < A - 1`): `scarfIX2Num1I`, `scarfIX2Num2I`, `scarfIX2DenomI`,
    `scarfIX2DenomI_pos`, `scarfIX2SeedI`, `scarfIX2WaveI`, and spectral/orthonormality theorems.
  - Eq. (3.13) (Type II, `0 < B < A - 3 / 2`): `scarfIX2Num1II`, `scarfIX2Num2II`,
    `scarfIX2DenomII`, `scarfIX2DenomII_pos`, `scarfIX2SeedII`, `scarfIX2WaveII`, and
    spectral/orthonormality theorems.
  - Eq. (3.14) (Type III, `0 < B < A - 3 / 2`, `n = -2, 1, 2, ...`): `scarfIX2Num1III`,
    `scarfIX2Num2III`, `scarfIX2DenomIII`, `scarfIX2DenomIII_pos`, `scarfIX2SeedIII`,
    `scarfIEnergyZ`, `scarfIX2GroundUnnormIII`, `scarfIX2GroundNormIII`, `scarfIX2WaveIII`, and
    spectral/orthonormality theorems.
  - `\label{eq:pot-ext}` (eq. (3.7), `ω = a = 1, b = 3` benchmark, `(A, B) = (7/2, 3/2)`):
    `scarfIX2_benchmark_witness`.

## Formalization Notes

None.
-/

public section

open ODE Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2309_11364

/-! ### 1. Potentials and Denominator Positivity for Types I, II, and III -/

/-- Type I `X₂`-Scarf I numerator `N₁(u)`. -/
noncomputable def scarfIX2Num1I (A B u : ℝ) : ℝ := -4 * ((2 * A - 1) * (2 * B - 1) * (2 * B - 2) *
  Real.sin u + 2 * (2 * A - 1) ^ 2 - (2 * B - 2) ^ 2 * (2 * B + 1))
/-- Definitional formula for `scarfIX2Num1I`. -/
theorem scarfIX2Num1I_def (A B : ℝ) : scarfIX2Num1I A B = fun u ↦ -4 * ((2 * A - 1) *
    (2 * B - 1) * (2 * B - 2) * Real.sin u + 2 * (2 * A - 1) ^ 2 -
    (2 * B - 2) ^ 2 * (2 * B + 1)) := (rfl)
/-- Pointwise formula for `scarfIX2Num1I`. -/
@[simp, grind =] theorem scarfIX2Num1I_apply (A B u : ℝ) : scarfIX2Num1I A B u = -4 *
    ((2 * A - 1) * (2 * B - 1) * (2 * B - 2) * Real.sin u + 2 * (2 * A - 1) ^ 2 -
    (2 * B - 2) ^ 2 * (2 * B + 1)) := (rfl)

/-- Type I `X₂`-Scarf I numerator `N₂(u)`. -/
noncomputable def scarfIX2Num2I (A B u : ℝ) : ℝ := -8 * (2 * B - 2) * (2 * A - 2 * B + 1) *
  (2 * A + 2 * B - 3) * (2 * (2 * A - 1) * (2 * B - 1) * Real.sin u - (2 * A - 1) ^ 2 -
    2 * B * (2 * B - 2))
/-- Definitional formula for `scarfIX2Num2I`. -/
theorem scarfIX2Num2I_def (A B : ℝ) : scarfIX2Num2I A B = fun u ↦ -8 * (2 * B - 2) *
    (2 * A - 2 * B + 1) * (2 * A + 2 * B - 3) * (2 * (2 * A - 1) * (2 * B - 1) * Real.sin u -
    (2 * A - 1) ^ 2 - 2 * B * (2 * B - 2)) := (rfl)
/-- Pointwise formula for `scarfIX2Num2I`. -/
@[simp, grind =] theorem scarfIX2Num2I_apply (A B u : ℝ) : scarfIX2Num2I A B u = -8 *
    (2 * B - 2) * (2 * A - 2 * B + 1) * (2 * A + 2 * B - 3) * (2 * (2 * A - 1) * (2 * B - 1) *
    Real.sin u - (2 * A - 1) ^ 2 - 2 * B * (2 * B - 2)) := (rfl)

/-- Type I `X₂`-Scarf I denominator `D(u)`. -/
noncomputable def scarfIX2DenomI (A B u : ℝ) : ℝ := (2 * B - 1) * ((2 * B - 2) * Real.sin u -
  (2 * A - 1)) ^ 2 - (2 * A - 2 * B + 1) * (2 * A + 2 * B - 3)
/-- Definitional formula for `scarfIX2DenomI`. -/
theorem scarfIX2DenomI_def (A B : ℝ) : scarfIX2DenomI A B = fun u ↦ (2 * B - 1) *
    ((2 * B - 2) * Real.sin u - (2 * A - 1)) ^ 2 - (2 * A - 2 * B + 1) * (2 * A + 2 * B - 3) :=
  (rfl)
/-- Pointwise formula for `scarfIX2DenomI`. -/
@[simp, grind =] theorem scarfIX2DenomI_apply (A B u : ℝ) : scarfIX2DenomI A B u = (2 * B - 1) *
    ((2 * B - 2) * Real.sin u - (2 * A - 1)) ^ 2 - (2 * A - 2 * B + 1) * (2 * A + 2 * B - 3) :=
  (rfl)

/-- Type I `X₂`-Scarf I rational potential correction `U_rat(u)`. -/
noncomputable def scarfIX2RatI (A B u : ℝ) : ℝ :=
  scarfIX2Num1I A B u / scarfIX2DenomI A B u + scarfIX2Num2I A B u / scarfIX2DenomI A B u ^ 2
/-- Definitional formula for `scarfIX2RatI`. -/
theorem scarfIX2RatI_def (A B : ℝ) : scarfIX2RatI A B = fun u ↦ scarfIX2Num1I A B u /
    scarfIX2DenomI A B u + scarfIX2Num2I A B u / scarfIX2DenomI A B u ^ 2 := (rfl)
/-- Pointwise formula for `scarfIX2RatI`. -/
@[simp, grind =] theorem scarfIX2RatI_apply (A B u : ℝ) : scarfIX2RatI A B u =
    scarfIX2Num1I A B u / scarfIX2DenomI A B u + scarfIX2Num2I A B u / scarfIX2DenomI A B u ^ 2 :=
  (rfl)

/-- Type I `X₂`-Scarf I rationally extended potential `U_ext(u) = U(u) + U_rat(u)`. -/
noncomputable def scarfIX2PotentialI (A B u : ℝ) : ℝ := scarfIPotential A B u + scarfIX2RatI A B u
/-- Definitional formula for `scarfIX2PotentialI`. -/
theorem scarfIX2PotentialI_def (A B : ℝ) :
    scarfIX2PotentialI A B = fun u ↦ scarfIPotential A B u + scarfIX2RatI A B u := (rfl)
/-- Pointwise formula for `scarfIX2PotentialI`. -/
@[simp, grind =] theorem scarfIX2PotentialI_apply (A B u : ℝ) :
    scarfIX2PotentialI A B u = scarfIPotential A B u + scarfIX2RatI A B u := (rfl)

/-- Type II `X₂`-Scarf I numerator `N₁(u)`. -/
noncomputable def scarfIX2Num1II (A B u : ℝ) : ℝ := -4 * ((2 * A - 1) * (2 * B + 1) *
  (2 * B + 2) * Real.sin u - 2 * (2 * A - 1) ^ 2 - (2 * B + 2) ^ 2 * (2 * B - 1))
/-- Definitional formula for `scarfIX2Num1II`. -/
theorem scarfIX2Num1II_def (A B : ℝ) : scarfIX2Num1II A B = fun u ↦ -4 * ((2 * A - 1) *
    (2 * B + 1) * (2 * B + 2) * Real.sin u - 2 * (2 * A - 1) ^ 2 -
    (2 * B + 2) ^ 2 * (2 * B - 1)) := (rfl)
/-- Pointwise formula for `scarfIX2Num1II`. -/
@[simp, grind =] theorem scarfIX2Num1II_apply (A B u : ℝ) : scarfIX2Num1II A B u = -4 *
    ((2 * A - 1) * (2 * B + 1) * (2 * B + 2) * Real.sin u - 2 * (2 * A - 1) ^ 2 -
    (2 * B + 2) ^ 2 * (2 * B - 1)) := (rfl)

/-- Type II `X₂`-Scarf I numerator `N₂(u)`. -/
noncomputable def scarfIX2Num2II (A B u : ℝ) : ℝ := 8 * (2 * B + 2) * (2 * A - 2 * B - 3) *
  (2 * A + 2 * B + 1) * (2 * (2 * A - 1) * (2 * B + 1) * Real.sin u - (2 * A - 1) ^ 2 -
    2 * B * (2 * B + 2))
/-- Definitional formula for `scarfIX2Num2II`. -/
theorem scarfIX2Num2II_def (A B : ℝ) : scarfIX2Num2II A B = fun u ↦ 8 * (2 * B + 2) *
    (2 * A - 2 * B - 3) * (2 * A + 2 * B + 1) * (2 * (2 * A - 1) * (2 * B + 1) * Real.sin u -
    (2 * A - 1) ^ 2 - 2 * B * (2 * B + 2)) := (rfl)
/-- Pointwise formula for `scarfIX2Num2II`. -/
@[simp, grind =] theorem scarfIX2Num2II_apply (A B u : ℝ) : scarfIX2Num2II A B u = 8 *
    (2 * B + 2) * (2 * A - 2 * B - 3) * (2 * A + 2 * B + 1) * (2 * (2 * A - 1) * (2 * B + 1) *
    Real.sin u - (2 * A - 1) ^ 2 - 2 * B * (2 * B + 2)) := (rfl)

/-- Type II `X₂`-Scarf I denominator `D(u)`. -/
noncomputable def scarfIX2DenomII (A B u : ℝ) : ℝ := (2 * B + 1) * ((2 * B + 2) * Real.sin u -
  (2 * A - 1)) ^ 2 + (2 * A - 2 * B - 3) * (2 * A + 2 * B + 1)
/-- Definitional formula for `scarfIX2DenomII`. -/
theorem scarfIX2DenomII_def (A B : ℝ) : scarfIX2DenomII A B = fun u ↦ (2 * B + 1) *
    ((2 * B + 2) * Real.sin u - (2 * A - 1)) ^ 2 + (2 * A - 2 * B - 3) * (2 * A + 2 * B + 1) :=
  (rfl)
/-- Pointwise formula for `scarfIX2DenomII`. -/
@[simp, grind =] theorem scarfIX2DenomII_apply (A B u : ℝ) : scarfIX2DenomII A B u = (2 * B + 1) *
    ((2 * B + 2) * Real.sin u - (2 * A - 1)) ^ 2 + (2 * A - 2 * B - 3) * (2 * A + 2 * B + 1) :=
  (rfl)

/-- Type II `X₂`-Scarf I rational potential correction `U_rat(u)`. -/
noncomputable def scarfIX2RatII (A B u : ℝ) : ℝ :=
  scarfIX2Num1II A B u / scarfIX2DenomII A B u + scarfIX2Num2II A B u / scarfIX2DenomII A B u ^ 2
/-- Definitional formula for `scarfIX2RatII`. -/
theorem scarfIX2RatII_def (A B : ℝ) : scarfIX2RatII A B = fun u ↦ scarfIX2Num1II A B u /
    scarfIX2DenomII A B u + scarfIX2Num2II A B u / scarfIX2DenomII A B u ^ 2 := (rfl)
/-- Pointwise formula for `scarfIX2RatII`. -/
@[simp, grind =] theorem scarfIX2RatII_apply (A B u : ℝ) : scarfIX2RatII A B u =
    scarfIX2Num1II A B u / scarfIX2DenomII A B u +
      scarfIX2Num2II A B u / scarfIX2DenomII A B u ^ 2 := (rfl)

/-- Type II `X₂`-Scarf I rationally extended potential `U_ext(u) = U(u) + U_rat(u)`. -/
noncomputable def scarfIX2PotentialII (A B u : ℝ) : ℝ :=
  scarfIPotential A B u + scarfIX2RatII A B u
/-- Definitional formula for `scarfIX2PotentialII`. -/
theorem scarfIX2PotentialII_def (A B : ℝ) :
    scarfIX2PotentialII A B = fun u ↦ scarfIPotential A B u + scarfIX2RatII A B u := (rfl)
/-- Pointwise formula for `scarfIX2PotentialII`. -/
@[simp, grind =] theorem scarfIX2PotentialII_apply (A B u : ℝ) :
    scarfIX2PotentialII A B u = scarfIPotential A B u + scarfIX2RatII A B u := (rfl)

/-- Type III `X₂`-Scarf I numerator `N₁(u)`. -/
noncomputable def scarfIX2Num1III (A B u : ℝ) : ℝ :=
  -8 * (B * (2 * A - 2) * (2 * A - 3) * Real.sin u - A * (2 * A - 3) ^ 2 + 4 * B ^ 2)
/-- Definitional formula for `scarfIX2Num1III`. -/
theorem scarfIX2Num1III_def (A B : ℝ) : scarfIX2Num1III A B = fun u ↦ -8 * (B * (2 * A - 2) *
    (2 * A - 3) * Real.sin u - A * (2 * A - 3) ^ 2 + 4 * B ^ 2) := (rfl)
/-- Pointwise formula for `scarfIX2Num1III`. -/
@[simp, grind =] theorem scarfIX2Num1III_apply (A B u : ℝ) : scarfIX2Num1III A B u = -8 * (B *
    (2 * A - 2) * (2 * A - 3) * Real.sin u - A * (2 * A - 3) ^ 2 + 4 * B ^ 2) := (rfl)

/-- Type III `X₂`-Scarf I numerator `N₂(u)`. -/
noncomputable def scarfIX2Num2III (A B u : ℝ) : ℝ := 8 * (2 * A - 3) * (2 * A - 2 * B - 3) *
  (2 * A + 2 * B - 3) * (4 * B * (2 * A - 2) * Real.sin u - 4 * B ^ 2 - (2 * A - 1) * (2 * A - 3))
/-- Definitional formula for `scarfIX2Num2III`. -/
theorem scarfIX2Num2III_def (A B : ℝ) : scarfIX2Num2III A B = fun u ↦ 8 * (2 * A - 3) *
    (2 * A - 2 * B - 3) * (2 * A + 2 * B - 3) * (4 * B * (2 * A - 2) * Real.sin u -
    4 * B ^ 2 - (2 * A - 1) * (2 * A - 3)) := (rfl)
/-- Pointwise formula for `scarfIX2Num2III`. -/
@[simp, grind =] theorem scarfIX2Num2III_apply (A B u : ℝ) : scarfIX2Num2III A B u = 8 *
    (2 * A - 3) * (2 * A - 2 * B - 3) * (2 * A + 2 * B - 3) * (4 * B * (2 * A - 2) * Real.sin u -
    4 * B ^ 2 - (2 * A - 1) * (2 * A - 3)) := (rfl)

/-- Type III `X₂`-Scarf I denominator `D(u)`. -/
noncomputable def scarfIX2DenomIII (A B u : ℝ) : ℝ :=
  (2 * A - 2) * ((2 * A - 3) * Real.sin u - 2 * B) ^ 2 + (2 * A - 2 * B - 3) * (2 * A + 2 * B - 3)
/-- Definitional formula for `scarfIX2DenomIII`. -/
theorem scarfIX2DenomIII_def (A B : ℝ) : scarfIX2DenomIII A B = fun u ↦ (2 * A - 2) *
    ((2 * A - 3) * Real.sin u - 2 * B) ^ 2 + (2 * A - 2 * B - 3) * (2 * A + 2 * B - 3) := (rfl)
/-- Pointwise formula for `scarfIX2DenomIII`. -/
@[simp, grind =] theorem scarfIX2DenomIII_apply (A B u : ℝ) : scarfIX2DenomIII A B u =
    (2 * A - 2) * ((2 * A - 3) * Real.sin u - 2 * B) ^ 2 +
      (2 * A - 2 * B - 3) * (2 * A + 2 * B - 3) := (rfl)

/-- Type III `X₂`-Scarf I rational potential correction `U_rat(u)`. -/
noncomputable def scarfIX2RatIII (A B u : ℝ) : ℝ :=
  scarfIX2Num1III A B u / scarfIX2DenomIII A B u +
    scarfIX2Num2III A B u / scarfIX2DenomIII A B u ^ 2
/-- Definitional formula for `scarfIX2RatIII`. -/
theorem scarfIX2RatIII_def (A B : ℝ) : scarfIX2RatIII A B = fun u ↦ scarfIX2Num1III A B u /
    scarfIX2DenomIII A B u + scarfIX2Num2III A B u / scarfIX2DenomIII A B u ^ 2 := (rfl)
/-- Pointwise formula for `scarfIX2RatIII`. -/
@[simp, grind =] theorem scarfIX2RatIII_apply (A B u : ℝ) : scarfIX2RatIII A B u =
    scarfIX2Num1III A B u / scarfIX2DenomIII A B u +
      scarfIX2Num2III A B u / scarfIX2DenomIII A B u ^ 2 := (rfl)

/-- Type III `X₂`-Scarf I rationally extended potential `U_ext(u) = U(u) + U_rat(u)`. -/
noncomputable def scarfIX2PotentialIII (A B u : ℝ) : ℝ :=
  scarfIPotential A B u + scarfIX2RatIII A B u
/-- Definitional formula for `scarfIX2PotentialIII`. -/
theorem scarfIX2PotentialIII_def (A B : ℝ) :
    scarfIX2PotentialIII A B = fun u ↦ scarfIPotential A B u + scarfIX2RatIII A B u := (rfl)
/-- Pointwise formula for `scarfIX2PotentialIII`. -/
@[simp, grind =] theorem scarfIX2PotentialIII_apply (A B u : ℝ) :
    scarfIX2PotentialIII A B u = scarfIPotential A B u + scarfIX2RatIII A B u := (rfl)

/-- Strict positivity of `scarfIX2DenomI` on `ℝ` whenever `1 < B < A - 1`. -/
theorem scarfIX2DenomI_pos {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (u : ℝ) :
    0 < scarfIX2DenomI A B u := by
  have hmul := mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ 2 * B - 2) (Real.sin_le_one u)
  have hsq : (2 * A - 2 * B + 1) ^ 2 ≤ ((2 * B - 2) * Real.sin u - (2 * A - 1)) ^ 2 := by
    nlinarith [show (0 : ℝ) < 2 * A - 2 * B + 1 by linarith]
  have hle := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * B - 1)
  have hlow := mul_pos (mul_pos (mul_pos (by linarith : 0 < 2 * (B - 1))
    (by linarith : 0 < 2 * A - 2 * B - 1)) (by linarith : 0 < 2 * A - 2 * B + 1)) one_pos
  rw [scarfIX2DenomI_apply]
  nlinarith [show (2 * B - 1) * (2 * A - 2 * B + 1) ^ 2 -
      (2 * A - 2 * B + 1) * (2 * A + 2 * B - 3) =
    2 * (B - 1) * (2 * A - 2 * B - 1) * (2 * A - 2 * B + 1) * 1 by ring]

/-- Strict positivity of `scarfIX2DenomII` on `ℝ` whenever `0 < B < A - 3 / 2`. -/
theorem scarfIX2DenomII_pos {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (u : ℝ) :
    0 < scarfIX2DenomII A B u := by
  rw [scarfIX2DenomII_apply]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * B + 1)
      (sq_nonneg ((2 * B + 2) * Real.sin u - (2 * A - 1))),
    mul_pos (by linarith : (0 : ℝ) < 2 * A - 2 * B - 3)
      (by linarith : (0 : ℝ) < 2 * A + 2 * B + 1)]

/-- Strict positivity of `scarfIX2DenomIII` on `ℝ` whenever `0 < B < A - 3 / 2`. -/
theorem scarfIX2DenomIII_pos {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (u : ℝ) :
    0 < scarfIX2DenomIII A B u := by
  rw [scarfIX2DenomIII_apply]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * A - 2)
      (sq_nonneg ((2 * A - 3) * Real.sin u - 2 * B)),
    mul_pos (by linarith : (0 : ℝ) < 2 * A - 2 * B - 3)
      (by linarith : (0 : ℝ) < 2 * A + 2 * B - 3)]

/-! ### 2. Shared Darboux, Regularity, and FTC Orthonormality Helpers -/

private lemma cos_ne_zero_of_mem_Ioo_pi {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (h1 : u ≠ -(Real.pi / 2)) (h2 : u ≠ Real.pi / 2) : Real.cos u ≠ 0 := by
  intro hc; rcases Real.cos_eq_zero_iff.mp hc with ⟨k, hk⟩
  have hk_int : -2 < 2 * k + 1 ∧ 2 * k + 1 < 2 :=
    ⟨by exact_mod_cast (by nlinarith [hu.1, Real.pi_pos] : (-2 : ℝ) < 2 * (k : ℝ) + 1),
     by exact_mod_cast (by nlinarith [hu.2, Real.pi_pos] : 2 * (k : ℝ) + 1 < 2)⟩
  rcases (by omega : k = -1 ∨ k = 0) with rfl | rfl <;> [exact h1 (by linarith);
    exact h2 (by linarith)]

private lemma one_sub_sin_pos_of_cos_ne {u : ℝ} (hc : Real.cos u ≠ 0) : 0 < 1 - Real.sin u := by
  nlinarith [Real.sin_sq_add_cos_sq u, Real.sin_le_one u, sq_pos_of_ne_zero hc]

private lemma one_add_sin_pos_of_cos_ne {u : ℝ} (hc : Real.cos u ≠ 0) : 0 < 1 + Real.sin u := by
  nlinarith [Real.sin_sq_add_cos_sq u, Real.neg_one_le_sin u, sq_pos_of_ne_zero hc]

private lemma abs_cos_eq_rpow_of_ne {u : ℝ} (hc : Real.cos u ≠ 0) :
    |Real.cos u| = (1 - Real.sin u) ^ (1 / 2 : ℝ) * (1 + Real.sin u) ^ (1 / 2 : ℝ) := by
  have hsq : |Real.cos u| ^ (2 : ℝ) = (1 - Real.sin u) * (1 + Real.sin u) := by
    rw [Real.rpow_two, sq_abs]; linarith [Real.sin_sq_add_cos_sq u]
  rw [← Real.mul_rpow (one_sub_sin_pos_of_cos_ne hc).le (one_add_sin_pos_of_cos_ne hc).le,
    ← hsq, ← Real.rpow_mul (abs_nonneg _)]
  norm_num

private lemma hasDerivAt_scarfIGround_of_cos_ne (A B : ℝ) {u : ℝ} (hc : Real.cos u ≠ 0) :
    HasDerivAt (scarfIGround A B) ((B - A * Real.sin u) / Real.cos u * scarfIGround A B u) u := by
  have hs1 := one_sub_sin_pos_of_cos_ne hc; have hs2 := one_add_sin_pos_of_cos_ne hc
  rw [show scarfIGround A B = fun t ↦ (1 - Real.sin t) ^ ((A - B) / 2) *
    (1 + Real.sin t) ^ ((A + B) / 2) from funext (scarfIGround_def A B)]
  refine ((((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_sin u)).rpow_const
    (Or.inl hs1.ne')).fun_mul (((hasDerivAt_const u (1 : ℝ)).fun_add
    (Real.hasDerivAt_sin u)).rpow_const (Or.inl hs2.ne'))).congr_deriv ?_
  dsimp only; rw [Real.rpow_sub hs1, Real.rpow_one, Real.rpow_sub hs2, Real.rpow_one]
  field_simp [hs1.ne', hs2.ne', hc]
  linear_combination (2 * (B - A * Real.sin u)) * (by linarith [Real.sin_sq_add_cos_sq u] :
    Real.cos u ^ 2 = 1 - Real.sin u ^ 2)

private noncomputable def quadSin (c₂ c₁ c₀ c₃ u : ℝ) : ℝ := c₂ * (c₁ * Real.sin u - c₀) ^ 2 + c₃
private noncomputable def quadDeriv (c₂ c₁ c₀ z : ℝ) : ℝ := 2 * c₂ * c₁ * (c₁ * z - c₀)

private lemma contDiffAt_quadSin (c₂ c₁ c₀ c₃ : ℝ) {k : WithTop ℕ∞} (u : ℝ) :
    ContDiffAt ℝ k (quadSin c₂ c₁ c₀ c₃) u :=
  (contDiffAt_const.mul (((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).sub
    contDiffAt_const).pow 2)).add contDiffAt_const

private lemma hasDerivAt_quadSin (c₂ c₁ c₀ c₃ u : ℝ) :
    HasDerivAt (quadSin c₂ c₁ c₀ c₃) (Real.cos u * quadDeriv c₂ c₁ c₀ (Real.sin u)) u :=
  ((((((Real.hasDerivAt_sin u).const_mul c₁).sub_const c₀).pow 2).const_mul c₂).add_const
    c₃).congr_deriv (by simp only [quadDeriv]; ring)

private lemma hasDerivAt_cos_mul_quadDeriv (c₂ c₁ c₀ u : ℝ) :
    HasDerivAt (fun t ↦ Real.cos t * quadDeriv c₂ c₁ c₀ (Real.sin t))
      ((1 - Real.sin u ^ 2) * (2 * c₂ * c₁ ^ 2) - Real.sin u * quadDeriv c₂ c₁ c₀ (Real.sin u))
      u := by
  have hd : HasDerivAt (fun t ↦ quadDeriv c₂ c₁ c₀ (Real.sin t)) (Real.cos u * (2 * c₂ * c₁ ^ 2))
      u := ((((Real.hasDerivAt_sin u).const_mul c₁).sub_const c₀).const_mul
    (2 * c₂ * c₁)).congr_deriv (by ring)
  refine ((Real.hasDerivAt_cos u).fun_mul hd).congr_deriv ?_
  simp only [quadDeriv]; linear_combination (2 * c₂ * c₁ ^ 2) *
    (by linarith [Real.sin_sq_add_cos_sq u] : Real.cos u ^ 2 = 1 - Real.sin u ^ 2)

private lemma schrodingerOp_scarfIGround_mul_quad {A1 B1 c₂ c₁ c₀ c₃ E_s u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hode : (1 - Real.sin u ^ 2) * (2 * c₂ * c₁ ^ 2) +
        (2 * B1 - (2 * A1 + 1) * Real.sin u) * quadDeriv c₂ c₁ c₀ (Real.sin u) +
        (E_s - A1 ^ 2) * quadSin c₂ c₁ c₀ c₃ u = 0) :
    schrodingerOp (scarfIPotential A1 B1)
        (fun t ↦ scarfIGround A1 B1 t * quadSin c₂ c₁ c₀ c₃ t) u =
      E_s * (scarfIGround A1 B1 u * quadSin c₂ c₁ c₀ c₃ u) := by
  let D : ℝ → ℝ := fun z ↦ c₂ * (c₁ * z - c₀) ^ 2 + c₃
  have hDcd : ContDiffAt ℝ 2 D (Real.sin u) := (contDiffAt_const.mul
    (((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const).pow 2)).add contDiffAt_const
  have hD1 : ∀ z, HasDerivAt D (quadDeriv c₂ c₁ c₀ z) z := fun z ↦
    (((((hasDerivAt_id' z).const_mul c₁).sub_const c₀).pow 2).const_mul c₂).add_const c₃
      |>.congr_deriv (by simp only [quadDeriv]; ring)
  have hD2 : deriv (deriv D) (Real.sin u) = 2 * c₂ * c₁ ^ 2 := by
    rw [show deriv D = fun z ↦ 2 * c₂ * c₁ * (c₁ * z - c₀) from funext fun z ↦ (hD1 z).deriv,
      ((((hasDerivAt_id' (Real.sin u)).const_mul c₁).sub_const c₀).const_mul
        (2 * c₂ * c₁)).deriv]; ring
  have hφ₀ := scarfIGround_pos A1 B1 hu; have hc := Real.cos_pos_of_mem_Ioo hu
  have hgauge := inv_mul_schrodingerOp_div_comp (U := scarfIPotential A1 B1)
    (φ₀ := scarfIGround A1 B1) (η := Real.sin) (Ξ := fun _ ↦ 1) (P := D)
    (contDiffAt_scarfIGround A1 B1 hu) Real.contDiff_sin.contDiffAt contDiffAt_const
    hDcd hφ₀.ne' one_ne_zero
  simp only [div_one, deriv_const', mul_zero, sub_zero, add_zero,
    schrodingerOp_scarfIGround A1 B1 hu, Real.deriv_sin, (Real.hasDerivAt_cos u).deriv,
    (hasDerivAt_scarfIGround_of_cos_ne A1 B1 hc.ne').deriv, (hD1 (Real.sin u)).deriv,
    hD2] at hgauge
  rw [mul_div_cancel_right₀ _ hφ₀.ne', mul_div_cancel_right₀ _ hφ₀.ne',
    show 2 * ((B1 - A1 * Real.sin u) / Real.cos u) * Real.cos u = 2 * B1 - 2 * A1 * Real.sin u by
      field_simp [hc.ne'],
    show Real.cos u ^ 2 = 1 - Real.sin u ^ 2 by linarith [Real.sin_sq_add_cos_sq u],
    inv_mul_eq_iff_eq_mul₀ hφ₀.ne'] at hgauge
  change schrodingerOp (scarfIPotential A1 B1)
    (fun t ↦ scarfIGround A1 B1 t * D (Real.sin t)) u = _
  rw [hgauge]; dsimp only [D, quadSin] at *; linear_combination -(scarfIGround A1 B1 u) * hode

private lemma darbouxPotential_scarfIGround_mul_quad {A1 B1 A B c₂ c₁ c₀ c₃ N1 N2 u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hD : quadSin c₂ c₁ c₀ c₃ u ≠ 0)
    (hpol : let z := Real.sin u; let D := quadSin c₂ c₁ c₀ c₃ u; let D' := quadDeriv c₂ c₁ c₀ z
      ((A1 ^ 2 + B1 ^ 2 + A1 - B1 * (2 * A1 + 1) * z) -
          (A ^ 2 + B ^ 2 - A - B * (2 * A - 1) * z)) * D ^ 2 -
        2 * (1 - z ^ 2) * (((1 - z ^ 2) * (2 * c₂ * c₁ ^ 2) - z * D') * D -
          (1 - z ^ 2) * D' ^ 2) = (1 - z ^ 2) * (N1 * D + N2)) :
    darbouxPotential (scarfIPotential A1 B1)
        (fun t ↦ scarfIGround A1 B1 t * quadSin c₂ c₁ c₀ c₃ t) u =
      scarfIPotential A B u + N1 / quadSin c₂ c₁ c₀ c₃ u +
        N2 / quadSin c₂ c₁ c₀ c₃ u ^ 2 := by
  have hc := Real.cos_pos_of_mem_Ioo hu; have hφ₀ := scarfIGround_pos A1 B1 hu
  have hev_log : deriv (fun t ↦ Real.log |scarfIGround A1 B1 t|) =ᶠ[𝓝 u]
      fun t ↦ (B1 - A1 * Real.sin t) / Real.cos t := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    have hlg : (fun s ↦ Real.log |scarfIGround A1 B1 s|) =ᶠ[𝓝 t]
        fun s ↦ Real.log (scarfIGround A1 B1 s) := Eventually.of_forall fun _ ↦ Real.log_abs _
    rw [hlg.deriv_eq, ((hasDerivAt_scarfIGround_of_cos_ne A1 B1
      (Real.cos_pos_of_mem_Ioo ht).ne').log (scarfIGround_pos A1 B1 ht).ne').deriv,
      mul_div_cancel_right₀ _ (scarfIGround_pos A1 B1 ht).ne']
  have hd2_log1 : deriv (deriv (fun t ↦ Real.log |scarfIGround A1 B1 t|)) u =
      (-A1 + B1 * Real.sin u) / Real.cos u ^ 2 := by
    rw [hev_log.deriv_eq, (((hasDerivAt_const u B1).fun_sub
      ((Real.hasDerivAt_sin u).const_mul A1)).fun_div (Real.hasDerivAt_cos u) hc.ne').deriv]
    field_simp [hc.ne']; linear_combination -A1 * Real.sin_sq_add_cos_sq u
  have hD_d2 : deriv (deriv (quadSin c₂ c₁ c₀ c₃)) u = (1 - Real.sin u ^ 2) * (2 * c₂ * c₁ ^ 2) -
      Real.sin u * quadDeriv c₂ c₁ c₀ (Real.sin u) := by
    rw [show deriv (quadSin c₂ c₁ c₀ c₃) = fun t ↦ Real.cos t * quadDeriv c₂ c₁ c₀ (Real.sin t)
      from funext fun t ↦ (hasDerivAt_quadSin c₂ c₁ c₀ c₃ t).deriv]
    exact (hasDerivAt_cos_mul_quadDeriv c₂ c₁ c₀ u).deriv
  rw [darbouxPotential_def, deriv_deriv_log_abs_mul (contDiffAt_scarfIGround A1 B1 hu)
      (contDiffAt_quadSin c₂ c₁ c₀ c₃ u) hφ₀.ne' hD, hd2_log1,
    deriv_deriv_log_abs (contDiffAt_quadSin c₂ c₁ c₀ c₃ (k := 2) u) hD,
    (hasDerivAt_quadSin c₂ c₁ c₀ c₃ u).deriv, hD_d2, scarfIPotential_def, scarfIPotential_def]
  have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  have h1s : 1 - Real.sin u ^ 2 ≠ 0 := by rw [← hcs]; exact pow_ne_zero 2 hc.ne'
  field_simp [hc.ne', hD, h1s]; rw [hcs]; dsimp only at hpol; linear_combination hpol

private lemma schrodingerOp_darbouxPotential_inv {U χ : ℝ → ℝ} {E_s u : ℝ}
    (hχ : ContDiffAt ℝ 2 χ u) (hχ0 : χ u ≠ 0) (heig : schrodingerOp U χ u = E_s * χ u) :
    schrodingerOp (darbouxPotential U χ) (fun t ↦ (χ t)⁻¹) u = E_s * (χ u)⁻¹ := by
  have hev : deriv (fun t ↦ (χ t)⁻¹) =ᶠ[𝓝 u] fun t ↦ -deriv χ t / χ t ^ 2 := by
    filter_upwards [hχ.eventually (by norm_num), hχ.continuousAt.eventually_ne hχ0] with t ht hne
    exact ((ht.differentiableAt (by norm_num)).hasDerivAt.inv hne).deriv
  have hd1 := (hχ.differentiableAt (by norm_num)).hasDerivAt
  have hd2 := ((hχ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
  have hd_quot : HasDerivAt (fun t ↦ -deriv χ t / χ t ^ 2)
      ((-deriv (deriv χ) u * χ u ^ 2 + deriv χ u * (2 * χ u * deriv χ u)) / (χ u ^ 2) ^ 2) u :=
    (hd2.fun_neg.fun_div (hd1.fun_pow 2) (pow_ne_zero 2 hχ0)).congr_deriv (by ring)
  rw [schrodingerOp_def, hev.deriv_eq, hd_quot.deriv, darbouxPotential_def,
    deriv_deriv_log_abs hχ hχ0]
  rw [schrodingerOp_def] at heig; field_simp [hχ0]; linear_combination (χ u) * heig

private lemma integral_darbouxTransform_mul_eq {U χ φ₁ φ₂ : ℝ → ℝ} {E_s E₂ : ℝ}
    (hcd : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ContDiffAt ℝ 2 χ u ∧ ContDiffAt ℝ 2 φ₁ u ∧ ContDiffAt ℝ 2 φ₂ u ∧ χ u ≠ 0)
    (heig_χ : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), schrodingerOp U χ u = E_s * χ u)
    (heig_φ₂ : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), schrodingerOp U φ₂ u = E₂ * φ₂ u)
    (hc_dt1 : ContinuousOn (darbouxTransform χ φ₁) (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (hc_dt2 : ContinuousOn (darbouxTransform χ φ₂) (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (hc_φ1 : ContinuousOn φ₁ (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (hc_φ2 : ContinuousOn φ₂ (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (ht_neg : Tendsto φ₁ (𝓝 (-(Real.pi / 2))) (𝓝 0))
    (ht_pos : Tendsto φ₁ (𝓝 (Real.pi / 2)) (𝓝 0))
    (ht_dt_neg : Tendsto (darbouxTransform χ φ₂) (𝓝 (-(Real.pi / 2))) (𝓝 0))
    (ht_dt_pos : Tendsto (darbouxTransform χ φ₂) (𝓝 (Real.pi / 2)) (𝓝 0)) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), darbouxTransform χ φ₁ u * darbouxTransform χ φ₂ u =
      (E₂ - E_s) * ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), φ₁ u * φ₂ u := by
  have hpi : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  let F : ℝ → ℝ := fun t ↦ φ₁ t * darbouxTransform χ φ₂ t
  let G : ℝ → ℝ := fun t ↦
    darbouxTransform χ φ₁ t * darbouxTransform χ φ₂ t - (E₂ - E_s) * (φ₁ t * φ₂ t)
  have hderiv : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt F (G t) t := fun t ht ↦ by
    obtain ⟨hχ, hφ1, hφ2, hχ_ne⟩ := hcd t ht
    have hW : HasDerivAt (analyticWronskian ![χ, φ₂])
        (χ t * deriv (deriv φ₂) t - deriv (deriv χ) t * φ₂ t) t := by
      rw [show analyticWronskian ![χ, φ₂] = fun r ↦ χ r * deriv φ₂ r - deriv χ r * φ₂ r from
        funext (analyticWronskian_pair χ φ₂)]
      have h0d := ((hχ.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
      have h2d := ((hφ2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
      exact (((hχ.differentiableAt (by norm_num)).hasDerivAt.fun_mul h2d).fun_sub
        (h0d.fun_mul (hφ2.differentiableAt (by norm_num)).hasDerivAt)).congr_deriv (by ring)
    have hdt : HasDerivAt (darbouxTransform χ φ₂)
        ((E_s - E₂) * φ₂ t - (deriv χ t / χ t) * darbouxTransform χ φ₂ t) t := by
      rw [show darbouxTransform χ φ₂ = fun s ↦ analyticWronskian ![χ, φ₂] s / χ s from
        funext (darbouxTransform_def χ φ₂)]
      refine (hW.fun_div ((hχ.differentiableAt (by norm_num)).hasDerivAt) hχ_ne).congr_deriv ?_
      have he0 := heig_χ t ht; have he2 := heig_φ₂ t ht; simp only [schrodingerOp_def] at he0 he2
      dsimp only; rw [analyticWronskian_pair, show deriv (deriv χ) t = (U t - E_s) * χ t by
        linarith, show deriv (deriv φ₂) t = (U t - E₂) * φ₂ t by linarith]
      field_simp [hχ_ne]; ring
    refine ((hφ1.differentiableAt (by norm_num)).hasDerivAt.fun_mul hdt).congr_deriv ?_
    dsimp only [G]
    rw [@darbouxTransform_eq_sub χ φ₁ t hχ_ne, @darbouxTransform_eq_sub χ φ₂ t hχ_ne]; ring
  have hint1 : IntervalIntegrable (fun t ↦ darbouxTransform χ φ₁ t * darbouxTransform χ φ₂ t)
      volume (-(Real.pi / 2)) (Real.pi / 2) := (hc_dt1.mul hc_dt2).intervalIntegrable_of_Icc hpi.le
  have hint2 : IntervalIntegrable (fun t ↦ (E₂ - E_s) * (φ₁ t * φ₂ t))
      volume (-(Real.pi / 2)) (Real.pi / 2) :=
    ((continuousOn_const (c := E₂ - E_s)).mul (hc_φ1.mul hc_φ2)).intervalIntegrable_of_Icc hpi.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpi hderiv
    (hint1.sub hint2) (by simpa [F] using (ht_neg.mul ht_dt_neg).mono_left nhdsWithin_le_nhds)
    (by simpa [F] using (ht_pos.mul ht_dt_pos).mono_left nhdsWithin_le_nhds)
  rw [sub_self] at hftc; dsimp only [G] at hftc
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    sub_eq_zero] at hftc
  rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]

private lemma integral_inv_mul_darbouxTransform_eq_zero {χ₀ ψ : ℝ → ℝ}
    (hcd : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ContDiffAt ℝ 2 χ₀ u ∧ ContDiffAt ℝ 2 ψ u ∧ χ₀ u ≠ 0)
    (hc_int : ContinuousOn (fun u ↦ (χ₀ u)⁻¹ * darbouxTransform χ₀ ψ u)
      (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (ht_neg : Tendsto (fun u ↦ ψ u / χ₀ u) (𝓝[>] (-(Real.pi / 2))) (𝓝 0))
    (ht_pos : Tendsto (fun u ↦ ψ u / χ₀ u) (𝓝[<] (Real.pi / 2)) (𝓝 0)) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), (χ₀ u)⁻¹ * darbouxTransform χ₀ ψ u = 0 := by
  have hpi : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hderiv : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun s ↦ ψ s / χ₀ s) ((χ₀ t)⁻¹ * darbouxTransform χ₀ ψ t) t := fun t ht ↦ by
    obtain ⟨hχ, hψ, hχ_ne⟩ := hcd t ht
    refine ((hψ.differentiableAt (by norm_num)).hasDerivAt.fun_div
      (hχ.differentiableAt (by norm_num)).hasDerivAt hχ_ne).congr_deriv ?_
    rw [darbouxTransform_def, analyticWronskian_pair]; field_simp [hχ_ne]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hpi hderiv
    (hc_int.intervalIntegrable_of_Icc hpi.le) ht_neg ht_pos
  rw [sub_self] at hftc
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]; exact hftc

private lemma continuous_scarfIGround_pos {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B) :
    Continuous (scarfIGround A B) := by
  rw [show scarfIGround A B = fun u ↦ (1 - Real.sin u) ^ ((A - B) / 2) *
    (1 + Real.sin u) ^ ((A + B) / 2) from funext (scarfIGround_def A B)]
  exact ((continuous_const.sub Real.continuous_sin).rpow_const fun _ ↦ Or.inr (by linarith)).mul
    ((continuous_const.add Real.continuous_sin).rpow_const fun _ ↦ Or.inr (by linarith))

private lemma contDiffAt_poly_eval_sin (P : ℝ[X]) {k : WithTop ℕ∞} (u : ℝ) :
    ContDiffAt ℝ k (fun t ↦ P.eval (Real.sin t)) u := by
  have h : ContDiffAt ℝ k (fun t ↦ P.eval t) (Real.sin u) :=
    P.induction_on' (fun _ _ hp hq ↦ by simpa only [eval_add] using hp.add hq) fun m a ↦ by
      simpa only [eval_monomial] using
        (contDiffAt_const.mul (contDiffAt_id.pow m) : ContDiffAt ℝ k (fun t : ℝ ↦ a * t ^ m) _)
  exact h.comp u Real.contDiff_sin.contDiffAt

private lemma continuousOn_scarfIWave {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B) (n : ℕ) :
    ContinuousOn (scarfIWave A B n) (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
  ((continuous_const.mul (continuous_scarfIGround_pos hAB₁ hAB₂)).mul
    (continuous_iff_continuousAt.mpr fun t ↦
      (contDiffAt_poly_eval_sin _ (k := 0) t).continuousAt)).continuousOn.congr
    fun u _ ↦ (scarfIWave_def A B n u).symm

private noncomputable def quadDarbouxQ (c₂ c₁ c₀ c₃ a b c d e : ℝ) (P : ℝ[X]) (u : ℝ) : ℝ :=
  (a + b * Real.sin u + c * Real.sin u ^ 2) *
      (quadSin c₂ c₁ c₀ c₃ u * P.derivative.eval (Real.sin u) -
        quadDeriv c₂ c₁ c₀ (Real.sin u) * P.eval (Real.sin u)) +
    (d + e * Real.sin u) * quadSin c₂ c₁ c₀ c₃ u * P.eval (Real.sin u)

private lemma contDiffAt_quadDarbouxQ (c₂ c₁ c₀ c₃ a b c d e : ℝ) (P : ℝ[X]) {k : WithTop ℕ∞}
    (u : ℝ) : ContDiffAt ℝ k (quadDarbouxQ c₂ c₁ c₀ c₃ a b c d e P) u := by
  have hD' : ContDiffAt ℝ k (fun t ↦ quadDeriv c₂ c₁ c₀ (Real.sin t)) u := contDiffAt_const.mul
    ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).sub contDiffAt_const)
  have h1 : ContDiffAt ℝ k (fun t ↦ a + b * Real.sin t + c * Real.sin t ^ 2) u :=
    (contDiffAt_const.add (contDiffAt_const.mul Real.contDiff_sin.contDiffAt)).add
      (contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.pow 2))
  have h2 : ContDiffAt ℝ k (fun t ↦ d + e * Real.sin t) u :=
    contDiffAt_const.add (contDiffAt_const.mul Real.contDiff_sin.contDiffAt)
  exact (h1.mul (((contDiffAt_quadSin c₂ c₁ c₀ c₃ u).mul
    (contDiffAt_poly_eval_sin P.derivative u)).sub (hD'.mul (contDiffAt_poly_eval_sin P u)))).add
    ((h2.mul (contDiffAt_quadSin c₂ c₁ c₀ c₃ u)).mul (contDiffAt_poly_eval_sin P u))

private abbrev WaveRegularity (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧ Tendsto f (𝓝 (Real.pi / 2)) (𝓝 0) ∧
    Tendsto f (𝓝 (-(Real.pi / 2))) (𝓝 0) ∧
    (∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ContDiffAt ℝ 2 f u)

private lemma scarfIX2_quad_summary {A B A1 B1 A2 B2 c₂ c₁ c₀ c₃ a b c d e N : ℝ} {p q : ℕ}
    (P : ℝ[X]) (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B) (hA1₁ : (A1 - B1) / 2 ≠ 0)
    (hA1₂ : (A1 + B1) / 2 ≠ 0) (hDpos : ∀ t, 0 < quadSin c₂ c₁ c₀ c₃ t)
    (hp : (p : ℝ) + (A2 - B2) / 2 = 1 / 2 + (A - B) / 2)
    (hq : (q : ℝ) + (A2 + B2) / 2 = 1 / 2 + (A + B) / 2)
    (hpoly : ∀ u, (1 - Real.sin u ^ 2) * (quadSin c₂ c₁ c₀ c₃ u * P.derivative.eval (Real.sin u) -
          quadDeriv c₂ c₁ c₀ (Real.sin u) * P.eval (Real.sin u)) +
        ((B2 - B1) - (A2 - A1) * Real.sin u) * quadSin c₂ c₁ c₀ c₃ u * P.eval (Real.sin u) =
      (1 - Real.sin u) ^ p * (1 + Real.sin u) ^ q * quadDarbouxQ c₂ c₁ c₀ c₃ a b c d e P u) :
    WaveRegularity (darbouxTransform (fun t ↦ scarfIGround A1 B1 t * quadSin c₂ c₁ c₀ c₃ t)
      (fun t ↦ N * scarfIGround A2 B2 t * P.eval (Real.sin t))) := by
  let χ := fun t ↦ scarfIGround A1 B1 t * quadSin c₂ c₁ c₀ c₃ t
  let ψ := fun t ↦ N * scarfIGround A2 B2 t * P.eval (Real.sin t)
  change WaveRegularity (darbouxTransform χ ψ)
  let g := fun t ↦ N * scarfIGround A B t / quadSin c₂ c₁ c₀ c₃ t *
    quadDarbouxQ c₂ c₁ c₀ c₃ a b c d e P t
  have hg_cont : Continuous g :=
    ((continuous_const.mul (continuous_scarfIGround_pos hAB₁ hAB₂)).div
      ((continuous_const.mul (((continuous_const.mul Real.continuous_sin).sub
        continuous_const).pow 2)).add continuous_const) fun t ↦ (hDpos t).ne').mul
      (continuous_iff_continuousAt.mpr fun t ↦
        (contDiffAt_quadDarbouxQ _ _ _ _ _ _ _ _ _ P (k := 0) t).continuousAt)
  have hχ_neg : χ (-(Real.pi / 2)) = 0 := by simp [χ, scarfIGround_def, Real.zero_rpow hA1₂]
  have hχ_pos : χ (Real.pi / 2) = 0 := by simp [χ, scarfIGround_def, Real.zero_rpow hA1₁]
  have hg_neg : g (-(Real.pi / 2)) = 0 := by
    simp [g, scarfIGround_def, Real.zero_rpow (by linarith : (A + B) / 2 ≠ 0)]
  have hg_pos : g (Real.pi / 2) = 0 := by
    simp [g, scarfIGround_def, Real.zero_rpow (by linarith : (A - B) / 2 ≠ 0)]
  have hcos_eq : ∀ u, Real.cos u ≠ 0 →
      darbouxTransform χ ψ u = (|Real.cos u| / Real.cos u) * g u := fun u hc ↦ by
    have h1 := one_sub_sin_pos_of_cos_ne hc; have h2 := one_add_sin_pos_of_cos_ne hc
    have hφ1 : scarfIGround A1 B1 u ≠ 0 := by
      rw [scarfIGround_def]
      exact mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne'
    have hd_χ := (hasDerivAt_scarfIGround_of_cos_ne A1 B1 hc).fun_mul
      (hasDerivAt_quadSin c₂ c₁ c₀ c₃ u)
    have hd_P : HasDerivAt (fun t ↦ P.eval (Real.sin t))
        (P.derivative.eval (Real.sin u) * Real.cos u) u :=
      (P.hasDerivAt (Real.sin u)).comp u (Real.hasDerivAt_sin u)
    have hd_φ := ((hasDerivAt_scarfIGround_of_cos_ne A2 B2 hc).const_mul N).fun_mul hd_P
    have hDne := (hDpos u).ne'
    have hdt : darbouxTransform χ ψ u = N * (scarfIGround A2 B2 u * ((1 - Real.sin u ^ 2) *
          (quadSin c₂ c₁ c₀ c₃ u * P.derivative.eval (Real.sin u) -
            quadDeriv c₂ c₁ c₀ (Real.sin u) * P.eval (Real.sin u)) +
          ((B2 - B1) - (A2 - A1) * Real.sin u) * quadSin c₂ c₁ c₀ c₃ u * P.eval (Real.sin u))) /
        (Real.cos u * quadSin c₂ c₁ c₀ c₃ u) := by
      rw [@darbouxTransform_eq_sub χ ψ u (mul_ne_zero hφ1 hDne)]
      dsimp only [χ, ψ]; rw [hd_φ.deriv, hd_χ.deriv]; field_simp [hc, hφ1, hDne]
      rw [show Real.cos u ^ 2 = 1 - Real.sin u ^ 2 by linarith [Real.sin_sq_add_cos_sq u]]; ring
    have hshift : (1 - Real.sin u) ^ p * (1 + Real.sin u) ^ q * scarfIGround A2 B2 u =
        |Real.cos u| * scarfIGround A B u := by
      rw [abs_cos_eq_rpow_of_ne hc, scarfIGround_def, scarfIGround_def,
        ← Real.rpow_natCast (1 - Real.sin u) p, ← Real.rpow_natCast (1 + Real.sin u) q]
      calc _ = ((1 - Real.sin u) ^ (p : ℝ) * (1 - Real.sin u) ^ ((A2 - B2) / 2)) *
            ((1 + Real.sin u) ^ (q : ℝ) * (1 + Real.sin u) ^ ((A2 + B2) / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add h1, hp, Real.rpow_add h1, ← Real.rpow_add h2, hq,
            Real.rpow_add h2]; ring
    rw [hdt, hpoly u, show scarfIGround A2 B2 u * ((1 - Real.sin u) ^ p * (1 + Real.sin u) ^ q *
          quadDarbouxQ c₂ c₁ c₀ c₃ a b c d e P u) =
        (|Real.cos u| * scarfIGround A B u) * quadDarbouxQ c₂ c₁ c₀ c₃ a b c d e P u by
      rw [← hshift]; ring]
    dsimp only [g]; field_simp [hc, hDne]
  have hbd : ∀ u, u = -(Real.pi / 2) ∨ u = Real.pi / 2 → darbouxTransform χ ψ u = g u := by
    rintro u (rfl | rfl) <;> [rw [darbouxTransform_def, hχ_neg, div_zero, hg_neg];
      rw [darbouxTransform_def, hχ_pos, div_zero, hg_pos]]
  have heq_Icc : EqOn (darbouxTransform χ ψ) g (Icc (-(Real.pi / 2)) (Real.pi / 2)) :=
    fun u hu ↦ by
      by_cases h1 : u = -(Real.pi / 2) ∨ u = Real.pi / 2
      · exact hbd u h1
      · push Not at h1
        have hc := Real.cos_pos_of_mem_Ioo
          ⟨lt_of_le_of_ne hu.1 h1.1.symm, lt_of_le_of_ne hu.2 h1.2⟩
        rw [hcos_eq u hc.ne', abs_of_pos hc, div_self hc.ne', one_mul]
  have habs : ∀ u ∈ Ioo (-Real.pi) Real.pi, |darbouxTransform χ ψ u| = |g u| := fun u hu ↦ by
    by_cases h1 : u = -(Real.pi / 2) ∨ u = Real.pi / 2
    · rw [hbd u h1]
    · push Not at h1; have hc := cos_ne_zero_of_mem_Ioo_pi hu h1.1 h1.2
      rw [hcos_eq u hc, abs_mul, abs_div, abs_abs, div_self (abs_pos.mpr hc).ne', one_mul]
  have hpi := Real.pi_pos
  have ht1 : Tendsto (fun u ↦ |g u|) (𝓝 (Real.pi / 2)) (𝓝 0) := by
    simpa [hg_pos] using (hg_cont.abs.continuousAt (x := Real.pi / 2)).tendsto
  have ht2 : Tendsto (fun u ↦ |g u|) (𝓝 (-(Real.pi / 2))) (𝓝 0) := by
    simpa [hg_neg] using (hg_cont.abs.continuousAt (x := -(Real.pi / 2))).tendsto
  refine ⟨hg_cont.continuousOn.congr heq_Icc,
    tendsto_zero_iff_norm_tendsto_zero.mpr (ht1.congr' (eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun u hu ↦ (habs u hu).symm)),
    tendsto_zero_iff_norm_tendsto_zero.mpr (ht2.congr' (eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun u hu ↦ (habs u hu).symm)),
    fun u hu ↦ ((((contDiffAt_const.mul (contDiffAt_scarfIGround A B hu)).div
      (contDiffAt_quadSin c₂ c₁ c₀ c₃ u) (hDpos u).ne')).mul
      (contDiffAt_quadDarbouxQ _ _ _ _ _ _ _ _ _ P u)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun t ht ↦ heq_Icc (Ioo_subset_Icc_self ht))⟩

private lemma integrableOn_const_mul_darboux {χ ψ₁ ψ₂ : ℝ → ℝ} (c₁ c₂ : ℝ)
    (h₁ : ContinuousOn (darbouxTransform χ ψ₁) (Icc (-(Real.pi / 2)) (Real.pi / 2)))
    (h₂ : ContinuousOn (darbouxTransform χ ψ₂) (Icc (-(Real.pi / 2)) (Real.pi / 2))) :
    IntegrableOn (fun u ↦ (c₁ * darbouxTransform χ ψ₁ u) * (c₂ * darbouxTransform χ ψ₂ u))
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
  (((continuousOn_const.mul h₁).mul (continuousOn_const.mul h₂)).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

private lemma schrodingerOp_darboux_scarfIWave {U_ext χ : ℝ → ℝ} {A' B' E_s c u : ℝ} (m : ℕ)
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hχ_cd : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ContDiffAt ℝ 2 χ t ∧ χ t ≠ 0)
    (heig_χ : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      schrodingerOp (scarfIPotential A' B') χ t = E_s * χ t)
    (hpot : darbouxPotential (scarfIPotential A' B') χ u = U_ext u) :
    schrodingerOp U_ext (fun t ↦ c * darbouxTransform χ (scarfIWave A' B' m) t) u =
      scarfIEnergy A' m * (c * darbouxTransform χ (scarfIWave A' B' m) u) := by
  have hmem := isOpen_Ioo.mem_nhds hu
  have hdt := schrodingerOp_darbouxTransform (U := scarfIPotential A' B')
    (E₀ := E_s) (E := scarfIEnergy A' m) (hχ_cd u hu).1 (contDiffAt_scarfIWave A' B' m hu)
    (hχ_cd u hu).2 (eventually_of_mem hmem fun t ht ↦ heig_χ t ht)
    (eventually_of_mem hmem fun t ht ↦ schrodingerOp_scarfIWave A' B' m ht)
  rw [schrodingerOp_congr hpot EventuallyEq.rfl] at hdt; rw [schrodingerOp_smul, hdt]; ring

private lemma integral_darboux_scarfIWave_mul_Ioo {χ : ℝ → ℝ} {A' B' E_s : ℝ}
    (hA' : 0 < A') (hAB₁ : 0 < A' - B') (hAB₂ : 0 < A' + B')
    (hχ_cd : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), ContDiffAt ℝ 2 χ u ∧ χ u ≠ 0)
    (heig_χ : ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      schrodingerOp (scarfIPotential A' B') χ u = E_s * χ u)
    (hs : ∀ k : ℕ, WaveRegularity (darbouxTransform χ (scarfIWave A' B' k)))
    {m n : ℕ} (hdiff : E_s < scarfIEnergy A' m) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ((Real.sqrt (scarfIEnergy A' m - E_s))⁻¹ * darbouxTransform χ (scarfIWave A' B' m) u) *
          ((Real.sqrt (scarfIEnergy A' n - E_s))⁻¹ * darbouxTransform χ (scarfIWave A' B' n) u) =
      if m = n then 1 else 0 := by
  have hftc := integral_darbouxTransform_mul_eq (U := scarfIPotential A' B')
    (fun u hu ↦ ⟨(hχ_cd u hu).1, contDiffAt_scarfIWave A' B' m hu,
      contDiffAt_scarfIWave A' B' n hu, (hχ_cd u hu).2⟩)
    heig_χ (fun _ hu ↦ schrodingerOp_scarfIWave A' B' n hu)
    (hs m).1 (hs n).1 (continuousOn_scarfIWave hAB₁ hAB₂ m)
    (continuousOn_scarfIWave hAB₁ hAB₂ n) (tendsto_scarfIWave_neg_pi_div_two hAB₁ hAB₂ m)
    (tendsto_scarfIWave_pi_div_two hAB₁ hAB₂ m) (hs n).2.2.1 (hs n).2.1
  rw [show (fun u ↦ ((Real.sqrt (scarfIEnergy A' m - E_s))⁻¹ *
          darbouxTransform χ (scarfIWave A' B' m) u) *
        ((Real.sqrt (scarfIEnergy A' n - E_s))⁻¹ * darbouxTransform χ (scarfIWave A' B' n) u)) =
      fun u ↦ ((Real.sqrt (scarfIEnergy A' m - E_s))⁻¹ *
        (Real.sqrt (scarfIEnergy A' n - E_s))⁻¹) *
        (darbouxTransform χ (scarfIWave A' B' m) u *
          darbouxTransform χ (scarfIWave A' B' n) u) from funext fun _ ↦ by ring,
    integral_const_mul, hftc, integral_scarfIWave_mul_Ioo hA' (by linarith) (by linarith) m n]
  split_ifs with hmn
  · subst hmn; rw [mul_one, ← mul_inv, ← sq, Real.sq_sqrt (sub_pos.mpr hdiff).le,
      inv_mul_cancel₀ (sub_pos.mpr hdiff).ne']
  · simp

/-! ### 3. Type I Rational Extension (`1 < B < A - 1`) -/

/-- Type I Darboux seed eigenfunction `χ_I(u)` at `scarfIPotential A (B + 1)`, energy
`(B - 3 / 2)^2`. -/
noncomputable def scarfIX2SeedI (A B u : ℝ) : ℝ :=
  (1 - Real.sin u) ^ ((A - B - 1) / 2) * (1 + Real.sin u) ^ (-(A + B) / 2) * scarfIX2DenomI A B u
/-- Definitional formula for `scarfIX2SeedI`. -/
theorem scarfIX2SeedI_def (A B : ℝ) : scarfIX2SeedI A B = fun u ↦ (1 - Real.sin u) ^
    ((A - B - 1) / 2) * (1 + Real.sin u) ^ (-(A + B) / 2) * scarfIX2DenomI A B u := (rfl)
/-- Pointwise formula for `scarfIX2SeedI`. -/
@[simp, grind =] theorem scarfIX2SeedI_apply (A B u : ℝ) : scarfIX2SeedI A B u =
    (1 - Real.sin u) ^ ((A - B - 1) / 2) * (1 + Real.sin u) ^ (-(A + B) / 2) *
      scarfIX2DenomI A B u := (rfl)

private lemma scarfIX2DenomI_eq_quadSin (A B : ℝ) : scarfIX2DenomI A B =
    quadSin (2 * B - 1) (2 * B - 2) (2 * A - 1) (-((2 * A - 2 * B + 1) * (2 * A + 2 * B - 3))) :=
  funext fun u ↦ by rw [scarfIX2DenomI_apply, quadSin]; ring

private lemma scarfIX2SeedI_eq_quad (A B : ℝ) : scarfIX2SeedI A B = fun u ↦
    scarfIGround (-B - 1 / 2) (1 / 2 - A) u * quadSin (2 * B - 1) (2 * B - 2) (2 * A - 1)
      (-((2 * A - 2 * B + 1) * (2 * A + 2 * B - 3))) u := by
  ext u; rw [scarfIX2SeedI_apply, scarfIGround_def, ← scarfIX2DenomI_eq_quadSin,
    show (-B - 1 / 2 - (1 / 2 - A)) / 2 = (A - B - 1) / 2 by ring,
    show (-B - 1 / 2 + (1 / 2 - A)) / 2 = -(A + B) / 2 by ring]

/-- Strict positivity of `scarfIX2SeedI` on `(-π/2, π/2)` when `1 < B < A - 1`. -/
theorem scarfIX2SeedI_pos {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < scarfIX2SeedI A B u := by
  rw [scarfIX2SeedI_eq_quad, ← scarfIX2DenomI_eq_quadSin]
  exact mul_pos (scarfIGround_pos _ _ hu) (scarfIX2DenomI_pos hB hBA u)

/-- Smoothness (`C^k` for every `k`) of `scarfIX2SeedI` on `(-π/2, π/2)`. -/
theorem contDiffAt_scarfIX2SeedI (A B : ℝ) {k : WithTop ℕ∞} {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : ContDiffAt ℝ k (scarfIX2SeedI A B) u :=
  scarfIX2SeedI_eq_quad A B ▸
    (contDiffAt_scarfIGround (-B - 1 / 2) (1 / 2 - A) hu).mul (contDiffAt_quadSin _ _ _ _ u)

/-- Type I seed Schrödinger eigenvalue equation at `scarfIPotential A (B + 1)`, energy
`(B - 3 / 2)^2`. -/
theorem schrodingerOp_scarfIX2SeedI (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIPotential A (B + 1)) (scarfIX2SeedI A B) u =
      (B - 3 / 2) ^ 2 * scarfIX2SeedI A B u := by
  rw [show scarfIPotential A (B + 1) = scarfIPotential (-B - 1 / 2) (1 / 2 - A) from
    funext fun t ↦ by simp only [scarfIPotential_def]; ring, scarfIX2SeedI_eq_quad]
  exact schrodingerOp_scarfIGround_mul_quad hu (by simp only [quadSin, quadDeriv]; ring)

/-- Type I Darboux potential identity: `darbouxPotential` along `scarfIX2SeedI` equals
`scarfIX2PotentialI`. -/
theorem darbouxPotential_scarfIX2SeedI {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    darbouxPotential (scarfIPotential A (B + 1)) (scarfIX2SeedI A B) u =
      scarfIX2PotentialI A B u := by
  have hD := scarfIX2DenomI_eq_quadSin A B ▸ (scarfIX2DenomI_pos hB hBA u).ne'
  rw [show scarfIPotential A (B + 1) = scarfIPotential (-B - 1 / 2) (1 / 2 - A) from
    funext fun _ ↦ by simp only [scarfIPotential_def]; ring, scarfIX2SeedI_eq_quad]
  have hd := darbouxPotential_scarfIGround_mul_quad (A1 := -B - 1 / 2) (B1 := 1 / 2 - A)
    (A := A) (B := B) (c₂ := 2 * B - 1) (c₁ := 2 * B - 2) (c₀ := 2 * A - 1)
    (c₃ := -((2 * A - 2 * B + 1) * (2 * A + 2 * B - 3)))
    (N1 := scarfIX2Num1I A B u) (N2 := scarfIX2Num2I A B u) hu hD
    (by dsimp only [quadSin, quadDeriv, scarfIX2Num1I, scarfIX2Num2I]; ring)
  rw [← scarfIX2DenomI_eq_quadSin] at hd ⊢
  rw [hd, scarfIX2PotentialI_apply, scarfIX2RatI_apply, add_assoc]

/-- Normalized `n`-th Type I `X₂`-Scarf I eigenfunction (`n : ℕ`). -/
noncomputable def scarfIX2WaveI (A B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt ((A + n) ^ 2 - (B - 3 / 2) ^ 2))⁻¹ *
    darbouxTransform (scarfIX2SeedI A B) (scarfIWave A (B + 1) n) u
/-- Definitional formula for `scarfIX2WaveI`. -/
theorem scarfIX2WaveI_def (A B : ℝ) (n : ℕ) : scarfIX2WaveI A B n = fun u ↦
    (Real.sqrt ((A + n) ^ 2 - (B - 3 / 2) ^ 2))⁻¹ *
      darbouxTransform (scarfIX2SeedI A B) (scarfIWave A (B + 1) n) u := (rfl)
/-- Pointwise formula for `scarfIX2WaveI`. -/
@[simp, grind =] theorem scarfIX2WaveI_apply (A B : ℝ) (n : ℕ) (u : ℝ) : scarfIX2WaveI A B n u =
    (Real.sqrt ((A + n) ^ 2 - (B - 3 / 2) ^ 2))⁻¹ *
      darbouxTransform (scarfIX2SeedI A B) (scarfIWave A (B + 1) n) u := (rfl)

/-- Isospectral Schrödinger eigenvalue equation `H_I Ψ_n^I = (A + n)^2 Ψ_n^I` on
`(-π/2, π/2)`. -/
theorem schrodingerOp_scarfIX2WaveI {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIX2PotentialI A B) (scarfIX2WaveI A B n) u =
      scarfIEnergy A n * scarfIX2WaveI A B n u :=
  scarfIX2WaveI_def A B n ▸ schrodingerOp_darboux_scarfIWave n hu
    (fun _ ht ↦ ⟨contDiffAt_scarfIX2SeedI A B ht, (scarfIX2SeedI_pos hB hBA ht).ne'⟩)
    (fun _ ht ↦ schrodingerOp_scarfIX2SeedI A B ht) (darbouxPotential_scarfIX2SeedI hB hBA hu)

private lemma scarfIX2WaveI_summary {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (n : ℕ) :
    WaveRegularity (darbouxTransform (scarfIX2SeedI A B) (scarfIWave A (B + 1) n)) := by
  let P := jacobiPoly ℝ (A - (B + 1) - 1 / 2) (A + (B + 1) - 1 / 2) n
  have hsum := scarfIX2_quad_summary (A := A) (B := B) (A1 := -B - 1 / 2) (B1 := 1 / 2 - A)
    (A2 := A) (B2 := B + 1) (c₂ := 2 * B - 1) (c₁ := 2 * B - 2) (c₀ := 2 * A - 1)
    (c₃ := -((2 * A - 2 * B + 1) * (2 * A + 2 * B - 3))) (a := 1) (b := 1) (c := 0)
    (d := A + B + 1 / 2) (e := 0) (N := scarfINorm A (B + 1) n) (p := 1) (q := 0) P
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun t ↦ scarfIX2DenomI_eq_quadSin A B ▸ scarfIX2DenomI_pos hB hBA t)
    (by ring) (by ring) (fun _ ↦ by dsimp only [quadDarbouxQ]; ring)
  rwa [← scarfIX2SeedI_eq_quad A B,
    show (fun t ↦ scarfINorm A (B + 1) n * scarfIGround A (B + 1) t * P.eval (Real.sin t)) =
      scarfIWave A (B + 1) n from funext fun t ↦ (scarfIWave_def A (B + 1) n t).symm] at hsum

/-- Smoothness (`C^2`) of `scarfIX2WaveI` on `(-π/2, π/2)` when `1 < B < A - 1`. -/
theorem contDiffAt_scarfIX2WaveI {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : ContDiffAt ℝ 2 (scarfIX2WaveI A B n) u :=
  scarfIX2WaveI_def A B n ▸ contDiffAt_const.mul ((scarfIX2WaveI_summary hB hBA n).2.2.2 u hu)

/-- Dirichlet boundary vanishing `Ψ_n^I(u) → 0` as `u → π/2` when `1 < B < A - 1`. -/
theorem tendsto_scarfIX2WaveI_pi_div_two {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (n : ℕ) :
    Tendsto (scarfIX2WaveI A B n) (𝓝 (Real.pi / 2)) (𝓝 0) := by
  rw [scarfIX2WaveI_def]; simpa using tendsto_const_nhds.mul (scarfIX2WaveI_summary hB hBA n).2.1

/-- Dirichlet boundary vanishing `Ψ_n^I(u) → 0` as `u → -π/2` when `1 < B < A - 1`. -/
theorem tendsto_scarfIX2WaveI_neg_pi_div_two {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (n : ℕ) :
    Tendsto (scarfIX2WaveI A B n) (𝓝 (-(Real.pi / 2))) (𝓝 0) := by
  rw [scarfIX2WaveI_def]; simpa using tendsto_const_nhds.mul (scarfIX2WaveI_summary hB hBA n).2.2.1

/-- Integrability of `u ↦ scarfIX2WaveI A B m u * scarfIX2WaveI A B n u` on `(-π/2, π/2)`
when `1 < B < A - 1`. -/
theorem integrableOn_scarfIX2WaveI_mul {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (m n : ℕ) :
    IntegrableOn (fun u ↦ scarfIX2WaveI A B m u * scarfIX2WaveI A B n u)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  simp only [scarfIX2WaveI_apply]
  exact integrableOn_const_mul_darboux _ _
    (scarfIX2WaveI_summary hB hBA m).1 (scarfIX2WaveI_summary hB hBA n).1

/-- Exact `L²(-π/2, π/2)` orthonormality of `scarfIX2WaveI` when `1 < B < A - 1`. -/
theorem integral_scarfIX2WaveI_mul_Ioo {A B : ℝ} (hB : 1 < B) (hBA : B < A - 1) (m n : ℕ) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), scarfIX2WaveI A B m u * scarfIX2WaveI A B n u =
      if m = n then 1 else 0 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simpa only [scarfIX2WaveI_apply, scarfIEnergy_def] using
    integral_darboux_scarfIWave_mul_Ioo (χ := scarfIX2SeedI A B) (E_s := (B - 3 / 2) ^ 2)
      (by linarith) (by linarith) (by linarith)
      (fun _ hu ↦ ⟨contDiffAt_scarfIX2SeedI A B hu, (scarfIX2SeedI_pos hB hBA hu).ne'⟩)
      (fun _ hu ↦ schrodingerOp_scarfIX2SeedI A B hu) (scarfIX2WaveI_summary hB hBA)
      (by rw [scarfIEnergy_def]; nlinarith)

/-! ### 4. Type II Rational Extension (`0 < B < A - 3 / 2`) -/

/-- Type II Darboux seed eigenfunction `χ_II(u)` at `scarfIPotential A (B - 1)`, energy
`(B + 3 / 2)^2`. -/
noncomputable def scarfIX2SeedII (A B u : ℝ) : ℝ :=
  (1 - Real.sin u) ^ (-(A - B) / 2) * (1 + Real.sin u) ^ ((A + B - 1) / 2) * scarfIX2DenomII A B u
/-- Definitional formula for `scarfIX2SeedII`. -/
theorem scarfIX2SeedII_def (A B : ℝ) : scarfIX2SeedII A B = fun u ↦ (1 - Real.sin u) ^
    (-(A - B) / 2) * (1 + Real.sin u) ^ ((A + B - 1) / 2) * scarfIX2DenomII A B u := (rfl)
/-- Pointwise formula for `scarfIX2SeedII`. -/
@[simp, grind =] theorem scarfIX2SeedII_apply (A B u : ℝ) : scarfIX2SeedII A B u =
    (1 - Real.sin u) ^ (-(A - B) / 2) * (1 + Real.sin u) ^ ((A + B - 1) / 2) *
      scarfIX2DenomII A B u := (rfl)

private lemma scarfIX2DenomII_eq_quadSin (A B : ℝ) : scarfIX2DenomII A B =
    quadSin (2 * B + 1) (2 * B + 2) (2 * A - 1) ((2 * A - 2 * B - 3) * (2 * A + 2 * B + 1)) :=
  funext fun u ↦ by rw [scarfIX2DenomII_apply, quadSin]

private lemma scarfIX2SeedII_eq_quad (A B : ℝ) : scarfIX2SeedII A B = fun u ↦
    scarfIGround (B - 1 / 2) (A - 1 / 2) u * quadSin (2 * B + 1) (2 * B + 2) (2 * A - 1)
      ((2 * A - 2 * B - 3) * (2 * A + 2 * B + 1)) u := by
  ext u; rw [scarfIX2SeedII_apply, scarfIGround_def, ← scarfIX2DenomII_eq_quadSin,
    show (B - 1 / 2 - (A - 1 / 2)) / 2 = -(A - B) / 2 by ring,
    show (B - 1 / 2 + (A - 1 / 2)) / 2 = (A + B - 1) / 2 by ring]

/-- Strict positivity of `scarfIX2SeedII` on `(-π/2, π/2)` when `0 < B < A - 3 / 2`. -/
theorem scarfIX2SeedII_pos {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < scarfIX2SeedII A B u := by
  rw [scarfIX2SeedII_eq_quad, ← scarfIX2DenomII_eq_quadSin]
  exact mul_pos (scarfIGround_pos _ _ hu) (scarfIX2DenomII_pos hB hBA u)

/-- Smoothness (`C^k` for every `k`) of `scarfIX2SeedII` on `(-π/2, π/2)`. -/
theorem contDiffAt_scarfIX2SeedII (A B : ℝ) {k : WithTop ℕ∞} {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : ContDiffAt ℝ k (scarfIX2SeedII A B) u :=
  scarfIX2SeedII_eq_quad A B ▸
    (contDiffAt_scarfIGround (B - 1 / 2) (A - 1 / 2) hu).mul (contDiffAt_quadSin _ _ _ _ u)

/-- Type II seed Schrödinger eigenvalue equation at `scarfIPotential A (B - 1)`, energy
`(B + 3 / 2)^2`. -/
theorem schrodingerOp_scarfIX2SeedII (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIPotential A (B - 1)) (scarfIX2SeedII A B) u =
      (B + 3 / 2) ^ 2 * scarfIX2SeedII A B u := by
  rw [show scarfIPotential A (B - 1) = scarfIPotential (B - 1 / 2) (A - 1 / 2) from
    funext fun t ↦ by simp only [scarfIPotential_def]; ring, scarfIX2SeedII_eq_quad]
  exact schrodingerOp_scarfIGround_mul_quad hu (by simp only [quadSin, quadDeriv]; ring)

/-- Type II Darboux potential identity: `darbouxPotential` along `scarfIX2SeedII` equals
`scarfIX2PotentialII`. -/
theorem darbouxPotential_scarfIX2SeedII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    darbouxPotential (scarfIPotential A (B - 1)) (scarfIX2SeedII A B) u =
      scarfIX2PotentialII A B u := by
  have hD := scarfIX2DenomII_eq_quadSin A B ▸ (scarfIX2DenomII_pos hB hBA u).ne'
  rw [show scarfIPotential A (B - 1) = scarfIPotential (B - 1 / 2) (A - 1 / 2) from
    funext fun _ ↦ by simp only [scarfIPotential_def]; ring, scarfIX2SeedII_eq_quad]
  have hd := darbouxPotential_scarfIGround_mul_quad (A1 := B - 1 / 2) (B1 := A - 1 / 2)
    (A := A) (B := B) (c₂ := 2 * B + 1) (c₁ := 2 * B + 2) (c₀ := 2 * A - 1)
    (c₃ := (2 * A - 2 * B - 3) * (2 * A + 2 * B + 1))
    (N1 := scarfIX2Num1II A B u) (N2 := scarfIX2Num2II A B u) hu hD
    (by dsimp only [quadSin, quadDeriv, scarfIX2Num1II, scarfIX2Num2II]; ring)
  rw [← scarfIX2DenomII_eq_quadSin] at hd ⊢
  rw [hd, scarfIX2PotentialII_apply, scarfIX2RatII_apply, add_assoc]

/-- Normalized `n`-th Type II `X₂`-Scarf I eigenfunction (`n : ℕ`). -/
noncomputable def scarfIX2WaveII (A B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt ((A + n) ^ 2 - (B + 3 / 2) ^ 2))⁻¹ *
    darbouxTransform (scarfIX2SeedII A B) (scarfIWave A (B - 1) n) u
/-- Definitional formula for `scarfIX2WaveII`. -/
theorem scarfIX2WaveII_def (A B : ℝ) (n : ℕ) : scarfIX2WaveII A B n = fun u ↦
    (Real.sqrt ((A + n) ^ 2 - (B + 3 / 2) ^ 2))⁻¹ *
      darbouxTransform (scarfIX2SeedII A B) (scarfIWave A (B - 1) n) u := (rfl)
/-- Pointwise formula for `scarfIX2WaveII`. -/
@[simp, grind =] theorem scarfIX2WaveII_apply (A B : ℝ) (n : ℕ) (u : ℝ) : scarfIX2WaveII A B n u =
    (Real.sqrt ((A + n) ^ 2 - (B + 3 / 2) ^ 2))⁻¹ *
      darbouxTransform (scarfIX2SeedII A B) (scarfIWave A (B - 1) n) u := (rfl)

/-- Isospectral Schrödinger eigenvalue equation `H_II Ψ_n^II = (A + n)^2 Ψ_n^II` on
`(-π/2, π/2)`. -/
theorem schrodingerOp_scarfIX2WaveII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIX2PotentialII A B) (scarfIX2WaveII A B n) u =
      scarfIEnergy A n * scarfIX2WaveII A B n u :=
  scarfIX2WaveII_def A B n ▸ schrodingerOp_darboux_scarfIWave n hu
    (fun _ ht ↦ ⟨contDiffAt_scarfIX2SeedII A B ht, (scarfIX2SeedII_pos hB hBA ht).ne'⟩)
    (fun _ ht ↦ schrodingerOp_scarfIX2SeedII A B ht) (darbouxPotential_scarfIX2SeedII hB hBA hu)

private lemma scarfIX2WaveII_summary {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (n : ℕ) :
    WaveRegularity (darbouxTransform (scarfIX2SeedII A B) (scarfIWave A (B - 1) n)) := by
  let P := jacobiPoly ℝ (A - (B - 1) - 1 / 2) (A + (B - 1) - 1 / 2) n
  have hsum := scarfIX2_quad_summary (A := A) (B := B) (A1 := B - 1 / 2) (B1 := A - 1 / 2)
    (A2 := A) (B2 := B - 1) (c₂ := 2 * B + 1) (c₁ := 2 * B + 2) (c₀ := 2 * A - 1)
    (c₃ := (2 * A - 2 * B - 3) * (2 * A + 2 * B + 1)) (a := 1) (b := -1) (c := 0)
    (d := -(A - B + 1 / 2)) (e := 0) (N := scarfINorm A (B - 1) n) (p := 0) (q := 1) P
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun t ↦ scarfIX2DenomII_eq_quadSin A B ▸ scarfIX2DenomII_pos hB hBA t)
    (by ring) (by ring) (fun _ ↦ by dsimp only [quadDarbouxQ]; ring)
  rwa [← scarfIX2SeedII_eq_quad A B,
    show (fun t ↦ scarfINorm A (B - 1) n * scarfIGround A (B - 1) t * P.eval (Real.sin t)) =
      scarfIWave A (B - 1) n from funext fun t ↦ (scarfIWave_def A (B - 1) n t).symm] at hsum

/-- Smoothness (`C^2`) of `scarfIX2WaveII` on `(-π/2, π/2)` when `0 < B < A - 3 / 2`. -/
theorem contDiffAt_scarfIX2WaveII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : ContDiffAt ℝ 2 (scarfIX2WaveII A B n) u :=
  scarfIX2WaveII_def A B n ▸ contDiffAt_const.mul ((scarfIX2WaveII_summary hB hBA n).2.2.2 u hu)

/-- Dirichlet boundary vanishing `Ψ_n^II(u) → 0` as `u → π/2` when `0 < B < A - 3 / 2`. -/
theorem tendsto_scarfIX2WaveII_pi_div_two {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (n : ℕ) :
    Tendsto (scarfIX2WaveII A B n) (𝓝 (Real.pi / 2)) (𝓝 0) := by
  rw [scarfIX2WaveII_def]; simpa using tendsto_const_nhds.mul (scarfIX2WaveII_summary hB hBA n).2.1

/-- Dirichlet boundary vanishing `Ψ_n^II(u) → 0` as `u → -π/2` when `0 < B < A - 3 / 2`. -/
theorem tendsto_scarfIX2WaveII_neg_pi_div_two {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2)
    (n : ℕ) : Tendsto (scarfIX2WaveII A B n) (𝓝 (-(Real.pi / 2))) (𝓝 0) := by
  rw [scarfIX2WaveII_def]
  simpa using tendsto_const_nhds.mul (scarfIX2WaveII_summary hB hBA n).2.2.1

/-- Integrability of `u ↦ scarfIX2WaveII A B m u * scarfIX2WaveII A B n u` on `(-π/2, π/2)`
when `0 < B < A - 3 / 2`. -/
theorem integrableOn_scarfIX2WaveII_mul {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (m n : ℕ) :
    IntegrableOn (fun u ↦ scarfIX2WaveII A B m u * scarfIX2WaveII A B n u)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  simp only [scarfIX2WaveII_apply]
  exact integrableOn_const_mul_darboux _ _
    (scarfIX2WaveII_summary hB hBA m).1 (scarfIX2WaveII_summary hB hBA n).1

/-- Exact `L²(-π/2, π/2)` orthonormality of `scarfIX2WaveII` when `0 < B < A - 3 / 2`. -/
theorem integral_scarfIX2WaveII_mul_Ioo {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (m n : ℕ) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), scarfIX2WaveII A B m u * scarfIX2WaveII A B n u =
      if m = n then 1 else 0 := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  simpa only [scarfIX2WaveII_apply, scarfIEnergy_def] using
    integral_darboux_scarfIWave_mul_Ioo (χ := scarfIX2SeedII A B) (E_s := (B + 3 / 2) ^ 2)
      (by linarith) (by linarith) (by linarith)
      (fun _ hu ↦ ⟨contDiffAt_scarfIX2SeedII A B hu, (scarfIX2SeedII_pos hB hBA hu).ne'⟩)
      (fun _ hu ↦ schrodingerOp_scarfIX2SeedII A B hu) (scarfIX2WaveII_summary hB hBA)
      (by rw [scarfIEnergy_def]; nlinarith)

/-! ### 5. Type III Rational Extension (`0 < B < A - 3 / 2`, `n = -2 ∨ 1 ≤ n`) -/

/-- Type III Darboux seed eigenfunction `χ_III(u)` at `scarfIPotential (A + 1) B`, energy
`(A - 2)^2`. -/
noncomputable def scarfIX2SeedIII (A B u : ℝ) : ℝ :=
  (1 - Real.sin u) ^ (-(A - B) / 2) * (1 + Real.sin u) ^ (-(A + B) / 2) * scarfIX2DenomIII A B u
/-- Definitional formula for `scarfIX2SeedIII`. -/
theorem scarfIX2SeedIII_def (A B : ℝ) : scarfIX2SeedIII A B = fun u ↦ (1 - Real.sin u) ^
    (-(A - B) / 2) * (1 + Real.sin u) ^ (-(A + B) / 2) * scarfIX2DenomIII A B u := (rfl)
/-- Pointwise formula for `scarfIX2SeedIII`. -/
@[simp, grind =] theorem scarfIX2SeedIII_apply (A B u : ℝ) : scarfIX2SeedIII A B u =
    (1 - Real.sin u) ^ (-(A - B) / 2) * (1 + Real.sin u) ^ (-(A + B) / 2) *
      scarfIX2DenomIII A B u := (rfl)

private lemma scarfIX2DenomIII_eq_quadSin (A B : ℝ) : scarfIX2DenomIII A B =
    quadSin (2 * A - 2) (2 * A - 3) (2 * B) ((2 * A - 2 * B - 3) * (2 * A + 2 * B - 3)) :=
  funext fun u ↦ by rw [scarfIX2DenomIII_apply, quadSin]

private lemma scarfIX2SeedIII_eq_quad (A B : ℝ) : scarfIX2SeedIII A B = fun u ↦
    scarfIGround (-A) (-B) u * quadSin (2 * A - 2) (2 * A - 3) (2 * B)
      ((2 * A - 2 * B - 3) * (2 * A + 2 * B - 3)) u := by
  ext u; rw [scarfIX2SeedIII_apply, scarfIGround_def, ← scarfIX2DenomIII_eq_quadSin,
    show (-A - (-B)) / 2 = -(A - B) / 2 by ring,
    show (-A + (-B)) / 2 = -(A + B) / 2 by ring]

/-- Strict positivity of `scarfIX2SeedIII` on `(-π/2, π/2)` when `0 < B < A - 3 / 2`. -/
theorem scarfIX2SeedIII_pos {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < scarfIX2SeedIII A B u := by
  rw [scarfIX2SeedIII_eq_quad, ← scarfIX2DenomIII_eq_quadSin]
  exact mul_pos (scarfIGround_pos _ _ hu) (scarfIX2DenomIII_pos hB hBA u)

/-- Smoothness (`C^k` for every `k`) of `scarfIX2SeedIII` on `(-π/2, π/2)`. -/
theorem contDiffAt_scarfIX2SeedIII (A B : ℝ) {k : WithTop ℕ∞} {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : ContDiffAt ℝ k (scarfIX2SeedIII A B) u :=
  scarfIX2SeedIII_eq_quad A B ▸
    (contDiffAt_scarfIGround (-A) (-B) hu).mul (contDiffAt_quadSin _ _ _ _ u)

/-- Type III seed Schrödinger eigenvalue equation at `scarfIPotential (A + 1) B`, energy
`(A - 2)^2`. -/
theorem schrodingerOp_scarfIX2SeedIII (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIPotential (A + 1) B) (scarfIX2SeedIII A B) u =
      (A - 2) ^ 2 * scarfIX2SeedIII A B u := by
  rw [show scarfIPotential (A + 1) B = scarfIPotential (-A) (-B) from
    funext fun t ↦ by simp only [scarfIPotential_def]; ring, scarfIX2SeedIII_eq_quad]
  exact schrodingerOp_scarfIGround_mul_quad hu (by simp only [quadSin, quadDeriv]; ring)

/-- Type III Darboux potential identity: `darbouxPotential` along `scarfIX2SeedIII` equals
`scarfIX2PotentialIII`. -/
theorem darbouxPotential_scarfIX2SeedIII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    darbouxPotential (scarfIPotential (A + 1) B) (scarfIX2SeedIII A B) u =
      scarfIX2PotentialIII A B u := by
  have hD := scarfIX2DenomIII_eq_quadSin A B ▸ (scarfIX2DenomIII_pos hB hBA u).ne'
  rw [show scarfIPotential (A + 1) B = scarfIPotential (-A) (-B) from
    funext fun _ ↦ by simp only [scarfIPotential_def]; ring, scarfIX2SeedIII_eq_quad]
  have hd := darbouxPotential_scarfIGround_mul_quad (A1 := -A) (B1 := -B)
    (A := A) (B := B) (c₂ := 2 * A - 2) (c₁ := 2 * A - 3) (c₀ := 2 * B)
    (c₃ := (2 * A - 2 * B - 3) * (2 * A + 2 * B - 3))
    (N1 := scarfIX2Num1III A B u) (N2 := scarfIX2Num2III A B u) hu hD
    (by dsimp only [quadSin, quadDeriv, scarfIX2Num1III, scarfIX2Num2III]; ring)
  rw [← scarfIX2DenomIII_eq_quadSin] at hd ⊢
  rw [hd, scarfIX2PotentialIII_apply, scarfIX2RatIII_apply, add_assoc]

/-- Integer-indexed Scarf I energy `ε_n = (A + n)^2`, matching `scarfIEnergy A k` at `n = k` and
the Type III ground-state energy `(A - 2)^2` at `n = -2`. -/
def scarfIEnergyZ (A : ℝ) (n : ℤ) : ℝ := (A + (n : ℝ)) ^ 2
/-- Definitional formula for `scarfIEnergyZ`. -/
theorem scarfIEnergyZ_def (A : ℝ) (n : ℤ) : scarfIEnergyZ A n = (A + (n : ℝ)) ^ 2 := (rfl)
/-- Pointwise formula for `scarfIEnergyZ`. -/
@[simp, grind =] theorem scarfIEnergyZ_apply (A : ℝ) (n : ℤ) :
    scarfIEnergyZ A n = (A + (n : ℝ)) ^ 2 := (rfl)

/-- Coincidence of `scarfIEnergyZ` with `scarfIEnergy` on nonnegative integers. -/
theorem scarfIEnergyZ_natCast (A : ℝ) (n : ℕ) : scarfIEnergyZ A (n : ℤ) = scarfIEnergy A n := by
  simp [scarfIEnergy_def]

/-- Type III ground-state energy `ε_{-2} = (A - 2)^2`. -/
theorem scarfIEnergyZ_neg_two (A : ℝ) : scarfIEnergyZ A (-2) = (A - 2) ^ 2 := by simp; ring

/-- Unnormalized Type III ground state `(χ_III(u))⁻¹`. -/
noncomputable def scarfIX2GroundUnnormIII (A B u : ℝ) : ℝ := (scarfIX2SeedIII A B u)⁻¹
/-- Definitional formula for `scarfIX2GroundUnnormIII`. -/
theorem scarfIX2GroundUnnormIII_def (A B : ℝ) :
    scarfIX2GroundUnnormIII A B = fun u ↦ (scarfIX2SeedIII A B u)⁻¹ := (rfl)
/-- Pointwise formula for `scarfIX2GroundUnnormIII`. -/
@[simp, grind =] theorem scarfIX2GroundUnnormIII_apply (A B u : ℝ) :
    scarfIX2GroundUnnormIII A B u = (scarfIX2SeedIII A B u)⁻¹ := (rfl)

/-- Global identity `scarfIX2GroundUnnormIII A B u = scarfIGround A B u / scarfIX2DenomIII A B u`
valid for all `u : ℝ`. -/
theorem scarfIX2GroundUnnormIII_eq_div (A B u : ℝ) :
    scarfIX2GroundUnnormIII A B u = scarfIGround A B u / scarfIX2DenomIII A B u := by
  rw [scarfIX2GroundUnnormIII_apply, scarfIX2SeedIII_apply, scarfIGround_def,
    show -(A - B) / 2 = -((A - B) / 2) by ring, show -(A + B) / 2 = -((A + B) / 2) by ring,
    Real.rpow_neg (sub_nonneg.mpr (Real.sin_le_one u)),
    Real.rpow_neg (by linarith [Real.neg_one_le_sin u]),
    mul_inv, mul_inv, inv_inv, inv_inv, ← div_eq_mul_inv]

private lemma continuous_scarfIX2GroundUnnormIII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) :
    Continuous (scarfIX2GroundUnnormIII A B) := by
  rw [show scarfIX2GroundUnnormIII A B = fun u ↦ scarfIGround A B u / scarfIX2DenomIII A B u from
    funext (scarfIX2GroundUnnormIII_eq_div A B)]
  exact (continuous_scarfIGround_pos (by linarith) (by linarith)).div
    ((continuous_const.mul (((continuous_const.mul Real.continuous_sin).sub
      continuous_const).pow 2)).add continuous_const) fun u ↦ (scarfIX2DenomIII_pos hB hBA u).ne'

/-- Strict positivity of `scarfIX2GroundUnnormIII` on `(-π/2, π/2)` when `0 < B < A - 3 / 2`. -/
theorem scarfIX2GroundUnnormIII_pos {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < scarfIX2GroundUnnormIII A B u :=
  inv_pos.mpr (scarfIX2SeedIII_pos hB hBA hu)

/-- Smoothness (`C^k` for every `k`) of `scarfIX2GroundUnnormIII` on `(-π/2, π/2)`. -/
theorem contDiffAt_scarfIX2GroundUnnormIII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2)
    {k : WithTop ℕ∞} {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContDiffAt ℝ k (scarfIX2GroundUnnormIII A B) u :=
  scarfIX2GroundUnnormIII_def A B ▸
    (contDiffAt_scarfIX2SeedIII A B hu).inv (scarfIX2SeedIII_pos hB hBA hu).ne'

/-- Type III ground-state Schrödinger eigenvalue equation at `E_{-2} = (A - 2)^2`. -/
theorem schrodingerOp_scarfIX2GroundUnnormIII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2)
    {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIX2PotentialIII A B) (scarfIX2GroundUnnormIII A B) u =
      (A - 2) ^ 2 * scarfIX2GroundUnnormIII A B u := by
  have h := schrodingerOp_darbouxPotential_inv (contDiffAt_scarfIX2SeedIII A B hu)
    (scarfIX2SeedIII_pos hB hBA hu).ne' (schrodingerOp_scarfIX2SeedIII A B hu)
  rwa [schrodingerOp_congr (darbouxPotential_scarfIX2SeedIII hB hBA hu) EventuallyEq.rfl] at h

/-- `L²(-π/2, π/2)` normalization constant for the Type III ground state at `n = -2`. -/
noncomputable def scarfIX2GroundNormIII (A B : ℝ) : ℝ :=
  (Real.sqrt (∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), (scarfIX2GroundUnnormIII A B u) ^ 2))⁻¹
/-- Definitional formula for `scarfIX2GroundNormIII`. -/
theorem scarfIX2GroundNormIII_def (A B : ℝ) : scarfIX2GroundNormIII A B =
    (Real.sqrt (∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      (scarfIX2GroundUnnormIII A B u) ^ 2))⁻¹ := (rfl)

private lemma integral_scarfIX2GroundUnnormIII_sq_pos {A B : ℝ} (hB : 0 < B)
    (hBA : B < A - 3 / 2) :
    0 < ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), (scarfIX2GroundUnnormIII A B u) ^ 2 := by
  have hpi : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (((continuous_scarfIX2GroundUnnormIII hB hBA).pow 2).intervalIntegrable _ _)
    (fun u hu ↦ sq_pos_of_pos (scarfIX2GroundUnnormIII_pos hB hBA hu)) hpi

/-- Strict positivity of `scarfIX2GroundNormIII` when `0 < B < A - 3 / 2`. -/
theorem scarfIX2GroundNormIII_pos {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) :
    0 < scarfIX2GroundNormIII A B :=
  inv_pos.mpr (Real.sqrt_pos.mpr (integral_scarfIX2GroundUnnormIII_sq_pos hB hBA))

/-- Normalized Type III `X₂`-Scarf I eigenfunction indexed by `n : ℤ` (`n = -2` or `1 ≤ n`). -/
noncomputable def scarfIX2WaveIII (A B : ℝ) (n : ℤ) (u : ℝ) : ℝ :=
  match n with
  | Int.negSucc 1 => scarfIX2GroundNormIII A B * scarfIX2GroundUnnormIII A B u
  | Int.ofNat (m + 1) =>
    (Real.sqrt ((A + m + 1) ^ 2 - (A - 2) ^ 2))⁻¹ *
      darbouxTransform (scarfIX2SeedIII A B) (scarfIWave (A + 1) B m) u
  | _ => 0
/-- Definitional formula for `scarfIX2WaveIII`. -/
theorem scarfIX2WaveIII_def (A B : ℝ) (n : ℤ) : scarfIX2WaveIII A B n = fun u ↦
    match n with
    | Int.negSucc 1 => scarfIX2GroundNormIII A B * scarfIX2GroundUnnormIII A B u
    | Int.ofNat (m + 1) =>
      (Real.sqrt ((A + m + 1) ^ 2 - (A - 2) ^ 2))⁻¹ *
        darbouxTransform (scarfIX2SeedIII A B) (scarfIWave (A + 1) B m) u
    | _ => 0 := (rfl)
/-- Pointwise formula for `scarfIX2WaveIII` at the ground state `n = -2`. -/
@[simp, grind =] theorem scarfIX2WaveIII_neg_two (A B u : ℝ) : scarfIX2WaveIII A B (-2) u =
    scarfIX2GroundNormIII A B * scarfIX2GroundUnnormIII A B u := (rfl)
/-- Pointwise formula for `scarfIX2WaveIII` at excited states `n = (m : ℤ) + 1`. -/
@[simp, grind =] theorem scarfIX2WaveIII_succ (A B : ℝ) (m : ℕ) (u : ℝ) :
    scarfIX2WaveIII A B ((m : ℤ) + 1) u = (Real.sqrt ((A + m + 1) ^ 2 - (A - 2) ^ 2))⁻¹ *
      darbouxTransform (scarfIX2SeedIII A B) (scarfIWave (A + 1) B m) u := by
  rw [show (m : ℤ) + 1 = Int.ofNat (m + 1) from (Nat.cast_succ m).symm, scarfIX2WaveIII_def]

private lemma scarfIX2WaveIII_eq_ground (A B : ℝ) : scarfIX2WaveIII A B (-2) =
    fun t ↦ scarfIX2GroundNormIII A B * scarfIX2GroundUnnormIII A B t :=
  funext (scarfIX2WaveIII_neg_two A B)

private lemma scarfIX2WaveIII_eq_excited (A B : ℝ) (m : ℕ) : scarfIX2WaveIII A B ((m : ℤ) + 1) =
    fun t ↦ (Real.sqrt ((A + m + 1) ^ 2 - (A - 2) ^ 2))⁻¹ *
      darbouxTransform (scarfIX2SeedIII A B) (scarfIWave (A + 1) B m) t :=
  funext (scarfIX2WaveIII_succ A B m)

private lemma int_cases_typeIII {n : ℤ} (hn : n = -2 ∨ 1 ≤ n) :
    n = -2 ∨ ∃ m : ℕ, n = (m : ℤ) + 1 := by
  rcases hn with rfl | h1 <;> [exact Or.inl rfl; exact Or.inr ⟨(n - 1).toNat, by omega⟩]

/-- Isospectral Schrödinger eigenvalue equation `H_III Ψ_n^III = (A + n)^2 Ψ_n^III` on
`(-π/2, π/2)` for `n = -2` or `1 ≤ n`. -/
theorem schrodingerOp_scarfIX2WaveIII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {n : ℤ}
    (hn : n = -2 ∨ 1 ≤ n) {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIX2PotentialIII A B) (scarfIX2WaveIII A B n) u =
      scarfIEnergyZ A n * scarfIX2WaveIII A B n u := by
  rcases int_cases_typeIII hn with rfl | ⟨m, rfl⟩
  · rw [scarfIX2WaveIII_eq_ground, schrodingerOp_smul,
      schrodingerOp_scarfIX2GroundUnnormIII hB hBA hu, scarfIEnergyZ_neg_two]; ring
  · rw [scarfIX2WaveIII_eq_excited]
    have h := schrodingerOp_darboux_scarfIWave
      (c := (Real.sqrt ((A + m + 1) ^ 2 - (A - 2) ^ 2))⁻¹) m hu
      (fun _ ht ↦ ⟨contDiffAt_scarfIX2SeedIII A B ht, (scarfIX2SeedIII_pos hB hBA ht).ne'⟩)
      (fun _ ht ↦ schrodingerOp_scarfIX2SeedIII A B ht)
      (darbouxPotential_scarfIX2SeedIII hB hBA hu)
    rwa [show scarfIEnergy (A + 1) m = scarfIEnergyZ A ((m : ℤ) + 1) by
      simp only [scarfIEnergy_def, scarfIEnergyZ_def, Int.cast_add, Int.cast_natCast,
        Int.cast_one]; ring] at h

private lemma scarfIX2WaveIII_summary {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) (m : ℕ) :
    WaveRegularity (darbouxTransform (scarfIX2SeedIII A B) (scarfIWave (A + 1) B m)) := by
  let P := jacobiPoly ℝ (A + 1 - B - 1 / 2) (A + 1 + B - 1 / 2) m
  have hsum := scarfIX2_quad_summary (A := A) (B := B) (A1 := -A) (B1 := -B)
    (A2 := A + 1) (B2 := B) (c₂ := 2 * A - 2) (c₁ := 2 * A - 3) (c₀ := 2 * B)
    (c₃ := (2 * A - 2 * B - 3) * (2 * A + 2 * B - 3)) (a := 1) (b := 0) (c := -1) (d := 2 * B)
    (e := -(2 * A + 1)) (N := scarfINorm (A + 1) B m) (p := 0) (q := 0) P
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun t ↦ by rw [← scarfIX2DenomIII_eq_quadSin]; exact scarfIX2DenomIII_pos hB hBA t)
    (by ring) (by ring) (fun _ ↦ by dsimp only [quadDarbouxQ]; ring)
  rwa [← scarfIX2SeedIII_eq_quad A B,
    show (fun t ↦ scarfINorm (A + 1) B m * scarfIGround (A + 1) B t * P.eval (Real.sin t)) =
      scarfIWave (A + 1) B m from funext fun t ↦ (scarfIWave_def (A + 1) B m t).symm] at hsum

private lemma tendsto_scarfIX2GroundUnnormIII_end {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) :
    Tendsto (scarfIX2GroundUnnormIII A B) (𝓝 (Real.pi / 2)) (𝓝 0) ∧
      Tendsto (scarfIX2GroundUnnormIII A B) (𝓝 (-(Real.pi / 2))) (𝓝 0) := by
  have hc := continuous_scarfIX2GroundUnnormIII hB hBA
  have hp : scarfIX2GroundUnnormIII A B (Real.pi / 2) = 0 := by
    rw [scarfIX2GroundUnnormIII_eq_div, scarfIGround_def, Real.sin_pi_div_two, sub_self,
      Real.zero_rpow (by linarith : (A - B) / 2 ≠ 0), zero_mul, zero_div]
  have hn : scarfIX2GroundUnnormIII A B (-(Real.pi / 2)) = 0 := by
    rw [scarfIX2GroundUnnormIII_eq_div, scarfIGround_def, Real.sin_neg, Real.sin_pi_div_two,
      add_neg_cancel, Real.zero_rpow (by linarith : (A + B) / 2 ≠ 0), mul_zero, zero_div]
  exact ⟨by simpa only [hp] using (hc.continuousAt (x := Real.pi / 2)).tendsto,
    by simpa only [hn] using (hc.continuousAt (x := -(Real.pi / 2))).tendsto⟩

/-- Smoothness (`C^2`) of `scarfIX2WaveIII` on `(-π/2, π/2)` for `n = -2` or `1 ≤ n`. -/
theorem contDiffAt_scarfIX2WaveIII {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {n : ℤ}
    (hn : n = -2 ∨ 1 ≤ n) {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContDiffAt ℝ 2 (scarfIX2WaveIII A B n) u := by
  rcases int_cases_typeIII hn with rfl | ⟨m, rfl⟩
  · exact scarfIX2WaveIII_eq_ground A B ▸
      contDiffAt_const.mul (contDiffAt_scarfIX2GroundUnnormIII hB hBA hu)
  · exact scarfIX2WaveIII_eq_excited A B m ▸
      contDiffAt_const.mul ((scarfIX2WaveIII_summary hB hBA m).2.2.2 u hu)

/-- Dirichlet boundary vanishing `Ψ_n^III(u) → 0` as `u → π/2` for `n = -2` or `1 ≤ n`. -/
theorem tendsto_scarfIX2WaveIII_pi_div_two {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {n : ℤ}
    (hn : n = -2 ∨ 1 ≤ n) : Tendsto (scarfIX2WaveIII A B n) (𝓝 (Real.pi / 2)) (𝓝 0) := by
  rcases int_cases_typeIII hn with rfl | ⟨m, rfl⟩ <;>
    [rw [scarfIX2WaveIII_eq_ground]; rw [scarfIX2WaveIII_eq_excited]]
  · simpa using tendsto_const_nhds.mul (tendsto_scarfIX2GroundUnnormIII_end hB hBA).1
  · simpa using tendsto_const_nhds.mul (scarfIX2WaveIII_summary hB hBA m).2.1

/-- Dirichlet boundary vanishing `Ψ_n^III(u) → 0` as `u → -π/2` for `n = -2` or `1 ≤ n`. -/
theorem tendsto_scarfIX2WaveIII_neg_pi_div_two {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2)
    {n : ℤ} (hn : n = -2 ∨ 1 ≤ n) :
    Tendsto (scarfIX2WaveIII A B n) (𝓝 (-(Real.pi / 2))) (𝓝 0) := by
  rcases int_cases_typeIII hn with rfl | ⟨m, rfl⟩ <;>
    [rw [scarfIX2WaveIII_eq_ground]; rw [scarfIX2WaveIII_eq_excited]]
  · simpa using tendsto_const_nhds.mul (tendsto_scarfIX2GroundUnnormIII_end hB hBA).2
  · simpa using tendsto_const_nhds.mul (scarfIX2WaveIII_summary hB hBA m).2.2.1

/-- Integrability of `u ↦ scarfIX2WaveIII A B m u * scarfIX2WaveIII A B n u` on `(-π/2, π/2)`
for `m, n ∈ {-2} ∪ {k : ℤ | 1 ≤ k}`. -/
theorem integrableOn_scarfIX2WaveIII_mul {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {m n : ℤ}
    (hm : m = -2 ∨ 1 ≤ m) (hn : n = -2 ∨ 1 ≤ n) :
    IntegrableOn (fun u ↦ scarfIX2WaveIII A B m u * scarfIX2WaveIII A B n u)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  have hc : ∀ {k : ℤ}, k = -2 ∨ 1 ≤ k →
      ContinuousOn (scarfIX2WaveIII A B k) (Icc (-(Real.pi / 2)) (Real.pi / 2)) := fun hk ↦ by
    rcases int_cases_typeIII hk with rfl | ⟨j, rfl⟩ <;>
      [rw [scarfIX2WaveIII_eq_ground]; rw [scarfIX2WaveIII_eq_excited]]
    · exact (continuous_const.mul (continuous_scarfIX2GroundUnnormIII hB hBA)).continuousOn
    · exact continuousOn_const.mul (scarfIX2WaveIII_summary hB hBA j).1
  exact (((hc hm).mul (hc hn)).integrableOn_Icc).mono_set Ioo_subset_Icc_self

private lemma integral_ground_mul_excited_eq_zero {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2)
    (k : ℕ) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      scarfIX2WaveIII A B (-2) u * scarfIX2WaveIII A B ((k : ℤ) + 1) u = 0 := by
  have hdiv : (fun u ↦ scarfIWave (A + 1) B k u / scarfIX2SeedIII A B u) =
      fun u ↦ scarfIWave (A + 1) B k u * scarfIX2GroundUnnormIII A B u :=
    funext fun _ ↦ by rw [div_eq_mul_inv, scarfIX2GroundUnnormIII_apply]
  have hint0 := integral_inv_mul_darbouxTransform_eq_zero (χ₀ := scarfIX2SeedIII A B)
    (ψ := scarfIWave (A + 1) B k)
    (fun _ hu ↦ ⟨contDiffAt_scarfIX2SeedIII A B hu, contDiffAt_scarfIWave (A + 1) B k hu,
      (scarfIX2SeedIII_pos hB hBA hu).ne'⟩)
    ((continuous_scarfIX2GroundUnnormIII hB hBA).continuousOn.mul
      (scarfIX2WaveIII_summary hB hBA k).1)
    (by rw [hdiv]; simpa only [mul_zero] using ((tendsto_scarfIWave_neg_pi_div_two (A := A + 1)
      (B := B) (by linarith) (by linarith) k).mul
      (tendsto_scarfIX2GroundUnnormIII_end hB hBA).2).mono_left nhdsWithin_le_nhds)
    (by rw [hdiv]; simpa only [mul_zero] using ((tendsto_scarfIWave_pi_div_two (A := A + 1)
      (B := B) (by linarith) (by linarith) k).mul
      (tendsto_scarfIX2GroundUnnormIII_end hB hBA).1).mono_left nhdsWithin_le_nhds)
  rw [show (fun u ↦ scarfIX2WaveIII A B (-2) u * scarfIX2WaveIII A B ((k : ℤ) + 1) u) = fun u ↦
      (scarfIX2GroundNormIII A B * (Real.sqrt ((A + k + 1) ^ 2 - (A - 2) ^ 2))⁻¹) *
        ((scarfIX2SeedIII A B u)⁻¹ *
          darbouxTransform (scarfIX2SeedIII A B) (scarfIWave (A + 1) B k) u) from
      funext fun _ ↦ by
        simp only [scarfIX2WaveIII_neg_two, scarfIX2WaveIII_succ, scarfIX2GroundUnnormIII_apply]
        ring,
    integral_const_mul, hint0, mul_zero]

/-- Exact `L²(-π/2, π/2)` orthonormality of `scarfIX2WaveIII` for `m, n ∈ {-2} ∪ {k : ℤ | 1 ≤ k}`
when `0 < B < A - 3 / 2`. -/
theorem integral_scarfIX2WaveIII_mul_Ioo {A B : ℝ} (hB : 0 < B) (hBA : B < A - 3 / 2) {m n : ℤ}
    (hm : m = -2 ∨ 1 ≤ m) (hn : n = -2 ∨ 1 ≤ n) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), scarfIX2WaveIII A B m u * scarfIX2WaveIII A B n u =
      if m = n then 1 else 0 := by
  rcases int_cases_typeIII hm with rfl | ⟨m', rfl⟩ <;>
    rcases int_cases_typeIII hn with rfl | ⟨n', rfl⟩
  · have hI := integral_scarfIX2GroundUnnormIII_sq_pos hB hBA
    simp only [↓reduceIte]
    rw [show (fun u ↦ scarfIX2WaveIII A B (-2) u * scarfIX2WaveIII A B (-2) u) =
        fun u ↦ scarfIX2GroundNormIII A B ^ 2 * (scarfIX2GroundUnnormIII A B u) ^ 2 from
      funext fun _ ↦ by simp only [scarfIX2WaveIII_neg_two]; ring,
      integral_const_mul, scarfIX2GroundNormIII_def, inv_pow, Real.sq_sqrt hI.le,
      inv_mul_cancel₀ hI.ne']
  · simp only [show (-2 : ℤ) ≠ (n' : ℤ) + 1 by omega, ↓reduceIte]
    exact integral_ground_mul_excited_eq_zero hB hBA n'
  · simp only [show (m' : ℤ) + 1 ≠ -2 by omega, ↓reduceIte]
    rw [show (fun u ↦ scarfIX2WaveIII A B ((m' : ℤ) + 1) u * scarfIX2WaveIII A B (-2) u) =
      fun u ↦ scarfIX2WaveIII A B (-2) u * scarfIX2WaveIII A B ((m' : ℤ) + 1) u from
      funext fun _ ↦ mul_comm _ _]
    exact integral_ground_mul_excited_eq_zero hB hBA m'
  · have hm'0 : (0 : ℝ) ≤ m' := Nat.cast_nonneg m'
    have hmain := integral_darboux_scarfIWave_mul_Ioo (χ := scarfIX2SeedIII A B)
      (E_s := (A - 2) ^ 2) (by linarith) (by linarith) (by linarith)
      (fun _ hu ↦ ⟨contDiffAt_scarfIX2SeedIII A B hu, (scarfIX2SeedIII_pos hB hBA hu).ne'⟩)
      (fun _ hu ↦ schrodingerOp_scarfIX2SeedIII A B hu) (scarfIX2WaveIII_summary hB hBA)
      (m := m') (n := n') (by rw [scarfIEnergy_def]; nlinarith)
    simpa only [scarfIX2WaveIII_succ, Int.cast_natCast,
      show (A + (m' : ℝ) + 1) ^ 2 = scarfIEnergy (A + 1) m' by rw [scarfIEnergy_def]; ring,
      show (A + (n' : ℝ) + 1) ^ 2 = scarfIEnergy (A + 1) n' by rw [scarfIEnergy_def]; ring,
      show ((m' : ℤ) + 1 = (n' : ℤ) + 1) ↔ m' = n' by omega] using hmain

/-! ### 6. Concrete Benchmark Witness -/

/-- Concrete benchmark witness at `A = 7 / 2`, `B = 3 / 2` (`ω = a = 1`, `b = 3`): verifies both
parameter regimes `1 < B < A - 1` and `0 < B < A - 3 / 2`, strict positivity of all three
denominators on `ℝ`, the Type III ground-state energy `scarfIEnergyZ (7 / 2) (-2) = 9 / 4`,
exact Schrödinger eigenvalue equations, and `L²(-π/2, π/2)` orthonormality for all three
`X₂`-Scarf I families. -/
theorem scarfIX2_benchmark_witness :
    (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < (7 / 2 : ℝ) - 1 ∧
      (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < (7 / 2 : ℝ) - 3 / 2 ∧
      (∀ u : ℝ, 0 < scarfIX2DenomI (7 / 2) (3 / 2) u ∧ 0 < scarfIX2DenomII (7 / 2) (3 / 2) u ∧
        0 < scarfIX2DenomIII (7 / 2) (3 / 2) u) ∧
      scarfIEnergyZ (7 / 2) (-2) = 9 / 4 ∧
      (∀ n : ℕ, ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        schrodingerOp (scarfIX2PotentialI (7 / 2) (3 / 2)) (scarfIX2WaveI (7 / 2) (3 / 2) n) u =
          scarfIEnergy (7 / 2) n * scarfIX2WaveI (7 / 2) (3 / 2) n u ∧
        schrodingerOp (scarfIX2PotentialII (7 / 2) (3 / 2)) (scarfIX2WaveII (7 / 2) (3 / 2) n) u =
          scarfIEnergy (7 / 2) n * scarfIX2WaveII (7 / 2) (3 / 2) n u) ∧
      (∀ n : ℤ, (n = -2 ∨ 1 ≤ n) → ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        schrodingerOp (scarfIX2PotentialIII (7 / 2) (3 / 2))
            (scarfIX2WaveIII (7 / 2) (3 / 2) n) u =
          scarfIEnergyZ (7 / 2) n * scarfIX2WaveIII (7 / 2) (3 / 2) n u) ∧
      (∀ m n : ℕ,
        (∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          scarfIX2WaveI (7 / 2) (3 / 2) m u * scarfIX2WaveI (7 / 2) (3 / 2) n u =
            if m = n then 1 else 0) ∧
        (∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          scarfIX2WaveII (7 / 2) (3 / 2) m u * scarfIX2WaveII (7 / 2) (3 / 2) n u =
            if m = n then 1 else 0)) ∧
      (∀ m n : ℤ, (m = -2 ∨ 1 ≤ m) → (n = -2 ∨ 1 ≤ n) →
        ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
          scarfIX2WaveIII (7 / 2) (3 / 2) m u * scarfIX2WaveIII (7 / 2) (3 / 2) n u =
            if m = n then 1 else 0) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun u ↦ ⟨scarfIX2DenomI_pos (by norm_num) (by norm_num) u,
      scarfIX2DenomII_pos (by norm_num) (by norm_num) u,
      scarfIX2DenomIII_pos (by norm_num) (by norm_num) u⟩,
    by rw [scarfIEnergyZ_neg_two]; norm_num,
    fun _ _ hu ↦ ⟨schrodingerOp_scarfIX2WaveI (by norm_num) (by norm_num) _ hu,
      schrodingerOp_scarfIX2WaveII (by norm_num) (by norm_num) _ hu⟩,
    fun _ hn _ hu ↦ schrodingerOp_scarfIX2WaveIII (by norm_num) (by norm_num) hn hu,
    fun m n ↦ ⟨integral_scarfIX2WaveI_mul_Ioo (by norm_num) (by norm_num) m n,
      integral_scarfIX2WaveII_mul_Ioo (by norm_num) (by norm_num) m n⟩,
    fun _ _ hm hn ↦ integral_scarfIX2WaveIII_mul_Ioo (by norm_num) (by norm_num) hm hn⟩

end Papers.arxiv_2309_11364
