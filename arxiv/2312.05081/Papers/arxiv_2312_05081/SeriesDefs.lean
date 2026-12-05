module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Arndt-Carlitz
   compositions", arXiv:2312.05081 (v1), https://arxiv.org/abs/2312.05081v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Generating Function Components and Unit-Disc Analyticity

This module defines the complex and real analytic generating-function series `α(z, u)`, `β(z, u)`,
their specializations at `u = 1` and `u = z`, and the resulting rational-in-series expressions for
the even-, odd-, and total-part Arndt-Carlitz generating functions from Helmut Prodinger,
*"Arndt-Carlitz compositions"* (`arXiv:2312.05081v1`, Sections 2–4).

We establish uniform tail bounds and summability on the open unit disc `Metric.ball (0 : ℂ) 1`,
analyticity (`AnalyticOnNhd`) of every component and the regularized denominator
`denomTildeC z = (1 - z) * denomC z`, real specialization identities, and conjugation symmetry.

## Main declarations

- `Papers.arxiv_2312_05081.radiusR`: certification radius `17 / 25` (`0.68`).
- `Papers.arxiv_2312_05081.alpha1Term`, `Papers.arxiv_2312_05081.alphaZZTerm`,
  `Papers.arxiv_2312_05081.beta1Term`, `Papers.arxiv_2312_05081.betaZZTerm`: complex summands.
- `Papers.arxiv_2312_05081.alpha1C`, `Papers.arxiv_2312_05081.alphaZZC`,
  `Papers.arxiv_2312_05081.beta1C`, `Papers.arxiv_2312_05081.betaZZC`: specialized `α, β` sums.
- `Papers.arxiv_2312_05081.denomC`, `Papers.arxiv_2312_05081.num1C`,
  `Papers.arxiv_2312_05081.numZZC`, `Papers.arxiv_2312_05081.numOddC`,
  `Papers.arxiv_2312_05081.numTotalC`, `Papers.arxiv_2312_05081.denomTildeC`: numerators
  and denominators.
- `Papers.arxiv_2312_05081.evenGFC`, `Papers.arxiv_2312_05081.zzGFC`,
  `Papers.arxiv_2312_05081.oddGFC`, `Papers.arxiv_2312_05081.totalGFC`: complex generating
  functions.
- `Papers.arxiv_2312_05081.alpha1R`, `Papers.arxiv_2312_05081.alphaZZR`,
  `Papers.arxiv_2312_05081.beta1R`, `Papers.arxiv_2312_05081.betaZZR`,
  `Papers.arxiv_2312_05081.denomR`, `Papers.arxiv_2312_05081.num1R`,
  `Papers.arxiv_2312_05081.numOddR`, `Papers.arxiv_2312_05081.numTotalR`: real specializations.
- `Papers.arxiv_2312_05081.analyticOnNhd_denomC`, `Papers.arxiv_2312_05081.analyticOnNhd_num1C`,
  `Papers.arxiv_2312_05081.analyticOnNhd_numOddC`,
  `Papers.arxiv_2312_05081.analyticOnNhd_numTotalC`,
  `Papers.arxiv_2312_05081.analyticOnNhd_denomTildeC`: analyticity on `Metric.ball 0 1`.
- `Papers.arxiv_2312_05081.denomC_star`, `Papers.arxiv_2312_05081.denomTildeC_star`,
  `Papers.arxiv_2312_05081.analyticOrderNatAt_denomTildeC_eq`: conjugation symmetry and zero
  order.

## Source correspondence

- Section 2 (`α(z, 1)`, `α(z, z)`, `β(z, 1)`, `β(z, z)`, `F(z, 1)` denominator and numerator):
  `alpha1C`, `alphaZZC`, `beta1C`, `betaZZC`, `denomC`, `num1C`, `evenGFC`.
- Section 3 (`F(z, z)` and odd-part generating function): `numZZC`, `zzGFC`, `numOddC`, `oddGFC`,
  `numOddC_eq_of_denom_ne`.
- Section 4 (analytic continuation on the unit disc and total generating function): `numTotalC`,
  `totalGFC`, `totalGFC_eq_of_denom_ne`, `analyticOnNhd_*`, `denomTildeC`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_05081

open Complex Metric Set Filter Topology

/-! ### Complex and real generating-function components -/

/-- Radius `17 / 25` (`0.68`) of the disc used to isolate the dominant pole. -/
noncomputable def radiusR : ℝ := 17 / 25

/-- Definitional unfolding of `radiusR`. -/
theorem radiusR_def : radiusR = 17 / 25 := rfl

/-- The `k`-th summand (0-indexed) in the complex series factor of `α(z, 1)`. -/
noncomputable def alpha1Term (z : ℂ) (k : ℕ) : ℂ :=
  z ^ (2 * k + 2) / ((1 - z ^ (2 * k + 2)) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1)))

/-- Definitional unfolding of `alpha1Term`. -/
theorem alpha1Term_def (z : ℂ) (k : ℕ) : alpha1Term z k =
    z ^ (2 * k + 2) / ((1 - z ^ (2 * k + 2)) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1))) :=
  rfl

/-- The `k`-th summand (0-indexed) in the complex series factor of `α(z, z)`. -/
noncomputable def alphaZZTerm (z : ℂ) (k : ℕ) : ℂ :=
  z ^ (2 * k + 3) / ((1 - z ^ (2 * k + 3)) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 2)))

/-- Definitional unfolding of `alphaZZTerm`. -/
theorem alphaZZTerm_def (z : ℂ) (k : ℕ) : alphaZZTerm z k =
    z ^ (2 * k + 3) / ((1 - z ^ (2 * k + 3)) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 2))) :=
  rfl

/-- The `k`-th summand (0-indexed) in the complex series for `β(z, 1)`. -/
noncomputable def beta1Term (z : ℂ) (k : ℕ) : ℂ :=
  -(z ^ (2 * k + 1) / ∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 1)))

/-- Definitional unfolding of `beta1Term`. -/
theorem beta1Term_def (z : ℂ) (k : ℕ) :
    beta1Term z k = -(z ^ (2 * k + 1) / ∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 1))) :=
  rfl

/-- The `k`-th summand (0-indexed) in the complex series for `β(z, z)`. -/
noncomputable def betaZZTerm (z : ℂ) (k : ℕ) : ℂ :=
  -(z ^ (2 * k + 2) / ∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 2)))

/-- Definitional unfolding of `betaZZTerm`. -/
theorem betaZZTerm_def (z : ℂ) (k : ℕ) :
    betaZZTerm z k = -(z ^ (2 * k + 2) / ∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + 2))) :=
  rfl

/-- Complex specialization of `α(z, 1)`. -/
noncomputable def alpha1C (z : ℂ) : ℂ := (z / (1 - z)) * ∑' k, alpha1Term z k

/-- Definitional unfolding of `alpha1C`. -/
theorem alpha1C_def (z : ℂ) : alpha1C z = (z / (1 - z)) * ∑' k, alpha1Term z k := rfl

/-- Complex specialization of `α(z, z)`. -/
noncomputable def alphaZZC (z : ℂ) : ℂ := (z / (1 - z)) * ∑' k, alphaZZTerm z k

/-- Definitional unfolding of `alphaZZC`. -/
theorem alphaZZC_def (z : ℂ) : alphaZZC z = (z / (1 - z)) * ∑' k, alphaZZTerm z k := rfl

/-- Complex specialization of `β(z, 1)`. -/
noncomputable def beta1C (z : ℂ) : ℂ := ∑' k, beta1Term z k

/-- Definitional unfolding of `beta1C`. -/
theorem beta1C_def (z : ℂ) : beta1C z = ∑' k, beta1Term z k := rfl

/-- Complex specialization of `β(z, z)`. -/
noncomputable def betaZZC (z : ℂ) : ℂ := ∑' k, betaZZTerm z k

/-- Definitional unfolding of `betaZZC`. -/
theorem betaZZC_def (z : ℂ) : betaZZC z = ∑' k, betaZZTerm z k := rfl

/-- Common complex denominator `1 - α(z, 1) - β(z, z) + β(z, z)α(z, 1) - α(z, z)β(z, 1)`. -/
noncomputable def denomC (z : ℂ) : ℂ :=
  1 - alpha1C z - betaZZC z + betaZZC z * alpha1C z - alphaZZC z * beta1C z

/-- Definitional unfolding of `denomC`. -/
theorem denomC_def (z : ℂ) :
    denomC z = 1 - alpha1C z - betaZZC z + betaZZC z * alpha1C z - alphaZZC z * beta1C z :=
  rfl

/-- Complex numerator of `F(z, 1)`. -/
noncomputable def num1C (z : ℂ) : ℂ := alpha1C z + alphaZZC z * beta1C z - alpha1C z * betaZZC z

/-- Definitional unfolding of `num1C`. -/
theorem num1C_def (z : ℂ) :
    num1C z = alpha1C z + alphaZZC z * beta1C z - alpha1C z * betaZZC z := rfl

/-- Complex numerator of `F(z, z)`. -/
noncomputable def numZZC (z : ℂ) : ℂ := alphaZZC z

/-- Definitional unfolding of `numZZC`. -/
theorem numZZC_def (z : ℂ) : numZZC z = alphaZZC z := rfl

/-- Complex numerator of the odd-part generating function. -/
noncomputable def numOddC (z : ℂ) : ℂ := (z / (1 - z)) * (1 - betaZZC z) - alphaZZC z

/-- Definitional unfolding of `numOddC`. -/
theorem numOddC_def (z : ℂ) : numOddC z = (z / (1 - z)) * (1 - betaZZC z) - alphaZZC z := rfl

/-- Complex numerator of the total generating function. -/
noncomputable def numTotalC (z : ℂ) : ℂ := num1C z + numOddC z

/-- Definitional unfolding of `numTotalC`. -/
theorem numTotalC_def (z : ℂ) : numTotalC z = num1C z + numOddC z := rfl

/-- Complex generating function for Arndt-Carlitz compositions with an even number of parts. -/
noncomputable def evenGFC (z : ℂ) : ℂ := num1C z / denomC z

/-- Definitional unfolding of `evenGFC`. -/
theorem evenGFC_def (z : ℂ) : evenGFC z = num1C z / denomC z := rfl

/-- Complex generating function `F(z, z)`. -/
noncomputable def zzGFC (z : ℂ) : ℂ := numZZC z / denomC z

/-- Definitional unfolding of `zzGFC`. -/
theorem zzGFC_def (z : ℂ) : zzGFC z = numZZC z / denomC z := rfl

/-- Complex generating function for Arndt-Carlitz compositions with an odd number of parts. -/
noncomputable def oddGFC (z : ℂ) : ℂ := z / (1 - z) + evenGFC z * (z / (1 - z)) - zzGFC z

/-- Definitional unfolding of `oddGFC`. -/
theorem oddGFC_def (z : ℂ) : oddGFC z = z / (1 - z) + evenGFC z * (z / (1 - z)) - zzGFC z := rfl

/-- Complex total generating function for Arndt-Carlitz compositions. -/
noncomputable def totalGFC (z : ℂ) : ℂ := evenGFC z + oddGFC z

/-- Definitional unfolding of `totalGFC`. -/
theorem totalGFC_def (z : ℂ) : totalGFC z = evenGFC z + oddGFC z := rfl

/-- Quotient representation `oddGFC z = numOddC z / denomC z` wherever `denomC z ≠ 0`. -/
theorem numOddC_eq_of_denom_ne {z : ℂ} (hz : denomC z ≠ 0) : oddGFC z = numOddC z / denomC z := by
  rw [oddGFC_def, evenGFC_def, zzGFC_def, numZZC_def, numOddC_def]
  have hsum : denomC z + num1C z = 1 - betaZZC z := by rw [denomC_def, num1C_def]; ring
  rw [← hsum]
  field_simp [hz]

/-- Quotient representation `totalGFC z = numTotalC z / denomC z` wherever `denomC z ≠ 0`. -/
theorem totalGFC_eq_of_denom_ne {z : ℂ} (hz : denomC z ≠ 0) :
    totalGFC z = numTotalC z / denomC z := by
  rw [totalGFC_def, evenGFC_def, numOddC_eq_of_denom_ne hz, numTotalC_def, add_div]

/-- Real `k`-th summand in `α(x, 1)`. -/
noncomputable def alpha1TermR (x : ℝ) (k : ℕ) : ℝ :=
  x ^ (2 * k + 2) / ((1 - x ^ (2 * k + 2)) * ∏ l ∈ Finset.range k, (1 - x ^ (2 * l + 1)))

/-- Definitional unfolding of `alpha1TermR`. -/
theorem alpha1TermR_def (x : ℝ) (k : ℕ) : alpha1TermR x k =
    x ^ (2 * k + 2) / ((1 - x ^ (2 * k + 2)) * ∏ l ∈ Finset.range k, (1 - x ^ (2 * l + 1))) :=
  rfl

/-- Real `k`-th summand in `α(x, x)`. -/
noncomputable def alphaZZTermR (x : ℝ) (k : ℕ) : ℝ :=
  x ^ (2 * k + 3) / ((1 - x ^ (2 * k + 3)) * ∏ l ∈ Finset.range k, (1 - x ^ (2 * l + 2)))

/-- Definitional unfolding of `alphaZZTermR`. -/
theorem alphaZZTermR_def (x : ℝ) (k : ℕ) : alphaZZTermR x k =
    x ^ (2 * k + 3) / ((1 - x ^ (2 * k + 3)) * ∏ l ∈ Finset.range k, (1 - x ^ (2 * l + 2))) :=
  rfl

/-- Real `k`-th summand in `β(x, 1)`. -/
noncomputable def beta1TermR (x : ℝ) (k : ℕ) : ℝ :=
  -(x ^ (2 * k + 1) / ∏ l ∈ Finset.range (k + 1), (1 - x ^ (2 * l + 1)))

/-- Definitional unfolding of `beta1TermR`. -/
theorem beta1TermR_def (x : ℝ) (k : ℕ) :
    beta1TermR x k = -(x ^ (2 * k + 1) / ∏ l ∈ Finset.range (k + 1), (1 - x ^ (2 * l + 1))) :=
  rfl

/-- Real `k`-th summand in `β(x, x)`. -/
noncomputable def betaZZTermR (x : ℝ) (k : ℕ) : ℝ :=
  -(x ^ (2 * k + 2) / ∏ l ∈ Finset.range (k + 1), (1 - x ^ (2 * l + 2)))

/-- Definitional unfolding of `betaZZTermR`. -/
theorem betaZZTermR_def (x : ℝ) (k : ℕ) :
    betaZZTermR x k = -(x ^ (2 * k + 2) / ∏ l ∈ Finset.range (k + 1), (1 - x ^ (2 * l + 2))) :=
  rfl

/-- Real specialization of `α(x, 1)`. -/
noncomputable def alpha1R (x : ℝ) : ℝ := (x / (1 - x)) * ∑' k, alpha1TermR x k

/-- Definitional unfolding of `alpha1R`. -/
theorem alpha1R_def (x : ℝ) : alpha1R x = (x / (1 - x)) * ∑' k, alpha1TermR x k := rfl

/-- Real specialization of `α(x, x)`. -/
noncomputable def alphaZZR (x : ℝ) : ℝ := (x / (1 - x)) * ∑' k, alphaZZTermR x k

/-- Definitional unfolding of `alphaZZR`. -/
theorem alphaZZR_def (x : ℝ) : alphaZZR x = (x / (1 - x)) * ∑' k, alphaZZTermR x k := rfl

/-- Real specialization of `β(x, 1)`. -/
noncomputable def beta1R (x : ℝ) : ℝ := ∑' k, beta1TermR x k

/-- Definitional unfolding of `beta1R`. -/
theorem beta1R_def (x : ℝ) : beta1R x = ∑' k, beta1TermR x k := rfl

/-- Real specialization of `β(x, x)`. -/
noncomputable def betaZZR (x : ℝ) : ℝ := ∑' k, betaZZTermR x k

/-- Definitional unfolding of `betaZZR`. -/
theorem betaZZR_def (x : ℝ) : betaZZR x = ∑' k, betaZZTermR x k := rfl

/-- Real denominator function. -/
noncomputable def denomR (x : ℝ) : ℝ :=
  1 - alpha1R x - betaZZR x + betaZZR x * alpha1R x - alphaZZR x * beta1R x

/-- Definitional unfolding of `denomR`. -/
theorem denomR_def (x : ℝ) :
    denomR x = 1 - alpha1R x - betaZZR x + betaZZR x * alpha1R x - alphaZZR x * beta1R x := rfl

/-- Real numerator of `F(x, 1)`. -/
noncomputable def num1R (x : ℝ) : ℝ := alpha1R x + alphaZZR x * beta1R x - alpha1R x * betaZZR x

/-- Definitional unfolding of `num1R`. -/
theorem num1R_def (x : ℝ) :
    num1R x = alpha1R x + alphaZZR x * beta1R x - alpha1R x * betaZZR x := rfl

/-- Real numerator of the odd-part generating function. -/
noncomputable def numOddR (x : ℝ) : ℝ := (x / (1 - x)) * (1 - betaZZR x) - alphaZZR x

/-- Definitional unfolding of `numOddR`. -/
theorem numOddR_def (x : ℝ) : numOddR x = (x / (1 - x)) * (1 - betaZZR x) - alphaZZR x := rfl

/-- Real numerator of the total generating function. -/
noncomputable def numTotalR (x : ℝ) : ℝ := num1R x + numOddR x

/-- Definitional unfolding of `numTotalR`. -/
theorem numTotalR_def (x : ℝ) : numTotalR x = num1R x + numOddR x := rfl

/-- Real-to-complex compatibility of `alpha1Term`. -/
theorem alpha1Term_ofReal (x : ℝ) (k : ℕ) : alpha1Term (x : ℂ) k = (alpha1TermR x k : ℂ) := by
  simp only [alpha1Term_def, alpha1TermR_def]; push_cast; rfl

/-- Real-to-complex compatibility of `alphaZZTerm`. -/
theorem alphaZZTerm_ofReal (x : ℝ) (k : ℕ) : alphaZZTerm (x : ℂ) k = (alphaZZTermR x k : ℂ) := by
  simp only [alphaZZTerm_def, alphaZZTermR_def]; push_cast; rfl

/-- Real-to-complex compatibility of `beta1Term`. -/
theorem beta1Term_ofReal (x : ℝ) (k : ℕ) : beta1Term (x : ℂ) k = (beta1TermR x k : ℂ) := by
  simp only [beta1Term_def, beta1TermR_def]; push_cast; rfl

/-- Real-to-complex compatibility of `betaZZTerm`. -/
theorem betaZZTerm_ofReal (x : ℝ) (k : ℕ) : betaZZTerm (x : ℂ) k = (betaZZTermR x k : ℂ) := by
  simp only [betaZZTerm_def, betaZZTermR_def]; push_cast; rfl

/-- Real-to-complex compatibility of `alpha1C`. -/
theorem alpha1C_ofReal (x : ℝ) : alpha1C (x : ℂ) = (alpha1R x : ℂ) := by
  rw [alpha1C_def, alpha1R_def]; simp_rw [alpha1Term_ofReal]
  rw [← Complex.ofReal_tsum]; push_cast; rfl

/-- Real-to-complex compatibility of `alphaZZC`. -/
theorem alphaZZC_ofReal (x : ℝ) : alphaZZC (x : ℂ) = (alphaZZR x : ℂ) := by
  rw [alphaZZC_def, alphaZZR_def]; simp_rw [alphaZZTerm_ofReal]
  rw [← Complex.ofReal_tsum]; push_cast; rfl

/-- Real-to-complex compatibility of `beta1C`. -/
theorem beta1C_ofReal (x : ℝ) : beta1C (x : ℂ) = (beta1R x : ℂ) := by
  rw [beta1C_def, beta1R_def]; simp_rw [beta1Term_ofReal]; exact (Complex.ofReal_tsum _).symm

/-- Real-to-complex compatibility of `betaZZC`. -/
theorem betaZZC_ofReal (x : ℝ) : betaZZC (x : ℂ) = (betaZZR x : ℂ) := by
  rw [betaZZC_def, betaZZR_def]; simp_rw [betaZZTerm_ofReal]; exact (Complex.ofReal_tsum _).symm

/-- Real-to-complex compatibility of `denomC`. -/
theorem denomC_ofReal (x : ℝ) : denomC (x : ℂ) = (denomR x : ℂ) := by
  simp only [denomC_def, denomR_def, alpha1C_ofReal, alphaZZC_ofReal, beta1C_ofReal, betaZZC_ofReal]
  push_cast; rfl

/-- Real-to-complex compatibility of `num1C`. -/
theorem num1C_ofReal (x : ℝ) : num1C (x : ℂ) = (num1R x : ℂ) := by
  simp only [num1C_def, num1R_def, alpha1C_ofReal, alphaZZC_ofReal, beta1C_ofReal, betaZZC_ofReal]
  push_cast; rfl

/-- Real-to-complex compatibility of `numOddC`. -/
theorem numOddC_ofReal (x : ℝ) : numOddC (x : ℂ) = (numOddR x : ℂ) := by
  simp only [numOddC_def, numOddR_def, alphaZZC_ofReal, betaZZC_ofReal]; push_cast; rfl

/-- Real-to-complex compatibility of `numTotalC`. -/
theorem numTotalC_ofReal (x : ℝ) : numTotalC (x : ℂ) = (numTotalR x : ℂ) := by
  simp only [numTotalC_def, numTotalR_def, num1C_ofReal, numOddC_ofReal]; push_cast; rfl

/-- Regularized denominator `(1 - z) * denomC z`, removing the `1 / (1 - z)` factor. -/
noncomputable def denomTildeC (z : ℂ) : ℂ := (1 - z) * denomC z

/-- Definitional unfolding of `denomTildeC`. -/
theorem denomTildeC_def (z : ℂ) : denomTildeC z = (1 - z) * denomC z := rfl

/-! ### Analyticity, summability, and conjugation symmetry on the unit disc -/

/-- Lower bound `1 - r ^ m ≤ ‖1 - z ^ m‖` whenever `‖z‖ ≤ r`. -/
theorem norm_one_sub_pow_ge {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) {m : ℕ} :
    1 - r ^ m ≤ ‖1 - z ^ m‖ := by
  have h1 : 1 - r ^ m ≤ ‖(1 : ℂ)‖ - ‖z ^ m‖ := by
    rw [norm_one, norm_pow]; linarith [pow_le_pow_left₀ (norm_nonneg z) hz m]
  exact h1.trans (norm_sub_norm_le 1 (z ^ m))

/-- Nonvanishing `1 - z ^ m ≠ 0` on the open unit disc `‖z‖ < 1` for `1 ≤ m`. -/
theorem one_sub_pow_ne_zero {z : ℂ} (hz : ‖z‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 - z ^ m ≠ 0 := by
  have hr : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz (by lia)
  have hge : 1 - ‖z‖ ^ m ≤ ‖1 - z ^ m‖ := norm_one_sub_pow_ge le_rfl
  intro h0; rw [h0, norm_zero] at hge; linarith

private lemma prod_one_sub_pow_norm_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {N : ℕ}
    (hN : ∀ m ≥ N, r ^ m ≤ 1 - r) (f : ℕ → ℕ) (hf : ∀ l, l + 1 ≤ f l) {z : ℂ} (hz : ‖z‖ ≤ r)
    (s : ℕ) : (1 - r) ^ N * r ^ s ≤ ‖∏ l ∈ Finset.range s, (1 - z ^ f l)‖ := by
  have h1r0 : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  have hstep : ∀ s : ℕ, (if s ≤ N then (1 - r) ^ s else (1 - r) ^ N * r ^ (s - N)) ≤
      ‖∏ l ∈ Finset.range s, (1 - z ^ f l)‖ := by
    intro s; induction s with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, norm_mul]
      have hfk : 1 ≤ f k := by have := hf k; lia
      have hge := norm_one_sub_pow_ge hz (m := f k)
      have h1r_le : 1 - r ≤ ‖1 - z ^ f k‖ := by
        linarith [pow_le_of_le_one hr0.le hr1.le (by lia : f k ≠ 0)]
      by_cases hk1 : k + 1 ≤ N
      · have hk : k ≤ N := by lia
        simp only [hk1, ↓reduceIte]; simp only [hk, ↓reduceIte] at ih
        rw [pow_succ]; exact mul_le_mul ih h1r_le h1r0 (norm_nonneg _)
      · have hr_le : r ≤ ‖1 - z ^ f k‖ := by linarith [hN (f k) (by have := hf k; lia)]
        by_cases hk : k ≤ N
        · have hkN : k = N := by lia
          have h1 : (if k + 1 ≤ N then (1 - r) ^ (k + 1) else (1 - r) ^ N * r ^ (k + 1 - N)) =
              (1 - r) ^ N * r := by
            split_ifs
            rw [hkN, show N + 1 - N = 1 by lia, pow_one]
          have h2 : (if k ≤ N then (1 - r) ^ k else (1 - r) ^ N * r ^ (k - N)) = (1 - r) ^ N := by
            split_ifs; rw [hkN]
          rw [h1]; rw [h2] at ih
          exact mul_le_mul ih hr_le hr0.le (norm_nonneg _)
        · simp only [hk1, ↓reduceIte, hk] at ⊢ ih
          rw [show k + 1 - N = (k - N) + 1 by lia, pow_succ, ← mul_assoc]
          exact mul_le_mul ih hr_le hr0.le (norm_nonneg _)
  refine le_trans ?_ (hstep s); split_ifs with hs
  · exact (mul_le_of_le_one_right (pow_nonneg h1r0 N) (pow_le_one₀ hr0.le hr1.le)).trans
      (pow_le_pow_of_le_one h1r0 (sub_le_self 1 hr0.le) hs)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (Nat.sub_le s N))
      (pow_nonneg h1r0 N)

private lemma norm_div_prod_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {N : ℕ}
    {num denom : ℂ} {k p : ℕ} (hp : 2 * k + 1 ≤ p) (hnum : ‖num‖ ≤ r ^ p)
    (hden : (1 - r) ^ (N + 1) * r ^ (k + 1) ≤ ‖denom‖) :
    ‖num / denom‖ ≤ ((1 - r) ^ (N + 1))⁻¹ * r ^ k := by
  have hpos : 0 < (1 - r) ^ (N + 1) * r ^ (k + 1) :=
    mul_pos (pow_pos (sub_pos.mpr hr1) _) (pow_pos hr0 _)
  rw [norm_div]
  calc ‖num‖ / ‖denom‖ ≤ r ^ (2 * k + 1) / ((1 - r) ^ (N + 1) * r ^ (k + 1)) :=
      div_le_div₀ (pow_nonneg hr0.le _) (hnum.trans (pow_le_pow_of_le_one hr0.le hr1.le hp))
        hpos hden
    _ = ((1 - r) ^ (N + 1))⁻¹ * r ^ k := by
      rw [show r ^ (2 * k + 1) = r ^ (k + 1) * r ^ k by rw [← pow_add]; congr 1; lia]
      field_simp [hr0.ne', (sub_pos.mpr hr1).ne']

private lemma analyticAt_prod_one_sub (f : ℕ → ℕ) (k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => ∏ l ∈ Finset.range k, (1 - w ^ f l)) z := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.prod_empty]; exact analyticAt_const
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul ((analyticAt_const (v := (1 : ℂ))).sub (analyticAt_id.pow _))

private lemma summable_and_analyticOnNhd_tsum {term : ℂ → ℕ → ℂ}
    (ht : ∀ k, AnalyticOnNhd ℂ (fun z => term z k) (ball (0 : ℂ) 1))
    (hb : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ z ∈ closedBall (0 : ℂ) r, ∀ k,
      ‖term z k‖ ≤ C * r ^ k) :
    (∀ z ∈ ball (0 : ℂ) 1, Summable (term z)) ∧
      AnalyticOnNhd ℂ (fun z => ∑' k, term z k) (ball (0 : ℂ) 1) := by
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable (term z) := by
    intro z hz; rw [mem_ball_zero_iff] at hz
    let r : ℝ := max (1 / 2) ((‖z‖ + 1) / 2)
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, max_lt (by norm_num) (by linarith)⟩
    obtain ⟨C, hC⟩ := hb r hr
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left C)
      fun k => hC z (mem_closedBall_zero_iff.mpr (le_trans (by linarith) (le_max_right _ _))) k
  refine ⟨hsum, fun z hz => ?_⟩; rw [mem_ball_zero_iff] at hz
  let r : ℝ := max (1 / 2) ((‖z‖ + 1) / 2)
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, max_lt (by norm_num) (by linarith)⟩
  obtain ⟨C, hC⟩ := hb r hr
  have hzr : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (lt_of_lt_of_le (by linarith)
    (le_max_right _ _))
  have hu := tendstoUniformlyOn_tsum_nat (f := fun k w => term w k)
    ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left C)
    fun k w hw => hC w (ball_subset_closedBall hw) k
  have hdiff := hu.differentiableOn (Eventually.of_forall fun n => DifferentiableOn.fun_sum
    fun k _ => ((ht k).mono (ball_subset_ball hr.2.le)).differentiableOn) isOpen_ball
  exact (hdiff.analyticOnNhd isOpen_ball) z hzr

private lemma alpha_spec (term : ℂ → ℕ → ℂ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hterm : ∀ z k, term z k =
      z ^ (2 * k + a) / ((1 - z ^ (2 * k + a)) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + b)))) :
    (∀ z ∈ ball (0 : ℂ) 1, Summable (term z)) ∧
      AnalyticOnNhd ℂ (fun z => ∑' k, term z k) (ball (0 : ℂ) 1) := by
  refine summable_and_analyticOnNhd_tsum (fun k z hz => ?_) (fun r ⟨hr0, hr1⟩ => ?_)
  · rw [mem_ball_zero_iff] at hz
    simp_rw [show (fun w => term w k) = fun w => w ^ (2 * k + a) /
      ((1 - w ^ (2 * k + a)) * ∏ l ∈ Finset.range k, (1 - w ^ (2 * l + b))) from
        funext fun w => hterm w k]
    refine (analyticAt_id.pow _).div
      (((analyticAt_const (v := (1 : ℂ))).sub (analyticAt_id.pow _)).mul
        (analyticAt_prod_one_sub (fun l => 2 * l + b) k z))
      (mul_ne_zero (one_sub_pow_ne_zero hz (by lia))
        (Finset.prod_ne_zero_iff.mpr fun l _ => one_sub_pow_ne_zero hz (by lia)))
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hr1) hr1
    have hNm : ∀ m ≥ N, r ^ m ≤ 1 - r := fun m hm =>
      (pow_le_pow_of_le_one hr0.le hr1.le hm).trans hN.le
    refine ⟨((1 - r) ^ (N + 1))⁻¹, fun z hz k => ?_⟩
    rw [mem_closedBall_zero_iff] at hz; rw [hterm z k]
    have h1r : 1 - r ≤ ‖1 - z ^ (2 * k + a)‖ := by
      linarith [norm_one_sub_pow_ge hz (m := 2 * k + a),
        pow_le_of_le_one hr0.le hr1.le (by lia : 2 * k + a ≠ 0)]
    have hp2 := prod_one_sub_pow_norm_ge hr0 hr1 hNm (fun l => 2 * l + b) (fun l => by lia) hz k
    have hden : (1 - r) ^ (N + 1) * r ^ (k + 1) ≤
        ‖(1 - z ^ (2 * k + a)) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + b))‖ := by
      rw [norm_mul]
      calc (1 - r) ^ (N + 1) * r ^ (k + 1) = (1 - r) * ((1 - r) ^ N * r ^ k) * r := by
            rw [pow_succ']; ring
        _ ≤ (1 - r) * ((1 - r) ^ N * r ^ k) * 1 :=
            mul_le_mul_of_nonneg_left hr1.le (mul_nonneg (sub_nonneg.mpr hr1.le)
              (mul_nonneg (pow_nonneg (sub_nonneg.mpr hr1.le) N) (pow_nonneg hr0.le k)))
        _ ≤ _ := by
            rw [mul_one]
            exact mul_le_mul h1r hp2 (mul_nonneg (pow_nonneg (sub_nonneg.mpr hr1.le) N)
              (pow_nonneg hr0.le k)) (norm_nonneg _)
    exact norm_div_prod_le hr0 hr1 (p := 2 * k + a) (by lia)
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _) hden

private lemma beta_spec (term : ℂ → ℕ → ℂ) (a : ℕ) (ha : 1 ≤ a)
    (hterm : ∀ z k, term z k =
      -(z ^ (2 * k + a) / ∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + a)))) :
    (∀ z ∈ ball (0 : ℂ) 1, Summable (term z)) ∧
      AnalyticOnNhd ℂ (fun z => ∑' k, term z k) (ball (0 : ℂ) 1) := by
  refine summable_and_analyticOnNhd_tsum (fun k z hz => ?_) (fun r ⟨hr0, hr1⟩ => ?_)
  · rw [mem_ball_zero_iff] at hz
    simp_rw [show (fun w => term w k) = fun w =>
      -(w ^ (2 * k + a) / ∏ l ∈ Finset.range (k + 1), (1 - w ^ (2 * l + a))) from
        funext fun w => hterm w k]
    exact ((analyticAt_id.pow _).div (analyticAt_prod_one_sub (fun l => 2 * l + a) (k + 1) z)
      (Finset.prod_ne_zero_iff.mpr fun l _ => one_sub_pow_ne_zero hz (by lia))).neg
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hr1) hr1
    have hNm : ∀ m ≥ N, r ^ m ≤ 1 - r := fun m hm =>
      (pow_le_pow_of_le_one hr0.le hr1.le hm).trans hN.le
    refine ⟨((1 - r) ^ (N + 1))⁻¹, fun z hz k => ?_⟩
    rw [mem_closedBall_zero_iff] at hz; rw [hterm z k, norm_neg]
    have hp2 := prod_one_sub_pow_norm_ge hr0 hr1 hNm (fun l => 2 * l + a) (fun l => by lia)
      hz (k + 1)
    have hden : (1 - r) ^ (N + 1) * r ^ (k + 1) ≤
        ‖∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + a))‖ := by
      calc (1 - r) ^ (N + 1) * r ^ (k + 1) = (1 - r) * ((1 - r) ^ N * r ^ (k + 1)) := by
            rw [pow_succ', mul_assoc]
        _ ≤ 1 * ((1 - r) ^ N * r ^ (k + 1)) := mul_le_mul_of_nonneg_right (sub_le_self 1 hr0.le)
            (mul_nonneg (pow_nonneg (sub_nonneg.mpr hr1.le) N) (pow_nonneg hr0.le _))
        _ ≤ _ := by rw [one_mul]; exact hp2
    exact norm_div_prod_le hr0 hr1 (p := 2 * k + a) (by lia)
      (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _) hden

/-- Summability of `alpha1Term z` on the open unit disc `Metric.ball 0 1`. -/
theorem summable_alpha1Term {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : Summable (alpha1Term z) :=
  (alpha_spec alpha1Term 2 1 (by norm_num) le_rfl alpha1Term_def).1 z hz

/-- Summability of `alphaZZTerm z` on the open unit disc `Metric.ball 0 1`. -/
theorem summable_alphaZZTerm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : Summable (alphaZZTerm z) :=
  (alpha_spec alphaZZTerm 3 2 (by norm_num) (by norm_num) alphaZZTerm_def).1 z hz

/-- Summability of `beta1Term z` on the open unit disc `Metric.ball 0 1`. -/
theorem summable_beta1Term {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : Summable (beta1Term z) :=
  (beta_spec beta1Term 1 le_rfl beta1Term_def).1 z hz

/-- Summability of `betaZZTerm z` on the open unit disc `Metric.ball 0 1`. -/
theorem summable_betaZZTerm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : Summable (betaZZTerm z) :=
  (beta_spec betaZZTerm 2 (by norm_num) betaZZTerm_def).1 z hz

private lemma analyticOnNhd_z_div_one_sub :
    AnalyticOnNhd ℂ (fun z : ℂ => z / (1 - z)) (ball (0 : ℂ) 1) := fun z hz =>
  analyticAt_id.div ((analyticAt_const (v := (1 : ℂ))).sub analyticAt_id)
    (by simpa using one_sub_pow_ne_zero (mem_ball_zero_iff.mp hz) (m := 1) le_rfl)

/-- Analyticity of `alpha1C` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_alpha1C : AnalyticOnNhd ℂ alpha1C (ball (0 : ℂ) 1) := by
  rw [show alpha1C = fun z => (z / (1 - z)) * ∑' k, alpha1Term z k from funext alpha1C_def]
  exact analyticOnNhd_z_div_one_sub.mul
    (alpha_spec alpha1Term 2 1 (by norm_num) le_rfl alpha1Term_def).2

/-- Analyticity of `alphaZZC` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_alphaZZC : AnalyticOnNhd ℂ alphaZZC (ball (0 : ℂ) 1) := by
  rw [show alphaZZC = fun z => (z / (1 - z)) * ∑' k, alphaZZTerm z k from funext alphaZZC_def]
  exact analyticOnNhd_z_div_one_sub.mul
    (alpha_spec alphaZZTerm 3 2 (by norm_num) (by norm_num) alphaZZTerm_def).2

/-- Analyticity of `beta1C` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_beta1C : AnalyticOnNhd ℂ beta1C (ball (0 : ℂ) 1) := by
  rw [show beta1C = fun z => ∑' k, beta1Term z k from funext beta1C_def]
  exact (beta_spec beta1Term 1 le_rfl beta1Term_def).2

/-- Analyticity of `betaZZC` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_betaZZC : AnalyticOnNhd ℂ betaZZC (ball (0 : ℂ) 1) := by
  rw [show betaZZC = fun z => ∑' k, betaZZTerm z k from funext betaZZC_def]
  exact (beta_spec betaZZTerm 2 (by norm_num) betaZZTerm_def).2

/-- Analyticity of `denomC` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_denomC : AnalyticOnNhd ℂ denomC (ball (0 : ℂ) 1) := by
  rw [show denomC = fun z => 1 - alpha1C z - betaZZC z + betaZZC z * alpha1C z -
      alphaZZC z * beta1C z from funext denomC_def]
  exact ((((analyticOnNhd_const (v := (1 : ℂ))).sub analyticOnNhd_alpha1C).sub
    analyticOnNhd_betaZZC).add (analyticOnNhd_betaZZC.mul analyticOnNhd_alpha1C)).sub
    (analyticOnNhd_alphaZZC.mul analyticOnNhd_beta1C)

/-- Analyticity of `num1C` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_num1C : AnalyticOnNhd ℂ num1C (ball (0 : ℂ) 1) := by
  rw [show num1C = fun z => alpha1C z + alphaZZC z * beta1C z - alpha1C z * betaZZC z from
    funext num1C_def]
  exact (analyticOnNhd_alpha1C.add (analyticOnNhd_alphaZZC.mul analyticOnNhd_beta1C)).sub
    (analyticOnNhd_alpha1C.mul analyticOnNhd_betaZZC)

/-- Analyticity of `numZZC` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_numZZC : AnalyticOnNhd ℂ numZZC (ball (0 : ℂ) 1) := by
  rw [show numZZC = alphaZZC from funext numZZC_def]
  exact analyticOnNhd_alphaZZC

/-- Analyticity of `numOddC` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_numOddC : AnalyticOnNhd ℂ numOddC (ball (0 : ℂ) 1) := by
  rw [show numOddC = fun z => (z / (1 - z)) * (1 - betaZZC z) - alphaZZC z from
    funext numOddC_def]
  exact (analyticOnNhd_z_div_one_sub.mul
    ((analyticOnNhd_const (v := (1 : ℂ))).sub analyticOnNhd_betaZZC)).sub analyticOnNhd_alphaZZC

/-- Analyticity of `numTotalC` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_numTotalC : AnalyticOnNhd ℂ numTotalC (ball (0 : ℂ) 1) := by
  rw [show numTotalC = fun z => num1C z + numOddC z from funext numTotalC_def]
  exact analyticOnNhd_num1C.add analyticOnNhd_numOddC

/-- Analyticity of `denomTildeC` on `Metric.ball 0 1`. -/
theorem analyticOnNhd_denomTildeC : AnalyticOnNhd ℂ denomTildeC (ball (0 : ℂ) 1) := by
  rw [show denomTildeC = fun z => (1 - z) * denomC z from funext denomTildeC_def]
  exact ((analyticOnNhd_const (v := (1 : ℂ))).sub analyticOnNhd_id).mul analyticOnNhd_denomC

private lemma tsum_star_eq {f : ℂ → ℕ → ℂ} {z : ℂ}
    (hf : ∀ k, f (star z) k = star (f z k)) :
    (∑' k, f (star z) k) = star (∑' k, f z k) := by
  simp_rw [hf]
  exact (ContinuousLinearEquiv.map_tsum Complex.conjCLE).symm

private lemma star_prod_one_sub (z : ℂ) (f : ℕ → ℕ) (k : ℕ) :
    star (∏ l ∈ Finset.range k, (1 - z ^ f l)) =
      ∏ l ∈ Finset.range k, (1 - star z ^ f l) := by
  change (starRingEnd ℂ) (∏ l ∈ Finset.range k, (1 - z ^ f l)) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [map_sub, map_one, map_pow, starRingEnd_apply]

/-- Conjugation equivariance of `denomC`: `denomC (star z) = star (denomC z)`. -/
theorem denomC_star {z : ℂ} : denomC (star z) = star (denomC z) := by
  have ha1 : alpha1C (star z) = star (alpha1C z) := by
    rw [alpha1C_def, alpha1C_def, tsum_star_eq]
    · simp only [star_div₀, star_sub, star_one, star_mul, mul_comm]
    · intro k
      simp only [alpha1Term_def, star_div₀, star_pow, star_mul, star_sub, star_one,
        star_prod_one_sub]
      ring
  have hazz : alphaZZC (star z) = star (alphaZZC z) := by
    rw [alphaZZC_def, alphaZZC_def, tsum_star_eq]
    · simp only [star_div₀, star_sub, star_one, star_mul, mul_comm]
    · intro k
      simp only [alphaZZTerm_def, star_div₀, star_pow, star_mul, star_sub, star_one,
        star_prod_one_sub]
      ring
  have hb1 : beta1C (star z) = star (beta1C z) := by
    rw [beta1C_def, beta1C_def, tsum_star_eq]
    intro k
    simp only [beta1Term_def, star_neg, star_div₀, star_pow, star_prod_one_sub]
  have hbzz : betaZZC (star z) = star (betaZZC z) := by
    rw [betaZZC_def, betaZZC_def, tsum_star_eq]
    intro k
    simp only [betaZZTerm_def, star_neg, star_div₀, star_pow, star_prod_one_sub]
  simp only [denomC_def, ha1, hazz, hb1, hbzz, star_sub, star_add, star_mul, star_one]
  ring

/-- Conjugation equivariance of `denomTildeC`: `denomTildeC (star z) = star (denomTildeC z)`. -/
theorem denomTildeC_star {z : ℂ} : denomTildeC (star z) = star (denomTildeC z) := by
  rw [denomTildeC_def, denomTildeC_def, denomC_star]
  simp only [star_mul, star_sub, star_one]
  ring

/-- On `Metric.closedBall 0 radiusR`, `denomTildeC z = 0` iff `denomC z = 0`. -/
theorem denomTildeC_eq_zero_iff {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) radiusR) :
    denomTildeC z = 0 ↔ denomC z = 0 := by
  rw [mem_closedBall_zero_iff, radiusR_def] at hz
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hne : 1 - z ≠ 0 := by simpa using one_sub_pow_ne_zero hz1 (m := 1) le_rfl
  rw [denomTildeC_def, mul_eq_zero, or_iff_right hne]

/-- On `Metric.closedBall 0 radiusR`, `denomTildeC` and `denomC` have equal analytic zero order. -/
theorem analyticOrderNatAt_denomTildeC_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) radiusR) :
    analyticOrderNatAt denomTildeC z = analyticOrderNatAt denomC z := by
  rw [mem_closedBall_zero_iff, radiusR_def] at hz
  have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hz (by norm_num))
  have hne : 1 - z ≠ 0 := by
    simpa using one_sub_pow_ne_zero (mem_ball_zero_iff.mp hz1) (m := 1) le_rfl
  have h1z : analyticOrderAt ((fun _ : ℂ => (1 : ℂ)) - id) z = 0 :=
    analyticOrderAt_eq_zero.mpr (.inr hne)
  have hprod : denomTildeC = ((fun _ : ℂ => (1 : ℂ)) - id) * denomC :=
    funext fun w => denomTildeC_def w
  rw [analyticOrderNatAt, analyticOrderNatAt, hprod,
    analyticOrderAt_mul ((analyticAt_const (v := (1 : ℂ))).sub analyticAt_id)
      (analyticOnNhd_denomC z hz1), h1z, zero_add]

end Papers.arxiv_2312_05081
