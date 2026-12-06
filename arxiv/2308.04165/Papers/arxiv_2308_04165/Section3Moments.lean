module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, D. J. Prabhakaran,
   "Univalent Functions involving Generalized Hypergeometric Series", arXiv:2308.04165 (v1),
   https://arxiv.org/abs/2308.04165. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04165.CoffeyJohnstonShifts

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Section 3 Moment Identities (`chp5lem3eqn1`) for `arxiv-2308.04165`

Repaired Section 3 moment lemma (`chp5lem3eqn1`, parts `(1)–(4)`) for the quartic `₅F₄(1)`
hypergeometric coefficients, formulated using convergent `seriesFiveFour` shifts, Coffey–Johnston
infinite series (both unconditional `tsum` and conditional `Filter.limUnder` partial sums on the
full half-plane `-1 < Re(c - 2a - b - 2k)`), and real-parameter Pochhammer specializations.

## Main declarations

* `summable_succ_mul_coeff_five_four_real`, `summable_succ_sq_mul_coeff_five_four_real`,
  `summable_succ_cube_mul_coeff_five_four_real`, `summable_coeff_five_four_div_succ_real`.
* `tsum_natCast_mul_coeff_five_four_eq_series`,
  `tsum_falling_two_mul_coeff_five_four_eq_series`,
  `tsum_falling_three_mul_coeff_five_four_eq_series`.
* `tsum_succ_mul_coeff_five_four_eq_series`, `tsum_succ_mul_coeff_five_four`,
  `tsum_succ_mul_coeff_five_four_real`, `tsum_succ_mul_pochhammer_five_four_real`,
  `tsum_succ_mul_coeff_five_four_lim`, `tsum_succ_mul_coeff_five_four_real_lim`,
  `tsum_succ_mul_pochhammer_five_four_real_lim`.
* `tsum_succ_sq_mul_coeff_five_four_eq_series`, `tsum_succ_sq_mul_coeff_five_four`,
  `tsum_succ_sq_mul_coeff_five_four_real`, `tsum_succ_sq_mul_pochhammer_five_four_real`,
  `tsum_succ_sq_mul_coeff_five_four_lim`, `tsum_succ_sq_mul_coeff_five_four_real_lim`,
  `tsum_succ_sq_mul_pochhammer_five_four_real_lim`.
* `tsum_succ_cube_mul_coeff_five_four_eq_series`, `tsum_succ_cube_mul_coeff_five_four`,
  `tsum_succ_cube_mul_coeff_five_four_real`, `tsum_succ_cube_mul_pochhammer_five_four_real`,
  `tsum_succ_cube_mul_coeff_five_four_lim`, `tsum_succ_cube_mul_coeff_five_four_real_lim`,
  `tsum_succ_cube_mul_pochhammer_five_four_real_lim`.
* `tsum_coeff_five_four_div_succ_eq_series`, `tsum_coeff_five_four_div_succ`,
  `tsum_coeff_five_four_div_succ_real`, `tsum_pochhammer_five_four_div_succ_real`,
  `tsum_coeff_five_four_div_succ_lim`, `tsum_coeff_five_four_div_succ_real_lim`,
  `tsum_pochhammer_five_four_div_succ_real_lim`.

## Source correspondence

* `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`), Section 3.2
  (`L856-L906`, `chp5lem3eqn1`): parts `(1)–(4)` with explicit convergence hypotheses
  `c - 2a - b > 2k - 1` (conditional partial sums) / `c - 2a - b > 2k` (unconditional `tsum`),
  `c > 4`, `b > 4`, and the unfactored `-(c - 4)_4 / ((a - 1)(b - 4)_4)` boundary term in part
  `(4)`.

## Formalization notes

See `Papers/arxiv-2308.04165/README.md#formalization-notes` for compiled statement discrepancies on
`chp5lem3eqn1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_04165

open Complex Filter Finset Polynomial
open scoped Nat

private lemma ascPochhammer_eval_three {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 3).eval x = x * (x + 1) * (x + 2) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
  push_cast; rfl

private lemma ascPochhammer_eval_four {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 4).eval x = x * (x + 1) * (x + 2) * (x + 3) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_three]; push_cast; rfl

/-- Real weighted summability of `((n : ℝ) + 1) * d_n` for the quartic `₅F₄(1)` series. -/
theorem summable_succ_mul_coeff_five_four_real {a b c : ℝ} (hc : 0 < c)
    (hcab : 1 < c - a - b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) *
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) := by
  simpa using summable_int_pow_mul_of_rpow 1
    (Complex.summable_norm_rpow_mul_generalizedCoeff_five_four_one_real hc
      (by push_cast; linarith))

/-- Real weighted summability of `((n : ℝ) + 1) ^ 2 * d_n` for the quartic `₅F₄(1)` series. -/
theorem summable_succ_sq_mul_coeff_five_four_real {a b c : ℝ} (hc : 0 < c)
    (hcab : 2 < c - a - b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 *
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) := by
  simpa using summable_int_pow_mul_of_rpow 2
    (Complex.summable_norm_rpow_mul_generalizedCoeff_five_four_one_real hc
      (by push_cast; linarith))

/-- Real weighted summability of `((n : ℝ) + 1) ^ 3 * d_n` for the quartic `₅F₄(1)` series. -/
theorem summable_succ_cube_mul_coeff_five_four_real {a b c : ℝ} (hc : 0 < c)
    (hcab : 3 < c - a - b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 *
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) := by
  simpa using summable_int_pow_mul_of_rpow 3
    (Complex.summable_norm_rpow_mul_generalizedCoeff_five_four_one_real hc
      (by push_cast; linarith))

/-- Real weighted summability of `d_n / ((n : ℝ) + 1)` for the quartic `₅F₄(1)` series. -/
theorem summable_coeff_five_four_div_succ_real {a b c : ℝ} (hc : 0 < c)
    (hcab : 0 < c - a - b + 1) :
    Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n / ((n : ℝ) + 1)) := by
  simpa [div_eq_mul_inv, mul_comm] using summable_int_pow_mul_of_rpow (-1)
    (Complex.summable_norm_rpow_mul_generalizedCoeff_five_four_one_real hc
      (by push_cast; linarith))

private lemma five_four_falling_moments {a b c : ℂ} (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    (1 < (c - a - b).re →
      Summable (fun n : ℕ ↦ (n : ℂ) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
        (a * b * (b + 1) * (b + 2) * (b + 3) / (c * (c + 1) * (c + 2) * (c + 3))) *
          seriesFiveFour (a + 1) (b + 4) (c + 4) 1) ∧
    (2 < (c - a - b).re →
      Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
        (a * (a + 1) * (ascPochhammer ℂ 8).eval b / (ascPochhammer ℂ 8).eval c) *
          seriesFiveFour (a + 2) (b + 8) (c + 8) 1) ∧
    (3 < (c - a - b).re →
      Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
        ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 12).eval b /
            (ascPochhammer ℂ 12).eval c) *
          seriesFiveFour (a + 3) (b + 12) (c + 12) 1) := by
  have h1 : ∀ {a' b' c' : ℂ}, (∀ m : ℕ, c' + (m : ℂ) ≠ 0) → 1 < (c' - a' - b').re →
      Summable (fun n : ℕ ↦ (n : ℂ) *
        Hypergeometric.generalizedCoeff
          ![a', b' / 4, (b' + 1) / 4, (b' + 2) / 4, (b' + 3) / 4]
          ![c' / 4, (c' + 1) / 4, (c' + 2) / 4, (c' + 3) / 4] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) *
        Hypergeometric.generalizedCoeff
          ![a', b' / 4, (b' + 1) / 4, (b' + 2) / 4, (b' + 3) / 4]
          ![c' / 4, (c' + 1) / 4, (c' + 2) / 4, (c' + 3) / 4] 1 n) =
        (a' * b' * (b' + 1) * (b' + 2) * (b' + 3) /
            (c' * (c' + 1) * (c' + 2) * (c' + 3))) *
          seriesFiveFour (a' + 1) (b' + 4) (c' + 4) 1 := by
    intro a' b' c' hc' hre'
    have hs := Complex.summable_generalizedCoeff_five_four_one
      (a := a' + 1) (b := b' + 4) (c := c' + 4)
      (fun m ↦ by convert hc' (4 + m) using 1; push_cast; ring)
      (by simp only [sub_re, add_re, one_re, re_ofNat] at hre' ⊢; linarith)
    have hshift : ∀ n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff
          ![a', b' / 4, (b' + 1) / 4, (b' + 2) / 4, (b' + 3) / 4]
          ![c' / 4, (c' + 1) / 4, (c' + 2) / 4, (c' + 3) / 4] 1 (n + 1) =
        (a' * b' * (b' + 1) * (b' + 2) * (b' + 3) /
            (c' * (c' + 1) * (c' + 2) * (c' + 3))) *
          Hypergeometric.generalizedCoeff
            ![a' + 1, (b' + 4) / 4, (b' + 4 + 1) / 4, (b' + 4 + 2) / 4, (b' + 4 + 3) / 4]
            ![(c' + 4) / 4, (c' + 4 + 1) / 4, (c' + 4 + 2) / 4, (c' + 4 + 3) / 4] 1 n :=
      fun n ↦ by rw [Hypergeometric.succ_mul_generalizedCoeff_five_four, mul_one]
    simpa only [← seriesFiveFour_one_eq_tsum_generalizedCoeff] using
      summable_natCast_mul_of_succ_mul hshift hs
  have h2 : ∀ {a' b' c' : ℂ}, (∀ m : ℕ, c' + (m : ℂ) ≠ 0) → 2 < (c' - a' - b').re →
      Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff
          ![a', b' / 4, (b' + 1) / 4, (b' + 2) / 4, (b' + 3) / 4]
          ![c' / 4, (c' + 1) / 4, (c' + 2) / 4, (c' + 3) / 4] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff
          ![a', b' / 4, (b' + 1) / 4, (b' + 2) / 4, (b' + 3) / 4]
          ![c' / 4, (c' + 1) / 4, (c' + 2) / 4, (c' + 3) / 4] 1 n) =
        (a' * (a' + 1) * (ascPochhammer ℂ 8).eval b' / (ascPochhammer ℂ 8).eval c') *
          seriesFiveFour (a' + 2) (b' + 8) (c' + 8) 1 := by
    intro a' b' c' hc' hre'
    have hprev := h1 (a' := a' + 1) (b' := b' + 4) (c' := c' + 4)
      (fun m ↦ by convert hc' (4 + m) using 1; push_cast; ring)
      (by simp only [sub_re, add_re, one_re, re_ofNat] at hre' ⊢; linarith)
    have hshift : ∀ n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff
          ![a', b' / 4, (b' + 1) / 4, (b' + 2) / 4, (b' + 3) / 4]
          ![c' / 4, (c' + 1) / 4, (c' + 2) / 4, (c' + 3) / 4] 1 (n + 1) =
        (a' * b' * (b' + 1) * (b' + 2) * (b' + 3) /
            (c' * (c' + 1) * (c' + 2) * (c' + 3))) *
          Hypergeometric.generalizedCoeff
            ![a' + 1, (b' + 4) / 4, (b' + 4 + 1) / 4, (b' + 4 + 2) / 4, (b' + 4 + 3) / 4]
            ![(c' + 4) / 4, (c' + 4 + 1) / 4, (c' + 4 + 2) / 4, (c' + 4 + 3) / 4] 1 n :=
      fun n ↦ by rw [Hypergeometric.succ_mul_generalizedCoeff_five_four, mul_one]
    obtain ⟨hs, hsum⟩ := summable_falling_two_of_succ_mul hshift hprev.1
    refine ⟨hs, ?_⟩
    rw [hsum, hprev.2, show (8 : ℕ) = 4 + 4 by norm_num,
      Hypergeometric.ascPochhammer_eval_add 4 4 b',
      Hypergeometric.ascPochhammer_eval_add 4 4 c', ascPochhammer_eval_four,
      ascPochhammer_eval_four, ascPochhammer_eval_four, ascPochhammer_eval_four]
    push_cast
    rw [show (a' + 1) + 1 = a' + 2 by ring, show (b' + 4) + 4 = b' + 8 by ring,
      show (c' + 4) + 4 = c' + 8 by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine ⟨h1 hc, h2 hc, fun hre3 ↦ ?_⟩
  have hprev := h2 (a' := a + 1) (b' := b + 4) (c' := c + 4)
    (fun m ↦ by convert hc (4 + m) using 1; push_cast; ring)
    (by simp only [sub_re, add_re, one_re, re_ofNat] at hre3 ⊢; linarith)
  have hshift : ∀ n : ℕ, ((n : ℂ) + 1) *
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 (n + 1) =
      (a * b * (b + 1) * (b + 2) * (b + 3) / (c * (c + 1) * (c + 2) * (c + 3))) *
        Hypergeometric.generalizedCoeff
          ![a + 1, (b + 4) / 4, (b + 4 + 1) / 4, (b + 4 + 2) / 4, (b + 4 + 3) / 4]
          ![(c + 4) / 4, (c + 4 + 1) / 4, (c + 4 + 2) / 4, (c + 4 + 3) / 4] 1 n :=
    fun n ↦ by rw [Hypergeometric.succ_mul_generalizedCoeff_five_four, mul_one]
  obtain ⟨hs, hsum⟩ := summable_falling_three_of_succ_mul hshift hprev.1
  refine ⟨hs, ?_⟩
  rw [hsum, hprev.2, show (12 : ℕ) = 4 + 8 by norm_num,
    Hypergeometric.ascPochhammer_eval_add 4 8 b,
    Hypergeometric.ascPochhammer_eval_add 4 8 c, ascPochhammer_eval_three a,
    ascPochhammer_eval_four b, ascPochhammer_eval_four c]
  push_cast
  rw [show (a + 1) + 2 = a + 3 by ring, show (b + 4) + 8 = b + 12 by ring,
    show (c + 4) + 8 = c + 12 by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- First falling-factorial moment identity for `seriesFiveFour` coefficients at `z = 1`. -/
theorem tsum_natCast_mul_coeff_five_four_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 1 < (c - a - b).re) :
    (∑' n : ℕ, (n : ℂ) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      (a * b * (b + 1) * (b + 2) * (b + 3) / (c * (c + 1) * (c + 2) * (c + 3))) *
        seriesFiveFour (a + 1) (b + 4) (c + 4) 1 :=
  ((five_four_falling_moments hc).1 hcab).2

/-- Second falling-factorial moment identity for `seriesFiveFour` coefficients at `z = 1`. -/
theorem tsum_falling_two_mul_coeff_five_four_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 2 < (c - a - b).re) :
    (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      (a * (a + 1) * (ascPochhammer ℂ 8).eval b / (ascPochhammer ℂ 8).eval c) *
        seriesFiveFour (a + 2) (b + 8) (c + 8) 1 :=
  ((five_four_falling_moments hc).2.1 hcab).2

/-- Third falling-factorial moment identity for `seriesFiveFour` coefficients at `z = 1`. -/
theorem tsum_falling_three_mul_coeff_five_four_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 3 < (c - a - b).re) :
    (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 12).eval b /
          (ascPochhammer ℂ 12).eval c) *
        seriesFiveFour (a + 3) (b + 12) (c + 12) 1 :=
  ((five_four_falling_moments hc).2.2 hcab).2

/-- Repaired Section 3 moment identity `(1)` in shifted `seriesFiveFour` form. -/
theorem tsum_succ_mul_coeff_five_four_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 1 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      (a * b * (b + 1) * (b + 2) * (b + 3) / (c * (c + 1) * (c + 2) * (c + 3))) *
        seriesFiveFour (a + 1) (b + 4) (c + 4) 1 + seriesFiveFour a b c 1 := by
  have h0 := Complex.summable_generalizedCoeff_five_four_one hc (by linarith)
  obtain ⟨h1, hm1⟩ := (five_four_falling_moments hc).1 hcab
  rw [tsum_succ_mul_of_moments h0 h1, hm1, ← seriesFiveFour_one_eq_tsum_generalizedCoeff a b c]

private lemma seriesFiveFour_one_shift_eq_coffeyJohnston {a b c : ℂ} (k : ℕ)
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hcab : (k : ℝ) < (c - a - b).re)
    (hc2ab : (2 * k : ℝ) < (c - 2 * a - b).re) :
    seriesFiveFour (a + (k : ℂ)) (b + 4 * (k : ℂ)) (c + 4 * (k : ℂ)) 1 =
      coffeyJohnstonPrefactor (a + (k : ℂ)) (b + 4 * (k : ℂ)) (c + 4 * (k : ℂ)) *
        ∑' n : ℕ, coffeyJohnstonTerm (a + (k : ℂ)) (b + 4 * (k : ℂ)) (c + 4 * (k : ℂ)) n :=
  seriesFiveFour_one_eq_coffeyJohnston
    (by simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
          sub_zero]; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by rw [add_sub_add_right_eq_sub]; exact hcb)
    (by rw [show (c + 4 * (k : ℂ)) - (a + (k : ℂ)) - (b + 4 * (k : ℂ)) =
          c - a - b - (k : ℂ) by ring]
        simp only [sub_re, natCast_re] at hcab ⊢; linarith)
    (by rw [show (c + 4 * (k : ℂ)) - 2 * (a + (k : ℂ)) - (b + 4 * (k : ℂ)) =
          c - 2 * a - b - 2 * (k : ℂ) by ring]
        simp only [sub_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
          sub_zero] at hc2ab ⊢; linarith)

private lemma seriesFiveFour_one_shift1 (a b c : ℂ) (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 1 < (c - a - b).re) (hc2ab : 2 < (c - 2 * a - b).re) :
    seriesFiveFour (a + 1) (b + 4) (c + 4) 1 =
      coffeyJohnstonPrefactor (a + 1) (b + 4) (c + 4) *
        ∑' n : ℕ, coffeyJohnstonTerm (a + 1) (b + 4) (c + 4) n := by
  have h := seriesFiveFour_one_shift_eq_coffeyJohnston (a := a) (b := b) (c := c) 1 hb hcb
    (by norm_num at hcab ⊢; linarith) (by norm_num at hc2ab ⊢; linarith)
  norm_num at h; exact h

private lemma seriesFiveFour_one_shift2 (a b c : ℂ) (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 2 < (c - a - b).re) (hc2ab : 4 < (c - 2 * a - b).re) :
    seriesFiveFour (a + 2) (b + 8) (c + 8) 1 =
      coffeyJohnstonPrefactor (a + 2) (b + 8) (c + 8) *
        ∑' n : ℕ, coffeyJohnstonTerm (a + 2) (b + 8) (c + 8) n := by
  have h := seriesFiveFour_one_shift_eq_coffeyJohnston (a := a) (b := b) (c := c) 2 hb hcb
    (by norm_num at hcab ⊢; linarith) (by norm_num at hc2ab ⊢; linarith)
  norm_num at h; exact h

private lemma seriesFiveFour_one_shift3 (a b c : ℂ) (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 3 < (c - a - b).re) (hc2ab : 6 < (c - 2 * a - b).re) :
    seriesFiveFour (a + 3) (b + 12) (c + 12) 1 =
      coffeyJohnstonPrefactor (a + 3) (b + 12) (c + 12) *
        ∑' n : ℕ, coffeyJohnstonTerm (a + 3) (b + 12) (c + 12) n := by
  have h := seriesFiveFour_one_shift_eq_coffeyJohnston (a := a) (b := b) (c := c) 3 hb hcb
    (by norm_num at hcab ⊢; linarith) (by norm_num at hc2ab ⊢; linarith)
  norm_num at h; exact h

/-- Repaired Section 3 moment identity `(1)` in Coffey–Johnston series form. -/
theorem tsum_succ_mul_coeff_five_four {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 1 < (c - a - b).re) (hc2ab : 2 < (c - 2 * a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      coffeyJohnstonPrefactor a b c *
        ((a / (c - a - b - 1)) *
          (∑' n : ℕ, coffeyJohnstonTerm (a + 1) (b + 4) (c + 4) n) +
          ∑' n : ℕ, coffeyJohnstonTerm a b c n) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hs0 := seriesFiveFour_one_eq_coffeyJohnston (a := a) (b := b) (c := c) hb hcb
    (by linarith) (by linarith)
  have hs1 := seriesFiveFour_one_shift1 a b c hb hcb hcab hc2ab
  rw [tsum_succ_mul_coeff_five_four_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    hs0, hs1, ← mul_assoc, coffeyJohnstonPrefactor_shift_one hb hcb hcab]
  ring

private lemma re_sub_two_mul_ofReal {a b c : ℝ} {k : ℝ} (h : k < c - 2 * a - b) :
    k < ((c : ℂ) - 2 * (a : ℂ) - (b : ℂ)).re := by
  simp only [sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact h

/-- Real-parameter Section 3 moment identity `(1)` in Coffey–Johnston series form. -/
theorem tsum_succ_mul_coeff_five_four_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 1 < c - a - b) (hc2ab : 2 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a / (c - a - b - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_mul_coeff_five_four_real (by linarith) hcab)
  have heq : (∑' n : ℕ, ((((n : ℝ) + 1) *
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) =
      coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) *
        (((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) *
          (∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n) +
          ∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n) := by
    simp_rw [ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_generalizedCoeff_five_four]
    exact tsum_succ_mul_coeff_five_four (by simpa using hb) (by simpa [sub_re] using hcb)
      (by simpa [sub_re] using hcab) (re_sub_two_mul_ofReal hc2ab)
  have hre0 := coffeyJohnston_tsum_re_eq (a := a) (b := b) (c := c) hb (by linarith) (by linarith)
  have hre1 := coffeyJohnston_tsum_offset_re_eq (a := a) (b := b) (c := c) (da := 1) (db := 4)
    (dc := 4) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_one, ofReal_ofNat] at hre1
  rw [real_tsum_of_complex hsum heq, mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul, sub_zero,
    add_re, show ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) =
      ((a / (c - a - b - 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, hre0, hre1]

/-- Real Pochhammer-ratio specialization of `tsum_succ_mul_coeff_five_four_real`. -/
theorem tsum_succ_mul_pochhammer_five_four_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 1 < c - a - b) (hc2ab : 2 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c))) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a / (c - a - b - 1)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    tsum_succ_mul_coeff_five_four_real hb hcb hcab hc2ab

/-- Repaired Section 3 moment identity `(2)` in shifted `seriesFiveFour` form. -/
theorem tsum_succ_sq_mul_coeff_five_four_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 2 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      (a * (a + 1) * (ascPochhammer ℂ 8).eval b / (ascPochhammer ℂ 8).eval c) *
        seriesFiveFour (a + 2) (b + 8) (c + 8) 1 +
        3 * (a * b * (b + 1) * (b + 2) * (b + 3) / (c * (c + 1) * (c + 2) * (c + 3))) *
          seriesFiveFour (a + 1) (b + 4) (c + 4) 1 +
        seriesFiveFour a b c 1 := by
  have h0 := Complex.summable_generalizedCoeff_five_four_one hc (by linarith)
  obtain ⟨h1, hm1⟩ := (five_four_falling_moments hc).1 (by linarith)
  obtain ⟨h2, hm2⟩ := (five_four_falling_moments hc).2.1 hcab
  rw [tsum_succ_sq_mul_of_moments h0 h1 h2, hm2, hm1,
    ← seriesFiveFour_one_eq_tsum_generalizedCoeff a b c]
  ring

/-- Repaired Section 3 moment identity `(2)` in Coffey–Johnston series form. -/
theorem tsum_succ_sq_mul_coeff_five_four {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 2 < (c - a - b).re) (hc2ab : 4 < (c - 2 * a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      coffeyJohnstonPrefactor a b c *
        ((a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          (∑' n : ℕ, coffeyJohnstonTerm (a + 2) (b + 8) (c + 8) n) +
          3 * (a / (c - a - b - 1)) *
            (∑' n : ℕ, coffeyJohnstonTerm (a + 1) (b + 4) (c + 4) n) +
          ∑' n : ℕ, coffeyJohnstonTerm a b c n) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hs0 := seriesFiveFour_one_eq_coffeyJohnston (a := a) (b := b) (c := c) hb hcb
    (by linarith) (by linarith)
  have hs1 := seriesFiveFour_one_shift1 a b c hb hcb (by linarith) (by linarith)
  have hs2 := seriesFiveFour_one_shift2 a b c hb hcb hcab hc2ab
  rw [tsum_succ_sq_mul_coeff_five_four_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    hs0, hs1, hs2, ← mul_assoc, coffeyJohnstonPrefactor_shift_two hb hcb hcab,
    mul_assoc 3, ← mul_assoc _ (coffeyJohnstonPrefactor _ _ _),
    coffeyJohnstonPrefactor_shift_one hb hcb (by linarith)]
  ring

/-- Real-parameter Section 3 moment identity `(2)` in Coffey–Johnston series form. -/
theorem tsum_succ_sq_mul_coeff_five_four_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 2 < c - a - b) (hc2ab : 4 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
          3 * (a / (c - a - b - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_sq_mul_coeff_five_four_real (by linarith) hcab)
  have heq : (∑' n : ℕ, ((((n : ℝ) + 1) ^ 2 *
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) =
      coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) *
        ((((a : ℂ) * ((a : ℂ) + 1) /
            (((c : ℂ) - (a : ℂ) - (b : ℂ) - 2) * ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1))) *
          (∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n) +
          3 * ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) *
            (∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n) +
          ∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n)) := by
    simp_rw [ofReal_mul, ofReal_pow, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_generalizedCoeff_five_four]
    exact tsum_succ_sq_mul_coeff_five_four (by simpa using hb) (by simpa [sub_re] using hcb)
      (by simpa [sub_re] using hcab) (re_sub_two_mul_ofReal hc2ab)
  have hre0 := coffeyJohnston_tsum_re_eq (a := a) (b := b) (c := c) hb (by linarith) (by linarith)
  have hre1 := coffeyJohnston_tsum_offset_re_eq (a := a) (b := b) (c := c) (da := 1) (db := 4)
    (dc := 4) (by linarith) (by linarith) (by linarith)
  have hre2 := coffeyJohnston_tsum_offset_re_eq (a := a) (b := b) (c := c) (da := 2) (db := 8)
    (dc := 8) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_one, ofReal_ofNat] at hre1 hre2
  rw [real_tsum_of_complex hsum heq, mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul, sub_zero,
    add_re, add_re,
    show ((a : ℂ) * ((a : ℂ) + 1) /
        (((c : ℂ) - (a : ℂ) - (b : ℂ) - 2) * ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1))) =
      ((a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1)) : ℝ) : ℂ) by push_cast; rfl,
    show 3 * ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) =
      ((3 * (a / (c - a - b - 1)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre0, hre1, hre2]

/-- Real Pochhammer-ratio specialization of `tsum_succ_sq_mul_coeff_five_four_real`. -/
theorem tsum_succ_sq_mul_pochhammer_five_four_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 2 < c - a - b) (hc2ab : 4 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c))) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
          3 * (a / (c - a - b - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    tsum_succ_sq_mul_coeff_five_four_real hb hcb hcab hc2ab

/-- Repaired Section 3 moment identity `(3)` in shifted `seriesFiveFour` form. -/
theorem tsum_succ_cube_mul_coeff_five_four_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 3 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 12).eval b /
          (ascPochhammer ℂ 12).eval c) * seriesFiveFour (a + 3) (b + 12) (c + 12) 1 +
        6 * (a * (a + 1) * (ascPochhammer ℂ 8).eval b / (ascPochhammer ℂ 8).eval c) *
          seriesFiveFour (a + 2) (b + 8) (c + 8) 1 +
        7 * (a * b * (b + 1) * (b + 2) * (b + 3) / (c * (c + 1) * (c + 2) * (c + 3))) *
          seriesFiveFour (a + 1) (b + 4) (c + 4) 1 +
        seriesFiveFour a b c 1 := by
  have h0 := Complex.summable_generalizedCoeff_five_four_one hc (by linarith)
  obtain ⟨h1, hm1⟩ := (five_four_falling_moments hc).1 (by linarith)
  obtain ⟨h2, hm2⟩ := (five_four_falling_moments hc).2.1 (by linarith)
  obtain ⟨h3, hm3⟩ := (five_four_falling_moments hc).2.2 hcab
  rw [tsum_succ_cube_mul_of_moments h0 h1 h2 h3, hm3, hm2, hm1,
    ← seriesFiveFour_one_eq_tsum_generalizedCoeff a b c]
  ring

/-- Repaired Section 3 moment identity `(3)` in Coffey–Johnston series form. -/
theorem tsum_succ_cube_mul_coeff_five_four {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 3 < (c - a - b).re) (hc2ab : 6 < (c - 2 * a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      coffeyJohnstonPrefactor a b c *
        (((ascPochhammer ℂ 3).eval a / (ascPochhammer ℂ 3).eval (c - a - b - 3)) *
          (∑' n : ℕ, coffeyJohnstonTerm (a + 3) (b + 12) (c + 12) n) +
          6 * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
            (∑' n : ℕ, coffeyJohnstonTerm (a + 2) (b + 8) (c + 8) n) +
          7 * (a / (c - a - b - 1)) *
            (∑' n : ℕ, coffeyJohnstonTerm (a + 1) (b + 4) (c + 4) n) +
          ∑' n : ℕ, coffeyJohnstonTerm a b c n) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hs0 := seriesFiveFour_one_eq_coffeyJohnston (a := a) (b := b) (c := c) hb hcb
    (by linarith) (by linarith)
  have hs1 := seriesFiveFour_one_shift1 a b c hb hcb (by linarith) (by linarith)
  have hs2 := seriesFiveFour_one_shift2 a b c hb hcb (by linarith) (by linarith)
  have hs3 := seriesFiveFour_one_shift3 a b c hb hcb hcab hc2ab
  rw [tsum_succ_cube_mul_coeff_five_four_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    hs0, hs1, hs2, hs3, ← mul_assoc, coffeyJohnstonPrefactor_shift_three hb hcb hcab,
    mul_assoc 6, ← mul_assoc _ (coffeyJohnstonPrefactor _ _ _),
    coffeyJohnstonPrefactor_shift_two hb hcb (by linarith),
    mul_assoc 7, ← mul_assoc _ (coffeyJohnstonPrefactor _ _ _),
    coffeyJohnstonPrefactor_shift_one hb hcb (by linarith)]
  ring

/-- Real-parameter Section 3 moment identity `(3)` in Coffey–Johnston series form. -/
theorem tsum_succ_cube_mul_coeff_five_four_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 3 < c - a - b) (hc2ab : 6 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        (((ascPochhammer ℝ 3).eval a / (ascPochhammer ℝ 3).eval (c - a - b - 3)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 3) ((b : ℂ) + 12) ((c : ℂ) + 12) n).re) +
          6 * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
          7 * (a / (c - a - b - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_cube_mul_coeff_five_four_real (by linarith) hcab)
  have heq : (∑' n : ℕ, ((((n : ℝ) + 1) ^ 3 *
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) =
      coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) *
        ((((ascPochhammer ℂ 3).eval (a : ℂ) /
            (ascPochhammer ℂ 3).eval ((c : ℂ) - (a : ℂ) - (b : ℂ) - 3)) *
          (∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) + 3) ((b : ℂ) + 12) ((c : ℂ) + 12) n) +
          6 * ((a : ℂ) * ((a : ℂ) + 1) /
              (((c : ℂ) - (a : ℂ) - (b : ℂ) - 2) * ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1))) *
            (∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n) +
          7 * ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) *
            (∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n) +
          ∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n)) := by
    simp_rw [ofReal_mul, ofReal_pow, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_generalizedCoeff_five_four]
    exact tsum_succ_cube_mul_coeff_five_four (by simpa using hb) (by simpa [sub_re] using hcb)
      (by simpa [sub_re] using hcab) (re_sub_two_mul_ofReal hc2ab)
  have hre0 := coffeyJohnston_tsum_re_eq (a := a) (b := b) (c := c) hb (by linarith) (by linarith)
  have hre1 := coffeyJohnston_tsum_offset_re_eq (a := a) (b := b) (c := c) (da := 1) (db := 4)
    (dc := 4) (by linarith) (by linarith) (by linarith)
  have hre2 := coffeyJohnston_tsum_offset_re_eq (a := a) (b := b) (c := c) (da := 2) (db := 8)
    (dc := 8) (by linarith) (by linarith) (by linarith)
  have hre3 := coffeyJohnston_tsum_offset_re_eq (a := a) (b := b) (c := c) (da := 3) (db := 12)
    (dc := 12) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_one, ofReal_ofNat] at hre1 hre2 hre3
  rw [real_tsum_of_complex hsum heq, mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul, sub_zero,
    add_re, add_re, add_re,
    show ((ascPochhammer ℂ 3).eval (a : ℂ) /
        (ascPochhammer ℂ 3).eval ((c : ℂ) - (a : ℂ) - (b : ℂ) - 3)) =
      (((ascPochhammer ℝ 3).eval a / (ascPochhammer ℝ 3).eval (c - a - b - 3) : ℝ) : ℂ) by
        rw [show ((c : ℂ) - (a : ℂ) - (b : ℂ) - 3) = ((c - a - b - 3 : ℝ) : ℂ) by push_cast; rfl,
          ← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval]; push_cast; rfl,
    show 6 * ((a : ℂ) * ((a : ℂ) + 1) /
        (((c : ℂ) - (a : ℂ) - (b : ℂ) - 2) * ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1))) =
      ((6 * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) : ℝ) : ℂ) by push_cast; rfl,
    show 7 * ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) =
      ((7 * (a / (c - a - b - 1)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    hre0, hre1, hre2, hre3]

/-- Real Pochhammer-ratio specialization of `tsum_succ_cube_mul_coeff_five_four_real`. -/
theorem tsum_succ_cube_mul_pochhammer_five_four_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 3 < c - a - b) (hc2ab : 6 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c))) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        (((ascPochhammer ℝ 3).eval a / (ascPochhammer ℝ 3).eval (c - a - b - 3)) *
          (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 3) ((b : ℂ) + 12) ((c : ℂ) + 12) n).re) +
          6 * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
          7 * (a / (c - a - b - 1)) *
            (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    tsum_succ_cube_mul_coeff_five_four_real hb hcb hcab hc2ab

/-- Repaired Section 3 moment identity `(4)` in shifted `seriesFiveFour` form. -/
theorem tsum_coeff_five_four_div_succ_eq_series {a b c : ℂ} (ha : a ≠ 1)
    (hb : (ascPochhammer ℂ 4).eval (b - 4) ≠ 0) (hc : ∀ m : ℕ, c - 4 + (m : ℂ) ≠ 0)
    (hcab : 0 < (c - a - b + 1).re) :
    (∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n / ((n : ℂ) + 1)) =
      ((c - 4) * (c - 3) * (c - 2) * (c - 1) /
          ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) *
        (seriesFiveFour (a - 1) (b - 4) (c - 4) 1 - 1) := by
  have hc_poch : (ascPochhammer ℂ 4).eval (c - 4) ≠ 0 := by
    rw [ascPochhammer_eval_four]
    have hc0 : c - 4 ≠ 0 := by simpa using hc 0
    have hc1 : c - 4 + 1 ≠ 0 := by simpa using hc 1
    have hc2 : c - 4 + 2 ≠ 0 := by simpa using hc 2
    have hc3 : c - 4 + 3 ≠ 0 := by simpa using hc 3
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 hc1) hc2) hc3
  have hs := Complex.summable_generalizedCoeff_five_four_one (a := a - 1) (b := b - 4)
    (c := c - 4) hc (by
      rw [show (c - 4) - (a - 1) - (b - 4) = c - a - b + 1 by ring]; exact hcab)
  have hdiv : ∀ n : ℕ,
      Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n / ((n : ℂ) + 1) =
        ((c - 4) * (c - 3) * (c - 2) * (c - 1) /
            ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) *
          Hypergeometric.generalizedCoeff
            ![a - 1, (b - 4) / 4, (b - 4 + 1) / 4, (b - 4 + 2) / 4, (b - 4 + 3) / 4]
            ![(c - 4) / 4, (c - 4 + 1) / 4, (c - 4 + 2) / 4, (c - 4 + 3) / 4] 1 (n + 1) :=
    fun n ↦ Hypergeometric.generalizedCoeff_five_four_div_succ (sub_ne_zero.mpr ha) hb hc_poch n
  have h0 : Hypergeometric.generalizedCoeff
      ![a - 1, (b - 4) / 4, (b - 4 + 1) / 4, (b - 4 + 2) / 4, (b - 4 + 3) / 4]
      ![(c - 4) / 4, (c - 4 + 1) / 4, (c - 4 + 2) / 4, (c - 4 + 3) / 4] 1 0 = 1 :=
    Hypergeometric.generalizedCoeff_zero _ _ _
  simpa only [← seriesFiveFour_one_eq_tsum_generalizedCoeff] using
    (summable_div_succ_of_div_succ hdiv hs h0).2

/-- Repaired Section 3 moment identity `(4)` in Coffey–Johnston series form. -/
theorem tsum_coeff_five_four_div_succ {a b c : ℂ} (ha : a ≠ 1) (hb : 4 < b.re)
    (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) (hc2ab : 0 < (c - 2 * a - b + 2).re) :
    (∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n / ((n : ℂ) + 1)) =
      coffeyJohnstonPrefactor a b c * ((c - a - b) / (a - 1)) *
        (∑' n : ℕ, coffeyJohnstonTerm (a - 1) (b - 4) (c - 4) n) -
        ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
          ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1))) := by
  have hb4 : 0 < (b - 4).re := by simp only [sub_re, re_ofNat]; linarith
  have hc4 : 4 < c.re := by linarith [sub_re c b]
  have hcab1 : 0 < (c - a - b + 1).re := by simp only [add_re, one_re]; linarith
  have hseries := tsum_coeff_five_four_div_succ_eq_series ha
    (ascPochhammer_eval_ne_zero_of_re_pos hb4 4)
    (fun m ↦ by simpa using sub_natCast_add_natCast_ne_zero (k := 4) (by simpa using hc4) m) hcab1
  have hcj := seriesFiveFour_one_eq_coffeyJohnston (a := a - 1) (b := b - 4) (c := c - 4)
    hb4 (by rw [show (c - 4) - (b - 4) = c - b by ring]; exact hcb)
    (by rw [show (c - 4) - (a - 1) - (b - 4) = c - a - b + 1 by ring]; exact hcab1)
    (by rw [show (c - 4) - 2 * (a - 1) - (b - 4) = c - 2 * a - b + 2 by ring]; exact hc2ab)
  rw [hseries, hcj, mul_sub, mul_one, ← mul_assoc,
    coffeyJohnstonPrefactor_shift_neg_one ha hb hcb hcab]

/-- Real-parameter Section 3 moment identity `(4)` in Coffey–Johnston series form. -/
theorem tsum_coeff_five_four_div_succ_real {a b c : ℝ} (ha : a ≠ 1) (hb : 4 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) (hc2ab : 0 < c - 2 * a - b + 2) :
    (∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n / ((n : ℝ) + 1)) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
        (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
        ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
          ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1))) := by
  have hsum : Summable (fun n : ℕ ↦
      ((Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n / ((n : ℝ) + 1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_coeff_five_four_div_succ_real (by linarith) (by linarith))
  have heq : (∑' n : ℕ,
      ((Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n / ((n : ℝ) + 1) : ℝ) : ℂ)) =
      coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) *
          ((((c : ℂ) - (a : ℂ) - (b : ℂ)) / ((a : ℂ) - 1)) *
          (∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n)) -
        (((c : ℂ) - 4) * ((c : ℂ) - 3) * ((c : ℂ) - 2) * ((c : ℂ) - 1)) /
          (((a : ℂ) - 1) * (((b : ℂ) - 4) * ((b : ℂ) - 3) * ((b : ℂ) - 2) * ((b : ℂ) - 1))) := by
    simp_rw [ofReal_div, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_generalizedCoeff_five_four]
    rw [← mul_assoc]
    exact tsum_coeff_five_four_div_succ (by exact_mod_cast ha) (by simpa using hb)
      (by simpa [sub_re] using hcb) (by simpa [sub_re] using hcab)
      (by simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero,
            sub_zero]
          exact hc2ab)
  have hre_s := coffeyJohnston_tsum_offset_re_eq (a := a) (b := b) (c := c) (da := -1) (db := -4)
    (dc := -4) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_neg, ofReal_one, ofReal_ofNat, ← sub_eq_add_neg] at hre_s
  rw [real_tsum_of_complex hsum heq, sub_re, mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul,
    sub_zero, show (((c : ℂ) - (a : ℂ) - (b : ℂ)) / ((a : ℂ) - 1)) =
      (((c - a - b) / (a - 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, hre_s, ← mul_assoc,
    show (((c : ℂ) - 4) * ((c : ℂ) - 3) * ((c : ℂ) - 2) * ((c : ℂ) - 1)) /
        (((a : ℂ) - 1) * (((b : ℂ) - 4) * ((b : ℂ) - 3) * ((b : ℂ) - 2) * ((b : ℂ) - 1))) =
      (((c - 4) * (c - 3) * (c - 2) * (c - 1) /
        ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1))) : ℝ) : ℂ) by push_cast; rfl,
    ofReal_re]

/-- Real Pochhammer-ratio specialization of `tsum_coeff_five_four_div_succ_real`. -/
theorem tsum_pochhammer_five_four_div_succ_real {a b c : ℝ} (ha : a ≠ 1) (hb : 4 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) (hc2ab : 0 < c - 2 * a - b + 2) :
    (∑' n : ℕ,
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c)) / ((n : ℝ) + 1)) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
        (∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
        ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
          ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1))) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    tsum_coeff_five_four_div_succ_real ha hb hcb hcab hc2ab

private lemma seriesFiveFour_one_shift_eq_coffeyJohnston_lim {a b c : ℂ} (k : ℕ)
    (hb : 0 < b.re) (hcb : 0 < (c - b).re) (hcab : (k : ℝ) < (c - a - b).re)
    (hc2ab : (2 * k - 1 : ℝ) < (c - 2 * a - b).re) :
    seriesFiveFour (a + (k : ℂ)) (b + 4 * (k : ℂ)) (c + 4 * (k : ℂ)) 1 =
      coffeyJohnstonPrefactor (a + (k : ℂ)) (b + 4 * (k : ℂ)) (c + 4 * (k : ℂ)) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              coffeyJohnstonTermCut (a + (k : ℂ)) (b + 4 * (k : ℂ)) (c + 4 * (k : ℂ)) n) :=
  seriesFiveFour_one_eq_coffeyJohnston_lim
    (by simp only [add_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
          sub_zero]; linarith [Nat.cast_nonneg (α := ℝ) k])
    (by rw [add_sub_add_right_eq_sub]; exact hcb)
    (by rw [show (c + 4 * (k : ℂ)) - (a + (k : ℂ)) - (b + 4 * (k : ℂ)) =
          c - a - b - (k : ℂ) by ring]
        simp only [sub_re, natCast_re] at hcab ⊢; linarith)
    (by rw [show (c + 4 * (k : ℂ)) - 2 * (a + (k : ℂ)) - (b + 4 * (k : ℂ)) =
          c - 2 * a - b - 2 * (k : ℂ) by ring]
        simp only [sub_re, mul_re, re_ofNat, im_ofNat, natCast_re, natCast_im, mul_zero,
          sub_zero] at hc2ab ⊢; linarith)

private lemma seriesFiveFour_one_shift1_lim (a b c : ℂ) (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 1 < (c - a - b).re) (hc2ab : 1 < (c - 2 * a - b).re) :
    seriesFiveFour (a + 1) (b + 4) (c + 4) 1 =
      coffeyJohnstonPrefactor (a + 1) (b + 4) (c + 4) *
        Filter.limUnder atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 1) (b + 4) (c + 4) n) := by
  have h := seriesFiveFour_one_shift_eq_coffeyJohnston_lim (a := a) (b := b) (c := c) 1 hb hcb
    (by norm_num at hcab ⊢; linarith) (by norm_num at hc2ab ⊢; linarith)
  norm_num at h; exact h

private lemma seriesFiveFour_one_shift2_lim (a b c : ℂ) (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 2 < (c - a - b).re) (hc2ab : 3 < (c - 2 * a - b).re) :
    seriesFiveFour (a + 2) (b + 8) (c + 8) 1 =
      coffeyJohnstonPrefactor (a + 2) (b + 8) (c + 8) *
        Filter.limUnder atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 2) (b + 8) (c + 8) n) := by
  have h := seriesFiveFour_one_shift_eq_coffeyJohnston_lim (a := a) (b := b) (c := c) 2 hb hcb
    (by norm_num at hcab ⊢; linarith) (by norm_num at hc2ab ⊢; linarith)
  norm_num at h; exact h

private lemma seriesFiveFour_one_shift3_lim (a b c : ℂ) (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 3 < (c - a - b).re) (hc2ab : 5 < (c - 2 * a - b).re) :
    seriesFiveFour (a + 3) (b + 12) (c + 12) 1 =
      coffeyJohnstonPrefactor (a + 3) (b + 12) (c + 12) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 3) (b + 12) (c + 12) n) := by
  have h := seriesFiveFour_one_shift_eq_coffeyJohnston_lim (a := a) (b := b) (c := c) 3 hb hcb
    (by norm_num at hcab ⊢; linarith) (by norm_num at hc2ab ⊢; linarith)
  norm_num at h; exact h

/-- Conditional Section 3 moment identity `(1)` in `coffeyJohnstonTermCut` partial-sum form
on the full convergence half-plane `1 < (c - 2 * a - b).re` (covering the strip `(1, 2]`). -/
theorem tsum_succ_mul_coeff_five_four_lim {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 1 < (c - a - b).re) (hc2ab : 1 < (c - 2 * a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      coffeyJohnstonPrefactor a b c *
        ((a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 1) (b + 4) (c + 4) n) +
          Filter.limUnder atTop
            (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut a b c n)) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hs0 := seriesFiveFour_one_eq_coffeyJohnston_lim (a := a) (b := b) (c := c) hb hcb
    (by linarith) (by linarith)
  have hs1 := seriesFiveFour_one_shift1_lim a b c hb hcb hcab hc2ab
  rw [tsum_succ_mul_coeff_five_four_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    hs0, hs1, ← mul_assoc, coffeyJohnstonPrefactor_shift_one hb hcb hcab]
  ring

private lemma cj_lim_re {a b c : ℝ} (da db dc : ℝ)
    (hb : 0 < b + db) (hcb : 0 < c + dc - (b + db)) (hcab : 0 < c + dc - (a + da) - (b + db))
    (hc2ab : -1 < c + dc - 2 * (a + da) - (b + db)) :
    (Filter.limUnder atTop (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      coffeyJohnstonTermCut ((a : ℂ) + (da : ℂ)) ((b : ℂ) + (db : ℂ))
        ((c : ℂ) + (dc : ℂ)) n)).re =
      Filter.limUnder atTop (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (coffeyJohnstonTermCut ((a : ℂ) + (da : ℂ)) ((b : ℂ) + (db : ℂ))
          ((c : ℂ) + (dc : ℂ)) n).re) :=
  coffeyJohnston_lim_offset_re_eq hb hcb hcab hc2ab

/-- Real-parameter conditional Section 3 moment identity `(1)` on `1 < c - 2 * a - b`. -/
theorem tsum_succ_mul_coeff_five_four_real_lim {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 1 < c - a - b) (hc2ab : 1 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_mul_coeff_five_four_real (by linarith) hcab)
  have heq := tsum_succ_mul_coeff_five_four_lim (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (by simpa using hb) (by simpa [sub_re] using hcb) (by simpa [sub_re] using hcab)
    (re_sub_two_mul_ofReal hc2ab)
  have hre0 := coffeyJohnston_lim_re_eq hb hcb (by linarith) (by linarith)
  have hre1 := cj_lim_re (a := a) (b := b) (c := c) 1 4 4
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_one, ofReal_ofNat] at hre1
  rw [real_tsum_of_complex hsum (by
      simpa only [ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one,
        ofReal_generalizedCoeff_five_four] using heq),
    mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul,
    sub_zero, add_re,
    show ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) =
      ((a / (c - a - b - 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, hre0, hre1]

/-- Real Pochhammer-ratio specialization of `tsum_succ_mul_coeff_five_four_real_lim`. -/
theorem tsum_succ_mul_pochhammer_five_four_real_lim {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 1 < c - a - b) (hc2ab : 1 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c))) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a / (c - a - b - 1)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    tsum_succ_mul_coeff_five_four_real_lim hb hcb hcab hc2ab

/-- Conditional Section 3 moment identity `(2)` in `coffeyJohnstonTermCut` partial-sum form
on `3 < (c - 2 * a - b).re` (covering the strip `(3, 4]`). -/
theorem tsum_succ_sq_mul_coeff_five_four_lim {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 2 < (c - a - b).re) (hc2ab : 3 < (c - 2 * a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      coffeyJohnstonPrefactor a b c *
        ((a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          Filter.limUnder atTop
            (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 2) (b + 8) (c + 8) n) +
          3 * (a / (c - a - b - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 1) (b + 4) (c + 4) n) +
          Filter.limUnder atTop
            (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut a b c n)) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hs0 := seriesFiveFour_one_eq_coffeyJohnston_lim (a := a) (b := b) (c := c) hb hcb
    (by linarith) (by linarith)
  have hs1 := seriesFiveFour_one_shift1_lim a b c hb hcb (by linarith) (by linarith)
  have hs2 := seriesFiveFour_one_shift2_lim a b c hb hcb hcab hc2ab
  rw [tsum_succ_sq_mul_coeff_five_four_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    hs0, hs1, hs2, ← mul_assoc, coffeyJohnstonPrefactor_shift_two hb hcb hcab,
    mul_assoc 3, ← mul_assoc _ (coffeyJohnstonPrefactor _ _ _),
    coffeyJohnstonPrefactor_shift_one hb hcb (by linarith)]
  ring

/-- Real-parameter conditional Section 3 moment identity `(2)` on `3 < c - 2 * a - b`. -/
theorem tsum_succ_sq_mul_coeff_five_four_real_lim {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 2 < c - a - b) (hc2ab : 3 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
          3 * (a / (c - a - b - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_sq_mul_coeff_five_four_real (by linarith) hcab)
  have hre0 := coffeyJohnston_lim_re_eq hb hcb (by linarith) (by linarith)
  have hre1 := cj_lim_re (a := a) (b := b) (c := c) 1 4 4
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hre2 := cj_lim_re (a := a) (b := b) (c := c) 2 8 8
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_one, ofReal_ofNat] at hre1 hre2
  have heq := tsum_succ_sq_mul_coeff_five_four_lim (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (by simpa using hb) (by simpa [sub_re] using hcb) (by simpa [sub_re] using hcab)
    (re_sub_two_mul_ofReal hc2ab)
  rw [real_tsum_of_complex hsum (by
      simpa only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_natCast, ofReal_one,
        ofReal_generalizedCoeff_five_four] using heq),
    mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul,
    sub_zero, add_re, add_re,
    show ((a : ℂ) * ((a : ℂ) + 1) /
        (((c : ℂ) - (a : ℂ) - (b : ℂ) - 2) * ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1))) =
      ((a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1)) : ℝ) : ℂ) by push_cast; rfl,
    show 3 * ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) =
      ((3 * (a / (c - a - b - 1)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, hre0, hre1, hre2]

/-- Real Pochhammer-ratio specialization of `tsum_succ_sq_mul_coeff_five_four_real_lim`. -/
theorem tsum_succ_sq_mul_pochhammer_five_four_real_lim {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 2 < c - a - b) (hc2ab : 3 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c))) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
          3 * (a / (c - a - b - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    tsum_succ_sq_mul_coeff_five_four_real_lim hb hcb hcab hc2ab

/-- Conditional Section 3 moment identity `(3)` in `coffeyJohnstonTermCut` partial-sum form
on `5 < (c - 2 * a - b).re` (covering the strip `(5, 6]`). -/
theorem tsum_succ_cube_mul_coeff_five_four_lim {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 3 < (c - a - b).re) (hc2ab : 5 < (c - 2 * a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n) =
      coffeyJohnstonPrefactor a b c *
        (((ascPochhammer ℂ 3).eval a / (ascPochhammer ℂ 3).eval (c - a - b - 3)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 3) (b + 12) (c + 12) n) +
          6 * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 2) (b + 8) (c + 8) n) +
          7 * (a / (c - a - b - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a + 1) (b + 4) (c + 4) n) +
          Filter.limUnder atTop
            (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut a b c n)) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hs0 := seriesFiveFour_one_eq_coffeyJohnston_lim (a := a) (b := b) (c := c) hb hcb
    (by linarith) (by linarith)
  have hs1 := seriesFiveFour_one_shift1_lim a b c hb hcb (by linarith) (by linarith)
  have hs2 := seriesFiveFour_one_shift2_lim a b c hb hcb (by linarith) (by linarith)
  have hs3 := seriesFiveFour_one_shift3_lim a b c hb hcb hcab hc2ab
  rw [tsum_succ_cube_mul_coeff_five_four_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    hs0, hs1, hs2, hs3, ← mul_assoc, coffeyJohnstonPrefactor_shift_three hb hcb hcab,
    mul_assoc 6, ← mul_assoc _ (coffeyJohnstonPrefactor _ _ _),
    coffeyJohnstonPrefactor_shift_two hb hcb (by linarith),
    mul_assoc 7, ← mul_assoc _ (coffeyJohnstonPrefactor _ _ _),
    coffeyJohnstonPrefactor_shift_one hb hcb (by linarith)]
  ring

/-- Real-parameter conditional Section 3 moment identity `(3)` on `5 < c - 2 * a - b`. -/
theorem tsum_succ_cube_mul_coeff_five_four_real_lim {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 3 < c - a - b) (hc2ab : 5 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        (((ascPochhammer ℝ 3).eval a / (ascPochhammer ℝ 3).eval (c - a - b - 3)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 3) ((b : ℂ) + 12) ((c : ℂ) + 12) n).re) +
          6 * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
          7 * (a / (c - a - b - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
          ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_cube_mul_coeff_five_four_real (by linarith) hcab)
  have hre0 := coffeyJohnston_lim_re_eq hb hcb (by linarith) (by linarith)
  have hre1 := cj_lim_re (a := a) (b := b) (c := c) 1 4 4
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hre2 := cj_lim_re (a := a) (b := b) (c := c) 2 8 8
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hre3 := cj_lim_re (a := a) (b := b) (c := c) 3 12 12
    (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_one, ofReal_ofNat] at hre1 hre2 hre3
  have heq := tsum_succ_cube_mul_coeff_five_four_lim (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (by simpa using hb) (by simpa [sub_re] using hcb) (by simpa [sub_re] using hcab)
    (re_sub_two_mul_ofReal hc2ab)
  rw [real_tsum_of_complex hsum (by
      simpa only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_natCast, ofReal_one,
        ofReal_generalizedCoeff_five_four] using heq),
    mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul,
    sub_zero, add_re, add_re, add_re,
    show ((ascPochhammer ℂ 3).eval (a : ℂ) /
        (ascPochhammer ℂ 3).eval ((c : ℂ) - (a : ℂ) - (b : ℂ) - 3)) =
      (((ascPochhammer ℝ 3).eval a / (ascPochhammer ℝ 3).eval (c - a - b - 3) : ℝ) : ℂ) by
        rw [show ((c : ℂ) - (a : ℂ) - (b : ℂ) - 3) = ((c - a - b - 3 : ℝ) : ℂ) by push_cast; rfl,
          ← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval]; push_cast; rfl,
    show 6 * ((a : ℂ) * ((a : ℂ) + 1) /
        (((c : ℂ) - (a : ℂ) - (b : ℂ) - 2) * ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1))) =
      ((6 * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) : ℝ) : ℂ) by push_cast; rfl,
    show 7 * ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) =
      ((7 * (a / (c - a - b - 1)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    hre0, hre1, hre2, hre3]

/-- Real Pochhammer-ratio specialization of `tsum_succ_cube_mul_coeff_five_four_real_lim`. -/
theorem tsum_succ_cube_mul_pochhammer_five_four_real_lim {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 3 < c - a - b) (hc2ab : 5 < c - 2 * a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c))) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        (((ascPochhammer ℝ 3).eval a / (ascPochhammer ℝ 3).eval (c - a - b - 3)) *
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N,
                (coffeyJohnstonTermCut ((a : ℂ) + 3) ((b : ℂ) + 12) ((c : ℂ) + 12) n).re) +
          6 * (a * (a + 1) / ((c - a - b - 2) * (c - a - b - 1))) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) + 2) ((b : ℂ) + 8) ((c : ℂ) + 8) n).re) +
          7 * (a / (c - a - b - 1)) *
            Filter.limUnder atTop
              (fun N : ℕ ↦
                ∑ n ∈ Finset.range N,
                  (coffeyJohnstonTermCut ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) +
          Filter.limUnder atTop
            (fun N : ℕ ↦
              ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    tsum_succ_cube_mul_coeff_five_four_real_lim hb hcb hcab hc2ab

/-- Conditional Section 3 moment identity `(4)` in `coffeyJohnstonTermCut` partial-sum form
on `-3 < (c - 2 * a - b).re` (covering the strip `(-3, -2]`). -/
theorem tsum_coeff_five_four_div_succ_lim {a b c : ℂ} (ha : a ≠ 1) (hb : 4 < b.re)
    (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) (hc2ab : -3 < (c - 2 * a - b).re) :
    (∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] 1 n / ((n : ℂ) + 1)) =
      coffeyJohnstonPrefactor a b c * ((c - a - b) / (a - 1)) *
        Filter.limUnder atTop
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a - 1) (b - 4) (c - 4) n) -
        ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
          ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1))) := by
  have hb4 : 0 < (b - 4).re := by simp only [sub_re, re_ofNat]; linarith
  have hc4 : 4 < c.re := by linarith [sub_re c b]
  have hcab1 : 0 < (c - a - b + 1).re := by simp only [add_re, one_re]; linarith
  have hseries := tsum_coeff_five_four_div_succ_eq_series ha
    (ascPochhammer_eval_ne_zero_of_re_pos hb4 4)
    (fun m ↦ by simpa using sub_natCast_add_natCast_ne_zero (k := 4) (by simpa using hc4) m) hcab1
  have hcj := seriesFiveFour_one_eq_coffeyJohnston_lim (a := a - 1) (b := b - 4) (c := c - 4)
    hb4 (by rw [show (c - 4) - (b - 4) = c - b by ring]; exact hcb)
    (by rw [show (c - 4) - (a - 1) - (b - 4) = c - a - b + 1 by ring]; exact hcab1)
    (by rw [show (c - 4) - 2 * (a - 1) - (b - 4) = c - 2 * a - b + 2 by ring]
        simp only [add_re, sub_re, mul_re, re_ofNat, im_ofNat] at hc2ab ⊢
        linarith)
  rw [hseries, hcj, mul_sub, mul_one, ← mul_assoc,
    coffeyJohnstonPrefactor_shift_neg_one ha hb hcb hcab]

/-- Real-parameter conditional Section 3 moment identity `(4)` on `-3 < c - 2 * a - b`. -/
theorem tsum_coeff_five_four_div_succ_real_lim {a b c : ℝ} (ha : a ≠ 1) (hb : 4 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) (hc2ab : -3 < c - 2 * a - b) :
    (∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n / ((n : ℝ) + 1)) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
        ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
          ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1))) := by
  have hsum : Summable (fun n : ℕ ↦
      ((Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n / ((n : ℝ) + 1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_coeff_five_four_div_succ_real (by linarith) (by linarith))
  have heq' : (∑' n : ℕ,
      ((Hypergeometric.generalizedCoeff ![a, b / 4, (b + 1) / 4, (b + 2) / 4, (b + 3) / 4]
        ![c / 4, (c + 1) / 4, (c + 2) / 4, (c + 3) / 4] (1 : ℝ) n / ((n : ℝ) + 1) : ℝ) : ℂ)) =
      coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) *
        (((c : ℂ) - (a : ℂ) - (b : ℂ)) / ((a : ℂ) - 1)) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, coffeyJohnstonTermCut ((a : ℂ) - 1) ((b : ℂ) - 4)
              ((c : ℂ) - 4) n) -
        (((c : ℂ) - 4) * ((c : ℂ) - 3) * ((c : ℂ) - 2) * ((c : ℂ) - 1)) /
          (((a : ℂ) - 1) * (((b : ℂ) - 4) * ((b : ℂ) - 3) * ((b : ℂ) - 2) * ((b : ℂ) - 1))) := by
    simp_rw [ofReal_div, ofReal_add, ofReal_natCast, ofReal_one, ofReal_generalizedCoeff_five_four]
    exact tsum_coeff_five_four_div_succ_lim (by exact_mod_cast ha) (by simpa using hb)
      (by simpa [sub_re] using hcb) (by simpa [sub_re] using hcab)
      (re_sub_two_mul_ofReal hc2ab)
  have hre_s := coffeyJohnston_lim_offset_re_eq (a := a) (b := b) (c := c) (da := -1) (db := -4)
    (dc := -4) (by linarith) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_neg, ofReal_one, ofReal_ofNat, ← sub_eq_add_neg] at hre_s
  rw [real_tsum_of_complex hsum heq', sub_re, mul_re,
    show (((c : ℂ) - (a : ℂ) - (b : ℂ)) / ((a : ℂ) - 1)) =
      (((c - a - b) / (a - 1) : ℝ) : ℂ) by push_cast; rfl]
  have him : ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) *
      (((c - a - b) / (a - 1) : ℝ) : ℂ))).im = 0 := by
    rw [mul_comm, Complex.im_ofReal_mul, coffeyJohnstonPrefactor_im_eq_zero, mul_zero]
  rw [him, zero_mul, sub_zero, mul_re, coffeyJohnstonPrefactor_im_eq_zero, ofReal_im, mul_zero,
    sub_zero, ofReal_re, hre_s,
    show (((c : ℂ) - 4) * ((c : ℂ) - 3) * ((c : ℂ) - 2) * ((c : ℂ) - 1)) /
        (((a : ℂ) - 1) * (((b : ℂ) - 4) * ((b : ℂ) - 3) * ((b : ℂ) - 2) * ((b : ℂ) - 1))) =
      (((c - 4) * (c - 3) * (c - 2) * (c - 1) /
        ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1))) : ℝ) : ℂ) by push_cast; rfl,
    ofReal_re]

/-- Real Pochhammer-ratio specialization of `tsum_coeff_five_four_div_succ_real_lim`. -/
theorem tsum_pochhammer_five_four_div_succ_real_lim {a b c : ℝ} (ha : a ≠ 1) (hb : 4 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) (hc2ab : -3 < c - 2 * a - b) :
    (∑' n : ℕ,
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (4 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (4 * n)).eval c)) / ((n : ℝ) + 1)) =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re * ((c - a - b) / (a - 1)) *
        Filter.limUnder atTop
          (fun N : ℕ ↦
            ∑ n ∈ Finset.range N,
              (coffeyJohnstonTermCut ((a : ℂ) - 1) ((b : ℂ) - 4) ((c : ℂ) - 4) n).re) -
        ((c - 4) * (c - 3) * (c - 2) * (c - 1)) /
          ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1))) := by
  simpa only [Hypergeometric.generalizedCoeff_five_four_mul_four, one_pow, mul_one] using
    tsum_coeff_five_four_div_succ_real_lim ha hb hcb hcab hc2ab

end Papers.arxiv_2308_04165

end
