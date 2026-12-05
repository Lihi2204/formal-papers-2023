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

public import Papers.arxiv_2308_04165.MomentHelpers

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Section 2 Moment Identities (`lem3eqn1`) for `arxiv-2308.04165`

Repaired Section 2 moment lemma (`lem3eqn1`, parts `(1)–(4)`) for the cubic `₄F₃(1)`
hypergeometric coefficients, formulated using convergent `seriesFourThree` shifts,
`eulerIntegral4F3`, and real-parameter Pochhammer specializations.

## Main declarations

* `summable_succ_mul_coeff_four_three_real`, `summable_succ_sq_mul_coeff_four_three_real`,
  `summable_succ_cube_mul_coeff_four_three_real`, `summable_coeff_four_three_div_succ_real`.
* `tsum_natCast_mul_coeff_four_three_eq_series`,
  `tsum_falling_two_mul_coeff_four_three_eq_series`,
  `tsum_falling_three_mul_coeff_four_three_eq_series`.
* `tsum_succ_mul_coeff_four_three_eq_series`, `tsum_succ_mul_coeff_four_three`,
  `tsum_succ_mul_coeff_four_three_real`, `tsum_succ_mul_pochhammer_four_three_real`.
* `tsum_succ_sq_mul_coeff_four_three_eq_series`, `tsum_succ_sq_mul_coeff_four_three`,
  `tsum_succ_sq_mul_coeff_four_three_real`, `tsum_succ_sq_mul_pochhammer_four_three_real`.
* `tsum_succ_cube_mul_coeff_four_three_eq_series`, `tsum_succ_cube_mul_coeff_four_three`,
  `tsum_succ_cube_mul_coeff_four_three_real`, `tsum_succ_cube_mul_pochhammer_four_three_real`.
* `tsum_coeff_four_three_div_succ_eq_series`, `tsum_coeff_four_three_div_succ`,
  `tsum_coeff_four_three_div_succ_real`, `tsum_pochhammer_four_three_div_succ_real`.

## Source correspondence

* `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`), Section 2.2
  (`L369-L417`, `\label{lem3eqn1}`): parts `(1)–(4)` using `seriesFourThree` and
  `eulerIntegral4F3` in place of divergent non-terminating Driver–Johnston series, and explicit
  `c > 3`, `b > 3` hypotheses in part `(4)`.

## Formalization notes

See `Papers/arxiv-2308.04165/README.md#formalization-notes` for compiled statement discrepancies on
`lem3eqn1`.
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

/-- Real weighted summability of `((n : ℝ) + 1) * c_n` for the cubic `₄F₃(1)` series. -/
theorem summable_succ_mul_coeff_four_three_real {a b c : ℝ} (hc : 0 < c)
    (hcab : 1 < c - a - b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) *
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n) := by
  simpa using summable_int_pow_mul_of_rpow 1
    (Complex.summable_norm_rpow_mul_generalizedCoeff_four_three_one_real hc
      (by push_cast; linarith))

/-- Real weighted summability of `((n : ℝ) + 1) ^ 2 * c_n` for the cubic `₄F₃(1)` series. -/
theorem summable_succ_sq_mul_coeff_four_three_real {a b c : ℝ} (hc : 0 < c)
    (hcab : 2 < c - a - b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 *
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n) := by
  simpa using summable_int_pow_mul_of_rpow 2
    (Complex.summable_norm_rpow_mul_generalizedCoeff_four_three_one_real hc
      (by push_cast; linarith))

/-- Real weighted summability of `((n : ℝ) + 1) ^ 3 * c_n` for the cubic `₄F₃(1)` series. -/
theorem summable_succ_cube_mul_coeff_four_three_real {a b c : ℝ} (hc : 0 < c)
    (hcab : 3 < c - a - b) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 3 *
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n) := by
  simpa using summable_int_pow_mul_of_rpow 3
    (Complex.summable_norm_rpow_mul_generalizedCoeff_four_three_one_real hc
      (by push_cast; linarith))

/-- Real weighted summability of `c_n / ((n : ℝ) + 1)` for the cubic `₄F₃(1)` series. -/
theorem summable_coeff_four_three_div_succ_real {a b c : ℝ} (hc : 0 < c)
    (hcab : 0 < c - a - b + 1) :
    Summable (fun n : ℕ ↦
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n / ((n : ℝ) + 1)) := by
  simpa [div_eq_mul_inv, mul_comm] using summable_int_pow_mul_of_rpow (-1)
    (Complex.summable_norm_rpow_mul_generalizedCoeff_four_three_one_real hc
      (by push_cast; linarith))

private lemma four_three_falling_moments {a b c : ℂ} (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) :
    (1 < (c - a - b).re →
      Summable (fun n : ℕ ↦ (n : ℂ) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
        (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          seriesFourThree (a + 1) (b + 3) (c + 3) 1) ∧
    (2 < (c - a - b).re →
      Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
        (a * (a + 1) * (ascPochhammer ℂ 6).eval b / (ascPochhammer ℂ 6).eval c) *
          seriesFourThree (a + 2) (b + 6) (c + 6) 1) ∧
    (3 < (c - a - b).re →
      Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
        ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 9).eval b /
            (ascPochhammer ℂ 9).eval c) *
          seriesFourThree (a + 3) (b + 9) (c + 9) 1) := by
  have h1 : ∀ {a' b' c' : ℂ}, (∀ m : ℕ, c' + (m : ℂ) ≠ 0) → 1 < (c' - a' - b').re →
      Summable (fun n : ℕ ↦ (n : ℂ) *
        Hypergeometric.generalizedCoeff ![a', b' / 3, (b' + 1) / 3, (b' + 2) / 3]
          ![c' / 3, (c' + 1) / 3, (c' + 2) / 3] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) *
        Hypergeometric.generalizedCoeff ![a', b' / 3, (b' + 1) / 3, (b' + 2) / 3]
          ![c' / 3, (c' + 1) / 3, (c' + 2) / 3] 1 n) =
        (a' * b' * (b' + 1) * (b' + 2) / (c' * (c' + 1) * (c' + 2))) *
          seriesFourThree (a' + 1) (b' + 3) (c' + 3) 1 := by
    intro a' b' c' hc' hre'
    have hs := Complex.summable_generalizedCoeff_four_three_one
      (a := a' + 1) (b := b' + 3) (c := c' + 3)
      (fun m ↦ by convert hc' (3 + m) using 1; push_cast; ring)
      (by simp only [sub_re, add_re, one_re, re_ofNat] at hre' ⊢; linarith)
    have hshift : ∀ n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff ![a', b' / 3, (b' + 1) / 3, (b' + 2) / 3]
          ![c' / 3, (c' + 1) / 3, (c' + 2) / 3] 1 (n + 1) =
        (a' * b' * (b' + 1) * (b' + 2) / (c' * (c' + 1) * (c' + 2))) *
          Hypergeometric.generalizedCoeff
            ![a' + 1, (b' + 3) / 3, (b' + 3 + 1) / 3, (b' + 3 + 2) / 3]
            ![(c' + 3) / 3, (c' + 3 + 1) / 3, (c' + 3 + 2) / 3] 1 n := fun n ↦ by
      rw [Hypergeometric.succ_mul_generalizedCoeff_four_three, mul_one]
    simpa only [← seriesFourThree_one_eq_tsum_generalizedCoeff] using
      summable_natCast_mul_of_succ_mul hshift hs
  have h2 : ∀ {a' b' c' : ℂ}, (∀ m : ℕ, c' + (m : ℂ) ≠ 0) → 2 < (c' - a' - b').re →
      Summable (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff ![a', b' / 3, (b' + 1) / 3, (b' + 2) / 3]
          ![c' / 3, (c' + 1) / 3, (c' + 2) / 3] 1 n) ∧
      (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff ![a', b' / 3, (b' + 1) / 3, (b' + 2) / 3]
          ![c' / 3, (c' + 1) / 3, (c' + 2) / 3] 1 n) =
        (a' * (a' + 1) * (ascPochhammer ℂ 6).eval b' / (ascPochhammer ℂ 6).eval c') *
          seriesFourThree (a' + 2) (b' + 6) (c' + 6) 1 := by
    intro a' b' c' hc' hre'
    have hprev := h1 (a' := a' + 1) (b' := b' + 3) (c' := c' + 3)
      (fun m ↦ by convert hc' (3 + m) using 1; push_cast; ring)
      (by simp only [sub_re, add_re, one_re, re_ofNat] at hre' ⊢; linarith)
    have hshift : ∀ n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff ![a', b' / 3, (b' + 1) / 3, (b' + 2) / 3]
          ![c' / 3, (c' + 1) / 3, (c' + 2) / 3] 1 (n + 1) =
        (a' * b' * (b' + 1) * (b' + 2) / (c' * (c' + 1) * (c' + 2))) *
          Hypergeometric.generalizedCoeff
            ![a' + 1, (b' + 3) / 3, (b' + 3 + 1) / 3, (b' + 3 + 2) / 3]
            ![(c' + 3) / 3, (c' + 3 + 1) / 3, (c' + 3 + 2) / 3] 1 n := fun n ↦ by
      rw [Hypergeometric.succ_mul_generalizedCoeff_four_three, mul_one]
    obtain ⟨hs, hsum⟩ := summable_falling_two_of_succ_mul hshift hprev.1
    refine ⟨hs, ?_⟩
    rw [hsum, hprev.2, show (6 : ℕ) = 3 + 3 by norm_num,
      Hypergeometric.ascPochhammer_eval_add 3 3 b',
      Hypergeometric.ascPochhammer_eval_add 3 3 c', ascPochhammer_eval_three,
      ascPochhammer_eval_three, ascPochhammer_eval_three, ascPochhammer_eval_three]
    push_cast
    rw [show (a' + 1) + 1 = a' + 2 by ring, show (b' + 3) + 3 = b' + 6 by ring,
      show (c' + 3) + 3 = c' + 6 by ring]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine ⟨h1 hc, h2 hc, fun hre3 ↦ ?_⟩
  have hprev := h2 (a' := a + 1) (b' := b + 3) (c' := c + 3)
    (fun m ↦ by convert hc (3 + m) using 1; push_cast; ring)
    (by simp only [sub_re, add_re, one_re, re_ofNat] at hre3 ⊢; linarith)
  have hshift : ∀ n : ℕ, ((n : ℂ) + 1) *
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 (n + 1) =
      (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
        Hypergeometric.generalizedCoeff
          ![a + 1, (b + 3) / 3, (b + 3 + 1) / 3, (b + 3 + 2) / 3]
          ![(c + 3) / 3, (c + 3 + 1) / 3, (c + 3 + 2) / 3] 1 n := fun n ↦ by
    rw [Hypergeometric.succ_mul_generalizedCoeff_four_three, mul_one]
  obtain ⟨hs, hsum⟩ := summable_falling_three_of_succ_mul hshift hprev.1
  refine ⟨hs, ?_⟩
  rw [hsum, hprev.2, show (9 : ℕ) = 3 + 6 by norm_num,
    Hypergeometric.ascPochhammer_eval_add 3 6 b,
    Hypergeometric.ascPochhammer_eval_add 3 6 c, ascPochhammer_eval_three a,
    ascPochhammer_eval_three b, ascPochhammer_eval_three c]
  push_cast
  rw [show (a + 1) + 2 = a + 3 by ring, show (b + 3) + 6 = b + 9 by ring,
    show (c + 3) + 6 = c + 9 by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- First falling-factorial moment identity for `seriesFourThree` coefficients at `z = 1`. -/
theorem tsum_natCast_mul_coeff_four_three_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 1 < (c - a - b).re) :
    (∑' n : ℕ, (n : ℂ) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
        seriesFourThree (a + 1) (b + 3) (c + 3) 1 :=
  ((four_three_falling_moments hc).1 hcab).2

/-- Second falling-factorial moment identity for `seriesFourThree` coefficients at `z = 1`. -/
theorem tsum_falling_two_mul_coeff_four_three_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 2 < (c - a - b).re) :
    (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      (a * (a + 1) * (ascPochhammer ℂ 6).eval b / (ascPochhammer ℂ 6).eval c) *
        seriesFourThree (a + 2) (b + 6) (c + 6) 1 :=
  ((four_three_falling_moments hc).2.1 hcab).2

/-- Third falling-factorial moment identity for `seriesFourThree` coefficients at `z = 1`. -/
theorem tsum_falling_three_mul_coeff_four_three_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 3 < (c - a - b).re) :
    (∑' n : ℕ, (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 9).eval b /
          (ascPochhammer ℂ 9).eval c) *
        seriesFourThree (a + 3) (b + 9) (c + 9) 1 :=
  ((four_three_falling_moments hc).2.2 hcab).2

/-- Repaired Section 2 moment identity `(1)` in shifted `seriesFourThree` form. -/
theorem tsum_succ_mul_coeff_four_three_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 1 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
        seriesFourThree (a + 1) (b + 3) (c + 3) 1 + seriesFourThree a b c 1 := by
  have h0 := Complex.summable_generalizedCoeff_four_three_one hc (by linarith)
  obtain ⟨h1, hm1⟩ := (four_three_falling_moments hc).1 hcab
  rw [tsum_succ_mul_of_moments h0 h1, hm1, ← seriesFourThree_one_eq_tsum_generalizedCoeff a b c]

/-- Repaired Section 2 moment identity `(1)` in `eulerIntegral4F3` form. -/
theorem tsum_succ_mul_coeff_four_three {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 1 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
        eulerIntegral4F3 (a + 1) (b + 3) (c + 3) + eulerIntegral4F3 a b c := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  rw [tsum_succ_mul_coeff_four_three_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    seriesFourThree_one_eq_eulerIntegral4F3 hb hcb (by linarith),
    seriesFourThree_one_eq_eulerIntegral4F3
      (by simp only [add_re, re_ofNat]; linarith)
      (by rw [add_sub_add_right_eq_sub]; exact hcb)
      (by simp only [add_re, sub_re, one_re, re_ofNat] at hcab ⊢; linarith)]

/-- Real-parameter Section 2 moment identity `(1)` in `eulerIntegral4F3` form. -/
theorem tsum_succ_mul_coeff_four_three_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 1 < c - a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n) =
      (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
        (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re +
        (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) * Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_mul_coeff_four_three_real (by linarith) hcab)
  have heq : (∑' n : ℕ, ((((n : ℝ) + 1) *
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n : ℝ) : ℂ)) =
      ((a : ℂ) * (b : ℂ) * ((b : ℂ) + 1) * ((b : ℂ) + 2) /
          ((c : ℂ) * ((c : ℂ) + 1) * ((c : ℂ) + 2))) *
        eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3) +
        eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ) := by
    simp_rw [ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_generalizedCoeff_four_three]
    exact tsum_succ_mul_coeff_four_three (by simpa using hb) (by simpa [sub_re] using hcb)
      (by simpa [sub_re] using hcab)
  rw [real_tsum_of_complex hsum heq, add_re,
    show ((a : ℂ) * (b : ℂ) * ((b : ℂ) + 1) * ((b : ℂ) + 2) /
        ((c : ℂ) * ((c : ℂ) + 1) * ((c : ℂ) + 2))) =
      ((a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

/-- Real Pochhammer-ratio specialization of `tsum_succ_mul_coeff_four_three_real`. -/
theorem tsum_succ_mul_pochhammer_four_three_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 1 < c - a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (3 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (3 * n)).eval c))) =
      (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
        (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re +
        (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  simpa only [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one] using
    tsum_succ_mul_coeff_four_three_real hb hcb hcab

/-- Repaired Section 2 moment identity `(2)` in shifted `seriesFourThree` form. -/
theorem tsum_succ_sq_mul_coeff_four_three_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 2 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      (a * (a + 1) * (ascPochhammer ℂ 6).eval b / (ascPochhammer ℂ 6).eval c) *
        seriesFourThree (a + 2) (b + 6) (c + 6) 1 +
        3 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          seriesFourThree (a + 1) (b + 3) (c + 3) 1 +
        seriesFourThree a b c 1 := by
  have h0 := Complex.summable_generalizedCoeff_four_three_one hc (by linarith)
  obtain ⟨h1, hm1⟩ := (four_three_falling_moments hc).1 (by linarith)
  obtain ⟨h2, hm2⟩ := (four_three_falling_moments hc).2.1 hcab
  rw [tsum_succ_sq_mul_of_moments h0 h1 h2, hm2, hm1,
    ← seriesFourThree_one_eq_tsum_generalizedCoeff a b c]
  ring

/-- Repaired Section 2 moment identity `(2)` in `eulerIntegral4F3` form. -/
theorem tsum_succ_sq_mul_coeff_four_three {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 2 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      (a * (a + 1) * (ascPochhammer ℂ 6).eval b / (ascPochhammer ℂ 6).eval c) *
        eulerIntegral4F3 (a + 2) (b + 6) (c + 6) +
        3 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          eulerIntegral4F3 (a + 1) (b + 3) (c + 3) +
        eulerIntegral4F3 a b c := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  rw [tsum_succ_sq_mul_coeff_four_three_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    seriesFourThree_one_eq_eulerIntegral4F3 hb hcb (by linarith),
    seriesFourThree_one_eq_eulerIntegral4F3
      (by simp only [add_re, re_ofNat]; linarith)
      (by rw [add_sub_add_right_eq_sub]; exact hcb)
      (by simp only [add_re, sub_re, re_ofNat] at hcab ⊢; linarith),
    seriesFourThree_one_eq_eulerIntegral4F3
      (by simp only [add_re, re_ofNat]; linarith)
      (by rw [add_sub_add_right_eq_sub]; exact hcb)
      (by simp only [add_re, sub_re, one_re, re_ofNat] at hcab ⊢; linarith)]

/-- Real-parameter Section 2 moment identity `(2)` in `eulerIntegral4F3` form. -/
theorem tsum_succ_sq_mul_coeff_four_three_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 2 < c - a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n) =
      (a * (a + 1) * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
        (eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6)).re +
        3 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re +
        (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ 2 * Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_sq_mul_coeff_four_three_real (by linarith) hcab)
  have heq : (∑' n : ℕ, ((((n : ℝ) + 1) ^ 2 *
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n : ℝ) : ℂ)) =
      ((a : ℂ) * ((a : ℂ) + 1) * (ascPochhammer ℂ 6).eval (b : ℂ) /
          (ascPochhammer ℂ 6).eval (c : ℂ)) *
        eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6) +
        3 * ((a : ℂ) * (b : ℂ) * ((b : ℂ) + 1) * ((b : ℂ) + 2) /
            ((c : ℂ) * ((c : ℂ) + 1) * ((c : ℂ) + 2))) *
          eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3) +
        eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ) := by
    simp_rw [ofReal_mul, ofReal_pow, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_generalizedCoeff_four_three]
    exact tsum_succ_sq_mul_coeff_four_three (by simpa using hb) (by simpa [sub_re] using hcb)
      (by simpa [sub_re] using hcab)
  rw [real_tsum_of_complex hsum heq, add_re, add_re,
    show ((a : ℂ) * ((a : ℂ) + 1) * (ascPochhammer ℂ 6).eval (b : ℂ) /
        (ascPochhammer ℂ 6).eval (c : ℂ)) =
      ((a * (a + 1) * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c : ℝ) : ℂ) by
        rw [← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval]; push_cast; rfl,
    show 3 * ((a : ℂ) * (b : ℂ) * ((b : ℂ) + 1) * ((b : ℂ) + 2) /
        ((c : ℂ) * ((c : ℂ) + 1) * ((c : ℂ) + 2))) =
      ((3 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) : ℝ) : ℂ) by
        push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- Real Pochhammer-ratio specialization of `tsum_succ_sq_mul_coeff_four_three_real`. -/
theorem tsum_succ_sq_mul_pochhammer_four_three_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 2 < c - a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (3 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (3 * n)).eval c))) =
      (a * (a + 1) * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
        (eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6)).re +
        3 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re +
        (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  simpa only [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one] using
    tsum_succ_sq_mul_coeff_four_three_real hb hcb hcab

/-- Repaired Section 2 moment identity `(3)` in shifted `seriesFourThree` form. -/
theorem tsum_succ_cube_mul_coeff_four_three_eq_series {a b c : ℂ}
    (hc : ∀ m : ℕ, c + (m : ℂ) ≠ 0) (hcab : 3 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 9).eval b /
          (ascPochhammer ℂ 9).eval c) * seriesFourThree (a + 3) (b + 9) (c + 9) 1 +
        6 * (a * (a + 1) * (ascPochhammer ℂ 6).eval b / (ascPochhammer ℂ 6).eval c) *
          seriesFourThree (a + 2) (b + 6) (c + 6) 1 +
        7 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          seriesFourThree (a + 1) (b + 3) (c + 3) 1 +
        seriesFourThree a b c 1 := by
  have h0 := Complex.summable_generalizedCoeff_four_three_one hc (by linarith)
  obtain ⟨h1, hm1⟩ := (four_three_falling_moments hc).1 (by linarith)
  obtain ⟨h2, hm2⟩ := (four_three_falling_moments hc).2.1 (by linarith)
  obtain ⟨h3, hm3⟩ := (four_three_falling_moments hc).2.2 hcab
  rw [tsum_succ_cube_mul_of_moments h0 h1 h2 h3, hm3, hm2, hm1,
    ← seriesFourThree_one_eq_tsum_generalizedCoeff a b c]
  ring

/-- Repaired Section 2 moment identity `(3)` in `eulerIntegral4F3` form. -/
theorem tsum_succ_cube_mul_coeff_four_three {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 3 < (c - a - b).re) :
    (∑' n : ℕ, ((n : ℂ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n) =
      ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 9).eval b /
          (ascPochhammer ℂ 9).eval c) * eulerIntegral4F3 (a + 3) (b + 9) (c + 9) +
        6 * (a * (a + 1) * (ascPochhammer ℂ 6).eval b / (ascPochhammer ℂ 6).eval c) *
          eulerIntegral4F3 (a + 2) (b + 6) (c + 6) +
        7 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          eulerIntegral4F3 (a + 1) (b + 3) (c + 3) +
        eulerIntegral4F3 a b c := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  rw [tsum_succ_cube_mul_coeff_four_three_eq_series (add_natCast_ne_zero_of_re_pos hc_re) hcab,
    seriesFourThree_one_eq_eulerIntegral4F3 hb hcb (by linarith),
    seriesFourThree_one_eq_eulerIntegral4F3
      (by simp only [add_re, re_ofNat]; linarith)
      (by rw [add_sub_add_right_eq_sub]; exact hcb)
      (by simp only [add_re, sub_re, re_ofNat] at hcab ⊢; linarith),
    seriesFourThree_one_eq_eulerIntegral4F3
      (by simp only [add_re, re_ofNat]; linarith)
      (by rw [add_sub_add_right_eq_sub]; exact hcb)
      (by simp only [add_re, sub_re, re_ofNat] at hcab ⊢; linarith),
    seriesFourThree_one_eq_eulerIntegral4F3
      (by simp only [add_re, re_ofNat]; linarith)
      (by rw [add_sub_add_right_eq_sub]; exact hcb)
      (by simp only [add_re, sub_re, one_re, re_ofNat] at hcab ⊢; linarith)]

/-- Real-parameter Section 2 moment identity `(3)` in `eulerIntegral4F3` form. -/
theorem tsum_succ_cube_mul_coeff_four_three_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 3 < c - a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 *
        Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n) =
      ((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 9).eval b /
          (ascPochhammer ℝ 9).eval c) *
        (eulerIntegral4F3 ((a : ℂ) + 3) ((b : ℂ) + 9) ((c : ℂ) + 9)).re +
        6 * (a * (a + 1) * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
          (eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6)).re +
        7 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re +
        (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hsum : Summable (fun n : ℕ ↦
      ((((n : ℝ) + 1) ^ 3 * Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_succ_cube_mul_coeff_four_three_real (by linarith) hcab)
  have heq : (∑' n : ℕ, ((((n : ℝ) + 1) ^ 3 *
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n : ℝ) : ℂ)) =
      ((ascPochhammer ℂ 3).eval (a : ℂ) * (ascPochhammer ℂ 9).eval (b : ℂ) /
          (ascPochhammer ℂ 9).eval (c : ℂ)) *
        eulerIntegral4F3 ((a : ℂ) + 3) ((b : ℂ) + 9) ((c : ℂ) + 9) +
        6 * ((a : ℂ) * ((a : ℂ) + 1) * (ascPochhammer ℂ 6).eval (b : ℂ) /
            (ascPochhammer ℂ 6).eval (c : ℂ)) *
          eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6) +
        7 * ((a : ℂ) * (b : ℂ) * ((b : ℂ) + 1) * ((b : ℂ) + 2) /
            ((c : ℂ) * ((c : ℂ) + 1) * ((c : ℂ) + 2))) *
          eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3) +
        eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ) := by
    simp_rw [ofReal_mul, ofReal_pow, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_generalizedCoeff_four_three]
    exact tsum_succ_cube_mul_coeff_four_three (by simpa using hb) (by simpa [sub_re] using hcb)
      (by simpa [sub_re] using hcab)
  rw [real_tsum_of_complex hsum heq, add_re, add_re, add_re,
    show ((ascPochhammer ℂ 3).eval (a : ℂ) * (ascPochhammer ℂ 9).eval (b : ℂ) /
        (ascPochhammer ℂ 9).eval (c : ℂ)) =
      (((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 9).eval b /
        (ascPochhammer ℝ 9).eval c : ℝ) : ℂ) by
        rw [← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval,
          ← ofReal_ascPochhammer_eval]; push_cast; rfl,
    show 6 * ((a : ℂ) * ((a : ℂ) + 1) * (ascPochhammer ℂ 6).eval (b : ℂ) /
        (ascPochhammer ℂ 6).eval (c : ℂ)) =
      ((6 * (a * (a + 1) * (ascPochhammer ℝ 6).eval b /
        (ascPochhammer ℝ 6).eval c) : ℝ) : ℂ) by
        rw [← ofReal_ascPochhammer_eval, ← ofReal_ascPochhammer_eval]; push_cast; rfl,
    show 7 * ((a : ℂ) * (b : ℂ) * ((b : ℂ) + 1) * ((b : ℂ) + 2) /
        ((c : ℂ) * ((c : ℂ) + 1) * ((c : ℂ) + 2))) =
      ((7 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) : ℝ) : ℂ) by
        push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- Real Pochhammer-ratio specialization of `tsum_succ_cube_mul_coeff_four_three_real`. -/
theorem tsum_succ_cube_mul_pochhammer_four_three_real {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 3 < c - a - b) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ 3 *
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (3 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (3 * n)).eval c))) =
      ((ascPochhammer ℝ 3).eval a * (ascPochhammer ℝ 9).eval b /
          (ascPochhammer ℝ 9).eval c) *
        (eulerIntegral4F3 ((a : ℂ) + 3) ((b : ℂ) + 9) ((c : ℂ) + 9)).re +
        6 * (a * (a + 1) * (ascPochhammer ℝ 6).eval b / (ascPochhammer ℝ 6).eval c) *
          (eulerIntegral4F3 ((a : ℂ) + 2) ((b : ℂ) + 6) ((c : ℂ) + 6)).re +
        7 * (a * b * (b + 1) * (b + 2) / (c * (c + 1) * (c + 2))) *
          (eulerIntegral4F3 ((a : ℂ) + 1) ((b : ℂ) + 3) ((c : ℂ) + 3)).re +
        (eulerIntegral4F3 (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  simpa only [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one] using
    tsum_succ_cube_mul_coeff_four_three_real hb hcb hcab

/-- Repaired Section 2 moment identity `(4)` in shifted `seriesFourThree` form. -/
theorem tsum_coeff_four_three_div_succ_eq_series {a b c : ℂ} (ha : a ≠ 1)
    (hb : (ascPochhammer ℂ 3).eval (b - 3) ≠ 0) (hc : ∀ m : ℕ, c - 3 + (m : ℂ) ≠ 0)
    (hcab : 0 < (c - a - b + 1).re) :
    (∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n / ((n : ℂ) + 1)) =
      ((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
        (seriesFourThree (a - 1) (b - 3) (c - 3) 1 - 1) := by
  have hc_poch : (ascPochhammer ℂ 3).eval (c - 3) ≠ 0 := by
    rw [ascPochhammer_eval_three]
    have hc0 : c - 3 ≠ 0 := by simpa using hc 0
    have hc1 : c - 3 + 1 ≠ 0 := by simpa using hc 1
    have hc2 : c - 3 + 2 ≠ 0 := by simpa using hc 2
    exact mul_ne_zero (mul_ne_zero hc0 hc1) hc2
  have hs := Complex.summable_generalizedCoeff_four_three_one (a := a - 1) (b := b - 3)
    (c := c - 3) hc (by
      rw [show (c - 3) - (a - 1) - (b - 3) = c - a - b + 1 by ring]; exact hcab)
  have hdiv : ∀ n : ℕ,
      Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
          ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n / ((n : ℂ) + 1) =
        ((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
          Hypergeometric.generalizedCoeff
            ![a - 1, (b - 3) / 3, (b - 3 + 1) / 3, (b - 3 + 2) / 3]
            ![(c - 3) / 3, (c - 3 + 1) / 3, (c - 3 + 2) / 3] 1 (n + 1) := fun n ↦
    Hypergeometric.generalizedCoeff_four_three_div_succ (sub_ne_zero.mpr ha) hb hc_poch n
  have h0 : Hypergeometric.generalizedCoeff
      ![a - 1, (b - 3) / 3, (b - 3 + 1) / 3, (b - 3 + 2) / 3]
      ![(c - 3) / 3, (c - 3 + 1) / 3, (c - 3 + 2) / 3] 1 0 = 1 :=
    Hypergeometric.generalizedCoeff_zero _ _ _
  simpa only [← seriesFourThree_one_eq_tsum_generalizedCoeff] using
    (summable_div_succ_of_div_succ hdiv hs h0).2

/-- Repaired Section 2 moment identity `(4)` in `eulerIntegral4F3` form. -/
theorem tsum_coeff_four_three_div_succ {a b c : ℂ} (ha : a ≠ 1) (hb : 3 < b.re)
    (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b + 1).re) :
    (∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] 1 n / ((n : ℂ) + 1)) =
      ((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
        (eulerIntegral4F3 (a - 1) (b - 3) (c - 3) - 1) := by
  have hb3 : 0 < (b - 3).re := by simp only [sub_re, re_ofNat]; linarith
  have hc3 : 3 < c.re := by linarith [sub_re c b]
  rw [tsum_coeff_four_three_div_succ_eq_series ha (ascPochhammer_eval_ne_zero_of_re_pos hb3 3)
      (fun m ↦ by simpa using sub_natCast_add_natCast_ne_zero (k := 3) (by simpa using hc3) m)
      hcab,
    seriesFourThree_one_eq_eulerIntegral4F3 hb3
      (by rw [show (c - 3) - (b - 3) = c - b by ring]; exact hcb)
      (by rw [show (c - 3) - (a - 1) - (b - 3) = c - a - b + 1 by ring]; exact hcab)]

/-- Real-parameter Section 2 moment identity `(4)` in `eulerIntegral4F3` form. -/
theorem tsum_coeff_four_three_div_succ_real {a b c : ℝ} (ha : a ≠ 1) (hb : 3 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b + 1) :
    (∑' n : ℕ, Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n / ((n : ℝ) + 1)) =
      ((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
        ((eulerIntegral4F3 ((a : ℂ) - 1) ((b : ℂ) - 3) ((c : ℂ) - 3)).re - 1) := by
  have hsum : Summable (fun n : ℕ ↦
      ((Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n / ((n : ℝ) + 1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (summable_coeff_four_three_div_succ_real (by linarith) hcab)
  have heq : (∑' n : ℕ, ((Hypergeometric.generalizedCoeff ![a, b / 3, (b + 1) / 3, (b + 2) / 3]
        ![c / 3, (c + 1) / 3, (c + 2) / 3] (1 : ℝ) n / ((n : ℝ) + 1) : ℝ) : ℂ)) =
      (((c : ℂ) - 3) * ((c : ℂ) - 2) * ((c : ℂ) - 1) /
          (((a : ℂ) - 1) * (((b : ℂ) - 3) * ((b : ℂ) - 2) * ((b : ℂ) - 1)))) *
        (eulerIntegral4F3 ((a : ℂ) - 1) ((b : ℂ) - 3) ((c : ℂ) - 3) - 1) := by
    simp_rw [ofReal_div, ofReal_add, ofReal_natCast, ofReal_one,
      ofReal_generalizedCoeff_four_three]
    exact tsum_coeff_four_three_div_succ (by exact_mod_cast ha)
      (by simpa using hb) (by simpa [sub_re] using hcb)
      (by simpa [add_re, sub_re, one_re] using hcab)
  rw [real_tsum_of_complex hsum heq,
    show (((c : ℂ) - 3) * ((c : ℂ) - 2) * ((c : ℂ) - 1) /
        (((a : ℂ) - 1) * (((b : ℂ) - 3) * ((b : ℂ) - 2) * ((b : ℂ) - 1)))) =
      (((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1))) : ℝ) : ℂ) by
        push_cast; rfl,
    Complex.re_ofReal_mul, sub_re, one_re]

/-- Real Pochhammer-ratio specialization of `tsum_coeff_four_three_div_succ_real`. -/
theorem tsum_pochhammer_four_three_div_succ_real {a b c : ℝ} (ha : a ≠ 1) (hb : 3 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b + 1) :
    (∑' n : ℕ,
        (((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ (3 * n)).eval b) /
          ((n ! : ℝ) * (ascPochhammer ℝ (3 * n)).eval c)) / ((n : ℝ) + 1)) =
      ((c - 3) * (c - 2) * (c - 1) / ((a - 1) * ((b - 3) * (b - 2) * (b - 1)))) *
        ((eulerIntegral4F3 ((a : ℂ) - 1) ((b : ℂ) - 3) ((c : ℂ) - 3)).re - 1) := by
  simpa only [Hypergeometric.generalizedCoeff_four_three_mul_three, one_pow, mul_one] using
    tsum_coeff_four_three_div_succ_real ha hb hcb hcab

end Papers.arxiv_2308_04165

end
