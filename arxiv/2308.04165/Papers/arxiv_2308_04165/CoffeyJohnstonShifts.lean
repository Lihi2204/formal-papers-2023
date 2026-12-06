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

public import Papers.arxiv_2308_04165.CoffeyJohnstonConditional
public import Papers.arxiv_2308_04165.MomentHelpers

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Coffey–Johnston Gamma Prefactor Shifts and Real-Part Helpers for `arxiv-2308.04165`

Parameter-shift identities (`+1, +4, +4`, `+2, +8, +8`, `+3, +12, +12`, `-1, -4, -4`) for the
Coffey–Johnston Gamma prefactor, positivity and real-part extraction lemmas for real parameters,
and factored offset summation helpers (both unconditional `tsum` and conditional `Filter.limUnder`
on `-1 < Re(c - 2a - b)`) used by the Section 3 moment lemmas and inclusion theorems.

## Main declarations

* `coffeyJohnstonPrefactor_shift_one`, `coffeyJohnstonPrefactor_shift_two`,
  `coffeyJohnstonPrefactor_shift_three`, `coffeyJohnstonPrefactor_shift_neg_one`.
* `coffeyJohnstonPrefactor_im_eq_zero`, `coffeyJohnstonPrefactor_re_pos`.
* `coffeyJohnstonTerm_im_eq_zero`, `coffeyJohnston_tsum_im_eq_zero`,
  `coffeyJohnston_tsum_re_eq`, `coffeyJohnston_tsum_re_pos_of_nonneg`.
* `coffeyJohnston_tsum_offset_re_eq`, `coffeyJohnston_tsum_shift_re_eq`.
* `coffeyJohnston_lim_im_eq_zero`, `coffeyJohnston_lim_re_eq`,
  `coffeyJohnston_lim_offset_im_eq_zero`, `coffeyJohnston_lim_offset_re_eq`.

## Source correspondence

* `main.tex` (`arXiv:2308.04165v1`, `2023-08-08`), Section 3.2
  (`L856-L906`, `chp5lem3eqn1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_04165

open Complex Filter Polynomial
open scoped Nat Topology

private lemma ne_neg_natCast_of_re_pos' {w : ℂ} (hw : 0 < w.re) (k : ℕ) : w ≠ -(k : ℂ) := by
  intro h
  have hre : w.re = -(k : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma gamma_ne_zero_of_re_pos' {w : ℂ} (hw : 0 < w.re) : Gamma w ≠ 0 :=
  Gamma_ne_zero (ne_neg_natCast_of_re_pos' hw)

private lemma ascPochhammer_eval_three' {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 3).eval x = x * (x + 1) * (x + 2) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
  push_cast; rfl

private lemma ascPochhammer_eval_four' {R : Type*} [CommSemiring R] (x : R) :
    (ascPochhammer R 4).eval x = x * (x + 1) * (x + 2) * (x + 3) := by
  rw [ascPochhammer_succ_eval, ascPochhammer_eval_three']; push_cast; rfl

private lemma shift_one_pochhammer_fmt (x y z : ℂ) :
    x * y * (y + 1) * (y + 2) * (y + 3) / (z * (z + 1) * (z + 2) * (z + 3)) =
      x * (ascPochhammer ℂ 4).eval y / (ascPochhammer ℂ 4).eval z := by
  rw [ascPochhammer_eval_four', ascPochhammer_eval_four']; ring

/-- Shift identity (`+1, +4, +4`) for `coffeyJohnstonPrefactor`. -/
theorem coffeyJohnstonPrefactor_shift_one {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 1 < (c - a - b).re) :
    (a * b * (b + 1) * (b + 2) * (b + 3) / (c * (c + 1) * (c + 2) * (c + 3))) *
        coffeyJohnstonPrefactor (a + 1) (b + 4) (c + 4) =
      coffeyJohnstonPrefactor a b c * (a / (c - a - b - 1)) := by
  have hc_re : 0 < c.re := by linarith [sub_re c b]
  have hcab1_re : 0 < (c - a - b - 1).re := by simp only [sub_re, one_re] at hcab ⊢; linarith
  have hGb_ne := gamma_ne_zero_of_re_pos' hb
  have hGc_ne := gamma_ne_zero_of_re_pos' hc_re
  have hGcb_ne := gamma_ne_zero_of_re_pos' hcb
  have hb4_ne := ascPochhammer_eval_ne_zero_of_re_pos hb 4
  have hc4_ne := ascPochhammer_eval_ne_zero_of_re_pos hc_re 4
  have hcab1_ne : c - a - b - 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; rw [zero_re] at hre; linarith
  have hGb4 : Gamma (b + 4) = (ascPochhammer ℂ 4).eval b * Gamma b := by
    simpa using (div_eq_iff hGb_ne).mp
      (Complex.Gamma_add_nat_div_Gamma_eq (n := 4) b (ne_neg_natCast_of_re_pos' hb))
  have hGc4 : Gamma (c + 4) = (ascPochhammer ℂ 4).eval c * Gamma c := by
    simpa using (div_eq_iff hGc_ne).mp
      (Complex.Gamma_add_nat_div_Gamma_eq (n := 4) c (ne_neg_natCast_of_re_pos' hc_re))
  have hGcab : Gamma (c - a - b) = (c - a - b - 1) * Gamma (c - a - b - 1) := by
    conv_lhs => rw [show c - a - b = (c - a - b - 1) + 1 by ring]
    exact Gamma_add_one (c - a - b - 1) hcab1_ne
  rw [coffeyJohnstonPrefactor_eq, coffeyJohnstonPrefactor_eq,
    show (c + 4) - (a + 1) - (b + 4) = c - a - b - 1 by ring,
    show (c + 4) - (b + 4) = c - b by ring, shift_one_pochhammer_fmt, hGb4, hGc4, hGcab]
  field_simp [hGb_ne, hGc_ne, hGcb_ne, hb4_ne, hc4_ne, hcab1_ne]

/-- Shift identity (`+2, +8, +8`) for `coffeyJohnstonPrefactor`. -/
theorem coffeyJohnstonPrefactor_shift_two {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 2 < (c - a - b).re) :
    (a * (a + 1) * (ascPochhammer ℂ 8).eval b / (ascPochhammer ℂ 8).eval c) *
        coffeyJohnstonPrefactor (a + 2) (b + 8) (c + 8) =
      coffeyJohnstonPrefactor a b c * ((a * (a + 1)) / ((c - a - b - 2) * (c - a - b - 1))) := by
  have hb4 : 0 < (b + 4).re := by simp only [add_re, re_ofNat]; linarith
  have hcb4 : 0 < ((c + 4) - (b + 4)).re := by rw [add_sub_add_right_eq_sub]; exact hcb
  have hcab4 : 1 < ((c + 4) - (a + 1) - (b + 4)).re := by
    simp only [add_re, sub_re, one_re, re_ofNat] at hcab ⊢; linarith
  have h1 := coffeyJohnstonPrefactor_shift_one hb hcb (by linarith)
  have h2 := coffeyJohnstonPrefactor_shift_one hb4 hcb4 hcab4
  rw [shift_one_pochhammer_fmt] at h1
  rw [shift_one_pochhammer_fmt, show (a + 1) + 1 = a + 2 by ring,
    show (b + 4) + 4 = b + 8 by ring, show (c + 4) + 4 = c + 8 by ring,
    show (c + 4) - (a + 1) - (b + 4) - 1 = c - a - b - 2 by ring] at h2
  have hpoch_b : (ascPochhammer ℂ 8).eval b =
      (ascPochhammer ℂ 4).eval b * (ascPochhammer ℂ 4).eval (b + 4) := by
    rw [show (8 : ℕ) = 4 + 4 by norm_num, Hypergeometric.ascPochhammer_eval_add 4 4 b]; push_cast
    rfl
  have hpoch_c : (ascPochhammer ℂ 8).eval c =
      (ascPochhammer ℂ 4).eval c * (ascPochhammer ℂ 4).eval (c + 4) := by
    rw [show (8 : ℕ) = 4 + 4 by norm_num, Hypergeometric.ascPochhammer_eval_add 4 4 c]; push_cast
    rfl
  calc (a * (a + 1) * (ascPochhammer ℂ 8).eval b / (ascPochhammer ℂ 8).eval c) *
        coffeyJohnstonPrefactor (a + 2) (b + 8) (c + 8)
      = (a * (ascPochhammer ℂ 4).eval b / (ascPochhammer ℂ 4).eval c) *
          (((a + 1) * (ascPochhammer ℂ 4).eval (b + 4) / (ascPochhammer ℂ 4).eval (c + 4)) *
            coffeyJohnstonPrefactor (a + 2) (b + 8) (c + 8)) := by
          rw [hpoch_b, hpoch_c]; ring
    _ = ((a * (ascPochhammer ℂ 4).eval b / (ascPochhammer ℂ 4).eval c) *
          coffeyJohnstonPrefactor (a + 1) (b + 4) (c + 4)) * ((a + 1) / (c - a - b - 2)) := by
          rw [h2]; ring
    _ = coffeyJohnstonPrefactor a b c *
          ((a * (a + 1)) / ((c - a - b - 2) * (c - a - b - 1))) := by
          rw [h1]
          simp only [div_eq_mul_inv, mul_inv]
          ring

/-- Shift identity (`+3, +12, +12`) for `coffeyJohnstonPrefactor`. -/
theorem coffeyJohnstonPrefactor_shift_three {a b c : ℂ} (hb : 0 < b.re) (hcb : 0 < (c - b).re)
    (hcab : 3 < (c - a - b).re) :
    ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 12).eval b / (ascPochhammer ℂ 12).eval c) *
        coffeyJohnstonPrefactor (a + 3) (b + 12) (c + 12) =
      coffeyJohnstonPrefactor a b c *
        ((ascPochhammer ℂ 3).eval a / (ascPochhammer ℂ 3).eval (c - a - b - 3)) := by
  have hb8 : 0 < (b + 8).re := by simp only [add_re, re_ofNat]; linarith
  have hcb8 : 0 < ((c + 8) - (b + 8)).re := by rw [add_sub_add_right_eq_sub]; exact hcb
  have hcab8 : 1 < ((c + 8) - (a + 2) - (b + 8)).re := by
    simp only [add_re, sub_re, re_ofNat] at hcab ⊢; linarith
  have h2 := coffeyJohnstonPrefactor_shift_two hb hcb (by linarith)
  have h1 := coffeyJohnstonPrefactor_shift_one hb8 hcb8 hcab8
  rw [shift_one_pochhammer_fmt, show (a + 2) + 1 = a + 3 by ring,
    show (b + 8) + 4 = b + 12 by ring, show (c + 8) + 4 = c + 12 by ring,
    show (c + 8) - (a + 2) - (b + 8) - 1 = c - a - b - 3 by ring] at h1
  have hpoch_b : (ascPochhammer ℂ 12).eval b =
      (ascPochhammer ℂ 8).eval b * (ascPochhammer ℂ 4).eval (b + 8) := by
    rw [show (12 : ℕ) = 8 + 4 by norm_num, Hypergeometric.ascPochhammer_eval_add 8 4 b]; push_cast
    rfl
  have hpoch_c : (ascPochhammer ℂ 12).eval c =
      (ascPochhammer ℂ 8).eval c * (ascPochhammer ℂ 4).eval (c + 8) := by
    rw [show (12 : ℕ) = 8 + 4 by norm_num, Hypergeometric.ascPochhammer_eval_add 8 4 c]; push_cast
    rfl
  calc ((ascPochhammer ℂ 3).eval a * (ascPochhammer ℂ 12).eval b / (ascPochhammer ℂ 12).eval c) *
        coffeyJohnstonPrefactor (a + 3) (b + 12) (c + 12)
      = (a * (a + 1) * (ascPochhammer ℂ 8).eval b / (ascPochhammer ℂ 8).eval c) *
          (((a + 2) * (ascPochhammer ℂ 4).eval (b + 8) / (ascPochhammer ℂ 4).eval (c + 8)) *
            coffeyJohnstonPrefactor (a + 3) (b + 12) (c + 12)) := by
          rw [ascPochhammer_eval_three' a, hpoch_b, hpoch_c]; ring
    _ = ((a * (a + 1) * (ascPochhammer ℂ 8).eval b / (ascPochhammer ℂ 8).eval c) *
          coffeyJohnstonPrefactor (a + 2) (b + 8) (c + 8)) * ((a + 2) / (c - a - b - 3)) := by
          rw [h1]; ring
    _ = coffeyJohnstonPrefactor a b c *
          ((ascPochhammer ℂ 3).eval a / (ascPochhammer ℂ 3).eval (c - a - b - 3)) := by
          rw [h2, ascPochhammer_eval_three' a, ascPochhammer_eval_three' (c - a - b - 3),
            show (c - a - b - 3) + 1 = c - a - b - 2 by ring,
            show (c - a - b - 3) + 2 = c - a - b - 1 by ring]
          simp only [div_eq_mul_inv, mul_inv]
          ring

/-- Backward shift identity (`-1, -4, -4`) for `coffeyJohnstonPrefactor`. -/
theorem coffeyJohnstonPrefactor_shift_neg_one {a b c : ℂ} (ha : a ≠ 1) (hb : 4 < b.re)
    (hcb : 0 < (c - b).re) (hcab : 0 < (c - a - b).re) :
    ((c - 4) * (c - 3) * (c - 2) * (c - 1) /
        ((a - 1) * ((b - 4) * (b - 3) * (b - 2) * (b - 1)))) *
        coffeyJohnstonPrefactor (a - 1) (b - 4) (c - 4) =
      coffeyJohnstonPrefactor a b c * ((c - a - b) / (a - 1)) := by
  have hb4 : 0 < (b - 4).re := by simp only [sub_re, re_ofNat]; linarith
  have hc4 : 0 < (c - 4).re := by simp only [sub_re, re_ofNat]; linarith [sub_re c b]
  have hcb4 : 0 < ((c - 4) - (b - 4)).re := by
    rw [show (c - 4) - (b - 4) = c - b by ring]; exact hcb
  have hcab4 : 1 < ((c - 4) - (a - 1) - (b - 4)).re := by
    rw [show (c - 4) - (a - 1) - (b - 4) = c - a - b + 1 by ring]
    simp only [add_re, one_re]; linarith
  have h1 := coffeyJohnstonPrefactor_shift_one hb4 hcb4 hcab4
  have hpb : (ascPochhammer ℂ 4).eval (b - 4) = (b - 4) * (b - 3) * (b - 2) * (b - 1) := by
    rw [ascPochhammer_eval_four', show b - 4 + 1 = b - 3 by ring,
      show b - 4 + 2 = b - 2 by ring, show b - 4 + 3 = b - 1 by ring]
  have hpc : (ascPochhammer ℂ 4).eval (c - 4) = (c - 4) * (c - 3) * (c - 2) * (c - 1) := by
    rw [ascPochhammer_eval_four', show c - 4 + 1 = c - 3 by ring,
      show c - 4 + 2 = c - 2 by ring, show c - 4 + 3 = c - 1 by ring]
  rw [shift_one_pochhammer_fmt, show (a - 1) + 1 = a by ring,
    show (b - 4) + 4 = b by ring, show (c - 4) + 4 = c by ring,
    show (c - 4) - (a - 1) - (b - 4) - 1 = c - a - b by ring] at h1
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hb4_ne : (ascPochhammer ℂ 4).eval (b - 4) ≠ 0 := ascPochhammer_eval_ne_zero_of_re_pos hb4 4
  have hc4_ne : (ascPochhammer ℂ 4).eval (c - 4) ≠ 0 := ascPochhammer_eval_ne_zero_of_re_pos hc4 4
  have hcab_ne : c - a - b ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; rw [zero_re] at hre; linarith
  rw [← hpb, ← hpc]
  symm
  calc coffeyJohnstonPrefactor a b c * ((c - a - b) / (a - 1))
      = (((a - 1) * (ascPochhammer ℂ 4).eval (b - 4) / (ascPochhammer ℂ 4).eval (c - 4)) *
          coffeyJohnstonPrefactor a b c) *
          (((ascPochhammer ℂ 4).eval (c - 4) /
              ((a - 1) * (ascPochhammer ℂ 4).eval (b - 4))) * ((c - a - b) / (a - 1))) := by
          field_simp [ha1, hb4_ne, hc4_ne, hcab_ne]
    _ = ((ascPochhammer ℂ 4).eval (c - 4) / ((a - 1) * (ascPochhammer ℂ 4).eval (b - 4))) *
          coffeyJohnstonPrefactor (a - 1) (b - 4) (c - 4) := by
          rw [h1]; field_simp [ha1, hb4_ne, hc4_ne, hcab_ne]

/-- Imaginary part of `coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)` vanishes for real
parameters. -/
theorem coffeyJohnstonPrefactor_im_eq_zero (a b c : ℝ) :
    (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).im = 0 := by
  rw [coffeyJohnstonPrefactor_eq,
    show (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) by push_cast; rfl,
    show (c : ℂ) - (b : ℂ) = ((c - b : ℝ) : ℂ) by push_cast; rfl,
    Gamma_ofReal c, Gamma_ofReal (c - a - b), Gamma_ofReal b, Gamma_ofReal (c - b),
    ← ofReal_mul, ← ofReal_mul, ← ofReal_div, ofReal_im]

/-- Strict positivity of `(coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re` for real
`0 < b`, `0 < c - b`, `0 < c - a - b`. -/
theorem coffeyJohnstonPrefactor_re_pos {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) :
    0 < (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re := by
  have hc : 0 < c := by linarith
  rw [coffeyJohnstonPrefactor_eq,
    show (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) by push_cast; rfl,
    show (c : ℂ) - (b : ℂ) = ((c - b : ℝ) : ℂ) by push_cast; rfl,
    Gamma_ofReal c, Gamma_ofReal (c - a - b), Gamma_ofReal b, Gamma_ofReal (c - b),
    ← ofReal_mul, ← ofReal_mul, ← ofReal_div, ofReal_re]
  exact div_pos (mul_pos (Real.Gamma_pos_of_pos hc) (Real.Gamma_pos_of_pos hcab))
    (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))

/-- Imaginary part of `coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n` vanishes for real
parameters. -/
theorem coffeyJohnstonTerm_im_eq_zero (a b c : ℝ) (n : ℕ) :
    (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).im = 0 := by
  have him_hg : (ordinaryHypergeometric (a : ℂ) ((b : ℂ) + 2 * (n : ℂ))
      ((c : ℂ) - (a : ℂ) + 2 * (n : ℂ)) (-1 : ℂ)).im = 0 := by
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    have heq : (fun k : ℕ ↦ ((k !⁻¹ : ℂ) * (ascPochhammer ℂ k).eval (a : ℂ) *
        (ascPochhammer ℂ k).eval ((b : ℂ) + 2 * (n : ℂ)) *
        ((ascPochhammer ℂ k).eval ((c : ℂ) - (a : ℂ) + 2 * (n : ℂ)))⁻¹) • (-1 : ℂ) ^ k) =
        fun k : ℕ ↦ (((k !⁻¹ : ℝ) * (ascPochhammer ℝ k).eval a *
          (ascPochhammer ℝ k).eval (b + 2 * (n : ℝ)) *
          ((ascPochhammer ℝ k).eval (c - a + 2 * (n : ℝ)))⁻¹ * (-1 : ℝ) ^ k : ℝ) : ℂ) := by
      ext k
      rw [smul_eq_mul,
        show (b : ℂ) + 2 * (n : ℂ) = ((b + 2 * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        show (c : ℂ) - (a : ℂ) + 2 * (n : ℂ) = ((c - a + 2 * (n : ℝ) : ℝ) : ℂ) by
          push_cast; rfl,
        ← ofReal_ascPochhammer_eval k a, ← ofReal_ascPochhammer_eval k (b + 2 * (n : ℝ)),
        ← ofReal_ascPochhammer_eval k (c - a + 2 * (n : ℝ))]
      push_cast; rfl
    rw [heq]
    exact im_tsum_ofReal _
  have hpre : (Ring.choose (-(a : ℂ)) n * (Gamma ((b : ℂ) + 2 * (n : ℂ)) /
      Gamma ((c : ℂ) - (a : ℂ) + 2 * (n : ℂ)))) =
      ((Ring.choose (-a) n * (Real.Gamma (b + 2 * (n : ℝ)) /
        Real.Gamma (c - a + 2 * (n : ℝ))) : ℝ) : ℂ) := by
    rw [show -(a : ℂ) = ((-a : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_choose,
      show (b : ℂ) + 2 * (n : ℂ) = ((b + 2 * (n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      show (c : ℂ) - (a : ℂ) + 2 * (n : ℂ) = ((c - a + 2 * (n : ℝ) : ℝ) : ℂ) by
        push_cast; rfl,
      Gamma_ofReal, Gamma_ofReal]
    push_cast; rfl
  rw [coffeyJohnstonTerm_eq, hpre, Complex.im_ofReal_mul, him_hg, mul_zero]

/-- Imaginary part of `∑' n, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n` vanishes for real
parameters. -/
theorem coffeyJohnston_tsum_im_eq_zero (a b c : ℝ) :
    (∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).im = 0 := by
  have heq : (fun n : ℕ ↦ coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n) =
      fun n : ℕ ↦ ((coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re : ℂ) := by
    ext n
    exact Complex.ext rfl (by simp [coffeyJohnstonTerm_im_eq_zero])
  rw [heq]
  exact im_tsum_ofReal _

/-- Interchange of `.re` and `∑' n` for convergent real-parameter `coffeyJohnstonTerm` sums. -/
theorem coffeyJohnston_tsum_re_eq {a b c : ℝ} (hb : 0 < b) (hcab : 0 < c - a - b)
    (hc2ab : 0 < c - 2 * a - b) :
    (∑' n : ℕ, coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re =
      ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
  have hsum : Summable (fun n : ℕ ↦ coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n) :=
    (summable_norm_coffeyJohnstonTerm (by simpa using hb) (by simpa [sub_re] using hcab)
      (by simp only [sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero,
            sub_zero]
          exact hc2ab)).of_norm
  simpa using Complex.reCLM.map_tsum hsum

/-- Shifted-parameter `.re` / `∑'` interchange for real `coffeyJohnstonTerm` sums. -/
theorem coffeyJohnston_tsum_offset_re_eq {a b c da db dc : ℝ} (hb : 0 < b + db)
    (hcab : 0 < (c + dc) - (a + da) - (b + db))
    (hc2ab : 0 < (c + dc) - 2 * (a + da) - (b + db)) :
    (∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) + (da : ℂ)) ((b : ℂ) + (db : ℂ))
        ((c : ℂ) + (dc : ℂ)) n).re =
      ∑' n : ℕ, (coffeyJohnstonTerm ((a : ℂ) + (da : ℂ)) ((b : ℂ) + (db : ℂ))
          ((c : ℂ) + (dc : ℂ)) n).re := by
  simpa only [← ofReal_add] using coffeyJohnston_tsum_re_eq hb hcab hc2ab

/-- Strict positivity of `∑' n, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re` for real
`0 ≤ a`, `0 < b`, `0 < c - b`, `0 < c - a - b`, `0 < c - 2 * a - b`. -/
theorem coffeyJohnston_tsum_re_pos_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hcb : 0 < c - b) (hcab : 0 < c - a - b) (hc2ab : 0 < c - 2 * a - b) :
    0 < ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
  have hc : 0 < c := by linarith
  have hseries := seriesFiveFour_one_eq_coffeyJohnston (a := (a : ℂ)) (b := (b : ℂ)) (c := (c : ℂ))
    (by simpa using hb) (by simpa [sub_re] using hcb) (by simpa [sub_re] using hcab)
    (by simp only [sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero, sub_zero]
        exact hc2ab)
  have hre : (seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1).re =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
    rw [hseries, mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul, sub_zero,
      coffeyJohnston_tsum_re_eq hb hcab hc2ab]
  have hpos : 0 < (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
      ∑' n : ℕ, (coffeyJohnstonTerm (a : ℂ) (b : ℂ) (c : ℂ) n).re := by
    rw [← hre]
    exact lt_of_lt_of_le zero_lt_one (one_le_seriesFiveFour_one_re ha hb.le hc hcab)
  exact pos_of_mul_pos_right hpos (coffeyJohnstonPrefactor_re_pos hb hcb hcab).le

/-- Real-part simplification of the shifted Coffey–Johnston prefactor product. -/
theorem coffeyJohnston_tsum_shift_re_eq {a b c : ℝ} (hb : 0 < b) (hcab : 1 < c - a - b)
    (hc2ab : 2 < c - 2 * a - b) :
    (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) *
        ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1) *
          ∑' n : ℕ, coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n)).re =
      (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ)).re *
        ((a / (c - a - b - 1)) *
          ∑' n : ℕ,
            (coffeyJohnstonTerm ((a : ℂ) + 1) ((b : ℂ) + 4) ((c : ℂ) + 4) n).re) := by
  have hre_s := coffeyJohnston_tsum_offset_re_eq (a := a) (b := b) (c := c) (da := 1) (db := 4)
    (dc := 4) (by linarith) (by linarith) (by linarith)
  simp only [ofReal_one, ofReal_ofNat] at hre_s
  rw [mul_re, coffeyJohnstonPrefactor_im_eq_zero, zero_mul, sub_zero,
    show ((a : ℂ) / ((c : ℂ) - (a : ℂ) - (b : ℂ) - 1)) =
      ((a / (c - a - b - 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, hre_s]

private lemma tendsto_coffeyJohnstonTermCut_ofReal {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) (hc2ab : -1 < c - 2 * a - b) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n)
      atTop
      (𝓝 ((coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ))⁻¹ *
        seriesFiveFour (a : ℂ) (b : ℂ) (c : ℂ) 1)) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hcb' : 0 < ((c : ℂ) - (b : ℂ)).re := by simpa [sub_re] using hcb
  have hcab' : 0 < ((c : ℂ) - (a : ℂ) - (b : ℂ)).re := by simpa [sub_re] using hcab
  have hc2ab' : -1 < ((c : ℂ) - 2 * (a : ℂ) - (b : ℂ)).re := by
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact hc2ab
  have hc_re : 0 < (c : ℂ).re := by
    have : 0 < c := by linarith
    simpa using this
  have hpre_ne : coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ) ≠ 0 := by
    rw [coffeyJohnstonPrefactor_eq]
    exact div_ne_zero
      (mul_ne_zero (gamma_ne_zero_of_re_pos' hc_re) (gamma_ne_zero_of_re_pos' hcab'))
      (mul_ne_zero (gamma_ne_zero_of_re_pos' hb') (gamma_ne_zero_of_re_pos' hcb'))
  have ht := (tendsto_sum_coffeyJohnstonTermCut hb' hcb' hcab' hc2ab').const_mul
    (coffeyJohnstonPrefactor (a : ℂ) (b : ℂ) (c : ℂ))⁻¹
  refine ht.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ inv_mul_cancel_left₀ hpre_ne _

/-- Imaginary part of the conditional Coffey–Johnston partial-sum limit vanishes for real
parameters (`0 < b`, `0 < c - b`, `0 < c - a - b`, `-1 < c - 2 * a - b`). -/
theorem coffeyJohnston_lim_im_eq_zero {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) (hc2ab : -1 < c - 2 * a - b) :
    (Filter.limUnder atTop
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n)).im = 0 := by
  have ht := tendsto_coffeyJohnstonTermCut_ofReal hb hcb hcab hc2ab
  have him_seq := Complex.continuous_im.continuousAt.tendsto.comp ht
  have him_zero : (fun N : ℕ ↦
      (∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).im) =
      fun _ ↦ (0 : ℝ) := by
    ext N
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun n _ ↦ coffeyJohnstonTermCut_im_eq_zero hb hcab n
  dsimp only [Function.comp_def] at him_seq
  rw [him_zero] at him_seq
  rw [ht.limUnder_eq]
  exact tendsto_nhds_unique him_seq tendsto_const_nhds

/-- Interchange of `.re` and `Filter.limUnder` for real-parameter `coffeyJohnstonTermCut` partial
sums on `-1 < c - 2 * a - b`. -/
theorem coffeyJohnston_lim_re_eq {a b c : ℝ} (hb : 0 < b) (hcb : 0 < c - b)
    (hcab : 0 < c - a - b) (hc2ab : -1 < c - 2 * a - b) :
    (Filter.limUnder atTop
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n)).re =
      Filter.limUnder atTop
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re) := by
  have ht := tendsto_coffeyJohnstonTermCut_ofReal hb hcb hcab hc2ab
  have hre := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hre' : Tendsto
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, (coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n).re)
      atTop
      (𝓝 ((Filter.limUnder atTop
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range N, coffeyJohnstonTermCut (a : ℂ) (b : ℂ) (c : ℂ) n)).re)) := by
    rw [ht.limUnder_eq]
    refine hre.congr fun N ↦ ?_
    exact Complex.re_sum _ _
  exact hre'.limUnder_eq.symm

/-- Shifted-parameter `.im = 0` for conditional real `coffeyJohnstonTermCut` partial-sum limits.
-/
theorem coffeyJohnston_lim_offset_im_eq_zero {a b c da db dc : ℝ} (hb : 0 < b + db)
    (hcb : 0 < (c + dc) - (b + db)) (hcab : 0 < (c + dc) - (a + da) - (b + db))
    (hc2ab : -1 < (c + dc) - 2 * (a + da) - (b + db)) :
    (Filter.limUnder atTop
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N,
          coffeyJohnstonTermCut ((a : ℂ) + (da : ℂ)) ((b : ℂ) + (db : ℂ))
            ((c : ℂ) + (dc : ℂ)) n)).im = 0 := by
  simpa only [← ofReal_add] using coffeyJohnston_lim_im_eq_zero hb hcb hcab hc2ab

/-- Shifted-parameter `.re` / `Filter.limUnder` interchange for real `coffeyJohnstonTermCut`
partial sums on `-1 < (c + dc) - 2 * (a + da) - (b + db)`. -/
theorem coffeyJohnston_lim_offset_re_eq {a b c da db dc : ℝ} (hb : 0 < b + db)
    (hcb : 0 < (c + dc) - (b + db)) (hcab : 0 < (c + dc) - (a + da) - (b + db))
    (hc2ab : -1 < (c + dc) - 2 * (a + da) - (b + db)) :
    (Filter.limUnder atTop
      (fun N : ℕ ↦
        ∑ n ∈ Finset.range N,
          coffeyJohnstonTermCut ((a : ℂ) + (da : ℂ)) ((b : ℂ) + (db : ℂ))
            ((c : ℂ) + (dc : ℂ)) n)).re =
      Filter.limUnder atTop
        (fun N : ℕ ↦
          ∑ n ∈ Finset.range N,
            (coffeyJohnstonTermCut ((a : ℂ) + (da : ℂ)) ((b : ℂ) + (db : ℂ))
              ((c : ℂ) + (dc : ℂ)) n).re) := by
  simpa only [← ofReal_add] using coffeyJohnston_lim_re_eq hb hcb hcab hc2ab

end Papers.arxiv_2308_04165

end
