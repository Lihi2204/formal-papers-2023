module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, G. Murugusundaramoorthy,
   D. J. Prabhakaran, "Univalent Functions with Non-Negative Coefficients involving Clausen's
   Hypergeometric Function", arXiv:2301.12927, https://arxiv.org/abs/2301.12927. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Clausen Summation Identities for `arxiv-2301.12927`

This module formalizes the unit-argument Clausen ${}_3F_2(1)$ summation theorem of Miller–Paris
and Shpot–Srivastava together with all four parts of Lemma 3 (weighted ${}_3F_2(1)$ series) and
divergence or pole-mismatch theorems for the non-convergent parameter regimes stated in
`main.tex` (`arXiv:2301.12927`, lines 163–197).

## Main declarations

* `ascPochhammer_eval_one_real`, `ascPochhammer_eval_div_succ`,
  `ascPochhammer_eval_div_succ_of_pos`: Pochhammer–factorial and telescoping shift identities.
* `hasSum_clausenThreeTwo_one`, `tsum_clausenThreeTwo_one`, `clausenThreeTwo_one_eq`:
  Miller–Paris / Shpot–Srivastava summation formula for ${}_3F_2(a, b, c; b + 1, c + 1; 1)$.
* `hasSum_clausenWeighted_one`, `tsum_clausenWeighted_one`,
  `not_summable_clausenWeighted_one_of_one_le`: Lemma 3(1) under `a < 1`, `0 < b`, `0 < c`,
  `c ≠ b`, and divergence for `1 ≤ a`.
* `hasSum_clausenWeighted_two`, `tsum_clausenWeighted_two`,
  `not_summable_clausenWeighted_two_of_pos`: Lemma 3(2) under `a < 0` and divergence for `0 < a`.
* `hasSum_clausenWeighted_three`, `tsum_clausenWeighted_three`,
  `not_summable_clausenWeighted_three_of_pos`: Lemma 3(3) under `a < -1` and divergence for
  `0 < a`.
* `hasSum_clausenWeighted_four`, `tsum_clausenWeighted_four`,
  `hasSum_clausenWeighted_four_at_two`, `not_summable_clausenWeighted_four_of_three_le`:
  Lemma 3(4) under `a < 3`, `a ≠ 2`, `a ≠ 1`, `0 < b`, `0 < c`, `b ≠ 1`, `c ≠ 1`, `c ≠ b`,
  pole mismatch at `a = 2`, and divergence for `3 ≤ a`.

## Source correspondence

* `main.tex` (`\label{chp2inteq6}`, lines 163–169):
  `hasSum_clausenThreeTwo_one`, `tsum_clausenThreeTwo_one`, `clausenThreeTwo_one_eq`.
* `main.tex` (`\label{chp2lem3eqn1}`, lines 173–197):
  - Part (1): `hasSum_clausenWeighted_one`, `tsum_clausenWeighted_one`,
    `not_summable_clausenWeighted_one_of_one_le`.
  - Part (2): `hasSum_clausenWeighted_two`, `tsum_clausenWeighted_two`,
    `not_summable_clausenWeighted_two_of_pos`.
  - Part (3): `hasSum_clausenWeighted_three`, `tsum_clausenWeighted_three`,
    `not_summable_clausenWeighted_three_of_pos`.
  - Part (4): `hasSum_clausenWeighted_four`, `tsum_clausenWeighted_four`,
    `hasSum_clausenWeighted_four_at_two`, `not_summable_clausenWeighted_four_of_three_le`.

## Formalization notes

See `Papers/arxiv_2301_12927/README.md` (`## Formalization Notes`): `main.tex` Lemma 3 assumes
`a, b, c > 0` and `b, c > a - 1` (and omits `c ≠ b` across all
parts, `a < 1` in Part (1), and `a < 3`, `a ≠ 2` in Part (4)). Part (1) diverges for `1 ≤ a`,
Parts (2) and (3) diverge for all `a, b, c > 0` (`not_summable_clausenWeighted_two_of_pos`,
`not_summable_clausenWeighted_three_of_pos`), holding instead for `a < 0` and `a < -1`, and Part
(4) hits a `Γ(0)` pole at `a = 2` and diverges for `3 ≤ a`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12927

open Finset Filter Polynomial
open scoped Nat Topology

/-! ### 1. Pochhammer–Factorial and Gauss Summation Helpers -/

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_ne_zero_of_forall {b : ℝ} {n : ℕ} (hb : ∀ k < n, b + k ≠ 0) :
    (ascPochhammer ℝ n).eval b ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hb k hk (by linear_combination hkc)

private lemma ascPochhammer_mono_of_pos {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (n : ℕ) :
    (ascPochhammer ℝ n).eval u ≤ (ascPochhammer ℝ n).eval v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by positivity) ((ascPochhammer_pos k u hu).le.trans ih)

/-- Evaluation of the ascending Pochhammer symbol `(1)_n` in `ℝ` as `n!`. -/
theorem ascPochhammer_eval_one_real (n : ℕ) : (ascPochhammer ℝ n).eval 1 = (n ! : ℝ) :=
  ascPochhammer_eval_one ℝ n

/-- Telescoping ratio `(b)_n / (b + 1)_n = b / (b + n)` whenever `b + k ≠ 0` for all `k ≤ n`. -/
theorem ascPochhammer_eval_div_succ {b : ℝ} {n : ℕ} (hb : ∀ k ≤ n, b + k ≠ 0) :
    (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval (b + 1) = b / (b + n) := by
  have hb1 : (ascPochhammer ℝ n).eval (b + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_forall fun k hk h ↦
      hb (k + 1) (by omega) (by push_cast; linarith)
  have hbn : b + (n : ℝ) ≠ 0 := hb n le_rfl
  rw [div_eq_div_iff hb1 hbn]
  exact (ascPochhammer_eval_succ n b).symm

/-- Telescoping ratio `(b)_n / (b + 1)_n = b / (b + n)` for `0 < b`. -/
theorem ascPochhammer_eval_div_succ_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval (b + 1) = b / (b + n) :=
  ascPochhammer_eval_div_succ fun k _ ↦ by positivity

private lemma clausen_pochhammer_partial_fraction {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hbc : c ≠ b) (n : ℕ) :
    (b * c / (c - b)) * (1 / (b + n) - 1 / (c + n)) =
      ((ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1)) := by
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc
  have hbn : b + (n : ℝ) ≠ 0 := by positivity
  have hcn : c + (n : ℝ) ≠ 0 := by positivity
  rw [← div_mul_div_comm, ascPochhammer_eval_div_succ_of_pos hb n,
    ascPochhammer_eval_div_succ_of_pos hc n]
  field_simp [hcb, hbn, hcn]; ring

private lemma hasSum_pochhammer_div_factorial_mul_inv {a b : ℝ} (ha1 : a < 1) (hb : 0 < b) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / (n ! : ℝ) * (1 / (b + n)))
      (Real.Gamma (1 - a) * (Real.Gamma b / Real.Gamma (1 - a + b))) := by
  have hs := Real.hasSum_ordinaryHypergeometricCoefficient (a := a) (b := b) (c := b + 1)
    (fun n ↦ by positivity) (by linarith)
  convert (hs.div_const b).congr_fun ?_ using 1
  · have hGab : Real.Gamma (1 - a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [Real.Gamma_add_one hb.ne', show (b + 1) - a - b = 1 - a by ring,
      show (b + 1) - a = 1 - a + b by ring, show (b + 1) - b = (1 : ℝ) by ring,
      Real.Gamma_one, mul_one]
    field_simp [hb.ne', hGab]
  · intro n
    simp only [ordinaryHypergeometricCoefficient]
    rw [show ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          ((ascPochhammer ℝ n).eval (b + 1))⁻¹) / b =
        ((ascPochhammer ℝ n).eval a / (n ! : ℝ)) *
          ((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval (b + 1)) / b by ring,
      ascPochhammer_eval_div_succ_of_pos hb n]
    field_simp [hb.ne', (by positivity : b + (n : ℝ) ≠ 0)]

private lemma hasSum_pochhammer_div_factorial_zero {a : ℝ} (ha0 : a < 0) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / (n ! : ℝ)) 0 := by
  have hs := Real.hasSum_ordinaryHypergeometricCoefficient (a := a) (b := 1) (c := 1)
    (fun n ↦ by positivity) (by linarith)
  convert hs.congr_fun fun n ↦ ?_ using 1
  · rw [sub_self, Real.Gamma_zero, mul_zero, div_zero]
  · have h1 : (ascPochhammer ℝ n).eval (1 : ℝ) ≠ 0 := (ascPochhammer_pos n 1 zero_lt_one).ne'
    simp only [ordinaryHypergeometricCoefficient]; field_simp [h1]

private lemma hasSum_natCast_mul_pochhammer_div_factorial_zero {a : ℝ} (ha1 : a < -1) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ((ascPochhammer ℝ n).eval a / (n ! : ℝ))) 0 := by
  have hs : HasSum (fun m : ℕ ↦ a * ((ascPochhammer ℝ m).eval (a + 1) / (m ! : ℝ))) 0 := by
    simpa only [mul_zero] using
      (hasSum_pochhammer_div_factorial_zero (a := a + 1) (by linarith)).mul_left a
  refine (hasSum_nat_add_iff' 1).mp ?_
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hs.congr_fun fun m ↦ ?_
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_succ, eval_ascPochhammer_succ_left, Nat.factorial_succ]
  push_cast
  field_simp [hm1]

private lemma hasSum_pochhammer_div_succ_factorial_mul_inv {a b : ℝ}
    (ha2 : a < 2) (ha1 : a ≠ 1) (hb : 0 < b) (hb1 : b ≠ 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / ((n + 1)! : ℝ) * (1 / (b + n)))
      ((Real.Gamma (2 - a) * Real.Gamma b / Real.Gamma (1 - a + b) - 1) /
        ((a - 1) * (b - 1))) := by
  have hs := Real.hasSum_ordinaryHypergeometricCoefficient (a := a - 1) (b := b - 1) (c := b)
    (fun n ↦ by positivity) (by linarith)
  have hshift :
      HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient (a - 1) (b - 1) b (n + 1))
        (Real.Gamma b * Real.Gamma (b - (a - 1) - (b - 1)) /
          (Real.Gamma (b - (a - 1)) * Real.Gamma (b - (b - 1))) - 1) := by
    simpa [Finset.sum_range_one, ordinaryHypergeometricCoefficient] using
      (hasSum_nat_add_iff' (f := ordinaryHypergeometricCoefficient (a - 1) (b - 1) b) 1).mpr hs
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hterm : (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (a - 1) (b - 1) b (n + 1) / ((a - 1) * (b - 1))) =
      fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / ((n + 1)! : ℝ) * (1 / (b + n)) := by
    funext n
    have hfor : ∀ k ≤ n + 1, (b - 1) + (k : ℝ) ≠ 0 := fun k _ ↦ by
      cases k with
      | zero => simpa using hb1'
      | succ j => push_cast; linarith
    have hdiv := ascPochhammer_eval_div_succ hfor
    rw [show b - 1 + 1 = b by ring,
      show b - 1 + ((n + 1 : ℕ) : ℝ) = b + n by push_cast; ring] at hdiv
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    simp only [ordinaryHypergeometricCoefficient]
    rw [eval_ascPochhammer_succ_left, show (a - 1) + 1 = a by ring,
      show ((n + 1)! : ℝ)⁻¹ * ((a - 1) * (ascPochhammer ℝ n).eval a) *
          (ascPochhammer ℝ (n + 1)).eval (b - 1) *
          ((ascPochhammer ℝ (n + 1)).eval b)⁻¹ / ((a - 1) * (b - 1)) =
        ((a - 1) * ((ascPochhammer ℝ n).eval a / ((n + 1)! : ℝ))) *
          ((ascPochhammer ℝ (n + 1)).eval (b - 1) / (ascPochhammer ℝ (n + 1)).eval b) /
          ((a - 1) * (b - 1)) by ring, hdiv]
    field_simp [ha1', hb1', hbn]
  have hval : (Real.Gamma b * Real.Gamma (b - (a - 1) - (b - 1)) /
        (Real.Gamma (b - (a - 1)) * Real.Gamma (b - (b - 1))) - 1) / ((a - 1) * (b - 1)) =
      (Real.Gamma (2 - a) * Real.Gamma b / Real.Gamma (1 - a + b) - 1) /
        ((a - 1) * (b - 1)) := by
    rw [show b - (a - 1) - (b - 1) = 2 - a by ring,
      show b - (a - 1) = 1 - a + b by ring, show b - (b - 1) = (1 : ℝ) by ring,
      Real.Gamma_one, mul_one, mul_comm (Real.Gamma b)]
  exact hval ▸ hterm ▸ hshift.div_const ((a - 1) * (b - 1))

private lemma hasSum_clausenWeighted_of_poly {a b c : ℝ}
    (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) (k : ℕ) {r : ℕ → ℝ} {Sr : ℝ}
    (hr : HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / (n ! : ℝ) * r n) Sr)
    (hpoly : ∀ n : ℕ,
      (b * c / (c - b)) * ((1 - b) ^ k * (1 / (b + n)) - (1 - c) ^ k * (1 / (c + n))) +
        b * c * r n =
      (n + 1 : ℝ) ^ k * ((b * c / (c - b)) * (1 / (b + n) - 1 / (c + n)))) :
    HasSum (fun n : ℕ ↦
        ((n + 1 : ℝ) ^ k * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
            (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ n).eval 1))
      ((b * c * Real.Gamma (1 - a) / (c - b)) *
        ((1 - b) ^ k * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) ^ k * Real.Gamma c / Real.Gamma (1 - a + c)) + b * c * Sr) := by
  have hs := ((((hasSum_pochhammer_div_factorial_mul_inv ha1 hb).mul_left ((1 - b) ^ k)).sub
    ((hasSum_pochhammer_div_factorial_mul_inv ha1 hc).mul_left ((1 - c) ^ k))).mul_left
      (b * c / (c - b))).add (hr.mul_left (b * c))
  convert hs.congr_fun ?_ using 1
  · ring
  · intro n
    rw [show (b * c / (c - b)) *
          ((1 - b) ^ k * ((ascPochhammer ℝ n).eval a / (n ! : ℝ) * (1 / (b + n))) -
            (1 - c) ^ k * ((ascPochhammer ℝ n).eval a / (n ! : ℝ) * (1 / (c + n)))) +
          b * c * ((ascPochhammer ℝ n).eval a / (n ! : ℝ) * r n) =
        ((ascPochhammer ℝ n).eval a / (n ! : ℝ)) * ((b * c / (c - b)) *
          ((1 - b) ^ k * (1 / (b + n)) - (1 - c) ^ k * (1 / (c + n))) + b * c * r n) by ring,
      hpoly n, clausen_pochhammer_partial_fraction hb hc hbc n, ← ascPochhammer_eval_one_real n]
    ring

/-! ### 2. Miller–Paris / Shpot–Srivastava Summation (`chp2inteq6`) -/

/-- **Miller–Paris / Shpot–Srivastava summation theorem** (`HasSum` form) for
${}_3F_2(a, b, c; b + 1, c + 1; 1)$ when `a < 1`, `0 < b`, `0 < c`, and `c ≠ b`. -/
theorem hasSum_clausenThreeTwo_one {a b c : ℝ}
    (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    HasSum (fun n : ℕ ↦
        ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ)))
      ((b * c / (c - b)) * Real.Gamma (1 - a) *
        (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c))) := by
  have hs := hasSum_clausenWeighted_of_poly ha1 hb hc hbc 0 (r := fun _ ↦ 0) (Sr := 0)
    (by simpa only [mul_zero] using (hasSum_zero (α := ℝ))) fun n ↦ by simp
  simpa only [pow_zero, one_mul, mul_zero, add_zero, ascPochhammer_eval_one_real,
    mul_div_assoc', show b * c * Real.Gamma (1 - a) / (c - b) =
      b * c / (c - b) * Real.Gamma (1 - a) by ring] using hs

/-- **Miller–Paris / Shpot–Srivastava summation theorem** (`tsum` form) for
${}_3F_2(a, b, c; b + 1, c + 1; 1)$. -/
theorem tsum_clausenThreeTwo_one {a b c : ℝ}
    (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    (∑' n : ℕ,
        ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ))) =
      (b * c / (c - b)) * Real.Gamma (1 - a) *
        (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c)) :=
  (hasSum_clausenThreeTwo_one ha1 hb hc hbc).tsum_eq

/-- Evaluation of `Hypergeometric.generalized ![a, b, c] ![b + 1, c + 1] (1 : ℝ)` when `a < 1`,
`0 < b`, `0 < c`, and `c ≠ b`. -/
theorem clausenThreeTwo_one_eq {a b c : ℝ}
    (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    Hypergeometric.generalized ![a, b, c] ![b + 1, c + 1] (1 : ℝ) =
      (b * c / (c - b)) * Real.Gamma (1 - a) *
        (Real.Gamma b / Real.Gamma (1 - a + b) - Real.Gamma c / Real.Gamma (1 - a + c)) := by
  rw [Hypergeometric.generalized_def]
  have hcongr :
      (fun n : ℕ ↦ Hypergeometric.generalizedCoeff ![a, b, c] ![b + 1, c + 1] (1 : ℝ) n) =
      fun n : ℕ ↦ ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) * (n ! : ℝ)) := by
    funext n
    rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one,
      Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hcongr]
  exact tsum_clausenThreeTwo_one ha1 hb hc hbc

/-! ### 3. Weighted Clausen Sums (`chp2lem3eqn1`) -/

/-- Weighted $(n + 1)$ ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ summation (`HasSum` form) under
`a < 1`, `0 < b`, `0 < c`, and `c ≠ b`. -/
theorem hasSum_clausenWeighted_one {a b c : ℝ}
    (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    HasSum (fun n : ℕ ↦
        ((n + 1 : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
            (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ n).eval 1))
      ((b * c * Real.Gamma (1 - a) / (c - b)) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - a + c))) := by
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc
  have hs := hasSum_clausenWeighted_of_poly ha1 hb hc hbc 1 (r := fun _ ↦ 0) (Sr := 0)
    (by simpa only [mul_zero] using (hasSum_zero (α := ℝ))) fun n ↦ by
      field_simp [hcb, (by positivity : b + (n : ℝ) ≠ 0), (by positivity : c + (n : ℝ) ≠ 0)]; ring
  simpa only [pow_one, mul_zero, add_zero] using hs

/-- Weighted $(n + 1)$ ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ summation (`tsum` form). -/
theorem tsum_clausenWeighted_one {a b c : ℝ}
    (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    (∑' n : ℕ,
        ((n + 1 : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
            (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ n).eval 1)) =
      (b * c * Real.Gamma (1 - a) / (c - b)) *
        ((1 - b) * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) * Real.Gamma c / Real.Gamma (1 - a + c)) :=
  (hasSum_clausenWeighted_one ha1 hb hc hbc).tsum_eq

/-- Divergence of the $(n + 1)$-weighted ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ series across the
entire regime `1 ≤ a`, `0 < b`, `0 < c`. -/
theorem not_summable_clausenWeighted_one_of_one_le {a b c : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    ¬ Summable (fun n : ℕ ↦
      ((n + 1 : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (ascPochhammer ℝ n).eval 1)) := by
  set f : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ) * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval c) /
      ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
        (ascPochhammer ℝ n).eval 1)
  let K : ℝ := b * c / ((b + 1) * (c + 1))
  have hK_pos : 0 < K := by positivity
  have hnot_harm : ¬ Summable (fun n : ℕ ↦ K * (1 / ((n : ℝ) + 1))) := by
    intro hsum
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
      (hsum.mul_left K⁻¹).congr fun n ↦ by
        simp only [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp
        (by simpa [Nat.cast_add, Nat.cast_one] using h1))
  intro hsum
  refine hnot_harm (Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have ha_ge : (1 : ℝ) ≤ (ascPochhammer ℝ n).eval a / (n ! : ℝ) := by
    rw [one_le_div hfac_pos, ← ascPochhammer_eval_one_real n]
    exact ascPochhammer_mono_of_pos zero_lt_one ha n
  have hbn_pos : 0 < b + (n : ℝ) := by positivity
  have hcn_pos : 0 < c + (n : ℝ) := by positivity
  have hb_ge : b / ((b + 1) * ((n : ℝ) + 1)) ≤ b / (b + (n : ℝ)) := by
    gcongr; nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hc_ge : c / ((c + 1) * ((n : ℝ) + 1)) ≤ c / (c + (n : ℝ)) := by
    gcongr; nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hf_eq : f n =
      ((n : ℝ) + 1) * ((ascPochhammer ℝ n).eval a / (n ! : ℝ)) *
        (b / (b + (n : ℝ))) * (c / (c + (n : ℝ))) := by
    simp only [f]
    rw [← ascPochhammer_eval_div_succ_of_pos hb n,
      ← ascPochhammer_eval_div_succ_of_pos hc n, ascPochhammer_eval_one_real]; ring
  rw [hf_eq, show K * (1 / ((n : ℝ) + 1)) = ((n : ℝ) + 1) * 1 *
      (b / ((b + 1) * ((n : ℝ) + 1))) * (c / ((c + 1) * ((n : ℝ) + 1))) by
    simp only [K]; field_simp [hn_pos.ne']]
  gcongr

/-- Weighted $(n + 1)^2$ ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ summation (`HasSum` form) in the
convergent regime `a < 0`, `0 < b`, `0 < c`, and `c ≠ b`. -/
theorem hasSum_clausenWeighted_two {a b c : ℝ}
    (ha0 : a < 0) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    HasSum (fun n : ℕ ↦
        ((n + 1 : ℝ) ^ 2 * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
            (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ n).eval 1))
      ((b * c * Real.Gamma (1 - a) / (c - b)) *
        ((1 - b) ^ 2 * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) ^ 2 * Real.Gamma c / Real.Gamma (1 - a + c))) := by
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc
  have hs := hasSum_clausenWeighted_of_poly (by linarith : a < 1) hb hc hbc 2 (r := fun _ ↦ 1)
    (Sr := 0) (by simpa only [mul_one] using hasSum_pochhammer_div_factorial_zero ha0) fun n ↦ by
      field_simp [hcb, (by positivity : b + (n : ℝ) ≠ 0), (by positivity : c + (n : ℝ) ≠ 0)]; ring
  simpa only [mul_zero, add_zero] using hs

/-- Weighted $(n + 1)^2$ ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ summation (`tsum` form) for
`a < 0`. -/
theorem tsum_clausenWeighted_two {a b c : ℝ}
    (ha0 : a < 0) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    (∑' n : ℕ,
        ((n + 1 : ℝ) ^ 2 * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
            (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ n).eval 1)) =
      (b * c * Real.Gamma (1 - a) / (c - b)) *
        ((1 - b) ^ 2 * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) ^ 2 * Real.Gamma c / Real.Gamma (1 - a + c)) :=
  (hasSum_clausenWeighted_two ha0 hb hc hbc).tsum_eq

/-- Divergence of the $(n + 1)^2$-weighted ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ series across
the entire positive-parameter regime `a, b, c > 0`. -/
theorem not_summable_clausenWeighted_two_of_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ Summable (fun n : ℕ ↦
      ((n + 1 : ℝ) ^ 2 * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (ascPochhammer ℝ n).eval 1)) := by
  set f : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ) ^ 2 * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
        (ascPochhammer ℝ n).eval c) /
      ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
        (ascPochhammer ℝ n).eval 1)
  let K : ℝ := a * b * c / ((b + 1) * (c + 1))
  have hK_pos : 0 < K := by positivity
  have hnot_harm : ¬ Summable (fun m : ℕ ↦ K * (1 / ((m : ℝ) + 1))) := by
    intro hsum
    have h1 : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) :=
      (hsum.mul_left K⁻¹).congr fun m ↦ by
        simp only [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp
        (by simpa [Nat.cast_add, Nat.cast_one] using h1))
  intro hsum
  refine hnot_harm (Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    ((summable_nat_add_iff 1).mpr hsum))
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpa : 0 ≤ (ascPochhammer ℝ (m + 1)).eval a := (ascPochhammer_pos (m + 1) a ha).le
  have hpoch_ge : (m ! : ℝ) ≤ (ascPochhammer ℝ m).eval (a + 1) := by
    rw [← ascPochhammer_eval_one_real m]
    exact ascPochhammer_mono_of_pos zero_lt_one (by linarith) m
  have hfac_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr m.factorial_pos
  have ha_ge : a / ((m : ℝ) + 1) ≤ (ascPochhammer ℝ (m + 1)).eval a / ((m + 1)! : ℝ) := by
    rw [eval_ascPochhammer_succ_left, Nat.factorial_succ]; push_cast
    rw [show a / ((m : ℝ) + 1) = (a * (m ! : ℝ)) / (((m : ℝ) + 1) * (m ! : ℝ)) by
      field_simp [hm_pos.ne', hfac_pos.ne']]
    gcongr
  have hbm_pos : 0 < b + ((m + 1 : ℕ) : ℝ) := by positivity
  have hcm_pos : 0 < c + ((m + 1 : ℕ) : ℝ) := by positivity
  have hb_ge : b / ((b + 1) * ((m : ℝ) + 1)) ≤ b / (b + ((m + 1 : ℕ) : ℝ)) := by
    gcongr; push_cast; nlinarith
  have hc_ge : c / ((c + 1) * ((m : ℝ) + 1)) ≤ c / (c + ((m + 1 : ℕ) : ℝ)) := by
    gcongr; push_cast; nlinarith
  have hm2_ge : ((m : ℝ) + 1) ^ 2 ≤ ((m + 1 : ℕ) + 1 : ℝ) ^ 2 := by push_cast; nlinarith
  have hf_eq : f (m + 1) =
      ((m + 1 : ℕ) + 1 : ℝ) ^ 2 * ((ascPochhammer ℝ (m + 1)).eval a / ((m + 1)! : ℝ)) *
        (b / (b + ((m + 1 : ℕ) : ℝ))) * (c / (c + ((m + 1 : ℕ) : ℝ))) := by
    simp only [f]
    rw [← ascPochhammer_eval_div_succ_of_pos hb (m + 1),
      ← ascPochhammer_eval_div_succ_of_pos hc (m + 1), ascPochhammer_eval_one_real]; ring
  rw [hf_eq, show K * (1 / ((m : ℝ) + 1)) = ((m : ℝ) + 1) ^ 2 * (a / ((m : ℝ) + 1)) *
      (b / ((b + 1) * ((m : ℝ) + 1))) * (c / ((c + 1) * ((m : ℝ) + 1))) by
    simp only [K]; field_simp [hm_pos.ne']]
  gcongr

/-- Weighted $(n + 1)^3$ ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ summation (`HasSum` form) in the
convergent regime `a < -1`, `0 < b`, `0 < c`, and `c ≠ b`. -/
theorem hasSum_clausenWeighted_three {a b c : ℝ}
    (ha1 : a < -1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    HasSum (fun n : ℕ ↦
        ((n + 1 : ℝ) ^ 3 * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
            (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ n).eval 1))
      ((b * c * Real.Gamma (1 - a) / (c - b)) *
        ((1 - b) ^ 3 * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) ^ 3 * Real.Gamma c / Real.Gamma (1 - a + c))) := by
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc
  have hr : HasSum (fun n : ℕ ↦
      (ascPochhammer ℝ n).eval a / (n ! : ℝ) * ((n : ℝ) + (3 - b - c))) 0 := by
    have h12 := (hasSum_natCast_mul_pochhammer_div_factorial_zero ha1).add
      ((hasSum_pochhammer_div_factorial_zero (by linarith : a < 0)).mul_left (3 - b - c))
    rw [mul_zero, add_zero] at h12
    exact h12.congr_fun fun n ↦ by ring
  have hs := hasSum_clausenWeighted_of_poly (by linarith : a < 1) hb hc hbc 3
    (r := fun n : ℕ ↦ (n : ℝ) + (3 - b - c)) hr fun n ↦ by
      field_simp [hcb, (by positivity : b + (n : ℝ) ≠ 0), (by positivity : c + (n : ℝ) ≠ 0)]; ring
  simpa only [mul_zero, add_zero] using hs

/-- Weighted $(n + 1)^3$ ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ summation (`tsum` form) for
`a < -1`. -/
theorem tsum_clausenWeighted_three {a b c : ℝ}
    (ha1 : a < -1) (hb : 0 < b) (hc : 0 < c) (hbc : c ≠ b) :
    (∑' n : ℕ,
        ((n + 1 : ℝ) ^ 3 * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
            (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ n).eval 1)) =
      (b * c * Real.Gamma (1 - a) / (c - b)) *
        ((1 - b) ^ 3 * Real.Gamma b / Real.Gamma (1 - a + b) -
          (1 - c) ^ 3 * Real.Gamma c / Real.Gamma (1 - a + c)) :=
  (hasSum_clausenWeighted_three ha1 hb hc hbc).tsum_eq

/-- Divergence of the $(n + 1)^3$-weighted ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ series across
the entire positive-parameter regime `a, b, c > 0`. -/
theorem not_summable_clausenWeighted_three_of_pos {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ¬ Summable (fun n : ℕ ↦
      ((n + 1 : ℝ) ^ 3 * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (ascPochhammer ℝ n).eval 1)) := by
  intro hsum
  have hpos (x : ℝ) (hx : 0 < x) (n : ℕ) : 0 ≤ (ascPochhammer ℝ n).eval x :=
    (ascPochhammer_pos n x hx).le
  refine not_summable_clausenWeighted_two_of_pos ha hb hc
    (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum)
  · have := hpos a ha n; have := hpos b hb n; have := hpos c hc n
    have := hpos (b + 1) (by positivity) n; have := hpos (c + 1) (by positivity) n
    have := hpos 1 zero_lt_one n; positivity
  · have := hpos a ha n; have := hpos b hb n; have := hpos c hc n
    have := hpos (b + 1) (by positivity) n; have := hpos (c + 1) (by positivity) n
    have := hpos 1 zero_lt_one n
    have hpow : (n + 1 : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 3 := by
      have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
    gcongr

private lemma inv_gamma_eq_self_mul_inv_gamma_add_one (s : ℝ) :
    (Real.Gamma s)⁻¹ = s * (Real.Gamma (s + 1))⁻¹ := by
  by_cases hs : s = 0
  · simp [hs, Real.Gamma_zero]
  · rw [Real.Gamma_add_one hs, mul_inv]
    field_simp [hs]

/-- Summation (`HasSum` form) of the $(n + 1)^{-1}$-weighted ${}_3F_2(a, b, c; b + 1, c + 1; 1)$
series across the full convergent regime `a < 3`, `a ≠ 2`, `a ≠ 1`, `0 < b`, `0 < c`, `b ≠ 1`,
`c ≠ 1`, `c ≠ b`. -/
theorem hasSum_clausenWeighted_four {a b c : ℝ}
    (ha3 : a < 3) (ha2 : a ≠ 2) (ha1 : a ≠ 1) (hb : 0 < b) (hc : 0 < c)
    (hb1 : b ≠ 1) (hc1 : c ≠ 1) (hbc : c ≠ b) :
    HasSum (fun n : ℕ ↦
        ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ (n + 1)).eval 1))
      ((b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1)) := by
  have ha1_lt : a - 1 < 2 := by linarith
  have ha1_ne : a - 1 ≠ 1 := fun h ↦ ha2 (by linarith)
  have hs := (((hasSum_pochhammer_div_succ_factorial_mul_inv ha1_lt ha1_ne hb hb1).mul_left
      (a - 1 - b)).sub
    ((hasSum_pochhammer_div_succ_factorial_mul_inv ha1_lt ha1_ne hc hc1).mul_left
      (a - 1 - c))).mul_left (b * c / ((a - 1) * (c - b)))
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hterm : (fun n : ℕ ↦ (b * c / ((a - 1) * (c - b))) *
        ((a - 1 - b) * ((ascPochhammer ℝ n).eval (a - 1) / ((n + 1)! : ℝ) * (1 / (b + n))) -
          (a - 1 - c) * ((ascPochhammer ℝ n).eval (a - 1) / ((n + 1)! : ℝ) * (1 / (c + n))))) =
      fun n : ℕ ↦ ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (ascPochhammer ℝ (n + 1)).eval 1) := by
    funext n
    have hpoch : (a - 1) * (ascPochhammer ℝ n).eval a =
        (ascPochhammer ℝ n).eval (a - 1) * (a - 1 + (n : ℝ)) := by
      have h1 := eval_ascPochhammer_succ_left n (a - 1)
      rw [show (a - 1) + 1 = a by ring] at h1
      rw [← h1, ascPochhammer_succ_eval]
    have ha_eq : (ascPochhammer ℝ n).eval a =
        (ascPochhammer ℝ n).eval (a - 1) * (a - 1 + (n : ℝ)) / (a - 1) :=
      eq_div_of_mul_eq ha1' (by linarith)
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hcn : c + (n : ℝ) ≠ 0 := by positivity
    have hfn : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (ascPochhammer ℝ (n + 1)).eval 1) =
        ((ascPochhammer ℝ n).eval a / ((n + 1)! : ℝ)) *
          ((ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval (b + 1)) *
          ((ascPochhammer ℝ n).eval c / (ascPochhammer ℝ n).eval (c + 1)) by
      rw [ascPochhammer_eval_one_real (n + 1)]; ring,
      ascPochhammer_eval_div_succ_of_pos hb n, ascPochhammer_eval_div_succ_of_pos hc n, ha_eq]
    field_simp [ha1', hcb, hbn, hcn, hfn]; ring
  have ha2' : a - 2 ≠ 0 := sub_ne_zero.mpr ha2
  have hb1' : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hG3a : Real.Gamma (3 - a) = (2 - a) * Real.Gamma (2 - a) := by
    rw [show (3 - a : ℝ) = (2 - a) + 1 by ring]
    exact Real.Gamma_add_one (sub_ne_zero.mpr ha2.symm)
  have hGb_inv : (a - 1 - b) * (Real.Gamma (2 - a + b))⁻¹ = -((Real.Gamma (1 - a + b))⁻¹) := by
    rw [show (2 - a + b : ℝ) = (1 - a + b) + 1 by ring, show a - 1 - b = -(1 - a + b) by ring,
      neg_mul, ← inv_gamma_eq_self_mul_inv_gamma_add_one (1 - a + b)]
  have hGc_inv : (a - 1 - c) * (Real.Gamma (2 - a + c))⁻¹ = -((Real.Gamma (1 - a + c))⁻¹) := by
    rw [show (2 - a + c : ℝ) = (1 - a + c) + 1 by ring, show a - 1 - c = -(1 - a + c) by ring,
      neg_mul, ← inv_gamma_eq_self_mul_inv_gamma_add_one (1 - a + c)]
  have hval : (b * c / ((a - 1) * (c - b))) *
        ((a - 1 - b) * ((Real.Gamma (2 - (a - 1)) * Real.Gamma b /
            Real.Gamma (1 - (a - 1) + b) - 1) / (((a - 1) - 1) * (b - 1))) -
          (a - 1 - c) * ((Real.Gamma (2 - (a - 1)) * Real.Gamma c /
            Real.Gamma (1 - (a - 1) + c) - 1) / (((a - 1) - 1) * (c - 1)))) =
      (b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1) := by
    rw [show (2 - (a - 1) : ℝ) = 3 - a by ring,
      show (1 - (a - 1) + b : ℝ) = 2 - a + b by ring,
      show (1 - (a - 1) + c : ℝ) = 2 - a + c by ring,
      show ((a - 1) - 1 : ℝ) = a - 2 by ring, hG3a]
    simp only [div_eq_mul_inv]
    rw [show (a - 1 - b) * (((2 - a) * Real.Gamma (2 - a) * Real.Gamma b *
          (Real.Gamma (2 - a + b))⁻¹ - 1) * ((a - 2) * (b - 1))⁻¹) =
        (((2 - a) * Real.Gamma (2 - a) * Real.Gamma b *
          ((a - 1 - b) * (Real.Gamma (2 - a + b))⁻¹) - (a - 1 - b)) *
            ((a - 2) * (b - 1))⁻¹) by ring,
      show (a - 1 - c) * (((2 - a) * Real.Gamma (2 - a) * Real.Gamma c *
          (Real.Gamma (2 - a + c))⁻¹ - 1) * ((a - 2) * (c - 1))⁻¹) =
        (((2 - a) * Real.Gamma (2 - a) * Real.Gamma c *
          ((a - 1 - c) * (Real.Gamma (2 - a + c))⁻¹) - (a - 1 - c)) *
            ((a - 2) * (c - 1))⁻¹) by ring,
      hGb_inv, hGc_inv]
    set Ib := (Real.Gamma (1 - a + b))⁻¹
    set Ic := (Real.Gamma (1 - a + c))⁻¹
    simp only [← div_eq_mul_inv]
    field_simp [ha1', ha2', hb1', hc1', hcb]; ring
  exact hval ▸ hterm ▸ hs

/-- Summation (`tsum` form) of the $(n + 1)^{-1}$-weighted ${}_3F_2(a, b, c; b + 1, c + 1; 1)$
series for `a < 3`, `a ≠ 2`, `a ≠ 1`, `0 < b`, `0 < c`, `b ≠ 1`, `c ≠ 1`, `c ≠ b`. -/
theorem tsum_clausenWeighted_four {a b c : ℝ}
    (ha3 : a < 3) (ha2 : a ≠ 2) (ha1 : a ≠ 1) (hb : 0 < b) (hc : 0 < c)
    (hb1 : b ≠ 1) (hc1 : c ≠ 1) (hbc : c ≠ b) :
    (∑' n : ℕ,
        ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
          ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
            (ascPochhammer ℝ (n + 1)).eval 1)) =
      (b * c / ((a - 1) * (b - 1) * (c - 1))) *
        (Real.Gamma (2 - a) / (c - b) *
          ((c - 1) * Real.Gamma b / Real.Gamma (1 - a + b) -
            (b - 1) * Real.Gamma c / Real.Gamma (1 - a + c)) - 1) :=
  (hasSum_clausenWeighted_four ha3 ha2 ha1 hb hc hb1 hc1 hbc).tsum_eq

/-- Counterexample at the `Γ(2 - a)` pole `a = 2, b = 2, c = 3`: the $(n + 1)^{-1}$-weighted
series converges to `3`, whereas the closed-form Gamma formula fails (`Real.Gamma 0` pole /
evaluates to `-3 ≠ 3`). -/
theorem hasSum_clausenWeighted_four_at_two :
    HasSum (fun n : ℕ ↦
        ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (2 : ℝ) *
            (ascPochhammer ℝ n).eval (3 : ℝ)) /
          ((ascPochhammer ℝ n).eval (3 : ℝ) * (ascPochhammer ℝ n).eval (4 : ℝ) *
            (ascPochhammer ℝ (n + 1)).eval 1)) 3 ∧
      ((2 : ℝ) * 3 / (((2 : ℝ) - 1) * (2 - 1) * (3 - 1))) *
        (Real.Gamma (2 - 2) / (3 - 2) *
          ((3 - 1) * Real.Gamma 2 / Real.Gamma (1 - 2 + 2) -
            (2 - 1) * Real.Gamma 3 / Real.Gamma (1 - 2 + 3)) - 1) ≠ 3 := by
  have hpoch2 : ∀ n : ℕ, (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1)! : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
      push_cast; ring
  have hterm : (fun n : ℕ ↦
      ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (2 : ℝ) *
          (ascPochhammer ℝ n).eval (3 : ℝ)) /
        ((ascPochhammer ℝ n).eval (3 : ℝ) * (ascPochhammer ℝ n).eval (4 : ℝ) *
          (ascPochhammer ℝ (n + 1)).eval 1)) =
      fun n : ℕ ↦ (6 : ℝ) * (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) := by
    funext n
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have hfn : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show ((ascPochhammer ℝ n).eval (2 : ℝ) * (ascPochhammer ℝ n).eval (2 : ℝ) *
          (ascPochhammer ℝ n).eval (3 : ℝ)) /
        ((ascPochhammer ℝ n).eval (3 : ℝ) * (ascPochhammer ℝ n).eval (4 : ℝ) *
          (ascPochhammer ℝ (n + 1)).eval 1) =
        ((ascPochhammer ℝ n).eval (2 : ℝ) / (ascPochhammer ℝ (n + 1)).eval 1) *
          ((ascPochhammer ℝ n).eval (2 : ℝ) / (ascPochhammer ℝ n).eval ((2 : ℝ) + 1)) *
          ((ascPochhammer ℝ n).eval (3 : ℝ) / (ascPochhammer ℝ n).eval ((3 : ℝ) + 1)) by
      norm_num; ring,
      ascPochhammer_eval_one_real (n + 1),
      ascPochhammer_eval_div_succ_of_pos (by norm_num : (0 : ℝ) < 2) n,
      ascPochhammer_eval_div_succ_of_pos (by norm_num : (0 : ℝ) < 3) n, hpoch2 n]
    field_simp [hfn, hn2, hn3]; ring
  have htele : HasSum (fun n : ℕ ↦ (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3))) (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))]
    have hsum : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3))) =
        fun N : ℕ ↦ 1 / 2 - 1 / ((N : ℝ) + 2) := by
      ext N; induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hsum]
    have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
  refine ⟨?_, ?_⟩
  · rw [hterm]
    convert htele.mul_left 6 using 1
    norm_num
  · simp only [sub_self, Real.Gamma_zero, zero_div, zero_mul, zero_sub]
    norm_num

/-- Divergence of the $(n + 1)^{-1}$-weighted ${}_3F_2(a, b, c; b + 1, c + 1; 1)$ series across
the entire regime `3 ≤ a`, `0 < b`, `0 < c`. -/
theorem not_summable_clausenWeighted_four_of_three_le {a b c : ℝ}
    (ha : 3 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    ¬ Summable (fun n : ℕ ↦
      ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
        ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
          (ascPochhammer ℝ (n + 1)).eval 1)) := by
  set f : ℕ → ℝ := fun n ↦
    ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b * (ascPochhammer ℝ n).eval c) /
      ((ascPochhammer ℝ n).eval (b + 1) * (ascPochhammer ℝ n).eval (c + 1) *
        (ascPochhammer ℝ (n + 1)).eval 1)
  let K : ℝ := b * c / (2 * (b + 1) * (c + 1))
  have hK_pos : 0 < K := by positivity
  have hnot_harm : ¬ Summable (fun n : ℕ ↦ K * (1 / ((n : ℝ) + 1))) := by
    intro hsum
    have h1 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
      (hsum.mul_left K⁻¹).congr fun n ↦ by
        simp only [← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp
        (by simpa [Nat.cast_add, Nat.cast_one] using h1))
  have hpoch3 : ∀ n : ℕ, (ascPochhammer ℝ n).eval (3 : ℝ) = ((n + 2)! : ℝ) / 2 := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 2)]
      push_cast; ring
  intro hsum
  refine hnot_harm (Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum)
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfn_pos : (0 : ℝ) < ((n + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ha_ge : ((n : ℝ) + 1) / 2 ≤ (ascPochhammer ℝ n).eval a / ((n + 1)! : ℝ) := by
    have h3 : ((n + 2)! : ℝ) / 2 ≤ (ascPochhammer ℝ n).eval a := by
      rw [← hpoch3 n]
      exact ascPochhammer_mono_of_pos (by norm_num) ha n
    have hle1 : ((n : ℝ) + 1) / 2 ≤ ((n : ℝ) + 2) / 2 := by linarith
    have h2 : ((n : ℝ) + 2) / 2 = (((n + 2)! : ℝ) / 2) / ((n + 1)! : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]; push_cast; field_simp [hfn_pos.ne']; ring
    exact hle1.trans (h2 ▸ div_le_div_of_nonneg_right h3 hfn_pos.le)
  have hbn_pos : 0 < b + (n : ℝ) := by positivity
  have hcn_pos : 0 < c + (n : ℝ) := by positivity
  have hb_ge : b / ((b + 1) * ((n : ℝ) + 1)) ≤ b / (b + (n : ℝ)) := by
    gcongr; nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hc_ge : c / ((c + 1) * ((n : ℝ) + 1)) ≤ c / (c + (n : ℝ)) := by
    gcongr; nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hf_eq : f n =
      ((ascPochhammer ℝ n).eval a / ((n + 1)! : ℝ)) *
        (b / (b + (n : ℝ))) * (c / (c + (n : ℝ))) := by
    simp only [f]
    rw [← ascPochhammer_eval_div_succ_of_pos hb n,
      ← ascPochhammer_eval_div_succ_of_pos hc n, ascPochhammer_eval_one_real (n + 1)]; ring
  rw [hf_eq, show K * (1 / ((n : ℝ) + 1)) = (((n : ℝ) + 1) / 2) *
      (b / ((b + 1) * ((n : ℝ) + 1))) * (c / ((c + 1) * ((n : ℝ) + 1))) by
    simp only [K]; field_simp [hn_pos.ne']]
  have ha_nn : 0 ≤ (ascPochhammer ℝ n).eval a / ((n + 1)! : ℝ) :=
    div_nonneg (ascPochhammer_pos n a (by linarith)).le hfn_pos.le
  exact mul_le_mul (mul_le_mul ha_ge hb_ge (by positivity) ha_nn) hc_ge (by positivity)
    (mul_nonneg ha_nn (by positivity))

end Papers.arxiv_2301_12927

end
