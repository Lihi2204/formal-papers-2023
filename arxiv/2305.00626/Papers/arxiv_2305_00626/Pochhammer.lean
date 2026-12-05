module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell and Paul Levrie, "On two-term
   hypergeometric recursions with free lower parameters", arXiv:2305.00626,
   https://arxiv.org/abs/2305.00626. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Pochhammer Symbols, Chu-Style Ratios, Hypergeometric Series, and Gamma Identities

This module defines the rising factorial (`poch`), Chu-style Pochhammer ratios (`pochRatio`), and
generalized hypergeometric series (`genHypergeom`), establishes multiplication-step and
product-reduction identities, bridges `genHypergeom [a, b] [c]` to Mathlib's `₂F₁`, and records
the Euler reflection and Legendre duplication evaluations of `Real.Gamma` used throughout
`Papers/arxiv-2305.00626`.

## Main declarations

* `Papers.arxiv_2305_00626.poch`, `poch_def`, `poch_zero`, `poch_one`, `poch_succ`,
  `poch_succ_left`, `poch_add`, `poch_ne_zero`, `poch_pos`, `poch_neg_natCast_of_lt`,
  `poch_one_eq_factorial`, `poch_two_eq_factorial`, `poch_three_eq_factorial`, `poch_half_eq`,
  `poch_three_halves_eq`, `poch_eq_Gamma_div_Gamma`.
* `Papers.arxiv_2305_00626.prod_range_poch_linear`, `poch_two_mul_step`, `poch_three_mul_step`,
  `poch_four_mul_step`, `poch_five_mul_step`.
* `Papers.arxiv_2305_00626.pochRatio`, `pochRatio_def`, `pochRatio_zero`, `pochRatio_succ`,
  `prod_range_eq_pow_mul_pochRatio`, `prod_range_eq_pow_mul_pochRatio_mul_div`.
* `Papers.arxiv_2305_00626.genHypergeom`, `genHypergeom_def`,
  `genHypergeom_two_one_eq_ordinaryHypergeometric`.
* `Papers.arxiv_2305_00626.Gamma_one_third_mul_Gamma_two_thirds`,
  `Gamma_one_fourth_mul_Gamma_three_fourths`, `Gamma_one_sixth_mul_Gamma_five_sixths`,
  `Gamma_one_sixth_mul_Gamma_two_thirds`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`):
  - Section 2: `poch`, `pochRatio`, `genHypergeom`,
    `genHypergeom_two_one_eq_ordinaryHypergeometric`, and the Gamma reflection and duplication
    evaluations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Papers.arxiv_2305_00626

/-! ### Ascending Pochhammer symbols and multiplication identities -/

section Pochhammer

/-- The rising factorial (ascending Pochhammer symbol) `(a)_n = a (a + 1) ⋯ (a + n - 1)`. -/
def poch (a : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval a

/-- Unfolding lemma for `poch`. -/
theorem poch_def (a : ℝ) (n : ℕ) : poch a n = (ascPochhammer ℝ n).eval a := by rw [poch]

@[simp, grind =]
theorem poch_zero (a : ℝ) : poch a 0 = 1 := by simp [poch]

@[simp, grind =]
theorem poch_one (a : ℝ) : poch a 1 = a := by simp [poch]

/-- Right step recurrence `(a)_{n + 1} = (a)_n (a + n)`. -/
theorem poch_succ (a : ℝ) (n : ℕ) : poch a (n + 1) = poch a n * (a + n) :=
  ascPochhammer_succ_eval n a

/-- Left step recurrence `(a)_{n + 1} = a (a + 1)_n`. -/
theorem poch_succ_left (a : ℝ) (n : ℕ) : poch a (n + 1) = a * poch (a + 1) n := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [poch, ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp [poch]

/-- Addition law `(a)_{m + n} = (a)_m (a + m)_n`. -/
theorem poch_add (a : ℝ) (m n : ℕ) : poch a (m + n) = poch a m * poch (a + m) n := by
  have h1 : (X + (m : ℝ[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ ℝ) := by simp
  rw [poch, ← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]; simp [poch]

/-- The Pochhammer symbol `(a)_n` is nonzero whenever `a + k ≠ 0` for all `k < n`. -/
theorem poch_ne_zero {a : ℝ} {n : ℕ} (ha : ∀ k < n, a + k ≠ 0) : poch a n ≠ 0 := by
  rw [poch, Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, hk, hka⟩
  exact ha k hk (by linear_combination hka)

/-- The Pochhammer symbol `(a)_n` is strictly positive for positive `a`. -/
theorem poch_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < poch a n := ascPochhammer_pos n a ha

/-- For a nonpositive integer `-k` with `k < n`, the Pochhammer symbol `(-k)_n` vanishes. -/
theorem poch_neg_natCast_of_lt {k n : ℕ} (h : k < n) : poch (-(k : ℝ)) n = 0 :=
  ascPochhammer_eval_neg_natCast_of_lt h

/-- Factorial identity `(1)_n = n!`. -/
theorem poch_one_eq_factorial (n : ℕ) : poch 1 n = (n ! : ℝ) := by rw [poch, ascPochhammer_eval_one]

/-- Shifted factorial identity `(2)_n = (n + 1)!`. -/
theorem poch_two_eq_factorial (n : ℕ) : poch 2 n = ((n + 1)! : ℝ) := by
  have h := poch_succ_left 1 n; rw [poch_one_eq_factorial, one_mul, one_add_one_eq_two] at h
  exact h.symm

/-- Twice-shifted factorial identity `(3)_n = (n + 2)! / 2`. -/
theorem poch_three_eq_factorial (n : ℕ) : poch 3 n = ((n + 2)! : ℝ) / 2 := by
  have h := poch_succ_left 2 n; rw [poch_two_eq_factorial, show (2 : ℝ) + 1 = 3 by norm_num] at h
  linarith

/-- Half-integer Pochhammer identity `(1/2)_n = (2n)! / (4^n n!)`. -/
theorem poch_half_eq (n : ℕ) : poch (1 / 2) n = ((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [poch_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp [h4, hfac, hn1]; ring

/-- Three-halves Pochhammer identity `(3/2)_n = (2n + 1)! / (4^n n!)`. -/
theorem poch_three_halves_eq (n : ℕ) :
    poch (3 / 2) n = ((2 * n + 1)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ)) := by
  have h1 := poch_succ_left (1 / 2) n; have h2 := poch_succ (1 / 2) n
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1; rw [h1, poch_half_eq] at h2
  have hfac_succ : ((2 * n + 1)! : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n)! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [hfac_succ]; field_simp [h4, hfac] at h2 ⊢; linarith

/-- Gamma ratio representation `(a)_n = Γ(a + n) / Γ(a)` away from nonpositive integers. -/
theorem poch_eq_Gamma_div_Gamma {a : ℝ} (ha : ∀ k : ℕ, a ≠ -(k : ℝ)) (n : ℕ) :
    poch a n = Real.Gamma (a + n) / Real.Gamma a :=
  (Real.Gamma_add_nat_div_Gamma_eq a ha).symm

/-- Linear-step product identity `∏_{i < j} (c + d * i) = d ^ j * (c / d)_j` for `d ≠ 0`. -/
theorem prod_range_poch_linear (c : ℝ) {d : ℝ} (hd : d ≠ 0) (j : ℕ) :
    ∏ i ∈ Finset.range j, (c + d * i) = d ^ j * poch (c / d) j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.prod_range_succ, ih, pow_succ, poch_succ]; field_simp [hd]

/-- Duplication step identity `(c)_{2 j} = 4 ^ j * (c / 2)_j * ((c + 1) / 2)_j`. -/
theorem poch_two_mul_step (c : ℝ) (j : ℕ) :
    poch c (2 * j) = 4 ^ j * poch (c / 2) j * poch ((c + 1) / 2) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, poch_succ, poch_succ, ih,
      poch_succ, poch_succ, pow_succ]
    push_cast; ring

/-- Triplication step identity
`(c)_{3 j} = 27 ^ j * (c / 3)_j * ((c + 1) / 3)_j * ((c + 2) / 3)_j`. -/
theorem poch_three_mul_step (c : ℝ) (j : ℕ) :
    poch c (3 * j) =
      27 ^ j * poch (c / 3) j * poch ((c + 1) / 3) j * poch ((c + 2) / 3) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 3 * (j + 1) = ((3 * j + 1) + 1) + 1 by omega,
      poch_succ, poch_succ, poch_succ, ih, poch_succ, poch_succ, poch_succ, pow_succ]
    push_cast; ring

/-- Quadruplication step identity
`(c)_{4 j} = 256 ^ j * (c / 4)_j * ((c + 1) / 4)_j * ((c + 2) / 4)_j * ((c + 3) / 4)_j`. -/
theorem poch_four_mul_step (c : ℝ) (j : ℕ) :
    poch c (4 * j) =
      256 ^ j * poch (c / 4) j * poch ((c + 1) / 4) j * poch ((c + 2) / 4) j *
        poch ((c + 3) / 4) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 4 * (j + 1) = (((4 * j + 1) + 1) + 1) + 1 by omega,
      poch_succ, poch_succ, poch_succ, poch_succ, ih,
      poch_succ, poch_succ, poch_succ, poch_succ, pow_succ]
    push_cast; ring

/-- Quintuplication step identity
`(c)_{5 j} = 3125 ^ j * (c / 5)_j * ((c + 1) / 5)_j * ((c + 2) / 5)_j * ((c + 3) / 5)_j *
((c + 4) / 5)_j`. -/
theorem poch_five_mul_step (c : ℝ) (j : ℕ) :
    poch c (5 * j) =
      3125 ^ j * poch (c / 5) j * poch ((c + 1) / 5) j * poch ((c + 2) / 5) j *
        poch ((c + 3) / 5) j * poch ((c + 4) / 5) j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 5 * (j + 1) = ((((5 * j + 1) + 1) + 1) + 1) + 1 by omega,
      poch_succ, poch_succ, poch_succ, poch_succ, poch_succ, ih,
      poch_succ, poch_succ, poch_succ, poch_succ, poch_succ, pow_succ]
    push_cast; ring

private lemma list_prod_map_poch_succ (u : List ℝ) (n : ℕ) :
    (u.map (fun a ↦ poch a (n + 1))).prod =
      (u.map (fun a ↦ poch a n)).prod * (u.map (fun a ↦ a + (n : ℝ))).prod := by
  induction u with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons]; rw [poch_succ, ih]; ring

/-- Chu-style Pochhammer ratio `[u; l]_n = (∏_{a ∈ u} (a)_n) / (∏_{b ∈ l} (b)_n)`. -/
def pochRatio (u l : List ℝ) (n : ℕ) : ℝ :=
  (u.map (fun a ↦ poch a n)).prod / (l.map (fun b ↦ poch b n)).prod

/-- Unfolding lemma for `pochRatio`. -/
theorem pochRatio_def (u l : List ℝ) (n : ℕ) :
    pochRatio u l n = (u.map (fun a ↦ poch a n)).prod / (l.map (fun b ↦ poch b n)).prod := by
  rw [pochRatio]

@[simp, grind =]
theorem pochRatio_zero (u l : List ℝ) : pochRatio u l 0 = 1 := by
  have hmap : ∀ s : List ℝ, (s.map (fun a ↦ poch a 0)).prod = 1 := fun s ↦ by
    induction s <;> simp
  rw [pochRatio, hmap, hmap, div_one]

/-- Step recurrence for Chu-style Pochhammer ratios. -/
theorem pochRatio_succ (u l : List ℝ) (n : ℕ) :
    pochRatio u l (n + 1) =
      pochRatio u l n *
        ((u.map (fun a ↦ a + (n : ℝ))).prod / (l.map (fun b ↦ b + (n : ℝ))).prod) := by
  rw [pochRatio, pochRatio, list_prod_map_poch_succ, list_prod_map_poch_succ, mul_div_mul_comm]

/-- Product-to-Pochhammer-ratio identity when each factor matches a Chu-style step ratio. -/
theorem prod_range_eq_pow_mul_pochRatio {g : ℕ → ℝ} {rate : ℝ} {u l : List ℝ}
    (hstep : ∀ i : ℕ,
      g i = rate * ((u.map (fun a ↦ a + (i : ℝ))).prod / (l.map (fun b ↦ b + (i : ℝ))).prod))
    (j : ℕ) :
    ∏ i ∈ Finset.range j, g i = rate ^ j * pochRatio u l j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.prod_range_succ, ih, hstep j, pow_succ, pochRatio_succ]; ring

/-- Product-to-Pochhammer-ratio identity with a telescoping rational factor `w (i + 1) / w i`. -/
theorem prod_range_eq_pow_mul_pochRatio_mul_div {g w : ℕ → ℝ} {rate : ℝ} {u l : List ℝ}
    (hw : ∀ i : ℕ, w i ≠ 0)
    (hstep : ∀ i : ℕ,
      g i = rate * ((u.map (fun a ↦ a + (i : ℝ))).prod / (l.map (fun b ↦ b + (i : ℝ))).prod) *
        (w (i + 1) / w i)) (j : ℕ) :
    ∏ i ∈ Finset.range j, g i = rate ^ j * pochRatio u l j * (w j / w 0) := by
  induction j with
  | zero => simp [div_self (hw 0)]
  | succ j ih =>
    rw [Finset.prod_range_succ, ih, hstep j, pow_succ, pochRatio_succ]
    have hwj := hw j; have hw0 := hw 0; field_simp [hwj, hw0]

/-- Generalized hypergeometric series `ₚF_q [u; l | x] = ∑' n, [u; l]_n * x ^ n / n!`. -/
def genHypergeom (u l : List ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, pochRatio u l n * (x ^ n / (n ! : ℝ))

/-- Unfolding lemma for `genHypergeom`. -/
theorem genHypergeom_def (u l : List ℝ) (x : ℝ) :
    genHypergeom u l x = ∑' n : ℕ, pochRatio u l n * (x ^ n / (n ! : ℝ)) := by rw [genHypergeom]

/-- The `[a, b]` / `[c]` generalized hypergeometric series coincides with Mathlib's `₂F₁`. -/
theorem genHypergeom_two_one_eq_ordinaryHypergeometric (a b c x : ℝ) :
    genHypergeom [a, b] [c] x = ₂F₁ a b c x := by
  rw [genHypergeom, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [pochRatio, poch, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, smul_eq_mul, div_eq_mul_inv]
  ring

end Pochhammer

/-! ### Gamma reflection and duplication special values -/

section GammaValues

/-- Reflection evaluation `Γ(1/3) * Γ(2/3) = 2 π / √3`. -/
theorem Gamma_one_third_mul_Gamma_two_thirds :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  rw [href]; ring

/-- Reflection evaluation `Γ(1/4) * Γ(3/4) = √2 * π`. -/
theorem Gamma_one_fourth_mul_Gamma_three_fourths :
    Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.sqrt 2 * Real.pi := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at href
  rw [href]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Reflection evaluation `Γ(1/6) * Γ(5/6) = 2 π`. -/
theorem Gamma_one_sixth_mul_Gamma_five_sixths :
    Real.Gamma (1 / 6) * Real.Gamma (5 / 6) = 2 * Real.pi := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 6)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
    show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six] at href
  rw [href]; ring

/-- Duplication evaluation `Γ(1/6) * Γ(2/3) = Γ(1/3) * (2 : ℝ) ^ (2 / 3 : ℝ) * √π`. -/
theorem Gamma_one_sixth_mul_Gamma_two_thirds :
    Real.Gamma (1 / 6) * Real.Gamma (2 / 3) =
      Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  norm_num at hdup
  exact hdup

end GammaValues

end Papers.arxiv_2305_00626

end
