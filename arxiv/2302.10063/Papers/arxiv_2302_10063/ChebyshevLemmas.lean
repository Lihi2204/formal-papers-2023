/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Lorenzo Morini, "Super band
   gaps and periodic approximants of generalised Fibonacci tilings", arXiv:2302.10063 (v1),
   https://arxiv.org/abs/2302.10063. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chebyshev Polynomials `d_k` for Generalised Fibonacci Trace Maps

Formalization of the rescaled second-kind Chebyshev polynomial family `d_k(x)` defined in
(2.10) and its properties proved in Section 3.3 of Bryn Davies and Lorenzo Morini,
*Super band gaps and periodic approximants of generalised Fibonacci tilings*
(`arXiv:2302.10063v1`, `main.tex`).

## Main declarations

- **Definition and recurrence ((2.10))**:
  `Papers.arxiv_2302_10063.chebD`, `Papers.arxiv_2302_10063.chebD_def`,
  `Papers.arxiv_2302_10063.chebD_zero`, `Papers.arxiv_2302_10063.chebD_one`,
  `Papers.arxiv_2302_10063.chebD_succ_eq_S`,
  `Papers.arxiv_2302_10063.chebD_sub_one_eq_S`,
  `Papers.arxiv_2302_10063.chebD_add_two`, `Papers.arxiv_2302_10063.chebD_two`,
  `Papers.arxiv_2302_10063.chebD_three`, `Papers.arxiv_2302_10063.chebD_four`,
  `Papers.arxiv_2302_10063.chebD_five`, `Papers.arxiv_2302_10063.map_chebD`.
- **Closed-form Binet formulas and boundary values ((3.8), Lemma 3.3)**:
  `Papers.arxiv_2302_10063.chebD_eval_eq_binet_complex`,
  `Papers.arxiv_2302_10063.chebD_eval_eq_binet_complex_ofReal`,
  `Papers.arxiv_2302_10063.chebD_eval_eq_binet_real`,
  `Papers.arxiv_2302_10063.chebD_eval_two`.
- **Parity (Lemma 3.4)**:
  `Papers.arxiv_2302_10063.chebD_isEven_of_odd`,
  `Papers.arxiv_2302_10063.chebD_isOdd_of_even`,
  `Papers.arxiv_2302_10063.chebD_eval_neg`,
  `Papers.arxiv_2302_10063.abs_chebD_eval_neg`.
- **Positivity, derivatives, and tridiagonal determinants (Lemma 3.5)**:
  `Papers.arxiv_2302_10063.chebD_eval_nonneg_of_two_le`,
  `Papers.arxiv_2302_10063.chebD_eval_pos_of_two_le`,
  `Papers.arxiv_2302_10063.chebD_eval_eq_zero_iff`,
  `Papers.arxiv_2302_10063.chebD_derivative_eval_nonneg_of_two_le`,
  `Papers.arxiv_2302_10063.chebD_derivative_eval_pos_of_two_le`,
  `Papers.arxiv_2302_10063.chebD_derivative_eval_eq_zero_iff`,
  `Papers.arxiv_2302_10063.det_toeplitzTridiag_eq_chebD_succ`,
  `Papers.arxiv_2302_10063.det_toeplitzTridiag_sub_one_eq_chebD`,
  `Papers.arxiv_2302_10063.erratum_lem_dkpositive_deriv_one`,
  `Papers.arxiv_2302_10063.erratum_lem_dkpositive_det_shift`.
- **Lower bounds, monotonicity, and sandwich inequalities (Corollary 3.6, Lemma 3.7,
  Corollary 3.8, Lemma 3.9)**:
  `Papers.arxiv_2302_10063.two_le_abs_chebD_eval`,
  `Papers.arxiv_2302_10063.chebD_eval_mono_nat`,
  `Papers.arxiv_2302_10063.abs_chebD_eval_mono`,
  `Papers.arxiv_2302_10063.chebD_eval_sandwich_ge`,
  `Papers.arxiv_2302_10063.chebD_eval_sandwich`,
  `Papers.arxiv_2302_10063.two_mul_abs_chebD_eval_le_succ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10063v1`):
- Equation (2.10) (`L144–149`): `Papers.arxiv_2302_10063.chebD`, `chebD_def`, `chebD_zero`,
  `chebD_one`, `chebD_add_two`, `chebD_two`, `chebD_three`, `chebD_four`, `chebD_five`.
- Equation (3.8) (`L257–261`): `chebD_eval_eq_binet_complex`,
  `chebD_eval_eq_binet_complex_ofReal`, `chebD_eval_eq_binet_real`.
- Lemma 3.3 (`L263–272`): `chebD_eval_two`.
- Lemma 3.4 (`L276–284`): `chebD_isEven_of_odd`, `chebD_isOdd_of_even`,
  `chebD_eval_neg`, `abs_chebD_eval_neg`. (Textual note: `L277` accidentally repeats the
  `k` odd clause where `L280–283` states and proves both odd-`k` evenness and even-`k` oddness.)
- Lemma 3.5 (`L286–317`): `chebD_eval_nonneg_of_two_le`,
  `chebD_eval_pos_of_two_le`, `chebD_eval_eq_zero_iff`,
  `chebD_derivative_eval_nonneg_of_two_le`, `chebD_derivative_eval_pos_of_two_le`,
  `chebD_derivative_eval_eq_zero_iff`, `det_toeplitzTridiag_eq_chebD_succ`,
  `det_toeplitzTridiag_sub_one_eq_chebD`, `erratum_lem_dkpositive_deriv_one`,
  `erratum_lem_dkpositive_det_shift`.
- Corollary 3.6 (`L319–324`): `two_le_abs_chebD_eval`.
- Lemma 3.7 (`L326–337`): `chebD_eval_mono_nat`.
- Corollary 3.8 (`L341–343`): `abs_chebD_eval_mono`.
- Lemma 3.9 (`L347–361`): `chebD_eval_sandwich`, `chebD_eval_sandwich_ge`.
  (Commented-out draft lemma `lem:alphagrowth` at `L363–391` is not part of the compiled
  text and is excluded.)
-/

@[expose] public section

/-- A polynomial over a semiring is even if all of its odd-degree coefficients vanish. -/
def _root_.Polynomial.IsEven {R : Type*} [Semiring R] (p : Polynomial R) : Prop :=
  ∀ n : ℕ, Odd n → p.coeff n = 0

/-- A polynomial over a semiring is odd if all of its even-degree coefficients vanish. -/
def _root_.Polynomial.IsOdd {R : Type*} [Semiring R] (p : Polynomial R) : Prop :=
  ∀ n : ℕ, Even n → p.coeff n = 0

/-- The `k × k` tridiagonal Toeplitz matrix with diagonal entries `x` and first sub- and
super-diagonal entries `1`. -/
def _root_.Matrix.toeplitzTridiag {R : Type*} [Zero R] [One R] (k : ℕ) (x : R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦
    if i = j then x else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

namespace Papers.arxiv_2302_10063

section DefinitionAndRecurrence

/-- The shifted rescaled Chebyshev polynomial of the second kind `d_k` over a commutative ring `R`,
satisfying `d_0 = 0`, `d_1 = 1`, and `d_{k+2} = X * d_{k+1} - d_k`, realized as
`Polynomial.Chebyshev.S R ((k : ℤ) - 1)`. -/
noncomputable def chebD (R : Type*) [CommRing R] (k : ℕ) : Polynomial R :=
  Polynomial.Chebyshev.S R ((k : ℤ) - 1)

variable {R : Type*} [CommRing R]

/-- Definitional expansion of `Papers.arxiv_2302_10063.chebD` in terms of
`Polynomial.Chebyshev.S`. -/
theorem chebD_def (k : ℕ) :
    chebD R k = Polynomial.Chebyshev.S R ((k : ℤ) - 1) :=
  rfl

/-- Base case `k = 0`: `chebD R 0 = 0`. -/
@[simp, grind =]
theorem chebD_zero : chebD R 0 = 0 := by
  rw [chebD_def]
  simp

/-- Base case `k = 1`: `chebD R 1 = 1`. -/
@[simp, grind =]
theorem chebD_one : chebD R 1 = 1 := by
  rw [chebD_def]
  simp

/-- Index-shift bridge from `chebD R (k + 1)` to `Polynomial.Chebyshev.S R k`. -/
theorem chebD_succ_eq_S (k : ℕ) :
    chebD R (k + 1) = Polynomial.Chebyshev.S R (k : ℤ) := by
  rw [chebD_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Index-shift bridge from `chebD R (k - 1)` to `Polynomial.Chebyshev.S R ((k : ℤ) - 2)` for
`1 ≤ k`. -/
theorem chebD_sub_one_eq_S {k : ℕ} (hk : 1 ≤ k) :
    chebD R (k - 1) = Polynomial.Chebyshev.S R ((k : ℤ) - 2) := by
  rw [chebD_def, Nat.cast_sub hk, Nat.cast_one]
  congr 1
  ring

/-- Three-term recurrence for `chebD`: `chebD R (k + 2) = X * chebD R (k + 1) - chebD R k`. -/
theorem chebD_add_two (k : ℕ) :
    chebD R (k + 2) = Polynomial.X * chebD R (k + 1) - chebD R k := by
  rw [chebD_def, chebD_def, chebD_def]
  have h := Polynomial.Chebyshev.S_add_two R ((k : ℤ) - 1)
  have h1 : (k : ℤ) - 1 + 2 = ((k + 2 : ℕ) : ℤ) - 1 := by push_cast; ring
  have h2 : (k : ℤ) - 1 + 1 = ((k + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
  rwa [h1, h2] at h

/-- Explicit polynomial `chebD R 2 = X`. -/
theorem chebD_two : chebD R 2 = Polynomial.X := by
  rw [chebD_add_two 0, chebD_one, chebD_zero, mul_one, sub_zero]

/-- Explicit polynomial `chebD R 3 = X ^ 2 - 1`. -/
theorem chebD_three : chebD R 3 = Polynomial.X ^ 2 - 1 := by
  rw [chebD_add_two 1, chebD_two, chebD_one, sq]

/-- Explicit polynomial `chebD R 4 = X ^ 3 - 2 * X`. -/
theorem chebD_four : chebD R 4 = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  rw [chebD_add_two 2, chebD_three, chebD_two]
  ring

/-- Explicit polynomial `chebD R 5 = X ^ 4 - 3 * X ^ 2 + 1`. -/
theorem chebD_five : chebD R 5 = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  rw [chebD_add_two 3, chebD_four, chebD_three]
  ring

/-- Mapping coefficients of `chebD R k` along a ring homomorphism `f : R →+* S` yields
`chebD S k`. -/
@[simp]
theorem map_chebD {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) :
    (chebD R k).map f = chebD S k := by
  rw [chebD_def, chebD_def, Polynomial.Chebyshev.map_S]

end DefinitionAndRecurrence

section BinetAndBoundary

private lemma mul_chebD_eval_eq_binet_complex (z s : ℂ) (hs_sq : s ^ 2 = z ^ 2 - 4) (k : ℕ) :
    s * (chebD ℂ k).eval z = ((z + s) / 2) ^ k - ((z - s) / 2) ^ k := by
  set α : ℂ := (z + s) / 2
  set β : ℂ := (z - s) / 2
  have hα : α ^ 2 = z * α - 1 := by
    dsimp only [α]
    linear_combination hs_sq / 4
  have hβ : β ^ 2 = z * β - 1 := by
    dsimp only [β]
    linear_combination hs_sq / 4
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [chebD_one, Polynomial.eval_one, mul_one, pow_one]
    dsimp only [α, β]
    ring
  | more m ih0 ih1 =>
    have hrec : (chebD ℂ (m + 2)).eval z =
        z * (chebD ℂ (m + 1)).eval z - (chebD ℂ m).eval z := by
      rw [chebD_add_two]
      simp
    calc
      s * (chebD ℂ (m + 2)).eval z
          = z * (s * (chebD ℂ (m + 1)).eval z) - s * (chebD ℂ m).eval z := by
              rw [hrec]
              ring
      _ = z * (α ^ (m + 1) - β ^ (m + 1)) - (α ^ m - β ^ m) := by rw [ih1, ih0]
      _ = (z * α - 1) * α ^ m - (z * β - 1) * β ^ m := by ring
      _ = α ^ 2 * α ^ m - β ^ 2 * β ^ m := by rw [hα, hβ]
      _ = α ^ (m + 2) - β ^ (m + 2) := by ring

/-- Complex Binet formula for `chebD ℂ k`: for every `z s : ℂ` with `s ^ 2 = z ^ 2 - 4` and
`s ≠ 0`, `(chebD ℂ k).eval z = (((z + s) / 2) ^ k - ((z - s) / 2) ^ k) / s`. -/
theorem chebD_eval_eq_binet_complex {z s : ℂ} (hs_sq : s ^ 2 = z ^ 2 - 4) (hs : s ≠ 0)
    (k : ℕ) :
    (chebD ℂ k).eval z = (((z + s) / 2) ^ k - ((z - s) / 2) ^ k) / s :=
  eq_div_of_mul_eq hs (by rw [mul_comm]; exact mul_chebD_eval_eq_binet_complex z s hs_sq k)

/-- Complex Binet formula specialized to all positive real arguments `x ∈ (0, ∞) \ {2}`: there
exists a square root `s : ℂ` of `(x : ℂ) ^ 2 - 4` (`s ≠ 0`) giving the closed-form Binet
representation of `((chebD ℝ k).eval x : ℂ)` for every `k : ℕ`. -/
theorem chebD_eval_eq_binet_complex_ofReal {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ) \ {(2 : ℝ)}) :
    ∃ s : ℂ, s ^ 2 = (x : ℂ) ^ 2 - 4 ∧ s ≠ 0 ∧
      ∀ k : ℕ, (((chebD ℝ k).eval x : ℝ) : ℂ) =
        ((((x : ℂ) + s) / 2) ^ k - (((x : ℂ) - s) / 2) ^ k) / s := by
  have hx_pos : 0 < x := hx.1
  have hx_ne : x ≠ 2 := hx.2
  have hofReal :
      ∀ k : ℕ, (((chebD ℝ k).eval x : ℝ) : ℂ) = (chebD ℂ k).eval (x : ℂ) := fun k ↦ by
    rw [← map_chebD Complex.ofRealHom k]
    exact (Polynomial.eval_map_apply Complex.ofRealHom x).symm
  rcases hx_ne.lt_or_gt with hx_lt | hx_gt
  · set r : ℝ := Real.sqrt (4 - x ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
    have hr_sq : r ^ 2 = 4 - x ^ 2 := Real.sq_sqrt (by nlinarith)
    set s : ℂ := (r : ℂ) * Complex.I
    have hs_sq : s ^ 2 = (x : ℂ) ^ 2 - 4 := by
      calc
        s ^ 2 = ((r ^ 2 : ℝ) : ℂ) * Complex.I ^ 2 := by
          dsimp only [s]
          push_cast
          ring
        _ = ((4 - x ^ 2 : ℝ) : ℂ) * (-1) := by rw [hr_sq, Complex.I_sq]
        _ = (x : ℂ) ^ 2 - 4 := by
          push_cast
          ring
    have hs_ne : s ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') Complex.I_ne_zero
    refine ⟨s, hs_sq, hs_ne, fun k ↦ ?_⟩
    rw [hofReal k]
    exact chebD_eval_eq_binet_complex hs_sq hs_ne k
  · set r : ℝ := Real.sqrt (x ^ 2 - 4)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
    have hr_sq : r ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    refine ⟨(r : ℂ), ?_, Complex.ofReal_ne_zero.mpr hr_pos.ne', fun k ↦ ?_⟩
    · exact_mod_cast hr_sq
    · rw [hofReal k]
      exact chebD_eval_eq_binet_complex (by exact_mod_cast hr_sq)
        (Complex.ofReal_ne_zero.mpr hr_pos.ne') k

/-- Real Binet formula for `(chebD ℝ k).eval x` when `2 < x`. -/
theorem chebD_eval_eq_binet_real {x : ℝ} (hx : 2 < x) (k : ℕ) :
    (chebD ℝ k).eval x =
      (((x + Real.sqrt (x ^ 2 - 4)) / 2) ^ k - ((x - Real.sqrt (x ^ 2 - 4)) / 2) ^ k) /
        Real.sqrt (x ^ 2 - 4) := by
  set r : ℝ := Real.sqrt (x ^ 2 - 4)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hofReal : (((chebD ℝ k).eval x : ℝ) : ℂ) = (chebD ℂ k).eval (x : ℂ) := by
    rw [← map_chebD Complex.ofRealHom k]
    exact (Polynomial.eval_map_apply Complex.ofRealHom x).symm
  apply Complex.ofReal_inj.mp
  rw [hofReal, chebD_eval_eq_binet_complex (by exact_mod_cast hr_sq)
    (Complex.ofReal_ne_zero.mpr hr_pos.ne') k]
  push_cast
  rfl

/-- Boundary evaluation at `2` over any commutative ring `R`: `(chebD R k).eval 2 = (k : R)`. -/
@[simp]
theorem chebD_eval_two (R : Type*) [CommRing R] (k : ℕ) :
    (chebD R k).eval (2 : R) = (k : R) := by
  rw [chebD_def, Polynomial.Chebyshev.S_eval_two]
  push_cast
  ring

end BinetAndBoundary

section Parity

private lemma chebD_parity {R : Type*} [CommRing R] (k : ℕ) :
    (Odd k → (chebD R k).IsEven) ∧ (Even k → (chebD R k).IsOdd) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    refine ⟨fun h ↦ (Nat.not_odd_zero h).elim, fun _ n _ ↦ ?_⟩
    simp
  | one =>
    refine ⟨fun _ n hn ↦ ?_, fun h ↦ by cases h with | intro m hm => omega⟩
    have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
    simp [Polynomial.coeff_one, hn0]
  | more k ih0 ih1 =>
    constructor
    · intro hk n hn
      have hk0 : Odd k := by rcases hk with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have hk1 : Even (k + 1) := by rcases hk with ⟨m, hm⟩; exact ⟨m, by omega⟩
      rcases n with _ | m
      · exact (Nat.not_odd_zero hn).elim
      · have hm : Even m := by rcases hn with ⟨r, hr⟩; exact ⟨r, by omega⟩
        rw [chebD_add_two, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          ih1.2 hk1 m hm, ih0.1 hk0 (m + 1) hn, sub_zero]
    · intro hk n hn
      have hk0 : Even k := by rcases hk with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have hk1 : Odd (k + 1) := by rcases hk with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      rw [chebD_add_two, Polynomial.coeff_sub, ih0.2 hk0 n hn, sub_zero]
      rcases n with _ | m
      · simp
      · have hm : Odd m := by rcases hn with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        rw [Polynomial.coeff_X_mul, ih1.1 hk1 m hm]

/-- For `1 ≤ k` odd, `chebD R k` is an even polynomial (contains only even powers of `X`). -/
theorem chebD_isEven_of_odd {R : Type*} [CommRing R] {k : ℕ} (hk1 : 1 ≤ k) (hk : Odd k) :
    (chebD R k).IsEven := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  exact (chebD_parity (m + 1)).1 hk

/-- For `1 ≤ k` even, `chebD R k` is an odd polynomial (contains only odd powers of `X`). -/
theorem chebD_isOdd_of_even {R : Type*} [CommRing R] {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) :
    (chebD R k).IsOdd := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  exact (chebD_parity (m + 1)).2 hk

/-- Evaluation parity for `1 ≤ k` over any commutative ring `R`:
`(chebD R k).eval (-x) = (-1 : R) ^ (k - 1) * (chebD R k).eval x`. -/
theorem chebD_eval_neg {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) (x : R) :
    (chebD R k).eval (-x) = (-1 : R) ^ (k - 1) * (chebD R k).eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rw [Nat.add_sub_cancel]
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [chebD_two]
  | more m ih0 ih1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 by ring, chebD_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      show m + 1 + 1 = m + 1 + 1 from rfl]
    rw [ih1, ih0]
    ring

/-- Absolute-value reflection invariance over `ℝ`:
`|(chebD ℝ k).eval (-x)| = |(chebD ℝ k).eval x|` for all `k : ℕ` and `x : ℝ`. -/
theorem abs_chebD_eval_neg (k : ℕ) (x : ℝ) :
    |(chebD ℝ k).eval (-x)| = |(chebD ℝ k).eval x| := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [chebD_eval_neg hk x, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end Parity

section PositivityAndDeterminant

private lemma chebD_eval_ge_and_step {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    (k : ℝ) ≤ (chebD ℝ k).eval x ∧ (chebD ℝ k).eval x + 1 ≤ (chebD ℝ (k + 1)).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : (chebD ℝ (k + 2)).eval x =
        x * (chebD ℝ (k + 1)).eval x - (chebD ℝ k).eval x := by
      rw [chebD_add_two]; simp
    have hnn : 0 ≤ (chebD ℝ (k + 1)).eval x := by linarith [ih.1, ih.2]
    refine ⟨?_, ?_⟩
    · push_cast; linarith [ih.1, ih.2]
    · nlinarith [ih.2, hnn]

/-- For `2 ≤ x` and any `k : ℕ`, `0 ≤ (chebD ℝ k).eval x`. -/
theorem chebD_eval_nonneg_of_two_le {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    0 ≤ (chebD ℝ k).eval x := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact hk.trans (chebD_eval_ge_and_step hx k).1

/-- For `2 ≤ x` and `1 ≤ k`, `0 < (chebD ℝ k).eval x`. -/
theorem chebD_eval_pos_of_two_le {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    0 < (chebD ℝ k).eval x := by
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact hk'.trans_le (chebD_eval_ge_and_step hx k).1

/-- Exact vanishing characterization for `chebD` on `[2, ∞)`:
`(chebD ℝ k).eval x = 0 ↔ k = 0` whenever `2 ≤ x`. -/
theorem chebD_eval_eq_zero_iff {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    (chebD ℝ k).eval x = 0 ↔ k = 0 := by
  constructor
  · intro hz
    by_contra hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    exact (chebD_eval_pos_of_two_le hx hk1).ne' hz
  · rintro rfl
    simp

private lemma chebD_deriv_eval_nonneg_and_step {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    0 ≤ (chebD ℝ k).derivative.eval x ∧
      (chebD ℝ k).derivative.eval x ≤ (chebD ℝ (k + 1)).derivative.eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : (chebD ℝ (k + 2)).derivative.eval x =
        (chebD ℝ (k + 1)).eval x + x * (chebD ℝ (k + 1)).derivative.eval x -
          (chebD ℝ k).derivative.eval x := by
      rw [chebD_add_two, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_X]
      simp
    have hval : 0 < (chebD ℝ (k + 1)).eval x := chebD_eval_pos_of_two_le hx (by omega)
    refine ⟨ih.1.trans ih.2, ?_⟩
    nlinarith [ih.1, ih.2, hval]

/-- For `2 ≤ x` and any `k : ℕ`, the formal derivative `(chebD ℝ k).derivative.eval x` is
nonnegative. -/
theorem chebD_derivative_eval_nonneg_of_two_le {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    0 ≤ (chebD ℝ k).derivative.eval x :=
  (chebD_deriv_eval_nonneg_and_step hx k).1

/-- For `2 ≤ x` and `2 ≤ k`, the formal derivative `(chebD ℝ k).derivative.eval x` is strictly
positive. The threshold `2 ≤ k` is sharp since `(chebD ℝ 1).derivative = 0`. -/
theorem chebD_derivative_eval_pos_of_two_le {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    0 < (chebD ℝ k).derivative.eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hrec : (chebD ℝ (m + 2)).derivative.eval x =
      (chebD ℝ (m + 1)).eval x + x * (chebD ℝ (m + 1)).derivative.eval x -
        (chebD ℝ m).derivative.eval x := by
    rw [chebD_add_two, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X]
    simp
  have hval : 0 < (chebD ℝ (m + 1)).eval x := chebD_eval_pos_of_two_le hx (by omega)
  have hih := chebD_deriv_eval_nonneg_and_step hx m
  nlinarith [hih.1, hih.2, hval]

/-- Exact vanishing characterization for the derivative on `[2, ∞)`:
`(chebD ℝ k).derivative.eval x = 0 ↔ k ≤ 1` whenever `2 ≤ x`. -/
theorem chebD_derivative_eval_eq_zero_iff {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    (chebD ℝ k).derivative.eval x = 0 ↔ k ≤ 1 := by
  constructor
  · intro hz
    by_contra hk
    have hk2 : 2 ≤ k := by omega
    exact (chebD_derivative_eval_pos_of_two_le hx hk2).ne' hz
  · intro hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp

private lemma toeplitzTridiag_submatrix_zero_zero {R : Type*} [Zero R] [One R] (n : ℕ) (x : R) :
    (Matrix.toeplitzTridiag (n + 1) x).submatrix Fin.succ Fin.succ =
      Matrix.toeplitzTridiag n x := by
  ext i j
  simp [Matrix.toeplitzTridiag, Fin.ext_iff]

private lemma toeplitzTridiag_submatrix_zero_one_det {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ((Matrix.toeplitzTridiag (n + 2) x).submatrix Fin.succ
      (Fin.succAbove (Fin.succ 0))).det = (Matrix.toeplitzTridiag n x).det := by
  rw [Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · have hent :
        (Matrix.toeplitzTridiag (n + 2) x).submatrix Fin.succ
          (Fin.succAbove (Fin.succ 0)) 0 0 = 1 := by
      simp [Matrix.toeplitzTridiag, Fin.succAbove]
    have hsub :
        ((Matrix.toeplitzTridiag (n + 2) x).submatrix Fin.succ
          (Fin.succAbove (Fin.succ 0))).submatrix (Fin.succAbove 0) Fin.succ =
            Matrix.toeplitzTridiag n x := by
      ext i j
      simp [Matrix.toeplitzTridiag, Fin.succAbove_zero, Fin.ext_iff]
    rw [hent, hsub]
    simp
  · intro i _ hi
    have hi_pos : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hi)
    have h0 : ((0 : Fin (n + 2)) : ℕ) = 0 := rfl
    have hent : Matrix.toeplitzTridiag (n + 2) x i.succ 0 = 0 := by
      simp only [Matrix.toeplitzTridiag, Matrix.of_apply]
      rw [ite_eq_right (Fin.succ_ne_zero i), ite_eq_right]
      simp only [Fin.val_succ, h0]
      omega
    simp [hent]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Over any commutative ring `R`, the determinant of the `k × k` tridiagonal Toeplitz matrix
`Matrix.toeplitzTridiag k x` equals `(chebD R (k + 1)).eval x`. -/
theorem det_toeplitzTridiag_eq_chebD_succ {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (Matrix.toeplitzTridiag k x).det = (chebD R (k + 1)).eval x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Matrix.det_isEmpty]
  | one => simp [Matrix.toeplitzTridiag, chebD_two]
  | more k ih0 ih1 =>
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest :
        ∑ j : Fin k, (-1 : R) ^ (j.succ.succ : ℕ) *
            Matrix.toeplitzTridiag (k + 2) x 0 j.succ.succ *
            ((Matrix.toeplitzTridiag (k + 2) x).submatrix Fin.succ
              (Fin.succAbove j.succ.succ)).det = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : ((0 : Fin (k + 2)) : ℕ) = 0 := rfl
      have hent : Matrix.toeplitzTridiag (k + 2) x 0 j.succ.succ = 0 := by
        simp only [Matrix.toeplitzTridiag, Matrix.of_apply]
        rw [ite_eq_right (Fin.succ_ne_zero j.succ).symm, ite_eq_right]
        simp only [Fin.val_succ, h0]
        omega
      simp [hent]
    rw [hrest, add_zero]
    have h00 : Matrix.toeplitzTridiag (k + 2) x 0 0 = x := by
      simp [Matrix.toeplitzTridiag]
    have h01 : Matrix.toeplitzTridiag (k + 2) x 0 (Fin.succ 0) = 1 := by
      simp [Matrix.toeplitzTridiag]
    have hsub0 :
        (Matrix.toeplitzTridiag (k + 2) x).submatrix Fin.succ (Fin.succAbove 0) =
          Matrix.toeplitzTridiag (k + 1) x := by
      simpa [Fin.succAbove_zero] using toeplitzTridiag_submatrix_zero_zero (k + 1) x
    have hsub1 :
        ((Matrix.toeplitzTridiag (k + 2) x).submatrix Fin.succ
          (Fin.succAbove (Fin.succ 0))).det = (Matrix.toeplitzTridiag k x).det :=
      toeplitzTridiag_submatrix_zero_one_det k x
    rw [h00, h01, hsub0, hsub1, ih1, ih0]
    conv_rhs => rw [show k + 2 + 1 = (k + 1) + 2 by ring, chebD_add_two]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, mul_one,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    ring

/-- Over any commutative ring `R`, for `1 ≤ k`, `(chebD R k).eval x` is the determinant of the
`(k - 1) × (k - 1)` tridiagonal Toeplitz matrix `Matrix.toeplitzTridiag (k - 1) x`. -/
theorem det_toeplitzTridiag_sub_one_eq_chebD {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (x : R) :
    (Matrix.toeplitzTridiag (k - 1) x).det = (chebD R k).eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  exact det_toeplitzTridiag_eq_chebD_succ m x

/-- Counterexample showing that at `k = 1 ≠ 0`, `chebD ℝ 1 = 1` is constant and therefore
`(chebD ℝ 1).derivative.eval x = 0` for every `x ≥ 2`. -/
theorem erratum_lem_dkpositive_deriv_one :
    ∀ x : ℝ, 2 ≤ x → (chebD ℝ 1).derivative.eval x = 0 :=
  fun _ hx ↦ (chebD_derivative_eval_eq_zero_iff hx 1).mpr le_rfl

/-- Counterexample showing that at `k = 1` and `x = 3`, `(Matrix.toeplitzTridiag 1 3).det = 3`
whereas `(chebD ℝ 1).eval 3 = 1`, distinguishing `det (toeplitzTridiag k x)` from
`(chebD ℝ k).eval x`. -/
theorem erratum_lem_dkpositive_det_shift :
    (Matrix.toeplitzTridiag 1 (3 : ℝ)).det = 3 ∧
      (chebD ℝ 1).eval 3 = 1 ∧
      (Matrix.toeplitzTridiag 1 (3 : ℝ)).det ≠ (chebD ℝ 1).eval 3 := by
  have hdet : (Matrix.toeplitzTridiag 1 (3 : ℝ)).det = 3 := by
    rw [det_toeplitzTridiag_eq_chebD_succ, chebD_two, Polynomial.eval_X]
  have hval : (chebD ℝ 1).eval (3 : ℝ) = 1 := by simp
  refine ⟨hdet, hval, ?_⟩
  rw [hdet, hval]
  norm_num

end PositivityAndDeterminant

section GrowthAndSandwich

private lemma abs_chebD_eval_eq_eval_abs (k : ℕ) (x : ℝ) :
    |(chebD ℝ k).eval x| = |(chebD ℝ k).eval (|x|)| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, abs_chebD_eval_neg]

/-- Lower bound `2 ≤ |(chebD ℝ k).eval x|` whenever `2 ≤ k` and `2 ≤ |x|`. -/
theorem two_le_abs_chebD_eval {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 2 ≤ |x|) :
    2 ≤ |(chebD ℝ k).eval x| := by
  rw [abs_chebD_eval_eq_eval_abs, abs_of_nonneg (chebD_eval_nonneg_of_two_le hx k)]
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact hk'.trans (chebD_eval_ge_and_step hx k).1

/-- Monotonicity on `[2, ∞)`: `(chebD ℝ k).eval x ≤ (chebD ℝ (k + 1)).eval x` for all `k : ℕ`
whenever `2 ≤ x`. -/
theorem chebD_eval_mono_nat {x : ℝ} (hx : 2 ≤ x) (k : ℕ) :
    (chebD ℝ k).eval x ≤ (chebD ℝ (k + 1)).eval x := by
  linarith [(chebD_eval_ge_and_step hx k).2]

/-- Monotonicity of magnitudes for `2 ≤ |x|`:
`|(chebD ℝ k).eval x| ≤ |(chebD ℝ (k + 1)).eval x|` for all `k : ℕ`. -/
theorem abs_chebD_eval_mono {x : ℝ} (hx : 2 ≤ |x|) (k : ℕ) :
    |(chebD ℝ k).eval x| ≤ |(chebD ℝ (k + 1)).eval x| := by
  rw [abs_chebD_eval_eq_eval_abs k, abs_chebD_eval_eq_eval_abs (k + 1),
    abs_of_nonneg (chebD_eval_nonneg_of_two_le hx k),
    abs_of_nonneg (chebD_eval_nonneg_of_two_le hx (k + 1))]
  exact chebD_eval_mono_nat hx k

/-- Two-sided sandwich inequality for `2 ≤ |x|` and `1 ≤ k`:
`|(chebD ℝ (k + 1)).eval x| ≤ |x * (chebD ℝ k).eval x| ≤ 2 * |(chebD ℝ (k + 1)).eval x|`. -/
theorem chebD_eval_sandwich_ge {x : ℝ} (hx : 2 ≤ |x|) {k : ℕ} (hk : 1 ≤ k) :
    |(chebD ℝ (k + 1)).eval x| ≤ |x * (chebD ℝ k).eval x| ∧
      |x * (chebD ℝ k).eval x| ≤ 2 * |(chebD ℝ (k + 1)).eval x| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [abs_mul, abs_chebD_eval_eq_eval_abs (m + 1 + 1), abs_chebD_eval_eq_eval_abs (m + 1),
    abs_of_nonneg (chebD_eval_nonneg_of_two_le hx (m + 1 + 1)),
    abs_of_nonneg (chebD_eval_nonneg_of_two_le hx (m + 1))]
  have hrec : (chebD ℝ (m + 2)).eval |x| =
      |x| * (chebD ℝ (m + 1)).eval |x| - (chebD ℝ m).eval |x| := by
    rw [chebD_add_two]; simp
  have hnn : 0 ≤ (chebD ℝ m).eval |x| := chebD_eval_nonneg_of_two_le hx m
  have hmono : (chebD ℝ m).eval |x| ≤ (chebD ℝ (m + 1)).eval |x| := chebD_eval_mono_nat hx m
  have hnn1 : 0 ≤ (chebD ℝ (m + 1)).eval |x| := chebD_eval_nonneg_of_two_le hx (m + 1)
  constructor <;> nlinarith

/-- Two-sided sandwich inequality for `2 < |x|` and `1 ≤ k`:
`|(chebD ℝ (k + 1)).eval x| ≤ |x * (chebD ℝ k).eval x| ≤ 2 * |(chebD ℝ (k + 1)).eval x|`. -/
theorem chebD_eval_sandwich {x : ℝ} (hx : 2 < |x|) {k : ℕ} (hk : 1 ≤ k) :
    |(chebD ℝ (k + 1)).eval x| ≤ |x * (chebD ℝ k).eval x| ∧
      |x * (chebD ℝ k).eval x| ≤ 2 * |(chebD ℝ (k + 1)).eval x| :=
  chebD_eval_sandwich_ge hx.le hk

private lemma two_mul_chebD_eval_le_succ_of_five_halves_le {x : ℝ} (hx : 5 / 2 ≤ x) (k : ℕ) :
    2 * (chebD ℝ k).eval x ≤ (chebD ℝ (k + 1)).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : (chebD ℝ (k + 2)).eval x =
        x * (chebD ℝ (k + 1)).eval x - (chebD ℝ k).eval x := by
      rw [chebD_add_two]; simp
    have hnn : 0 ≤ (chebD ℝ (k + 1)).eval x := chebD_eval_nonneg_of_two_le (by linarith) (k + 1)
    nlinarith

/-- Doubling growth for `5 / 2 ≤ |x|`: `2 * |(chebD ℝ k).eval x| ≤ |(chebD ℝ (k + 1)).eval x|`
for every `k : ℕ`. -/
theorem two_mul_abs_chebD_eval_le_succ {x : ℝ} (hx : 5 / 2 ≤ |x|) (k : ℕ) :
    2 * |(chebD ℝ k).eval x| ≤ |(chebD ℝ (k + 1)).eval x| := by
  have hx2 : 2 ≤ |x| := by linarith
  rw [abs_chebD_eval_eq_eval_abs k, abs_chebD_eval_eq_eval_abs (k + 1),
    abs_of_nonneg (chebD_eval_nonneg_of_two_le hx2 k),
    abs_of_nonneg (chebD_eval_nonneg_of_two_le hx2 (k + 1))]
  exact two_mul_chebD_eval_le_succ_of_five_halves_le hx k

end GrowthAndSandwich

end Papers.arxiv_2302_10063
