module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Papers.arxiv_2304_02694.Defs

/-!
# Recursively Defined Polynomials: Evaluation, Degree, Integrality, and Real-Zero Negativity

Pointwise evaluation recurrences, $X$-divisibility (`divX`), exact degrees, leading coefficients,
monicity of $Q_n^g(X)$ and $n!\, P_n^g(X)$, non-negative integer coefficients of $n!\, P_n(X)$,
algebraic integrality of D'Arcais roots, and strict negativity of nontrivial real zeros from
B. Heim, M. Neuhauser, and R. Tröger, *Zeros Transfer For Recursively defined Polynomials*
(`arXiv:2304.02694v1`, `HNT_2023_Transfer_04042023.tex`).

## Main declarations
- Evaluation recurrences and $X$-divisibility: `eval_recPoly_of_pos`, `mul_eval_recPoly_eq_mul_sum`,
  `X_dvd_recPoly`, `X_mul_divX_recPoly`, `divX_recPoly_of_pos`, `divX_volterraPoly_of_pos`,
  `eval_divX_recPoly_eq_div`, `eval_zero_divX_recPoly_of_pos`.
- Degree, leading coefficient, and monicity: `natDegree_recPoly`, `degree_recPoly`,
  `leadingCoeff_recPoly`, `monic_volterraPoly`, `leadingCoeff_hereditaryPoly`,
  `monic_C_factorial_mul_hereditaryPoly`, `monic_C_factorial_mul_dArcaisPoly`.
- Integrality of $n!\, P_n(X)$ and algebraic-integer zeros: `scaledDArcaisIntPoly`,
  `coeff_scaledDArcaisIntPoly_nonneg`, `map_scaledDArcaisIntPoly`, `monic_scaledDArcaisIntPoly`,
  `isIntegral_int_of_eval_dArcaisPoly_eq_zero`.
- Coefficient non-negativity and real-zero negativity: `coeff_recPoly_nonneg`,
  `eval_recPoly_pos_of_pos`, `neg_of_eval_recPoly_eq_zero`, `nonpos_of_eval_divX_recPoly_eq_zero`,
  `neg_of_eval_divX_recPoly_eq_zero`.

## Source correspondence
Source file: `HNT_2023_Transfer_04042023.tex`
(`arXiv:2304.02694v1`):
- Section 1, degree, monicity of $n!\, P_n(z)$, non-negative integer coefficients, and algebraic
  integrality of zeros (lines 206, 220–222): `natDegree_dArcaisPoly`, `degree_dArcaisPoly`,
  `monic_C_factorial_mul_dArcaisPoly`, `scaledDArcaisIntPoly`, `coeff_scaledDArcaisIntPoly_nonneg`,
  `map_scaledDArcaisIntPoly`, `monic_scaledDArcaisIntPoly`,
  `isIntegral_int_of_eval_dArcaisPoly_eq_zero`.
- Section 1.2, non-negative real coefficients and negativity of nontrivial real zeros
  (lines 465–466): `coeff_recPoly_nonneg`, `eval_recPoly_pos_of_pos`,
  `neg_of_eval_recPoly_eq_zero`, `nonpos_of_eval_divX_recPoly_eq_zero`,
  `neg_of_eval_divX_recPoly_eq_zero`.

## Formalization Notes
None.
-/

public section

open Polynomial
open scoped Nat Polynomial

namespace Papers.arxiv_2304_02694

/-! ### Evaluation recurrences and `X`-divisibility -/

section EvalAndDivX
variable {K : Type*} [Field K]

@[grind =] theorem eval_recPoly_zero (g h : ℕ → K) (x : K) :
    (recPoly g h 0).eval x = 1 := by simp

/-- Pointwise evaluation recurrence for `recPoly g h (n + 1)` at `x : K`. -/
theorem eval_recPoly_succ (g h : ℕ → K) (n : ℕ) (x : K) :
    (recPoly g h (n + 1)).eval x =
      (x / h (n + 1)) * ∑ k ∈ Finset.Icc 1 (n + 1), g k * (recPoly g h (n + 1 - k)).eval x := by
  rw [recPoly_succ, eval_mul, eval_mul, eval_C, eval_X, one_div_mul_eq_div, eval_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [eval_mul, eval_C]

/-- Pointwise evaluation recurrence for `recPoly g h n` (`1 ≤ n`). -/
theorem eval_recPoly_of_pos (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (recPoly g h n).eval x =
      (x / h n) * ∑ k ∈ Finset.Icc 1 n, g k * (recPoly g h (n - k)).eval x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact eval_recPoly_succ g h m x

/-- Cleared-denominator evaluation recurrence for `recPoly g h n` when `1 ≤ n` and `h n ≠ 0`. -/
theorem mul_eval_recPoly_eq_mul_sum (g : ℕ → K) {h : ℕ → K} {n : ℕ} (hn : 1 ≤ n)
    (hh : h n ≠ 0) (x : K) :
    h n * (recPoly g h n).eval x =
      x * ∑ k ∈ Finset.Icc 1 n, g k * (recPoly g h (n - k)).eval x := by
  have hev := congrArg (eval x) (C_mul_recPoly_eq_X_mul_sum g hn hh)
  rw [eval_mul, eval_C, eval_mul, eval_X, eval_finsetSum] at hev
  rw [hev]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [eval_mul, eval_C]

/-- Pointwise evaluation of `recPoly g h 1`. -/
theorem eval_recPoly_one (g h : ℕ → K) (x : K) :
    (recPoly g h 1).eval x = (g 1 / h 1) * x := by simp [recPoly_one]

/-- Pointwise evaluation of `recPoly g h 2` when `g` and `h` are normalized. -/
theorem eval_recPoly_two_of_isNormalizedArith {g h : ℕ → K} (hg : IsNormalizedArith g)
    (hh : IsNormalizedArith h) (x : K) :
    (recPoly g h 2).eval x = (x / h 2) * (x + g 2) := by
  rw [recPoly_two_of_isNormalizedArith hg hh, eval_mul, eval_mul, eval_C, eval_X, eval_add,
    eval_X, eval_C, one_div_mul_eq_div]

@[grind =] theorem eval_hereditaryPoly_zero (g : ℕ → K) (x : K) :
    (hereditaryPoly g 0).eval x = 1 := by simp

/-- Pointwise evaluation recurrence for `hereditaryPoly g (n + 1)`. -/
theorem eval_hereditaryPoly_succ (g : ℕ → K) (n : ℕ) (x : K) :
    (hereditaryPoly g (n + 1)).eval x =
      (x / ((n + 1 : ℕ) : K)) *
        ∑ k ∈ Finset.Icc 1 (n + 1), g k * (hereditaryPoly g (n + 1 - k)).eval x := by
  simp only [hereditaryPoly_def]
  exact eval_recPoly_succ g (fun k : ℕ ↦ (k : K)) n x

/-- Pointwise evaluation recurrence for `hereditaryPoly g n` (`1 ≤ n`). -/
theorem eval_hereditaryPoly_of_pos (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (hereditaryPoly g n).eval x =
      (x / (n : K)) * ∑ k ∈ Finset.Icc 1 n, g k * (hereditaryPoly g (n - k)).eval x := by
  simp only [hereditaryPoly_def]
  exact eval_recPoly_of_pos g (fun k : ℕ ↦ (k : K)) hn x

/-- Cleared-denominator evaluation recurrence for `hereditaryPoly` in characteristic zero. -/
theorem mul_eval_hereditaryPoly_eq_mul_sum [CharZero K] (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n)
    (x : K) :
    (n : K) * (hereditaryPoly g n).eval x =
      x * ∑ k ∈ Finset.Icc 1 n, g k * (hereditaryPoly g (n - k)).eval x := by
  simp only [hereditaryPoly_def]
  exact mul_eval_recPoly_eq_mul_sum g hn (Nat.cast_ne_zero.mpr (by omega)) x

@[grind =] theorem eval_volterraPoly_zero (g : ℕ → K) (x : K) :
    (volterraPoly g 0).eval x = 1 := by simp

/-- Pointwise evaluation recurrence for `volterraPoly g (n + 1)`. -/
theorem eval_volterraPoly_succ (g : ℕ → K) (n : ℕ) (x : K) :
    (volterraPoly g (n + 1)).eval x =
      x * ∑ k ∈ Finset.Icc 1 (n + 1), g k * (volterraPoly g (n + 1 - k)).eval x := by
  simp only [volterraPoly_def]
  have hev := eval_recPoly_succ g (fun _ ↦ (1 : K)) n x
  rw [div_one] at hev; exact hev

/-- Pointwise evaluation recurrence for `volterraPoly g n` (`1 ≤ n`). -/
theorem eval_volterraPoly_of_pos (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (volterraPoly g n).eval x =
      x * ∑ k ∈ Finset.Icc 1 n, g k * (volterraPoly g (n - k)).eval x := by
  simp only [volterraPoly_def]
  have hev := eval_recPoly_of_pos g (fun _ ↦ (1 : K)) hn x
  rw [div_one] at hev; exact hev

@[grind =] theorem eval_dArcaisPoly_zero (x : K) : (dArcaisPoly K 0).eval x = 1 := by simp

/-- Pointwise evaluation recurrence for `dArcaisPoly K (n + 1)`. -/
theorem eval_dArcaisPoly_succ (n : ℕ) (x : K) :
    (dArcaisPoly K (n + 1)).eval x =
      (x / ((n + 1 : ℕ) : K)) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (ArithmeticFunction.sigma 1 k : K) * (dArcaisPoly K (n + 1 - k)).eval x := by
  simp only [dArcaisPoly_def]
  exact eval_hereditaryPoly_succ _ n x

/-- Pointwise evaluation recurrence for `dArcaisPoly K n` (`1 ≤ n`). -/
theorem eval_dArcaisPoly_of_pos {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (dArcaisPoly K n).eval x =
      (x / (n : K)) *
        ∑ k ∈ Finset.Icc 1 n,
          (ArithmeticFunction.sigma 1 k : K) * (dArcaisPoly K (n - k)).eval x := by
  simp only [dArcaisPoly_def]
  exact eval_hereditaryPoly_of_pos _ hn x

/-- Cleared-denominator evaluation recurrence for `dArcaisPoly` in characteristic zero. -/
theorem mul_eval_dArcaisPoly_eq_mul_sum [CharZero K] {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (n : K) * (dArcaisPoly K n).eval x =
      x * ∑ k ∈ Finset.Icc 1 n,
        (ArithmeticFunction.sigma 1 k : K) * (dArcaisPoly K (n - k)).eval x := by
  simp only [dArcaisPoly_def]
  exact mul_eval_hereditaryPoly_eq_mul_sum _ hn x

@[simp] theorem eval_zero_recPoly_of_pos (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (recPoly g h n).eval 0 = 0 := by rw [eval_recPoly_of_pos g h hn, zero_div, zero_mul]

@[simp] theorem eval_zero_hereditaryPoly_of_pos (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (hereditaryPoly g n).eval 0 = 0 := by
  rw [hereditaryPoly_def, eval_zero_recPoly_of_pos g _ hn]

@[simp] theorem eval_zero_volterraPoly_of_pos (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (volterraPoly g n).eval 0 = 0 := by
  rw [volterraPoly_def, eval_zero_recPoly_of_pos g _ hn]

@[simp] theorem eval_zero_dArcaisPoly_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (dArcaisPoly K n).eval 0 = 0 := by
  rw [dArcaisPoly_def, eval_zero_hereditaryPoly_of_pos _ hn]

@[simp] theorem coeff_recPoly_zero_of_pos (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (recPoly g h n).coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_recPoly_of_pos g h hn]

/-- Every positive-degree `recPoly g h n` (`1 ≤ n`) is divisible by `X`. -/
theorem X_dvd_recPoly (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) : X ∣ recPoly g h n := by
  rw [X_dvd_iff]; exact coeff_recPoly_zero_of_pos g h hn

/-- Every positive-degree `hereditaryPoly g n` (`1 ≤ n`) is divisible by `X`. -/
theorem X_dvd_hereditaryPoly (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) : X ∣ hereditaryPoly g n := by
  rw [hereditaryPoly_def]; exact X_dvd_recPoly g _ hn

/-- Every positive-degree `volterraPoly g n` (`1 ≤ n`) is divisible by `X`. -/
theorem X_dvd_volterraPoly (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) : X ∣ volterraPoly g n := by
  rw [volterraPoly_def]; exact X_dvd_recPoly g _ hn

/-- Every positive-degree `dArcaisPoly K n` (`1 ≤ n`) is divisible by `X`. -/
theorem X_dvd_dArcaisPoly {n : ℕ} (hn : 1 ≤ n) : X ∣ dArcaisPoly K n := by
  rw [dArcaisPoly_def]; exact X_dvd_hereditaryPoly _ hn

/-- Factorization `X * (recPoly g h n).divX = recPoly g h n` for `1 ≤ n`. -/
theorem X_mul_divX_recPoly (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    X * (recPoly g h n).divX = recPoly g h n := by
  simpa [coeff_recPoly_zero_of_pos g h hn] using X_mul_divX_add (recPoly g h n)

/-- Explicit formula for `(recPoly g h n).divX` (`P_n^{g,h}(X) / X`) when `1 ≤ n`. -/
theorem divX_recPoly_of_pos (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (recPoly g h n).divX =
      C (1 / h n) * ∑ k ∈ Finset.Icc 1 n, C (g k) * recPoly g h (n - k) := by
  rw [recPoly_of_pos g h hn, mul_comm (C (1 / h n)) X, mul_assoc]
  ext m
  rw [coeff_divX, coeff_X_mul]

/-- Explicit formula for `(volterraPoly g n).divX` when `1 ≤ n`. -/
theorem divX_volterraPoly_of_pos (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (volterraPoly g n).divX = ∑ k ∈ Finset.Icc 1 n, C (g k) * volterraPoly g (n - k) := by
  simp only [volterraPoly_def]
  rw [divX_recPoly_of_pos g _ hn, div_one, C_1, one_mul]

/-- Away from `x = 0`, evaluating `(recPoly g h n).divX` divides `(recPoly g h n).eval x` by `x`. -/
theorem eval_divX_recPoly_eq_div (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) {x : K} (hx : x ≠ 0) :
    (recPoly g h n).divX.eval x = (recPoly g h n).eval x / x := by
  have hev := congrArg (eval x) (X_mul_divX_recPoly g h hn)
  rw [eval_mul, eval_X] at hev
  rw [← hev, mul_div_cancel_left₀ _ hx]

/-- Away from `x = 0`, `(hereditaryPoly g n).divX.eval x = (hereditaryPoly g n).eval x / x`. -/
theorem eval_divX_hereditaryPoly_eq_div (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) {x : K} (hx : x ≠ 0) :
    (hereditaryPoly g n).divX.eval x = (hereditaryPoly g n).eval x / x := by
  simp only [hereditaryPoly_def]
  exact eval_divX_recPoly_eq_div g _ hn hx

/-- Away from `x = 0`, `(volterraPoly g n).divX.eval x = (volterraPoly g n).eval x / x`. -/
theorem eval_divX_volterraPoly_eq_div (g : ℕ → K) {n : ℕ} (hn : 1 ≤ n) {x : K} (hx : x ≠ 0) :
    (volterraPoly g n).divX.eval x = (volterraPoly g n).eval x / x := by
  simp only [volterraPoly_def]
  exact eval_divX_recPoly_eq_div g _ hn hx

/-- Away from `x = 0`, `(dArcaisPoly K n).divX.eval x = (dArcaisPoly K n).eval x / x`. -/
theorem eval_divX_dArcaisPoly_eq_div {n : ℕ} (hn : 1 ≤ n) {x : K} (hx : x ≠ 0) :
    (dArcaisPoly K n).divX.eval x = (dArcaisPoly K n).eval x / x := by
  simp only [dArcaisPoly_def]
  exact eval_divX_hereditaryPoly_eq_div _ hn hx

@[simp] theorem eval_zero_divX_recPoly_of_pos (g h : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    (recPoly g h n).divX.eval 0 = g n / h n := by
  rw [divX_recPoly_of_pos g h hn, eval_mul, eval_C, eval_finsetSum]
  have hsum :
      (∑ k ∈ Finset.Icc 1 n, (C (g k) * recPoly g h (n - k)).eval 0) = g n := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      obtain ⟨_, hkle⟩ := Finset.mem_Icc.mp hk
      rw [eval_mul, eval_C, eval_zero_recPoly_of_pos g h (by omega), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot
  rw [hsum, one_div_mul_eq_div]

end EvalAndDivX

/-! ### Degree, leading coefficient, and monicity -/

section DegreeAndLeadingCoeff
variable {K : Type*} [Field K]

/-- Unconditional degree bound `(recPoly g h n).natDegree ≤ n` for all `g, h : ℕ → K` and
`n : ℕ`. -/
theorem natDegree_recPoly_le (g h : ℕ → K) (n : ℕ) : (recPoly g h n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    cases n with
    | zero => rw [recPoly_zero, coeff_one, ite_eq_right (by omega)]
    | succ m =>
      cases j with
      | zero => omega
      | succ i =>
        rw [recPoly_succ, mul_comm (C (1 / h (m + 1))) X, mul_assoc, coeff_X_mul,
          coeff_C_mul, finsetSum_coeff]
        have hzero :
            (∑ k ∈ Finset.Icc 1 (m + 1), (C (g k) * recPoly g h (m + 1 - k)).coeff i) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
          rw [coeff_C_mul,
            coeff_eq_zero_of_natDegree_lt ((ih (m + 1 - k) (by omega)).trans_lt (by omega)),
            mul_zero]
        rw [hzero, mul_zero]

/-- Unconditional formula for the `n`-th coefficient of `recPoly g h n`:
$[X^n] P_n^{g,h}(X) = g(1)^n / \prod_{k=1}^n h(k)$. -/
theorem coeff_recPoly_self (g h : ℕ → K) (n : ℕ) :
    (recPoly g h n).coeff n = g 1 ^ n / ∏ k ∈ Finset.Icc 1 n, h k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [recPoly_succ, mul_comm (C (1 / h (m + 1))) X, mul_assoc, coeff_X_mul, coeff_C_mul,
      finsetSum_coeff]
    have hsum :
        (∑ k ∈ Finset.Icc 1 (m + 1), (C (g k) * recPoly g h (m + 1 - k)).coeff m) =
          g 1 * (recPoly g h m).coeff m := by
      rw [Finset.sum_eq_single 1]
      · rw [Nat.add_sub_cancel, coeff_C_mul]
      · intro k hk hk1
        obtain ⟨hk_ge, _⟩ := Finset.mem_Icc.mp hk
        rw [coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt
            ((natDegree_recPoly_le g h (m + 1 - k)).trans_lt (by omega)),
          mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsum, ih, hIcc, Finset.prod_insert hnot, pow_succ']
    simp only [div_eq_mul_inv, mul_inv]
    ring

/-- When `g 1 ≠ 0` and `h k ≠ 0` for `1 ≤ k ≤ n`, `recPoly g h n` is non-zero. -/
theorem recPoly_ne_zero {g h : ℕ → K} {n : ℕ} (hg1 : g 1 ≠ 0)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    recPoly g h n ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : K[X] ↦ p.coeff n) h0
  rw [coeff_zero, coeff_recPoly_self] at hc
  have hprod : (∏ k ∈ Finset.Icc 1 n, h k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk; exact hh k hk1 hkn
  exact div_ne_zero (pow_ne_zero n hg1) hprod hc

/-- Exact `natDegree` of `recPoly g h n` when `g 1 ≠ 0` and `h k ≠ 0` on `1 ≤ k ≤ n`. -/
theorem natDegree_recPoly {g h : ℕ → K} {n : ℕ} (hg1 : g 1 ≠ 0)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (recPoly g h n).natDegree = n := by
  refine le_antisymm (natDegree_recPoly_le g h n) (le_natDegree_of_ne_zero ?_)
  rw [coeff_recPoly_self]
  exact div_ne_zero (pow_ne_zero n hg1) (Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk; exact hh k hk1 hkn)

/-- Exact `degree` of `recPoly g h n` when `g 1 ≠ 0` and `h k ≠ 0` on `1 ≤ k ≤ n`. -/
theorem degree_recPoly {g h : ℕ → K} {n : ℕ} (hg1 : g 1 ≠ 0)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (recPoly g h n).degree = n := by
  rw [degree_eq_natDegree (recPoly_ne_zero hg1 hh), natDegree_recPoly hg1 hh]

/-- Leading coefficient of `recPoly g h n`:
$\mathrm{lc}(P_n^{g,h}) = g(1)^n / \prod_{k=1}^n h(k)$ when `g 1 ≠ 0` and `h k ≠ 0`
(`1 ≤ k ≤ n`). -/
theorem leadingCoeff_recPoly {g h : ℕ → K} {n : ℕ} (hg1 : g 1 ≠ 0)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (recPoly g h n).leadingCoeff = g 1 ^ n / ∏ k ∈ Finset.Icc 1 n, h k := by
  rw [leadingCoeff, natDegree_recPoly hg1 hh, coeff_recPoly_self]

/-- For `1 ≤ n`, `(recPoly g h n).divX` is non-zero whenever `g 1 ≠ 0` and `h k ≠ 0` on
`1 ≤ k ≤ n`. -/
theorem divX_recPoly_ne_zero {g h : ℕ → K} {n : ℕ} (hn : 1 ≤ n) (hg1 : g 1 ≠ 0)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (recPoly g h n).divX ≠ 0 := by
  intro h0
  apply recPoly_ne_zero hg1 hh
  rw [← X_mul_divX_recPoly g h hn, h0, mul_zero]

/-- `(recPoly g h n).divX` has `natDegree` equal to `n - 1` whenever `g 1 ≠ 0` and `h k ≠ 0` on
`1 ≤ k ≤ n`. -/
theorem natDegree_divX_recPoly {g h : ℕ → K} {n : ℕ} (hg1 : g 1 ≠ 0)
    (hh : ∀ k, 1 ≤ k → k ≤ n → h k ≠ 0) :
    (recPoly g h n).divX.natDegree = n - 1 := by
  rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_recPoly hg1 hh]

/-- When `g` is normalized (`g 1 = 1`), every Volterra polynomial `volterraPoly g n` is monic. -/
theorem monic_volterraPoly {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    (volterraPoly g n).Monic := by
  rw [Monic, volterraPoly_def, leadingCoeff_recPoly hg.ne_zero (fun _ _ _ ↦ one_ne_zero),
    isNormalizedArith_iff.mp hg, one_pow, Finset.prod_const_one, div_one]

/-- When `g` is normalized, `volterraPoly g n` is non-zero. -/
theorem volterraPoly_ne_zero {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    volterraPoly g n ≠ 0 := (monic_volterraPoly hg n).ne_zero

/-- When `g` is normalized, `(volterraPoly g n).natDegree = n`. -/
theorem natDegree_volterraPoly {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    (volterraPoly g n).natDegree = n := by
  rw [volterraPoly_def]
  exact natDegree_recPoly hg.ne_zero fun _ _ _ ↦ one_ne_zero

/-- When `g` is normalized, `(volterraPoly g n).degree = n`. -/
theorem degree_volterraPoly {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    (volterraPoly g n).degree = n := by
  rw [volterraPoly_def]
  exact degree_recPoly hg.ne_zero fun _ _ _ ↦ one_ne_zero

/-- When `g` is normalized, `(volterraPoly g n).leadingCoeff = 1`. -/
theorem leadingCoeff_volterraPoly {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    (volterraPoly g n).leadingCoeff = 1 :=
  monic_volterraPoly hg n

/-- When `g` is normalized, `(volterraPoly g n).divX.natDegree = n - 1`. -/
theorem natDegree_divX_volterraPoly {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    (volterraPoly g n).divX.natDegree = n - 1 := by
  rw [volterraPoly_def]
  exact natDegree_divX_recPoly hg.ne_zero fun _ _ _ ↦ one_ne_zero

private lemma prod_Icc_natCast_eq_factorial (R : Type*) [CommSemiring R] (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, (k : R)) = (n ! : R) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ, Nat.cast_mul]

/-- In characteristic zero, `hereditaryPoly g n` is non-zero whenever `g` is normalized. -/
theorem hereditaryPoly_ne_zero [CharZero K] {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    hereditaryPoly g n ≠ 0 := by
  rw [hereditaryPoly_def]
  exact recPoly_ne_zero hg.ne_zero fun _ hk1 _ ↦ Nat.cast_ne_zero.mpr (by omega)

/-- In characteristic zero, `(hereditaryPoly g n).natDegree = n` whenever `g` is normalized. -/
theorem natDegree_hereditaryPoly [CharZero K] {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    (hereditaryPoly g n).natDegree = n := by
  rw [hereditaryPoly_def]
  exact natDegree_recPoly hg.ne_zero fun _ hk1 _ ↦ Nat.cast_ne_zero.mpr (by omega)

/-- In characteristic zero, `(hereditaryPoly g n).degree = n` whenever `g` is normalized. -/
theorem degree_hereditaryPoly [CharZero K] {g : ℕ → K} (hg : IsNormalizedArith g) (n : ℕ) :
    (hereditaryPoly g n).degree = n := by
  rw [hereditaryPoly_def]
  exact degree_recPoly hg.ne_zero fun _ hk1 _ ↦ Nat.cast_ne_zero.mpr (by omega)

/-- In characteristic zero, `(hereditaryPoly g n).leadingCoeff = 1 / (n ! : K)` whenever `g` is
normalized. -/
theorem leadingCoeff_hereditaryPoly [CharZero K] {g : ℕ → K} (hg : IsNormalizedArith g)
    (n : ℕ) :
    (hereditaryPoly g n).leadingCoeff = 1 / (n ! : K) := by
  rw [hereditaryPoly_def,
    leadingCoeff_recPoly hg.ne_zero (fun _ hk1 _ ↦ Nat.cast_ne_zero.mpr (by omega)),
    isNormalizedArith_iff.mp hg, one_pow, prod_Icc_natCast_eq_factorial]

/-- In characteristic zero, `n! * P_n^g(X)` is monic whenever `g` is normalized. -/
theorem monic_C_factorial_mul_hereditaryPoly [CharZero K] {g : ℕ → K} (hg : IsNormalizedArith g)
    (n : ℕ) :
    (C (n ! : K) * hereditaryPoly g n).Monic := by
  rw [Monic, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_hereditaryPoly hg n,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- In characteristic zero, `(hereditaryPoly g n).divX.natDegree = n - 1` whenever `g` is
normalized. -/
theorem natDegree_divX_hereditaryPoly [CharZero K] {g : ℕ → K} (hg : IsNormalizedArith g)
    (n : ℕ) :
    (hereditaryPoly g n).divX.natDegree = n - 1 := by
  rw [hereditaryPoly_def]
  exact natDegree_divX_recPoly hg.ne_zero fun _ hk1 _ ↦ Nat.cast_ne_zero.mpr (by omega)

end DegreeAndLeadingCoeff

/-- In characteristic zero, every D'Arcais polynomial `dArcaisPoly K n` is non-zero. -/
theorem dArcaisPoly_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    dArcaisPoly K n ≠ 0 := by
  rw [dArcaisPoly_def]
  exact hereditaryPoly_ne_zero isNormalizedArith_sigma_one n

@[simp] theorem natDegree_dArcaisPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (dArcaisPoly K n).natDegree = n := by
  rw [dArcaisPoly_def]
  exact natDegree_hereditaryPoly isNormalizedArith_sigma_one n

@[simp] theorem degree_dArcaisPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (dArcaisPoly K n).degree = n := by
  rw [dArcaisPoly_def]
  exact degree_hereditaryPoly isNormalizedArith_sigma_one n

/-- In characteristic zero, `(dArcaisPoly K n).leadingCoeff = 1 / (n ! : K)`. -/
theorem leadingCoeff_dArcaisPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (dArcaisPoly K n).leadingCoeff = 1 / (n ! : K) := by
  rw [dArcaisPoly_def]
  exact leadingCoeff_hereditaryPoly isNormalizedArith_sigma_one n

/-- In characteristic zero, `n! * P_n(X)` is monic. -/
theorem monic_C_factorial_mul_dArcaisPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (C (n ! : K) * dArcaisPoly K n).Monic := by
  rw [dArcaisPoly_def]
  exact monic_C_factorial_mul_hereditaryPoly isNormalizedArith_sigma_one n

/-- In characteristic zero, `(dArcaisPoly K n).divX.natDegree = n - 1`. -/
theorem natDegree_divX_dArcaisPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (dArcaisPoly K n).divX.natDegree = n - 1 := by
  rw [dArcaisPoly_def]
  exact natDegree_divX_hereditaryPoly isNormalizedArith_sigma_one n

/-! ### Integrality of $n!\, P_n(X)$ and algebraic-integer zeros -/

/-- The integral polynomial $n!\, P_n(X) \in \mathbb{Z}[X]$ defined over $\mathbb{Z}$ via the
cleared-denominator recurrence
$$(m + 1)!\, P_{m+1}(X)
  = X \sum_{k=1}^{m+1} \frac{m!}{(m + 1 - k)!}\, \sigma_1(k)\, (m + 1 - k)!\, P_{m+1-k}(X).$$ -/
noncomputable def scaledDArcaisIntPoly : ℕ → ℤ[X]
  | 0 => 1
  | m + 1 =>
    X * ∑ k ∈ (Finset.Icc 1 (m + 1)).attach,
      C (((m ! / (m + 1 - k.1)!) * ArithmeticFunction.sigma 1 k.1 : ℕ) : ℤ) *
        scaledDArcaisIntPoly (m + 1 - k.1)
  termination_by n => n
  decreasing_by
    have hk := (Finset.mem_Icc.mp k.2).1
    omega

@[simp] theorem scaledDArcaisIntPoly_zero : scaledDArcaisIntPoly 0 = 1 := by
  rw [scaledDArcaisIntPoly]

/-- Step recurrence for `scaledDArcaisIntPoly (m + 1)`. -/
theorem scaledDArcaisIntPoly_succ (m : ℕ) :
    scaledDArcaisIntPoly (m + 1) =
      X * ∑ k ∈ Finset.Icc 1 (m + 1),
        C (((m ! / (m + 1 - k)!) * ArithmeticFunction.sigma 1 k : ℕ) : ℤ) *
          scaledDArcaisIntPoly (m + 1 - k) := by
  rw [scaledDArcaisIntPoly, Finset.sum_attach (Finset.Icc 1 (m + 1))
    (fun k ↦ C (((m ! / (m + 1 - k)!) * ArithmeticFunction.sigma 1 k : ℕ) : ℤ) *
      scaledDArcaisIntPoly (m + 1 - k))]

/-- Every coefficient of `scaledDArcaisIntPoly n` is a non-negative integer. -/
theorem coeff_scaledDArcaisIntPoly_nonneg (n j : ℕ) : 0 ≤ (scaledDArcaisIntPoly n).coeff j := by
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero =>
      rw [scaledDArcaisIntPoly_zero, coeff_one]
      split_ifs <;> positivity
    | succ m =>
      cases j with
      | zero => rw [scaledDArcaisIntPoly_succ, coeff_X_mul_zero]
      | succ i =>
        rw [scaledDArcaisIntPoly_succ, coeff_X_mul, finsetSum_coeff]
        refine Finset.sum_nonneg fun k hk ↦ ?_
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        rw [coeff_C_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (ih (m + 1 - k) (by omega) i)

/-- Over any characteristic-zero field `K`, mapping `scaledDArcaisIntPoly n` along `ℤ →+* K`
produces `n! * P_n(X)`. -/
theorem map_scaledDArcaisIntPoly (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (scaledDArcaisIntPoly n).map (Int.castRingHom K) = C (n ! : K) * dArcaisPoly K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [scaledDArcaisIntPoly_succ, Polynomial.map_mul, map_X, Polynomial.map_sum]
      have hrec := congrArg (fun p : K[X] ↦ C (m ! : K) * p)
        (C_natCast_mul_dArcaisPoly K (Nat.succ_pos m))
      have hlhs :
          C (m ! : K) * (C ((m + 1 : ℕ) : K) * dArcaisPoly K (m + 1)) =
            C ((m + 1)! : K) * dArcaisPoly K (m + 1) := by
        rw [← mul_assoc, ← C_mul, Nat.factorial_succ, Nat.cast_mul, mul_comm (m ! : K)]
      rw [hlhs, ← mul_assoc, mul_comm (C (m ! : K)) X, mul_assoc, Finset.mul_sum] at hrec
      rw [hrec]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
      have hdvd : (m + 1 - k)! ∣ m ! := Nat.factorial_dvd_factorial (by omega)
      rw [Polynomial.map_mul, map_C, ih (m + 1 - k) (by omega)]
      simp only [eq_intCast, ← mul_assoc, ← C_mul]
      congr 2
      exact_mod_cast (by rw [mul_right_comm, Nat.div_mul_cancel hdvd] :
        ((m ! / (m + 1 - k)!) * ArithmeticFunction.sigma 1 k) * (m + 1 - k)! =
          m ! * ArithmeticFunction.sigma 1 k)

/-- The integral polynomial `scaledDArcaisIntPoly n` ($n!\, P_n(X) \in \mathbb{Z}[X]$) is monic of
degree `n`. -/
theorem monic_scaledDArcaisIntPoly (n : ℕ) : (scaledDArcaisIntPoly n).Monic := by
  have hmap : ((scaledDArcaisIntPoly n).map (Int.castRingHom ℚ)).Monic := by
    rw [map_scaledDArcaisIntPoly ℚ n]
    exact monic_C_factorial_mul_dArcaisPoly ℚ n
  exact monic_of_injective (Int.cast_injective (α := ℚ)) hmap

@[simp] theorem natDegree_scaledDArcaisIntPoly (n : ℕ) :
    (scaledDArcaisIntPoly n).natDegree = n := by
  have h := congrArg natDegree (map_scaledDArcaisIntPoly ℚ n)
  rw [(monic_scaledDArcaisIntPoly n).natDegree_map,
    natDegree_C_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), natDegree_dArcaisPoly] at h
  exact h

/-- **Algebraic integrality of D'Arcais zeros**: over any characteristic-zero field `K`, every
root `z : K` of `dArcaisPoly K n` is integral over `ℤ`. -/
theorem isIntegral_int_of_eval_dArcaisPoly_eq_zero {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {z : K} (hz : (dArcaisPoly K n).eval z = 0) :
    IsIntegral ℤ z := by
  refine ⟨scaledDArcaisIntPoly n, monic_scaledDArcaisIntPoly n, ?_⟩
  rw [eval₂_eq_eval_map]
  change ((scaledDArcaisIntPoly n).map (Int.castRingHom K)).eval z = 0
  rw [map_scaledDArcaisIntPoly K n, eval_mul, eval_C, hz, mul_zero]

/-! ### Coefficient non-negativity and negativity of nontrivial real zeros -/

section OrderedFieldRoots
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every coefficient of `recPoly g h n` is non-negative when `g` is non-negative and `h` is
positive-valued on positive integers. -/
theorem coeff_recPoly_nonneg {g h : ℕ → K} (hg : IsNonnegArith g) (hh : IsPosArith h)
    (n j : ℕ) :
    0 ≤ (recPoly g h n).coeff j := by
  have hg' := isNonnegArith_iff.mp hg
  have hh' := isPosArith_iff.mp hh
  induction n using Nat.strong_induction_on generalizing j with
  | ind n ih =>
    cases n with
    | zero =>
      rw [recPoly_zero, coeff_one]
      split_ifs <;> positivity
    | succ m =>
      cases j with
      | zero => rw [coeff_recPoly_zero_of_pos g h (Nat.succ_pos m)]
      | succ i =>
        rw [recPoly_succ, mul_comm (C (1 / h (m + 1))) X, mul_assoc, coeff_X_mul,
          coeff_C_mul, finsetSum_coeff]
        refine mul_nonneg (one_div_nonneg.mpr (hh' (m + 1) (Nat.succ_pos m)).le) ?_
        refine Finset.sum_nonneg fun k hk ↦ ?_
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        rw [coeff_C_mul]
        exact mul_nonneg (hg' k hk1) (ih (m + 1 - k) (by omega) i)

/-- Every coefficient of `dArcaisPoly K n` over an ordered field is non-negative. -/
theorem coeff_dArcaisPoly_nonneg (n j : ℕ) : 0 ≤ (dArcaisPoly K n).coeff j := by
  rw [dArcaisPoly_def, hereditaryPoly_def]
  exact coeff_recPoly_nonneg isNonnegArith_sigma_one isPosArith_natCast n j

/-- Strictly positive leading coefficient of `recPoly g h n` when `g` is normalized and `h` is
positive-valued. -/
theorem leadingCoeff_recPoly_pos {g h : ℕ → K} (hg : IsNormalizedArith g) (hh : IsPosArith h)
    (n : ℕ) :
    0 < (recPoly g h n).leadingCoeff := by
  have hh' := isPosArith_iff.mp hh
  rw [leadingCoeff_recPoly hg.ne_zero (fun _ hk1 _ ↦ hh.ne_zero hk1), isNormalizedArith_iff.mp hg,
    one_pow]
  exact div_pos one_pos (Finset.prod_pos fun k hk ↦ hh' k (Finset.mem_Icc.mp hk).1)

/-- Strict positivity of `(recPoly g h n).eval x` for every `x > 0` when `g` is normalized and
non-negative and `h` is positive-valued. -/
theorem eval_recPoly_pos_of_pos {g h : ℕ → K} (hg1 : IsNormalizedArith g)
    (hg : IsNonnegArith g) (hh : IsPosArith h) (n : ℕ) {x : K} (hx : 0 < x) :
    0 < (recPoly g h n).eval x := by
  have hg' := isNonnegArith_iff.mp hg
  have hh' := isPosArith_iff.mp hh
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [eval_recPoly_succ]
      refine mul_pos (div_pos hx (hh' (m + 1) (Nat.succ_pos m))) ?_
      have hmem : 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩
      have hterm : 0 < g 1 * (recPoly g h (m + 1 - 1)).eval x := by
        rw [isNormalizedArith_iff.mp hg1, one_mul, Nat.add_sub_cancel]
        exact ih m (Nat.lt_succ_self m)
      exact lt_of_lt_of_le hterm (Finset.single_le_sum
        (fun k hk ↦ by
          obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
          exact mul_nonneg (hg' k hk1) (ih (m + 1 - k) (by omega)).le)
        hmem)

/-- Strict positivity of `(recPoly g h n).divX.eval x` for `1 ≤ n` and `x > 0` when `g` is
normalized and non-negative and `h` is positive-valued. -/
theorem eval_divX_recPoly_pos_of_pos {g h : ℕ → K} (hg1 : IsNormalizedArith g)
    (hg : IsNonnegArith g) (hh : IsPosArith h) {n : ℕ} (hn : 1 ≤ n) {x : K} (hx : 0 < x) :
    0 < (recPoly g h n).divX.eval x := by
  rw [eval_divX_recPoly_eq_div g h hn hx.ne']
  exact div_pos (eval_recPoly_pos_of_pos hg1 hg hh n hx) hx

/-- **Negativity of nontrivial real zeros**: over any ordered field, every non-zero root `x` of
`recPoly g h n` satisfies `x < 0` when `g` is normalized and non-negative and `h` is
positive-valued. -/
theorem neg_of_eval_recPoly_eq_zero {g h : ℕ → K} (hg1 : IsNormalizedArith g)
    (hg : IsNonnegArith g) (hh : IsPosArith h) {n : ℕ} {x : K}
    (hroot : (recPoly g h n).eval x = 0) (hx : x ≠ 0) :
    x < 0 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact hlt
  · exact absurd rfl hx
  · exact absurd hroot (eval_recPoly_pos_of_pos hg1 hg hh n hgt).ne'

/-- Every root `x` of `(recPoly g h n).divX` (`1 ≤ n`) satisfies `x ≤ 0` when `g` is normalized and
non-negative and `h` is positive-valued. -/
theorem nonpos_of_eval_divX_recPoly_eq_zero {g h : ℕ → K} (hg1 : IsNormalizedArith g)
    (hg : IsNonnegArith g) (hh : IsPosArith h) {n : ℕ} (hn : 1 ≤ n) {x : K}
    (hroot : (recPoly g h n).divX.eval x = 0) :
    x ≤ 0 := by
  by_contra hpos
  push Not at hpos
  exact (eval_divX_recPoly_pos_of_pos hg1 hg hh hn hpos).ne' hroot

/-- Every root `x` of `(recPoly g h n).divX` (`1 ≤ n`) is strictly negative (`x < 0`) when `g` is
normalized and non-negative, `h` is positive-valued, and `0 < g n`. -/
theorem neg_of_eval_divX_recPoly_eq_zero {g h : ℕ → K} (hg1 : IsNormalizedArith g)
    (hg : IsNonnegArith g) (hh : IsPosArith h) {n : ℕ} (hn : 1 ≤ n) (hgn : 0 < g n) {x : K}
    (hroot : (recPoly g h n).divX.eval x = 0) :
    x < 0 := by
  refine lt_of_le_of_ne (nonpos_of_eval_divX_recPoly_eq_zero hg1 hg hh hn hroot) ?_
  rintro rfl
  rw [eval_zero_divX_recPoly_of_pos g h hn] at hroot
  exact (div_pos hgn ((isPosArith_iff.mp hh) n hn)).ne' hroot

end OrderedFieldRoots

end Papers.arxiv_2304_02694
