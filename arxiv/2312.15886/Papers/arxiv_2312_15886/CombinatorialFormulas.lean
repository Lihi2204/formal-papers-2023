module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Factorial Moments of the
   Geometric Distribution of Order k", arXiv:2312.15886, https://arxiv.org/abs/2312.15886.
   Original paper copyright (c) 2023 S. R. Mane, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2312_15886.Distribution

/-!
# Combinatorial PMF Formulas for the Geometric Distribution of Order $k$

This module formalizes the combinatorial probability mass function formulas for the geometric
distribution of order $k$ (`geomOrderPMFReal`) from S. R. Mane, *Factorial Moments of the Geometric
Distribution of Order $k$* (`arXiv:2312.15886`), including:

1. Generalized integer binomial coefficients `intBinom` and Mane's Addendum (12/30/2023)
   convention `addendumBinom`.
2. Mane's zero-free PMF representation `maneOrderPMFSum` / `maneOrderPMF`, together with the
   proof that every binomial coefficient in `\eqref{eq:pmf_me}` is strictly positive.
3. Muselli's PMF sum `muselliOrderPMF` (`\eqref{eq:pmf_Muselli}`), the failure of standard
   polynomial integer binomial coefficients `intBinom` at `n = k`, and the all-`n` agreement
   under `addendumBinom`.

## Main declarations

- **Generalized integer and Addendum binomial coefficients**:
  - `ProbabilityTheory.intBinom`, `ProbabilityTheory.intBinom_def`,
    `ProbabilityTheory.intBinom_ofNat`, `ProbabilityTheory.intBinom_negSucc_ofNat`,
    `ProbabilityTheory.intBinom_neg_right`, `ProbabilityTheory.intBinom_neg_one_zero`,
    `ProbabilityTheory.intBinom_neg_one_neg_one`.
  - `ProbabilityTheory.addendumBinom`, `ProbabilityTheory.addendumBinom_def`,
    `ProbabilityTheory.addendumBinom_of_nonneg_of_nonneg`,
    `ProbabilityTheory.addendumBinom_of_nonneg_of_neg`,
    `ProbabilityTheory.addendumBinom_self`, `ProbabilityTheory.addendumBinom_of_lt`,
    `ProbabilityTheory.addendumBinom_neg_one_neg_one`,
    `ProbabilityTheory.addendumBinom_neg_one_zero`.
- **Mane's zero-free PMF formula**:
  - `ProbabilityTheory.maneOrderPMFSum`, `ProbabilityTheory.maneOrderPMFSum_def`,
    `ProbabilityTheory.maneOrderPMFSum_eq_of_le`,
    `ProbabilityTheory.maneOrderPMFSum_eq_of_mem_Icc`,
    `ProbabilityTheory.maneOrderPMFSum_firstSum_nonempty`,
    `ProbabilityTheory.maneOrderPMFSum_choose_pos`.
  - `ProbabilityTheory.maneOrderPMF`, `ProbabilityTheory.maneOrderPMF_def`,
    `ProbabilityTheory.maneOrderPMF_of_lt`, `ProbabilityTheory.maneOrderPMF_self`,
    `ProbabilityTheory.maneOrderPMF_of_mem_Icc`, `ProbabilityTheory.maneOrderPMF_of_gt`.
  - `ProbabilityTheory.geomOrderPMFReal_eq_maneOrderPMFSum`,
    `ProbabilityTheory.geomOrderPMFReal_eq_maneOrderPMFSum_of_gt`,
    `ProbabilityTheory.geomOrderPMFReal_eq_maneOrderPMF`.
- **Muselli's PMF formula and Addendum 12/30/2023**:
  - `ProbabilityTheory.muselliOrderPMF`, `ProbabilityTheory.muselliOrderPMF_def`,
    `ProbabilityTheory.geomOrderPMFReal_eq_muselliNat`,
    `ProbabilityTheory.geomOrderPMFReal_eq_muselliInt_of_ne`,
    `ProbabilityTheory.muselliOrderPMF_intBinom_self`,
    `ProbabilityTheory.muselliOrderPMF_intBinom_self_ne`,
    `ProbabilityTheory.geomOrderPMFReal_eq_muselliAddendum`.

## Source correspondence

- `main.tex`:
  - `\label{eq:pmf_Muselli}` (lines 254–260): `muselliOrderPMF`, `intBinom`,
    `geomOrderPMFReal_eq_muselliNat`, `geomOrderPMFReal_eq_muselliInt_of_ne`.
  - Zero-free PMF formula `\label{eq:pmf_me}` (lines 272–279): `maneOrderPMFSum`,
    `maneOrderPMF`, `maneOrderPMFSum_eq_of_mem_Icc`, `maneOrderPMFSum_choose_pos`,
    `geomOrderPMFReal_eq_maneOrderPMFSum`, `geomOrderPMFReal_eq_maneOrderPMF`.
  - Addendum 12/30/2023 and `\label{eq:f_neqk}` (lines 309–327): `addendumBinom`,
    `muselliOrderPMF_intBinom_self`, `muselliOrderPMF_intBinom_self_ne`,
    `geomOrderPMFReal_eq_muselliAddendum`.

## Formalization Notes

- In `main.tex` (line 270 and Addendum 12/30/2023, lines 309–327), the original text noted at
  `n = k`, `m = 1` that `\eqref{eq:pmf_Muselli}` produces `\binom{-1}{-1} + q\binom{-1}{0}`.
  Under standard polynomial integer binomial coefficients `intBinom` (where `\binom{-1}{-1} = 0`
  and `\binom{-1}{0} = 1`), `muselliOrderPMF intBinom k p k` evaluates to `(1 - p) * p ^ k`, which
  differs from `geomOrderPMFReal k p k = p ^ k` for `0 < p ≤ 1`
  (`muselliOrderPMF_intBinom_self_ne`). Adopting Mane's Addendum convention `addendumBinom`
  (`\binom{-1}{-1} = 1`, `\binom{-1}{0} = 0`) restores `geomOrderPMFReal k p n` for all `n : ℕ`
  (`geomOrderPMFReal_eq_muselliAddendum`).
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Generalized integer and Addendum binomial coefficients -/

section BinomialCoefficients

/-- Standard polynomial / falling-factorial generalized integer binomial coefficient
`\binom{i}{j}`: `0` for `j < 0`, `n.choose m` for `i = n`, `j = m` nonnegative, and
`(-1)^m * (n + m).choose m` for `i = -(n + 1) < 0` and `j = m ≥ 0`. -/
def intBinom (i j : ℤ) : ℤ :=
  match i, j with
  | _, Int.negSucc _ => 0
  | Int.ofNat n, Int.ofNat m => (n.choose m : ℤ)
  | Int.negSucc n, Int.ofNat m => (-1 : ℤ) ^ m * ((n + m).choose m : ℤ)

/-- Defining equation for `ProbabilityTheory.intBinom`. -/
theorem intBinom_def (i j : ℤ) :
    intBinom i j =
      match i, j with
      | _, Int.negSucc _ => 0
      | Int.ofNat n, Int.ofNat m => (n.choose m : ℤ)
      | Int.negSucc n, Int.ofNat m => (-1 : ℤ) ^ m * ((n + m).choose m : ℤ) :=
  rfl

/-- Evaluation of `intBinom` on nonnegative integers `(n : ℤ)` and `(m : ℤ)`. -/
@[simp, grind =]
theorem intBinom_ofNat (n m : ℕ) : intBinom (n : ℤ) (m : ℤ) = (n.choose m : ℤ) :=
  rfl

/-- Evaluation of `intBinom` at negative upper index `Int.negSucc n` and nonnegative lower index
`(m : ℤ)`. -/
@[simp, grind =]
theorem intBinom_negSucc_ofNat (n m : ℕ) :
    intBinom (Int.negSucc n) (m : ℤ) = (-1 : ℤ) ^ m * ((n + m).choose m : ℤ) :=
  rfl

/-- For any negative lower index `j < 0`, `intBinom i j = 0`. -/
@[simp, grind =]
theorem intBinom_neg_right (i : ℤ) {j : ℤ} (hj : j < 0) : intBinom i j = 0 := by
  cases j with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast] at hj
    omega
  | negSucc m => cases i <;> rfl

/-- Under `intBinom`, `\binom{-1}{0} = 1`. -/
theorem intBinom_neg_one_zero : intBinom (-1) 0 = 1 := by
  rfl

/-- Under `intBinom`, `\binom{-1}{-1} = 0`. -/
theorem intBinom_neg_one_neg_one : intBinom (-1) (-1) = 0 := by
  rfl

/-- Mane's Addendum (12/30/2023) binomial convention `\binom{i}{j}` on `ℤ`: `0` when `i < j`,
`1` when `i < 0 ∧ i = j`, `0` when `i < 0 ∧ i ≠ j`, and `intBinom i j` when `0 ≤ i`. -/
def addendumBinom (i j : ℤ) : ℤ :=
  if j > i then 0
  else if i < 0 then if i = j then 1 else 0
  else intBinom i j

/-- Defining equation for `ProbabilityTheory.addendumBinom`. -/
theorem addendumBinom_def (i j : ℤ) :
    addendumBinom i j =
      if j > i then 0
      else if i < 0 then if i = j then 1 else 0
      else intBinom i j :=
  rfl

/-- On nonnegative integers `(n : ℤ)` and `(m : ℤ)`, `addendumBinom` agrees with
`Nat.choose n m`. -/
@[simp, grind =]
theorem addendumBinom_of_nonneg_of_nonneg (n m : ℕ) :
    addendumBinom (n : ℤ) (m : ℤ) = (n.choose m : ℤ) := by
  rw [addendumBinom_def]
  split_ifs with hgt hneg heq
  · have hlt : n < m := by omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · omega
  · omega
  · exact intBinom_ofNat n m

/-- For nonnegative upper index `0 ≤ i` and negative lower index `j < 0`, `addendumBinom i j = 0`.
-/
@[simp, grind =]
theorem addendumBinom_of_nonneg_of_neg {i j : ℤ} (hi : 0 ≤ i) (hj : j < 0) :
    addendumBinom i j = 0 := by
  rw [addendumBinom_def]
  split_ifs with hgt hneg heq
  · rfl
  · omega
  · rfl
  · exact intBinom_neg_right i hj

/-- For every integer `i : ℤ`, `addendumBinom i i = 1` (including negative `i`). -/
theorem addendumBinom_self (i : ℤ) : addendumBinom i i = 1 := by
  rw [addendumBinom_def]
  split_ifs with hgt hneg heq
  · omega
  · rfl
  · exact absurd rfl heq
  · cases i with
    | ofNat n => simp
    | negSucc n => omega

/-- Whenever `i < j`, `addendumBinom i j = 0`. -/
theorem addendumBinom_of_lt {i j : ℤ} (hij : i < j) : addendumBinom i j = 0 := by
  rw [addendumBinom_def, ite_eq_left hij]

/-- Under `addendumBinom`, `\binom{-1}{-1} = 1`. -/
theorem addendumBinom_neg_one_neg_one : addendumBinom (-1) (-1) = 1 := by
  decide

/-- Under `addendumBinom`, `\binom{-1}{0} = 0`. -/
theorem addendumBinom_neg_one_zero : addendumBinom (-1) 0 = 0 := by
  decide

end BinomialCoefficients

/-! ### 2. Mane's zero-free PMF formula (`\eqref{eq:pmf_me}`) -/

section ManeFormula

/-- Alternating double-sum formula (`\eqref{eq:pmf_me}`) for the geometric distribution of order
`k` when `n > 2 * k` (and valid for all `k + 1 ≤ n` when `p ∈ [0, 1]`). -/
noncomputable def maneOrderPMFSum (k : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  (1 - p) * p ^ k -
    ∑ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)),
      (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
        ((n - m * k - 1).choose (m - 2) : ℝ) -
    ∑ m ∈ Finset.Icc 2 (n / (k + 1)),
      (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
        ((n - m * k - 1).choose (m - 1) : ℝ)

/-- Defining equation for `ProbabilityTheory.maneOrderPMFSum`. -/
theorem maneOrderPMFSum_def (k : ℕ) (p : ℝ) (n : ℕ) :
    maneOrderPMFSum k p n =
      (1 - p) * p ^ k -
        ∑ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)),
          (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
            ((n - m * k - 1).choose (m - 2) : ℝ) -
        ∑ m ∈ Finset.Icc 2 (n / (k + 1)),
          (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
            ((n - m * k - 1).choose (m - 1) : ℝ) :=
  rfl

/-- Piecewise zero-free formula for the PMF of the geometric distribution of order `k`, matching
the four regimes `n < k`, `n = k`, `k + 1 ≤ n ≤ 2 * k`, and `2 * k < n`. -/
noncomputable def maneOrderPMF (k : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  if n < k then 0
  else if n = k then p ^ k
  else if n ≤ 2 * k then (1 - p) * p ^ k
  else maneOrderPMFSum k p n

/-- Defining equation for `ProbabilityTheory.maneOrderPMF`. -/
theorem maneOrderPMF_def (k : ℕ) (p : ℝ) (n : ℕ) :
    maneOrderPMF k p n =
      if n < k then 0
      else if n = k then p ^ k
      else if n ≤ 2 * k then (1 - p) * p ^ k
      else maneOrderPMFSum k p n :=
  rfl

/-- Evaluation of `maneOrderPMF` for `n < k`. -/
@[simp, grind =]
theorem maneOrderPMF_of_lt {k n : ℕ} (p : ℝ) (hn : n < k) :
    maneOrderPMF k p n = 0 := by
  rw [maneOrderPMF_def, ite_eq_left hn]

/-- Evaluation of `maneOrderPMF` at `n = k`. -/
@[simp, grind =]
theorem maneOrderPMF_self (k : ℕ) (p : ℝ) :
    maneOrderPMF k p k = p ^ k := by
  rw [maneOrderPMF_def, ite_eq_right (lt_irrefl k), ite_eq_left rfl]

/-- Evaluation of `maneOrderPMF` for `k + 1 ≤ n ≤ 2 * k`. -/
@[simp, grind =]
theorem maneOrderPMF_of_mem_Icc {k n : ℕ} (p : ℝ) (hn1 : k + 1 ≤ n) (hn2 : n ≤ 2 * k) :
    maneOrderPMF k p n = (1 - p) * p ^ k := by
  rw [maneOrderPMF_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hn2]

/-- Evaluation of `maneOrderPMF` for `2 * k < n`. -/
@[simp, grind =]
theorem maneOrderPMF_of_gt {k n : ℕ} (p : ℝ) (hn : 2 * k < n) :
    maneOrderPMF k p n = maneOrderPMFSum k p n := by
  rw [maneOrderPMF_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- For any `n ≤ 2 * k`, both sums in `maneOrderPMFSum` are empty, so
`maneOrderPMFSum k p n = (1 - p) * p ^ k`. -/
theorem maneOrderPMFSum_eq_of_le (k : ℕ) (p : ℝ) {n : ℕ} (hn : n ≤ 2 * k) :
    maneOrderPMFSum k p n = (1 - p) * p ^ k := by
  have h1 : (n + 1) / (k + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
  have h2 : n / (k + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
  have he1 : Finset.Icc 2 ((n + 1) / (k + 1)) = ∅ := Finset.Icc_eq_empty (by omega)
  have he2 : Finset.Icc 2 (n / (k + 1)) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [maneOrderPMFSum_def, he1, he2]
  simp

/-- For `n ∈ Finset.Icc (k + 1) (2 * k)`, `maneOrderPMFSum k p n = (1 - p) * p ^ k`. -/
theorem maneOrderPMFSum_eq_of_mem_Icc (k : ℕ) (p : ℝ) {n : ℕ}
    (hn : n ∈ Finset.Icc (k + 1) (2 * k)) :
    maneOrderPMFSum k p n = (1 - p) * p ^ k :=
  maneOrderPMFSum_eq_of_le k p (Finset.mem_Icc.1 hn).2

/-- For `2 * k < n`, the first summation range `Finset.Icc 2 ((n + 1) / (k + 1))` in
`maneOrderPMFSum` is nonempty. -/
theorem maneOrderPMFSum_firstSum_nonempty {k n : ℕ} (hn : 2 * k < n) :
    (Finset.Icc 2 ((n + 1) / (k + 1))).Nonempty := by
  refine ⟨2, Finset.mem_Icc.2 ⟨le_rfl, ?_⟩⟩
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2 (by omega)

/-- Every binomial coefficient appearing in `maneOrderPMFSum` (`\eqref{eq:pmf_me}`) has
denominator at most numerator and is strictly positive (no vanishing binomial coefficients).
This holds for all `k` and `n`, and in particular for `1 ≤ k` and `2 * k < n` (where the first
sum is nonempty by `maneOrderPMFSum_firstSum_nonempty`). -/
theorem maneOrderPMFSum_choose_pos (k n : ℕ) :
    (∀ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)),
      m - 2 ≤ n - m * k - 1 ∧ 0 < (n - m * k - 1).choose (m - 2)) ∧
    (∀ m ∈ Finset.Icc 2 (n / (k + 1)),
      m - 1 ≤ n - m * k - 1 ∧ 0 < (n - m * k - 1).choose (m - 1)) := by
  constructor
  · intro m hm
    rcases Finset.mem_Icc.1 hm with ⟨hm2, hm_le⟩
    have hmul : m * (k + 1) ≤ n + 1 := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).1 hm_le
    have hle : m - 2 ≤ n - m * k - 1 := by
      rw [Nat.mul_add, mul_one] at hmul
      omega
    exact ⟨hle, Nat.choose_pos hle⟩
  · intro m hm
    rcases Finset.mem_Icc.1 hm with ⟨hm2, hm_le⟩
    have hmul : m * (k + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).1 hm_le
    have hle : m - 1 ≤ n - m * k - 1 := by
      rw [Nat.mul_add, mul_one] at hmul
      omega
    exact ⟨hle, Nat.choose_pos hle⟩

private lemma geomOrderPMFReal_order_succ_recurrence {k n : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : k + 2 ≤ n) :
    geomOrderPMFReal k p n =
      geomOrderPMFReal k p (n - 1) - (1 - p) * p ^ k * geomOrderPMFReal k p (n - (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hrec_n := geomOrderPMFReal_recurrence hp0 hp1 (by omega : m + 1 + 1 ≤ n)
  have hrec_pred := geomOrderPMFReal_recurrence hp0 hp1 (by omega : m + 1 + 1 ≤ n - 1)
  have hmul : p * geomOrderPMFReal (m + 1) p (n - 1) =
      ∑ j ∈ Finset.range m,
        p ^ (j + 1) * (1 - p) * geomOrderPMFReal (m + 1) p (n - (j + 2)) +
      p ^ (m + 1) * (1 - p) * geomOrderPMFReal (m + 1) p (n - (m + 2)) := by
    rw [hrec_pred, Finset.mul_sum, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) ?_
    · rw [show n - 1 - (j + 1) = n - (j + 2) by omega, pow_succ']
      ring
    · rw [show n - 1 - (m + 1) = n - (m + 2) by omega, pow_succ']
      ring
  have hsplit_n : geomOrderPMFReal (m + 1) p n =
      (1 - p) * geomOrderPMFReal (m + 1) p (n - 1) +
      ∑ j ∈ Finset.range m,
        p ^ (j + 1) * (1 - p) * geomOrderPMFReal (m + 1) p (n - (j + 2)) := by
    rw [hrec_n, Finset.sum_range_succ', add_comm]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [show n - (j + 1 + 1) = n - (j + 2) by omega]
  rw [Nat.succ_eq_add_one, show m + 1 + 1 = m + 2 by omega]
  linarith

private noncomputable def maneTermA (k : ℕ) (p : ℝ) (n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) * ((n - m * k - 1).choose (m - 2) : ℝ)

private noncomputable def maneTermB (k : ℕ) (p : ℝ) (n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m * ((n - m * k - 1).choose (m - 1) : ℝ)

private lemma maneTermA_recurrence (k : ℕ) (p : ℝ) {n : ℕ} (hn : 2 * k + 2 ≤ n) :
    ∑ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)), maneTermA k p n m -
      ∑ m ∈ Finset.Icc 2 (n / (k + 1)), maneTermA k p (n - 1) m +
      (1 - p) * p ^ k *
        ∑ m ∈ Finset.Icc 2 ((n - (k + 1) + 1) / (k + 1)),
          maneTermA k p (n - (k + 1)) m = 0 := by
  have hdiv_ge2_n1 : 2 ≤ (n + 1) / (k + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2 (by omega)
  have hdiv_ge2_n : 2 ≤ n / (k + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2 (by omega)
  have hdiv_sub : (n - (k + 1) + 1) / (k + 1) + 1 = (n + 1) / (k + 1) := by
    have hnk : n - (k + 1) + 1 = n - k := by omega
    rw [hnk, ← Nat.add_div_right (n - k) (Nat.succ_pos k), show n - k + (k + 1) = n + 1 by omega]
  have hshift_A :
      (1 - p) * p ^ k *
          ∑ m' ∈ Finset.Icc 2 ((n - (k + 1) + 1) / (k + 1)),
            maneTermA k p (n - (k + 1)) m' =
        ∑ m ∈ Finset.Icc 3 ((n + 1) / (k + 1)),
          (1 - p) * p ^ k * maneTermA k p (n - (k + 1)) (m - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m' _ ↦ m' + 1) ?_ ?_ ?_ ?_
    · intro m' hm'
      rcases Finset.mem_Icc.1 hm' with ⟨hm'2, hm'le⟩
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ h
      omega
    · intro m hm
      rcases Finset.mem_Icc.1 hm with ⟨hm3, hmle⟩
      exact ⟨m - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro m' _
      simp
  have hpad_A :
      ∑ m ∈ Finset.Icc 3 (n / (k + 1)), maneTermA k p (n - 1) m =
        ∑ m ∈ Finset.Icc 3 ((n + 1) / (k + 1)), maneTermA k p (n - 1) m := by
    refine Finset.sum_subset
      (Finset.Icc_subset_Icc_right (Nat.div_le_div_right (Nat.le_succ n))) fun m hm hnot ↦ ?_
    rcases Finset.mem_Icc.1 hm with ⟨hm3, hm_le⟩
    have hgt : n / (k + 1) < m := by
      by_contra hle
      exact hnot (Finset.mem_Icc.2 ⟨hm3, not_lt.1 hle⟩)
    have hmul : n < m * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).1 hgt
    have hlt_choose : n - 1 - m * k - 1 < m - 2 := by
      rw [Nat.mul_add, mul_one] at hmul
      omega
    simp [maneTermA, Nat.choose_eq_zero_of_lt hlt_choose]
  have hsplit_n : Finset.Icc 2 ((n + 1) / (k + 1)) =
      insert 2 (Finset.Icc 3 ((n + 1) / (k + 1))) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hsplit_n1 : Finset.Icc 2 (n / (k + 1)) =
      insert 2 (Finset.Icc 3 (n / (k + 1))) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit_n, Finset.sum_insert (by simp), hsplit_n1, Finset.sum_insert (by simp),
    hpad_A, hshift_A]
  have hm2 : maneTermA k p n 2 = maneTermA k p (n - 1) 2 := by
    simp [maneTermA]
  have hsum3 :
      ∑ m ∈ Finset.Icc 3 ((n + 1) / (k + 1)),
          (maneTermA k p n m - maneTermA k p (n - 1) m +
            (1 - p) * p ^ k * maneTermA k p (n - (k + 1)) (m - 1)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rcases Finset.mem_Icc.1 hm with ⟨hm3, hm_le⟩
    have hmul : m * (k + 1) ≤ n + 1 := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).1 hm_le
    rw [Nat.mul_add, mul_one] at hmul
    have hge2 : m * k + 2 ≤ n := by omega
    have hN : n - m * k - 1 = (n - m * k - 2) + 1 := by omega
    have hN1 : n - 1 - m * k - 1 = n - m * k - 2 := by omega
    have hN2 : n - (k + 1) - (m - 1) * k - 1 = n - m * k - 2 := by
      have hmk : (m - 1) * k + k = m * k := by
        calc (m - 1) * k + k = (m - 1 + 1) * k := by rw [Nat.add_mul, one_mul]
          _ = m * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      omega
    have hM : m - 2 = (m - 3) + 1 := by omega
    have hM1 : m - 1 - 2 = m - 3 := by omega
    have hchoose : (n - m * k - 1).choose (m - 2) =
        (n - m * k - 2).choose (m - 3) + (n - m * k - 2).choose (m - 2) := by
      rw [hN, hM, ← Nat.succ_eq_add_one, ← Nat.succ_eq_add_one, Nat.choose_succ_succ,
        Nat.succ_eq_add_one, ← hM]
    have hpow_neg : (-1 : ℝ) ^ (m - 1) = -(-1 : ℝ) ^ m := by
      calc (-1 : ℝ) ^ (m - 1) = -(-(-1 : ℝ) ^ (m - 1)) := by ring
        _ = -((-1 : ℝ) ^ (m - 1 + 1)) := by rw [pow_succ]; ring
        _ = -(-1 : ℝ) ^ m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hpow_p : p ^ k * p ^ ((m - 1) * k) = p ^ (m * k) := by
      rw [← pow_add]
      congr 1
      have hmk : k + (m - 1) * k = (1 + (m - 1)) * k := by rw [Nat.add_mul, one_mul]
      rw [hmk, show 1 + (m - 1) = m by omega]
    have hpow_q : (1 - p) * (1 - p) ^ (m - 1 - 1) = (1 - p) ^ (m - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    simp only [maneTermA]
    rw [hchoose, hN1, hN2, hM1, Nat.cast_add]
    calc (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
          (((n - m * k - 2).choose (m - 3) : ℝ) + ((n - m * k - 2).choose (m - 2) : ℝ)) -
          (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
            ((n - m * k - 2).choose (m - 2) : ℝ) +
          (1 - p) * p ^ k *
            ((-1 : ℝ) ^ (m - 1) * p ^ ((m - 1) * k) * (1 - p) ^ (m - 1 - 1) *
              ((n - m * k - 2).choose (m - 3) : ℝ))
        = (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
            ((n - m * k - 2).choose (m - 3) : ℝ) +
          (-1 : ℝ) ^ (m - 1) * (p ^ k * p ^ ((m - 1) * k)) * ((1 - p) * (1 - p) ^ (m - 1 - 1)) *
            ((n - m * k - 2).choose (m - 3) : ℝ) := by ring
      _ = 0 := by rw [hpow_neg, hpow_p, hpow_q]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum3
  linarith

private lemma maneTermB_recurrence (k : ℕ) (p : ℝ) {n : ℕ} (hn : 2 * k + 2 ≤ n) :
    ∑ m ∈ Finset.Icc 2 (n / (k + 1)), maneTermB k p n m -
      ∑ m ∈ Finset.Icc 2 ((n - 1) / (k + 1)), maneTermB k p (n - 1) m +
      (1 - p) * p ^ k *
        ∑ m ∈ Finset.Icc 2 ((n - (k + 1)) / (k + 1)),
          maneTermB k p (n - (k + 1)) m = (1 - p) ^ 2 * p ^ (2 * k) := by
  have hdiv_ge2_n : 2 ≤ n / (k + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2 (by omega)
  have hdiv_sub : (n - (k + 1)) / (k + 1) + 1 = n / (k + 1) := by
    rw [← Nat.add_div_right (n - (k + 1)) (Nat.succ_pos k),
      show n - (k + 1) + (k + 1) = n by omega]
  have hshift_B :
      (1 - p) * p ^ k *
          ∑ m' ∈ Finset.Icc 2 ((n - (k + 1)) / (k + 1)),
            maneTermB k p (n - (k + 1)) m' =
        ∑ m ∈ Finset.Icc 3 (n / (k + 1)),
          (1 - p) * p ^ k * maneTermB k p (n - (k + 1)) (m - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m' _ ↦ m' + 1) ?_ ?_ ?_ ?_
    · intro m' hm'
      rcases Finset.mem_Icc.1 hm' with ⟨hm'2, hm'le⟩
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro m₁ _ m₂ _ h
      omega
    · intro m hm
      rcases Finset.mem_Icc.1 hm with ⟨hm3, hmle⟩
      exact ⟨m - 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro m' _
      simp
  have hpad_B :
      ∑ m ∈ Finset.Icc 2 ((n - 1) / (k + 1)), maneTermB k p (n - 1) m =
        ∑ m ∈ Finset.Icc 2 (n / (k + 1)), maneTermB k p (n - 1) m := by
    refine Finset.sum_subset
      (Finset.Icc_subset_Icc_right (Nat.div_le_div_right (Nat.sub_le n 1))) fun m hm hnot ↦ ?_
    rcases Finset.mem_Icc.1 hm with ⟨hm2, hm_le⟩
    have hgt : (n - 1) / (k + 1) < m := by
      by_contra hle
      exact hnot (Finset.mem_Icc.2 ⟨hm2, not_lt.1 hle⟩)
    have hmul : n - 1 < m * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).1 hgt
    have hlt_choose : n - 1 - m * k - 1 < m - 1 := by
      rw [Nat.mul_add, mul_one] at hmul
      omega
    simp [maneTermB, Nat.choose_eq_zero_of_lt hlt_choose]
  have hsplit_n : Finset.Icc 2 (n / (k + 1)) =
      insert 2 (Finset.Icc 3 (n / (k + 1))) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hpad_B, hsplit_n, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hshift_B]
  have hm2 : maneTermB k p n 2 - maneTermB k p (n - 1) 2 = (1 - p) ^ 2 * p ^ (2 * k) := by
    have hstep : n - 2 * k - 1 = (n - 2 * k - 2) + 1 := by omega
    have hstep' : n - 1 - 2 * k - 1 = n - 2 * k - 2 := by omega
    dsimp [maneTermB]
    rw [hstep, hstep', Nat.choose_one_right, Nat.choose_one_right]
    push_cast
    ring
  have hsum3 :
      ∑ m ∈ Finset.Icc 3 (n / (k + 1)),
          (maneTermB k p n m - maneTermB k p (n - 1) m +
            (1 - p) * p ^ k * maneTermB k p (n - (k + 1)) (m - 1)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rcases Finset.mem_Icc.1 hm with ⟨hm3, hm_le⟩
    have hmul : m * (k + 1) ≤ n := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).1 hm_le
    rw [Nat.mul_add, mul_one] at hmul
    have hge2 : m * k + 2 ≤ n := by omega
    have hN : n - m * k - 1 = (n - m * k - 2) + 1 := by omega
    have hN1 : n - 1 - m * k - 1 = n - m * k - 2 := by omega
    have hN2 : n - (k + 1) - (m - 1) * k - 1 = n - m * k - 2 := by
      have hmk : (m - 1) * k + k = m * k := by
        calc (m - 1) * k + k = (m - 1 + 1) * k := by rw [Nat.add_mul, one_mul]
          _ = m * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      omega
    have hM : m - 1 = (m - 2) + 1 := by omega
    have hM1 : m - 1 - 1 = m - 2 := by omega
    have hchoose : (n - m * k - 1).choose (m - 1) =
        (n - m * k - 2).choose (m - 2) + (n - m * k - 2).choose (m - 1) := by
      rw [hN, hM, ← Nat.succ_eq_add_one, ← Nat.succ_eq_add_one, Nat.choose_succ_succ,
        Nat.succ_eq_add_one, ← hM]
    have hpow_neg : (-1 : ℝ) ^ (m - 1) = -(-1 : ℝ) ^ m := by
      calc (-1 : ℝ) ^ (m - 1) = -(-(-1 : ℝ) ^ (m - 1)) := by ring
        _ = -((-1 : ℝ) ^ (m - 1 + 1)) := by rw [pow_succ]; ring
        _ = -(-1 : ℝ) ^ m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have hpow_p : p ^ k * p ^ ((m - 1) * k) = p ^ (m * k) := by
      rw [← pow_add]
      congr 1
      have hmk : k + (m - 1) * k = (1 + (m - 1)) * k := by rw [Nat.add_mul, one_mul]
      rw [hmk, show 1 + (m - 1) = m by omega]
    have hpow_q : (1 - p) * (1 - p) ^ (m - 1) = (1 - p) ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    simp only [maneTermB]
    rw [hchoose, hN1, hN2, hM1, Nat.cast_add]
    calc (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
          (((n - m * k - 2).choose (m - 2) : ℝ) + ((n - m * k - 2).choose (m - 1) : ℝ)) -
          (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
            ((n - m * k - 2).choose (m - 1) : ℝ) +
          (1 - p) * p ^ k *
            ((-1 : ℝ) ^ (m - 1) * p ^ ((m - 1) * k) * (1 - p) ^ (m - 1) *
              ((n - m * k - 2).choose (m - 2) : ℝ))
        = (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
            ((n - m * k - 2).choose (m - 2) : ℝ) +
          (-1 : ℝ) ^ (m - 1) * (p ^ k * p ^ ((m - 1) * k)) * ((1 - p) * (1 - p) ^ (m - 1)) *
            ((n - m * k - 2).choose (m - 2) : ℝ) := by ring
      _ = 0 := by rw [hpow_neg, hpow_p, hpow_q]; ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum3
  linarith

private lemma maneOrderPMFSum_recurrence (k : ℕ) (p : ℝ) {n : ℕ} (hn : 2 * k + 2 ≤ n) :
    maneOrderPMFSum k p n =
      maneOrderPMFSum k p (n - 1) - (1 - p) * p ^ k * maneOrderPMFSum k p (n - (k + 1)) := by
  have hA := maneTermA_recurrence k p hn
  have hB := maneTermB_recurrence k p hn
  dsimp [maneOrderPMFSum, maneTermA, maneTermB] at hA hB ⊢
  rw [show n - 1 + 1 = n by omega, mul_sub, mul_sub]
  have hsq : (1 - p) * p ^ k * ((1 - p) * p ^ k) = (1 - p) ^ 2 * p ^ (2 * k) := by ring
  linarith

private lemma maneOrderPMFSum_two_mul_add_one (k : ℕ) (p : ℝ) :
    maneOrderPMFSum k p (2 * k + 1) = (1 - p) * p ^ k - (1 - p) * p ^ (2 * k) := by
  have hdiv1 : (2 * k + 1 + 1) / (k + 1) = 2 := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.mul_div_left 2 (Nat.succ_pos k)]
  have hdiv2 : (2 * k + 1) / (k + 1) = 1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_ <;> omega
  have he2 : Finset.Icc 2 ((2 * k + 1) / (k + 1)) = ∅ := Finset.Icc_eq_empty (by omega)
  rw [maneOrderPMFSum_def, hdiv1, he2]
  simp only [Finset.Icc_self, Finset.sum_singleton, Finset.sum_empty, sub_zero]
  have hpow : (-1 : ℝ) ^ 2 * p ^ (2 * k) * (1 - p) ^ (2 - 1) *
      ((2 * k + 1 - 2 * k - 1).choose (2 - 2) : ℝ) = (1 - p) * p ^ (2 * k) := by
    simp
    ring
  rw [hpow]

/-- Mane's zero-free sum `maneOrderPMFSum k p n` equals `geomOrderPMFReal k p n` for all
`1 ≤ k`, `p ∈ [0, 1]`, and `n ≥ k + 1`. -/
theorem geomOrderPMFReal_eq_maneOrderPMFSum {k n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hn : k + 1 ≤ n) :
    geomOrderPMFReal k p n = maneOrderPMFSum k p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn2k : n ≤ 2 * k
    · rw [geomOrderPMFReal_of_mem_Icc hk hp0 hp1 hn hn2k, maneOrderPMFSum_eq_of_le k p hn2k]
    · have hn_gt : 2 * k < n := not_le.1 hn2k
      have hrec := geomOrderPMFReal_order_succ_recurrence hk hp0 hp1 (by omega : k + 2 ≤ n)
      by_cases hn_eq : n = 2 * k + 1
      · subst n
        rw [hrec, show 2 * k + 1 - 1 = 2 * k by omega,
          show 2 * k + 1 - (k + 1) = k by omega,
          geomOrderPMFReal_of_mem_Icc hk hp0 hp1 (by omega) le_rfl,
          geomOrderPMFReal_self hk hp0 hp1, maneOrderPMFSum_two_mul_add_one]
        ring
      · have hn_ge : 2 * k + 2 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega) (by omega)
        have ih2 := ih (n - (k + 1)) (by omega) (by omega)
        rw [hrec, ih1, ih2, maneOrderPMFSum_recurrence k p hn_ge]

/-- For `1 ≤ k`, `p ∈ [0, 1]`, and `2 * k < n`, `geomOrderPMFReal k p n = maneOrderPMFSum k p n`.
-/
theorem geomOrderPMFReal_eq_maneOrderPMFSum_of_gt {k n : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hn : 2 * k < n) :
    geomOrderPMFReal k p n = maneOrderPMFSum k p n :=
  geomOrderPMFReal_eq_maneOrderPMFSum hk hp0 hp1 (by omega)

/-- For `1 ≤ k`, `0 < p ≤ 1`, and every `n : ℕ`, `geomOrderPMFReal k p n = maneOrderPMF k p n`. -/
theorem geomOrderPMFReal_eq_maneOrderPMF {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (n : ℕ) :
    geomOrderPMFReal k p n = maneOrderPMF k p n := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [geomOrderPMFReal_eq_zero_of_lt hp0 hlt, maneOrderPMF_of_lt p hlt]
  · rw [geomOrderPMFReal_self hk hp0.le hp1, maneOrderPMF_self]
  · by_cases hn2k : n ≤ 2 * k
    · rw [geomOrderPMFReal_of_mem_Icc hk hp0.le hp1 hgt hn2k, maneOrderPMF_of_mem_Icc p hgt hn2k]
    · have hgt2 : 2 * k < n := not_le.1 hn2k
      rw [geomOrderPMFReal_eq_maneOrderPMFSum_of_gt hk hp0.le hp1 hgt2, maneOrderPMF_of_gt p hgt2]

end ManeFormula

/-! ### 3. Muselli's PMF formula (`\eqref{eq:pmf_Muselli}`) and Addendum 12/30/2023 -/

section MuselliFormula

/-- Muselli's combinatorial formula (`\eqref{eq:pmf_Muselli}`) parameterized by an integer
binomial convention `binom : ℤ → ℤ → ℤ` (such as `intBinom` or `addendumBinom`). -/
noncomputable def muselliOrderPMF (binom : ℤ → ℤ → ℤ) (k : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
    (-1 : ℝ) ^ (m - 1) * p ^ (m * k) * (1 - p) ^ (m - 1) *
      ((binom ((n : ℤ) - m * k - 1) ((m : ℤ) - 2) : ℝ) +
        (1 - p) * (binom ((n : ℤ) - m * k - 1) ((m : ℤ) - 1) : ℝ))

/-- Defining equation for `ProbabilityTheory.muselliOrderPMF`. -/
theorem muselliOrderPMF_def (binom : ℤ → ℤ → ℤ) (k : ℕ) (p : ℝ) (n : ℕ) :
    muselliOrderPMF binom k p n =
      ∑ m ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : ℝ) ^ (m - 1) * p ^ (m * k) * (1 - p) ^ (m - 1) *
          ((binom ((n : ℤ) - m * k - 1) ((m : ℤ) - 2) : ℝ) +
            (1 - p) * (binom ((n : ℤ) - m * k - 1) ((m : ℤ) - 1) : ℝ)) :=
  rfl

/-- Muselli's PMF formula with natural-number binomial coefficients (`if 2 ≤ m then ... else 0`
in the first binomial coefficient) holds for all `1 ≤ k`, `0 < p ≤ 1`, and `n ≠ k`. -/
theorem geomOrderPMFReal_eq_muselliNat {k n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hn : n ≠ k) :
    geomOrderPMFReal k p n =
      ∑ m ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : ℝ) ^ (m - 1) * p ^ (m * k) * (1 - p) ^ (m - 1) *
          ((if 2 ≤ m then ((n - m * k - 1).choose (m - 2) : ℝ) else 0) +
            (1 - p) * ((n - m * k - 1).choose (m - 1) : ℝ)) := by
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hdiv : (n + 1) / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [geomOrderPMFReal_eq_zero_of_lt hp0 hlt, hdiv, Finset.Icc_eq_empty (by omega),
      Finset.sum_empty]
  · rw [geomOrderPMFReal_eq_maneOrderPMFSum hk hp0.le hp1 hgt, maneOrderPMFSum_def]
    have hdiv_ge1 : 1 ≤ (n + 1) / (k + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos k)).2 (by omega)
    have hsplit : Finset.Icc 1 ((n + 1) / (k + 1)) =
        insert 1 (Finset.Icc 2 ((n + 1) / (k + 1))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hm1 : (-1 : ℝ) ^ (1 - 1) * p ^ (1 * k) * (1 - p) ^ (1 - 1) *
        ((if 2 ≤ 1 then ((n - 1 * k - 1).choose (1 - 2) : ℝ) else 0) +
          (1 - p) * ((n - 1 * k - 1).choose (1 - 1) : ℝ)) = (1 - p) * p ^ k := by
      simp
      ring
    rw [hm1]
    have hrest :
        ∑ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)),
            (-1 : ℝ) ^ (m - 1) * p ^ (m * k) * (1 - p) ^ (m - 1) *
              ((if 2 ≤ m then ((n - m * k - 1).choose (m - 2) : ℝ) else 0) +
                (1 - p) * ((n - m * k - 1).choose (m - 1) : ℝ)) =
          -(∑ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)),
              (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
                ((n - m * k - 1).choose (m - 2) : ℝ)) -
            ∑ m ∈ Finset.Icc 2 (n / (k + 1)),
              (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
                ((n - m * k - 1).choose (m - 1) : ℝ) := by
      have hterm :
          ∑ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)),
              (-1 : ℝ) ^ (m - 1) * p ^ (m * k) * (1 - p) ^ (m - 1) *
                ((if 2 ≤ m then ((n - m * k - 1).choose (m - 2) : ℝ) else 0) +
                  (1 - p) * ((n - m * k - 1).choose (m - 1) : ℝ)) =
            ∑ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)),
              (-((-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
                  ((n - m * k - 1).choose (m - 2) : ℝ)) +
                -((-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
                  ((n - m * k - 1).choose (m - 1) : ℝ))) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hm).1
        have hpow_neg : (-1 : ℝ) ^ (m - 1) = -(-1 : ℝ) ^ m := by
          calc (-1 : ℝ) ^ (m - 1) = -(-(-1 : ℝ) ^ (m - 1)) := by ring
            _ = -((-1 : ℝ) ^ (m - 1 + 1)) := by rw [pow_succ]; ring
            _ = -(-1 : ℝ) ^ m := by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
        have hpow_q : (1 - p) ^ (m - 1) * (1 - p) = (1 - p) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        rw [ite_eq_left hm2, hpow_neg]
        calc -(-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
              (((n - m * k - 1).choose (m - 2) : ℝ) +
                (1 - p) * ((n - m * k - 1).choose (m - 1) : ℝ))
            = -((-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
                  ((n - m * k - 1).choose (m - 2) : ℝ)) +
                -((-1 : ℝ) ^ m * p ^ (m * k) * ((1 - p) ^ (m - 1) * (1 - p)) *
                  ((n - m * k - 1).choose (m - 1) : ℝ)) := by ring
          _ = -((-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ (m - 1) *
                  ((n - m * k - 1).choose (m - 2) : ℝ)) +
                -((-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
                  ((n - m * k - 1).choose (m - 1) : ℝ)) := by rw [hpow_q]
      have hpad :
          ∑ m ∈ Finset.Icc 2 (n / (k + 1)),
              (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
                ((n - m * k - 1).choose (m - 1) : ℝ) =
            ∑ m ∈ Finset.Icc 2 ((n + 1) / (k + 1)),
              (-1 : ℝ) ^ m * p ^ (m * k) * (1 - p) ^ m *
                ((n - m * k - 1).choose (m - 1) : ℝ) := by
        refine Finset.sum_subset
          (Finset.Icc_subset_Icc_right (Nat.div_le_div_right (Nat.le_succ n))) fun m hm hnot ↦ ?_
        rcases Finset.mem_Icc.1 hm with ⟨hm2, hm_le⟩
        have hgt_div : n / (k + 1) < m := by
          by_contra hle
          exact hnot (Finset.mem_Icc.2 ⟨hm2, not_lt.1 hle⟩)
        have hmul : n < m * (k + 1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).1 hgt_div
        have hlt_choose : n - m * k - 1 < m - 1 := by
          rw [Nat.mul_add, mul_one] at hmul
          omega
        simp [Nat.choose_eq_zero_of_lt hlt_choose]
      rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hpad]
      ring
    rw [hrest]
    ring

private lemma geomOrderPMFReal_eq_muselliOrderPMF_of_ne {binom : ℤ → ℤ → ℤ}
    (hnonneg : ∀ a b : ℕ, binom (a : ℤ) (b : ℤ) = (a.choose b : ℤ))
    (hneg : ∀ a : ℕ, binom (a : ℤ) (-1) = 0)
    {k n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hn : n ≠ k) :
    geomOrderPMFReal k p n = muselliOrderPMF binom k p n := by
  rw [geomOrderPMFReal_eq_muselliNat hk hp0 hp1 hn, muselliOrderPMF_def]
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hdiv : (n + 1) / (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.1 hm with ⟨hm1, hm_le⟩
    have hmul : m * (k + 1) ≤ n + 1 := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).1 hm_le
    rw [Nat.mul_add, mul_one] at hmul
    have hmk_le : m * k + 1 ≤ n := by
      by_cases hm2 : 2 ≤ m
      · omega
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        omega
    have htop : (n : ℤ) - (m : ℤ) * (k : ℤ) - 1 = ((n - m * k - 1 : ℕ) : ℤ) := by
      rw [← Nat.cast_mul]
      omega
    have hbot2 : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
    rw [htop, hbot2, hnonneg]
    by_cases hm2 : 2 ≤ m
    · have hbot1 : (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) := by omega
      rw [ite_eq_left hm2, hbot1, hnonneg]
      simp
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      rw [ite_eq_right (by omega : ¬ 2 ≤ 1), Nat.cast_one, show (1 : ℤ) - 2 = -1 by norm_num, hneg]
      simp

/-- For `1 ≤ k`, `0 < p ≤ 1`, and `n ≠ k`, Muselli's formula with standard generalized integer
binomial coefficients `intBinom` equals `geomOrderPMFReal k p n`. -/
theorem geomOrderPMFReal_eq_muselliInt_of_ne {k n : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hn : n ≠ k) :
    geomOrderPMFReal k p n = muselliOrderPMF intBinom k p n :=
  geomOrderPMFReal_eq_muselliOrderPMF_of_ne intBinom_ofNat
    (fun a ↦ intBinom_neg_right (a : ℤ) (by norm_num)) hk hp0 hp1 hn

/-- At `n = k`, Muselli's formula with standard integer binomial coefficients `intBinom` evaluates
to `(1 - p) * p ^ k` (since `intBinom (-1) (-1) = 0` and `intBinom (-1) 0 = 1`). -/
theorem muselliOrderPMF_intBinom_self (k : ℕ) (p : ℝ) :
    muselliOrderPMF intBinom k p k = (1 - p) * p ^ k := by
  have hdiv : (k + 1) / (k + 1) = 1 := Nat.div_self (Nat.succ_pos k)
  rw [muselliOrderPMF_def, hdiv, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
  have htop : (k : ℤ) - (1 : ℤ) * (k : ℤ) - 1 = -1 := by ring
  rw [htop, show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
    intBinom_neg_one_neg_one, intBinom_neg_one_zero]
  simp
  ring

/-- Counterexample refuting `\eqref{eq:pmf_Muselli}` at `n = k` under `intBinom` for all `1 ≤ k`
and `0 < p ≤ 1`: `muselliOrderPMF intBinom k p k ≠ geomOrderPMFReal k p k`. -/
theorem muselliOrderPMF_intBinom_self_ne {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) :
    muselliOrderPMF intBinom k p k ≠ geomOrderPMFReal k p k := by
  rw [muselliOrderPMF_intBinom_self, geomOrderPMFReal_self hk hp0.le hp1]
  intro heq
  have hp_pow : p ^ k ≠ 0 := pow_ne_zero k hp0.ne'
  have hp_mul : p * p ^ k = 0 := by linarith
  exact mul_ne_zero hp0.ne' hp_pow hp_mul

/-- Under Mane's Addendum (12/30/2023) binomial convention `addendumBinom`, Muselli's formula
`muselliOrderPMF addendumBinom k p n` equals `geomOrderPMFReal k p n` for all `n : ℕ`. -/
theorem geomOrderPMFReal_eq_muselliAddendum {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p ≤ 1) (n : ℕ) :
    geomOrderPMFReal k p n = muselliOrderPMF addendumBinom k p n := by
  by_cases hn : n = k
  · subst n
    have hdiv : (k + 1) / (k + 1) = 1 := Nat.div_self (Nat.succ_pos k)
    rw [geomOrderPMFReal_self hk hp0.le hp1, muselliOrderPMF_def, hdiv, Finset.Icc_self,
      Finset.sum_singleton, Nat.cast_one]
    have htop : (k : ℤ) - (1 : ℤ) * (k : ℤ) - 1 = -1 := by ring
    rw [htop, show (1 : ℤ) - 2 = -1 by norm_num, show (1 : ℤ) - 1 = 0 by norm_num,
      addendumBinom_neg_one_neg_one, addendumBinom_neg_one_zero]
    simp
  · exact geomOrderPMFReal_eq_muselliOrderPMF_of_ne addendumBinom_of_nonneg_of_nonneg
      (fun a ↦ addendumBinom_of_nonneg_of_neg (Int.natCast_nonneg a) (by norm_num))
      hk hp0 hp1 hn

end MuselliFormula

end ProbabilityTheory
