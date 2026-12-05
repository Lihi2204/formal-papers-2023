module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Munesh Kumari, Rabiranjan
   Mohanta, Hrishikesh Mahato, "The sequence of higher order Mersenne numbers and associated
   binomial transforms", arXiv:2307.08073, https://arxiv.org/abs/2307.08073. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08073.Defs
public import Papers.arxiv_2307_08073.MersenneIdentities
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Formalization Notes Counterexamples and Boundary Witnesses

This module proves concrete counterexamples to the literal source statement of Theorem 2.11
(Vajda's identity, `main.tex:279-284`) in `arXiv:2307.08073v1`,
together with a standing-hypothesis non-vacuity witness and boundary sharpness witnesses for
tacit index bounds.

## Main declarations

- `Papers.arxiv_2307_08073.higherOrderMersenne_standing_nonvacuity`: witnesses that the
  standing hypotheses (`1 ≤ k` and nondegeneracy of `M_n^{(k)}`) hold on `ℕ` and `ℝ`.
- `Papers.arxiv_2307_08073.vajda_source_counterexample_rat` and
  `Papers.arxiv_2307_08073.vajda_source_counterexample_real`: explicit counterexample
  (`k = 1, n = 0, m = 1, r = 1`) showing `1 ≠ -3` in the literal source formula of Theorem 2.11.
- `Papers.arxiv_2307_08073.not_vajda_source_of_one_le` and
  `Papers.arxiv_2307_08073.not_vajda_source`: disproof of the literal source claim of
  Theorem 2.11 over `ℝ` for every fixed `k ≥ 1` and under universal quantification over `k ≥ 1`.
- `Papers.arxiv_2307_08073.binomial_alternating_sum_s_one_ne` and
  `Papers.arxiv_2307_08073.mersenneTridiagMatrix_det_zero`: boundary evaluations at `s = 1`
  and `n = 0` illustrating tacit index conventions.

## Source correspondence

- `main.tex` (`arXiv:2307.08073v1`):
  - Theorem 2.11 (Vajda's identity, L279–284): literal RHS has both `-` instead of `+` and
    `+ 1` instead of `- 1`. The sharp repair `vajda_identity` (and `vajda_identity_binet`) is
    proved in `Papers/arxiv_2307_08073/MersenneIdentities.lean`.
  - Theorem 2.20(2) (Binomial sum, L471): tacitly requires `2 ≤ s` (witnessed at `s = 1`).
  - Theorem 3.3 (Tridiagonal matrix determinant, L708–711): stated for `1 ≤ n` (holds at `n = 0`
    as well, giving `det V_0 = 1 = M_1^{(k)}`).

## Formalization Notes

Theorem 2.11 (`main.tex:279-284`) is refuted literally for every `k ≥ 1` by
`not_vajda_source_of_one_le` and `not_vajda_source`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_08073

/-- Non-vacuity witness for the standing assumptions on higher-order Mersenne numbers:
for `k = 1` (which satisfies `1 ≤ k`) and `n = 2`, `M_2^{(1)} = 3 > 0`, and the Binet formula
and Vajda identity hold jointly on `ℝ`. -/
theorem higherOrderMersenne_standing_nonvacuity :
    (1 : ℕ) ≤ 1 ∧ 0 < higherOrderMersenne 1 2 ∧
      (higherOrderMersenne 1 2 : ℝ) = (((2 : ℝ) ^ 1) ^ 2 - 1) / ((2 : ℝ) ^ 1 - 1) := by
  refine ⟨le_rfl, higherOrderMersenne_pos (k := 1) (n := 2) le_rfl (by decide), ?_⟩
  exact higherOrderMersenne_binet (K := ℝ) (k := 1) le_rfl 2

/-- Explicit rational counterexample (`k = 1, n = 0, m = 1, r = 1`) showing that
`M_{n+m}^{(k)} * M_{n+r}^{(k)} - M_n^{(k)} * M_{n+m+r}^{(k)} = 1`, whereas
`-(2^k)^n * (((2^k)^r + 1) / (2^k - 1)) * M_m^{(k)} = -3`. -/
theorem vajda_source_counterexample_rat :
    (higherOrderMersenne 1 (0 + 1) : ℚ) * (higherOrderMersenne 1 (0 + 1) : ℚ) -
        (higherOrderMersenne 1 0 : ℚ) * (higherOrderMersenne 1 (0 + 1 + 1) : ℚ) = 1 ∧
      -((2 : ℚ) ^ 1) ^ 0 * ((((2 : ℚ) ^ 1) ^ 1 + 1) / ((2 : ℚ) ^ 1 - 1)) *
        (higherOrderMersenne 1 1 : ℚ) = -3 ∧
      (higherOrderMersenne 1 (0 + 1) : ℚ) * (higherOrderMersenne 1 (0 + 1) : ℚ) -
        (higherOrderMersenne 1 0 : ℚ) * (higherOrderMersenne 1 (0 + 1 + 1) : ℚ) ≠
      -((2 : ℚ) ^ 1) ^ 0 * ((((2 : ℚ) ^ 1) ^ 1 + 1) / ((2 : ℚ) ^ 1 - 1)) *
        (higherOrderMersenne 1 1 : ℚ) := by
  simp [higherOrderMersenne_zero, higherOrderMersenne_one]
  norm_num

/-- Explicit real counterexample (`k = 1, n = 0, m = 1, r = 1`) showing that
`M_{n+m}^{(k)} * M_{n+r}^{(k)} - M_n^{(k)} * M_{n+m+r}^{(k)}` is distinct from
`-(2^k)^n * (((2^k)^r + 1) / (2^k - 1)) * M_m^{(k)}`. -/
theorem vajda_source_counterexample_real :
    (higherOrderMersenne 1 (0 + 1) : ℝ) * (higherOrderMersenne 1 (0 + 1) : ℝ) -
        (higherOrderMersenne 1 0 : ℝ) * (higherOrderMersenne 1 (0 + 1 + 1) : ℝ) ≠
      -((2 : ℝ) ^ 1) ^ 0 * ((((2 : ℝ) ^ 1) ^ 1 + 1) / ((2 : ℝ) ^ 1 - 1)) *
        (higherOrderMersenne 1 1 : ℝ) := by
  simp [higherOrderMersenne_zero, higherOrderMersenne_one]
  norm_num

/-- For every fixed integer `k ≥ 1`, the identity
`M_{n+m}^{(k)} * M_{n+r}^{(k)} - M_n^{(k)} * M_{n+m+r}^{(k)} =`
`-(2^k)^n * (((2^k)^r + 1) / (2^k - 1)) * M_m^{(k)}` fails at `n = 0, m = 1, r = 1` over `ℝ`. -/
theorem not_vajda_source_of_one_le {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∀ n m r : ℕ,
      (higherOrderMersenne k (n + m) : ℝ) * (higherOrderMersenne k (n + r) : ℝ) -
          (higherOrderMersenne k n : ℝ) * (higherOrderMersenne k (n + m + r) : ℝ) =
        -((2 : ℝ) ^ k) ^ n * ((((2 : ℝ) ^ k) ^ r + 1) / ((2 : ℝ) ^ k - 1)) *
          (higherOrderMersenne k m : ℝ) := by
  intro h
  have h011 := h 0 1 1
  simp only [zero_add, pow_zero, pow_one, higherOrderMersenne_zero, higherOrderMersenne_one hk,
    Nat.cast_zero, Nat.cast_one, mul_one, zero_mul, sub_zero, neg_one_mul] at h011
  have h2k_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by linarith
  have hnum_pos : (0 : ℝ) < (2 : ℝ) ^ k + 1 := by linarith
  have hquot_pos : (0 : ℝ) < ((2 : ℝ) ^ k + 1) / ((2 : ℝ) ^ k - 1) :=
    div_pos hnum_pos hden_pos
  linarith

/-- Universal refutation over `ℝ` under the standing hypothesis `1 ≤ k` of the identity
`M_{n+m}^{(k)} * M_{n+r}^{(k)} - M_n^{(k)} * M_{n+m+r}^{(k)} =`
`-(2^k)^n * (((2^k)^r + 1) / (2^k - 1)) * M_m^{(k)}`. -/
theorem not_vajda_source :
    ¬ ∀ k : ℕ, 1 ≤ k → ∀ n m r : ℕ,
      (higherOrderMersenne k (n + m) : ℝ) * (higherOrderMersenne k (n + r) : ℝ) -
          (higherOrderMersenne k n : ℝ) * (higherOrderMersenne k (n + m + r) : ℝ) =
        -((2 : ℝ) ^ k) ^ n * ((((2 : ℝ) ^ k) ^ r + 1) / ((2 : ℝ) ^ k - 1)) *
          (higherOrderMersenne k m : ℝ) := by
  intro h
  exact not_vajda_source_of_one_le (k := 1) le_rfl (h 1 le_rfl)

/-- At `s = 1`, the alternating binomial sum `∑_{n=0}^{s-1} (-1)^n C(s-1, n) M_n^{(1)}` equals `0`,
whereas `(-1)^{s-1} * M_1^{s-2} = 1` over `ℚ`, witnessing that `2 ≤ s` is required. -/
theorem binomial_alternating_sum_s_one_ne :
    (∑ n ∈ Finset.range 1, (-1 : ℚ) ^ n * ((1 - 1).choose n : ℚ) *
        (higherOrderMersenne 1 n : ℚ)) ≠
      (-1 : ℚ) ^ ((1 : ℤ) - 1) * (mersenne 1 : ℚ) ^ ((1 : ℤ) - 2) := by
  norm_num [higherOrderMersenne_zero, mersenne]

/-- Boundary evaluation at `n = 0` for the tridiagonal matrix `V_n`:
`det V_0 = 1 = M_1^{(k)}` for `k ≥ 1`. -/
theorem mersenneTridiagMatrix_det_zero {k : ℕ} (hk : 1 ≤ k) :
    (mersenneTridiagMatrix ℤ k 0).det = (higherOrderMersenne k 1 : ℤ) := by
  rw [mersenneTridiagMatrix_def, Matrix.det_tridiagonalMatrix_zero, higherOrderMersenne_one hk]
  simp

end Papers.arxiv_2307_08073
