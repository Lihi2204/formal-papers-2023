module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Detlefs, Wolfdieter Lang, "Improved
   Formula for the Multi-Section of the Linear Three-Term Recurrence Sequence",
   arXiv:2304.12937, https://arxiv.org/abs/2304.12937. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12937.MultiSection
public import Papers.arxiv_2304_12937.HoradamChebyshev

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Alternative Bisection Formulas and Concrete Multi-Section Examples

This module formalizes the alternative bisection identities for `H01` and `H`, together with the
Fibonacci trisection, Fibonacci generating-function trisection, Chebyshev `S`-polynomial
trisection, Chebyshev `S` generating-function trisection examples, the erratum counterexample,
and joint intended-domain non-vacuity witnesses of Gary Detlefs and Wolfdieter Lang, *"Improved
Formula for the Multi-Section of the Linear Three-Term Recurrence Sequence"*
(`arXiv:2304.12937`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_12937.horadam01Z_two_mul_add_one`,
  `Papers.arxiv_2304_12937.horadam01Seq_two_mul_add_one`,
  `Papers.arxiv_2304_12937.horadam01Z_two_mul`,
  `Papers.arxiv_2304_12937.horadam01Seq_two_mul`,
  `Papers.arxiv_2304_12937.horadamZ_two_mul_add_one`,
  `Papers.arxiv_2304_12937.horadamSeq_two_mul_add_one`,
  `Papers.arxiv_2304_12937.horadamZ_two_mul`,
  `Papers.arxiv_2304_12937.horadamSeq_two_mul`:
  alternative bisection formulas for `H01(r, s; 2m + 1)`, `H01(r, s; 2m)`,
  `H(p, q; r, s; 2m + 1)`, and `H(p, q; r, s; 2m)` across all `m : ℤ` and `m : ℕ`.
* `Papers.arxiv_2304_12937.fibSeq`, `Papers.arxiv_2304_12937.fibSeq_initial_values`,
  `Papers.arxiv_2304_12937.chebR_three_neg_I`,
  `Papers.arxiv_2304_12937.chebR_three_inv_I`,
  `Papers.arxiv_2304_12937.fib_trisection_part0`,
  `Papers.arxiv_2304_12937.fib_trisection_part1`,
  `Papers.arxiv_2304_12937.fib_trisection_part1_erratum_counterexample`,
  `Papers.arxiv_2304_12937.fib_trisection_part2`:
  the Fibonacci sequence, Fibonacci trisection formulas, and the `n = 0` sign counterexample.
* `Papers.arxiv_2304_12937.ogfFib`, `Papers.arxiv_2304_12937.gf3l`,
  `Papers.arxiv_2304_12937.example3_fib_trisection_ogf`,
  `Papers.arxiv_2304_12937.example3_fib_trisection_ogf_inv`:
  rational and unit-inverse ordinary generating function formulas for Fibonacci trisections.
* `Papers.arxiv_2304_12937.chebR_three_eq`, `Papers.arxiv_2304_12937.chebS_two_eq`,
  `Papers.arxiv_2304_12937.chebS_four_eq`, `Papers.arxiv_2304_12937.chebS_five_eq`,
  `Papers.arxiv_2304_12937.example4_chebS_trisection_part0`,
  `Papers.arxiv_2304_12937.example4_chebS_trisection_part1`,
  `Papers.arxiv_2304_12937.example4_chebS_trisection_part2`:
  low-degree Chebyshev identities and trisection formulas for `chebS R (3 * n + l) y`.
* `Papers.arxiv_2304_12937.gs3l`,
  `Papers.arxiv_2304_12937.example5_chebS_trisection_ogf`,
  `Papers.arxiv_2304_12937.example5_chebS_trisection_ogf_inv`:
  rational and unit-inverse ordinary generating function formulas for Chebyshev `S` trisections.
* `Papers.arxiv_2304_12937.intended_domain_nonvacuity_witness`:
  joint intended-domain non-vacuity witness on non-degenerate parameters `(2, 5, 3, 4)` and
  `(1, 2, 3, 1)` together with Fibonacci and Chebyshev trisections.

## Source correspondence

* `main.tex`:
  * Example 2, lines 295–307, Eqs. (38), repaired (39), and (40):
    `fibSeq`, `fibSeq_initial_values`, `chebR_three_neg_I`, `chebR_three_inv_I`
    (`R(3, 1 / √(-1)) = R(3, -i) = 4i`, giving `r' = -i * 4i = 4`),
    `fib_trisection_part0`, `fib_trisection_part1`,
    `fib_trisection_part1_erratum_counterexample`, `fib_trisection_part2`.
  * Example 3, lines 320–322:
    `ogfFib`, `gf3l`, `example3_fib_trisection_ogf`, `example3_fib_trisection_ogf_inv`.
  * Example 4, lines 385–391:
    `chebS_two_eq`, `chebS_three_eq`, `chebR_three_eq`, `chebS_four_eq`, `chebS_five_eq`,
    `example4_chebS_trisection_part0`, `example4_chebS_trisection_part1`,
    `example4_chebS_trisection_part2`.
  * Example 5, lines 410–416:
    `gs3l`, `example5_chebS_trisection_ogf`, `example5_chebS_trisection_ogf_inv`.
  * Alternative bisection formulas, lines 503–517, Eqs. (55)–(58):
    `horadam01Z_two_mul_add_one`, `horadam01Seq_two_mul_add_one` (Eq. 55),
    `horadam01Z_two_mul`, `horadam01Seq_two_mul` (Eq. 56),
    `horadamZ_two_mul_add_one`, `horadamSeq_two_mul_add_one` (Eq. 57),
    `horadamZ_two_mul`, `horadamSeq_two_mul` (Eq. 58).
-/

@[expose] public section

namespace Papers.arxiv_2304_12937

open scoped PowerSeries

/-! ### 1. Alternative Bisection Formulas for `H01` and `H` -/

section AlternativeBisection

private theorem sigma_ne_zero {K : Type*} [Field K] {s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) : σ ≠ 0 := by
  intro h0
  rw [h0, zero_pow two_ne_zero] at hσ
  exact hs (neg_eq_zero.mp hσ.symm)

private theorem chebS_two_mul_eq_add_one (R : Type*) [CommRing R] (m : ℤ) (y : R) :
    chebS R (2 * m) y = chebS R (m - 1) y * chebR R (m + 1) y + 1 := by
  have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_two_mul_eq_add_one R m)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    ← chebS_def, ← chebR_eq_chebyshevC] at h
  exact h

private theorem chebS_two_mul_sub_one (R : Type*) [CommRing R] (m : ℤ) (y : R) :
    chebS R (2 * m - 1) y = chebS R (m - 1) y * chebR R m y := by
  have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_two_mul_sub_one R m)
  simp only [Polynomial.eval_mul, ← chebS_def, ← chebR_eq_chebyshevC] at h
  exact h

/-- Alternative odd-index bisection for two-sided `H01(r, s; 2m + 1)` over a field `K` with
`s ≠ 0` and `σ ^ 2 = -s`. -/
theorem horadam01Z_two_mul_add_one {K : Type*} [Field K] {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℤ) :
    horadam01Z r s (2 * m + 1) =
        σ ^ (m + 1) * horadam01Z r s m * chebR K (m + 1) (r / σ) + (-s) ^ m ∧
      horadam01Z r s (2 * m + 1) =
        (-s) ^ m * (chebS K (m - 1) (r / σ) * chebR K (m + 1) (r / σ) + 1) := by
  have hσ0 : σ ≠ 0 := sigma_ne_zero hs hσ
  have h2m : σ ^ (2 * m) = (-s) ^ m := by
    have hσ2 : σ ^ (2 : ℤ) = -s := by rw [← hσ, zpow_two, sq]
    rw [zpow_mul σ 2 m, hσ2]
  have hform2 :
      horadam01Z r s (2 * m + 1) =
        (-s) ^ m * (chebS K (m - 1) (r / σ) * chebR K (m + 1) (r / σ) + 1) := by
    rw [horadam01Z_eq_chebS hσ hσ0 (2 * m + 1)]
    have hidx : 2 * m + 1 - 1 = 2 * m := by ring
    rw [hidx, h2m, chebS_two_mul_eq_add_one]
  refine ⟨?_, hform2⟩
  rw [hform2, horadam01Z_eq_chebS hσ hσ0 m]
  have hpow : σ ^ (m + 1) * σ ^ (m - 1) = (-s) ^ m := by
    rw [← zpow_add₀ hσ0]
    have hidx : m + 1 + (m - 1) = 2 * m := by ring
    rw [hidx, h2m]
  calc
    (-s) ^ m * (chebS K (m - 1) (r / σ) * chebR K (m + 1) (r / σ) + 1)
      = (-s) ^ m * chebS K (m - 1) (r / σ) * chebR K (m + 1) (r / σ) + (-s) ^ m := by ring
    _ = σ ^ (m + 1) * (σ ^ (m - 1) * chebS K (m - 1) (r / σ)) * chebR K (m + 1) (r / σ) +
          (-s) ^ m := by
        rw [← hpow]
        ring

/-- Alternative odd-index bisection for `horadam01Seq r s (2 * m + 1)` over a field `K` with
`s ≠ 0` and `σ ^ 2 = -s`. -/
theorem horadam01Seq_two_mul_add_one {K : Type*} [Field K] {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℕ) :
    horadam01Seq r s (2 * m + 1) =
        σ ^ (m + 1) * horadam01Seq r s m * chebR K (m + 1) (r / σ) + (-s) ^ m ∧
      horadam01Seq r s (2 * m + 1) =
        (-s) ^ m * (chebS K ((m : ℤ) - 1) (r / σ) * chebR K (m + 1) (r / σ) + 1) := by
  have h := horadam01Z_two_mul_add_one (r := r) hs hσ (m : ℤ)
  have hidx1 : (2 : ℤ) * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hidx2 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hidx1, hidx2, horadam01Z_natCast, horadam01Z_natCast, zpow_natCast, zpow_natCast] at h
  exact h

/-- Alternative even-index bisection for two-sided `H01(r, s; 2m)` over a field `K` with
`s ≠ 0` and `σ ^ 2 = -s`. -/
theorem horadam01Z_two_mul {K : Type*} [Field K] {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℤ) :
    horadam01Z r s (2 * m) = σ ^ m * horadam01Z r s m * chebR K m (r / σ) ∧
      horadam01Z r s (2 * m) =
        σ ^ (2 * m - 1) * chebS K (m - 1) (r / σ) * chebR K m (r / σ) := by
  have hσ0 : σ ≠ 0 := sigma_ne_zero hs hσ
  have hform2 :
      horadam01Z r s (2 * m) =
        σ ^ (2 * m - 1) * chebS K (m - 1) (r / σ) * chebR K m (r / σ) := by
    rw [horadam01Z_eq_chebS hσ hσ0 (2 * m), chebS_two_mul_sub_one, mul_assoc]
  refine ⟨?_, hform2⟩
  rw [hform2, horadam01Z_eq_chebS hσ hσ0 m]
  have hpow : σ ^ m * σ ^ (m - 1) = σ ^ (2 * m - 1) := by
    rw [← zpow_add₀ hσ0]
    congr 1
    ring
  calc
    σ ^ (2 * m - 1) * chebS K (m - 1) (r / σ) * chebR K m (r / σ)
      = (σ ^ m * σ ^ (m - 1)) * chebS K (m - 1) (r / σ) * chebR K m (r / σ) := by rw [hpow]
    _ = σ ^ m * (σ ^ (m - 1) * chebS K (m - 1) (r / σ)) * chebR K m (r / σ) := by ring

/-- Alternative even-index bisection for `horadam01Seq r s (2 * m)` over a field `K` with
`s ≠ 0` and `σ ^ 2 = -s`. -/
theorem horadam01Seq_two_mul {K : Type*} [Field K] {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℕ) :
    horadam01Seq r s (2 * m) = σ ^ m * horadam01Seq r s m * chebR K m (r / σ) ∧
      horadam01Seq r s (2 * m) =
        σ ^ (2 * (m : ℤ) - 1) * chebS K ((m : ℤ) - 1) (r / σ) * chebR K m (r / σ) := by
  have h := horadam01Z_two_mul (r := r) hs hσ (m : ℤ)
  have hidx : (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [hidx, horadam01Z_natCast, horadam01Z_natCast, zpow_natCast] at h
  exact h

/-- Alternative odd-index bisection for two-sided `H(p, q; r, s; 2m + 1)` over a field `K` with
`s ≠ 0` and `σ ^ 2 = -s`. -/
theorem horadamZ_two_mul_add_one {K : Type*} [Field K] (p q : K) {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℤ) :
    horadamZ p q r s (2 * m + 1) =
        σ ^ m *
          (horadam01Z r s m * (σ * q * chebR K (m + 1) (r / σ) + p * s * chebR K m (r / σ)) +
            σ ^ m * q) ∧
      horadamZ p q r s (2 * m + 1) =
        (-s) ^ m *
          (chebS K (m - 1) (r / σ) *
              (q * chebR K (m + 1) (r / σ) - σ * p * chebR K m (r / σ)) +
            q) := by
  have hσ0 : σ ≠ 0 := sigma_ne_zero hs hσ
  obtain ⟨h55a, h55b⟩ := horadam01Z_two_mul_add_one (r := r) hs hσ m
  obtain ⟨h56a, h56b⟩ := horadam01Z_two_mul (r := r) hs hσ m
  have h2m : (-s) ^ m = σ ^ (2 * m) := by
    have hσ2 : σ ^ (2 : ℤ) = -s := by rw [← hσ, zpow_two, sq]
    rw [zpow_mul σ 2 m, hσ2]
  have hσm_sq : σ ^ (2 * m) = σ ^ m * σ ^ m := by
    rw [← zpow_add₀ hσ0]
    congr 1
    ring
  have hσm_succ : σ ^ (m + 1) = σ ^ m * σ := by
    rw [zpow_add₀ hσ0 m 1, zpow_one]
  have hidx : 2 * m + 1 - 1 = 2 * m := by ring
  refine ⟨?_, ?_⟩
  · rw [horadamZ_def, hidx, h55a, h56a, h2m, hσm_sq, hσm_succ]
    ring
  · rw [horadamZ_def, hidx, h55b, h56b]
    have hpow : σ ^ (2 * m - 1) = (-s) ^ m * σ⁻¹ := by
      have hsub : 2 * m - 1 = 2 * m + (-1) := by ring
      rw [hsub, zpow_add₀ hσ0, zpow_neg_one, h2m]
    have hs_eq : s = -σ ^ 2 := by rw [hσ, neg_neg]
    rw [hpow, hs_eq]
    field_simp
    ring

/-- Alternative odd-index bisection for `horadamSeq p q r s (2 * m + 1)` over a field `K` with
`s ≠ 0` and `σ ^ 2 = -s`. -/
theorem horadamSeq_two_mul_add_one {K : Type*} [Field K] (p q : K) {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℕ) :
    horadamSeq p q r s (2 * m + 1) =
        σ ^ m *
          (horadam01Seq r s m * (σ * q * chebR K (m + 1) (r / σ) + p * s * chebR K m (r / σ)) +
            σ ^ m * q) ∧
      horadamSeq p q r s (2 * m + 1) =
        (-s) ^ m *
          (chebS K ((m : ℤ) - 1) (r / σ) *
              (q * chebR K (m + 1) (r / σ) - σ * p * chebR K m (r / σ)) +
            q) := by
  have h := horadamZ_two_mul_add_one p q (r := r) hs hσ (m : ℤ)
  have hidx1 : (2 : ℤ) * (m : ℤ) + 1 = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hidx2 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hidx1, hidx2, horadamZ_natCast p q r hs, horadam01Z_natCast,
    zpow_natCast, zpow_natCast] at h
  exact h

/-- Alternative even-index bisection for two-sided `H(p, q; r, s; 2m)` over a field `K` with
`s ≠ 0` and `σ ^ 2 = -s`. -/
theorem horadamZ_two_mul {K : Type*} [Field K] (p q : K) {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℤ) :
    horadamZ p q r s (2 * m) =
        σ ^ m *
          (chebR K m (r / σ) * (q * horadam01Z r s m + s * p * horadam01Z r s (m - 1)) -
            σ ^ m * p) ∧
      horadamZ p q r s (2 * m) =
        (-s) ^ (m - 1) *
          (chebR K m (r / σ) *
              (σ * q * chebS K (m - 1) (r / σ) + s * p * chebS K (m - 2) (r / σ)) +
            s * p) := by
  have hσ0 : σ ≠ 0 := sigma_ne_zero hs hσ
  have hneg_s : (-s : K) ≠ 0 := neg_ne_zero.mpr hs
  obtain ⟨h55a, h55b⟩ := horadam01Z_two_mul_add_one (r := r) hs hσ (m - 1)
  obtain ⟨h56a, h56b⟩ := horadam01Z_two_mul (r := r) hs hσ m
  have hidx1 : 2 * (m - 1) + 1 = 2 * m - 1 := by ring
  have hidx2 : m - 1 + 1 = m := by ring
  have hidx3 : m - 1 - 1 = m - 2 := by ring
  rw [hidx1, hidx2] at h55a
  rw [hidx1, hidx2, hidx3] at h55b
  have h2m1 : σ ^ (2 * (m - 1)) = (-s) ^ (m - 1) := by
    have hσ2 : σ ^ (2 : ℤ) = -s := by rw [← hσ, zpow_two, sq]
    rw [zpow_mul σ 2 (m - 1), hσ2]
  refine ⟨?_, ?_⟩
  · rw [horadamZ_def, h56a, h55a]
    have htail : s * (-s) ^ (m - 1) = -(σ ^ m * σ ^ m) := by
      have hs_eq : s = -(-s) := (neg_neg s).symm
      have hpow_neg : (-s) * (-s) ^ (m - 1) = (-s) ^ m := by
        rw [← zpow_one_add₀ hneg_s, add_sub_cancel]
      have h2m : (-s) ^ m = σ ^ (2 * m) := by
        have hσ2 : σ ^ (2 : ℤ) = -s := by rw [← hσ, zpow_two, sq]
        rw [zpow_mul σ 2 m, hσ2]
      have hσm_sq : σ ^ (2 * m) = σ ^ m * σ ^ m := by
        rw [← zpow_add₀ hσ0]
        congr 1
        ring
      calc
        s * (-s) ^ (m - 1) = -((-s) * (-s) ^ (m - 1)) := by
          nth_rw 1 [hs_eq]
          ring
        _ = -(-s) ^ m := by rw [hpow_neg]
        _ = -(σ ^ m * σ ^ m) := by rw [h2m, hσm_sq]
    calc
      q * (σ ^ m * horadam01Z r s m * chebR K m (r / σ)) +
          p * s * (σ ^ m * horadam01Z r s (m - 1) * chebR K m (r / σ) + (-s) ^ (m - 1))
        = σ ^ m * (chebR K m (r / σ) *
              (q * horadam01Z r s m + s * p * horadam01Z r s (m - 1))) +
            p * (s * (-s) ^ (m - 1)) := by ring
      _ = σ ^ m * (chebR K m (r / σ) *
              (q * horadam01Z r s m + s * p * horadam01Z r s (m - 1)) - σ ^ m * p) := by
          rw [htail]
          ring
  · rw [horadamZ_def, h56b, h55b]
    have hpow : σ ^ (2 * m - 1) = (-s) ^ (m - 1) * σ := by
      have hsub : 2 * m - 1 = 2 * (m - 1) + 1 := by ring
      rw [hsub, zpow_add₀ hσ0, zpow_one, h2m1]
    rw [hpow]
    ring

/-- Alternative even-index bisection for `horadamSeq p q r s (2 * m)` over a field `K` with
`s ≠ 0` and `σ ^ 2 = -s`. -/
theorem horadamSeq_two_mul {K : Type*} [Field K] (p q : K) {r s σ : K}
    (hs : s ≠ 0) (hσ : σ ^ 2 = -s) (m : ℕ) :
    horadamSeq p q r s (2 * m) =
        σ ^ m *
          (chebR K m (r / σ) *
              (q * horadam01Seq r s m + s * p * horadam01Z r s ((m : ℤ) - 1)) -
            σ ^ m * p) ∧
      horadamSeq p q r s (2 * m) =
        (-s) ^ ((m : ℤ) - 1) *
          (chebR K m (r / σ) *
              (σ * q * chebS K ((m : ℤ) - 1) (r / σ) + s * p * chebS K ((m : ℤ) - 2) (r / σ)) +
            s * p) := by
  have h := horadamZ_two_mul p q (r := r) hs hσ (m : ℤ)
  have hidx : (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
  rw [hidx, horadamZ_natCast p q r hs, horadam01Z_natCast, zpow_natCast] at h
  exact h

end AlternativeBisection

/-! ### 2. Example 2: Fibonacci Trisection and Erratum Counterexample -/

section FibonacciTrisection

/-- The Fibonacci sequence `F(n) = H(0, 1; 1, 1; n)` over a commutative ring `R`. -/
def fibSeq (R : Type*) [CommRing R] (n : ℕ) : R :=
  horadamSeq 0 1 1 1 n

/-- Definitional formula for `fibSeq`. -/
theorem fibSeq_def (R : Type*) [CommRing R] (n : ℕ) :
    fibSeq R n = horadamSeq 0 1 1 1 n :=
  rfl

/-- Initial value `fibSeq R 0 = 0`. -/
@[simp]
theorem fibSeq_zero (R : Type*) [CommRing R] : fibSeq R 0 = 0 := by
  rw [fibSeq_def, horadamSeq_zero]

/-- Initial value `fibSeq R 1 = 1`. -/
@[simp]
theorem fibSeq_one (R : Type*) [CommRing R] : fibSeq R 1 = 1 := by
  rw [fibSeq_def, horadamSeq_one]

/-- Recurrence relation `fibSeq R (n + 2) = fibSeq R (n + 1) + fibSeq R n`. -/
@[simp]
theorem fibSeq_add_two (R : Type*) [CommRing R] (n : ℕ) :
    fibSeq R (n + 2) = fibSeq R (n + 1) + fibSeq R n := by
  rw [fibSeq_def, horadamSeq_add_two, one_mul, one_mul]
  rfl

/-- Identification of `fibSeq R n` with the cast of `Nat.fib n`. -/
theorem fibSeq_eq_nat_fib (R : Type*) [CommRing R] (n : ℕ) :
    fibSeq R n = (Nat.fib n : R) := by
  rw [fibSeq_def, horadamSeq_def, LinearRecurrence.horadam_zero_one_eq_lucasU,
    LinearRecurrence.lucasU_one_neg_one_eq_fib]

/-- Initial Fibonacci values `[0, 1, 1, 2, 3, 5, 8, 13, 21]` for `0 ≤ n ≤ 8`. -/
theorem fibSeq_initial_values (R : Type*) [CommRing R] :
    (List.range 9).map (fibSeq R) = [0, 1, 1, 2, 3, 5, 8, 13, 21] := by
  have hnat : (List.range 9).map Nat.fib = [0, 1, 1, 2, 3, 5, 8, 13, 21] := by decide
  have hmap := congr_arg (List.map (Nat.cast : ℕ → R)) hnat
  simp only [List.map_map, Function.comp_def, ← fibSeq_eq_nat_fib] at hmap
  simpa using hmap

/-- Evaluation `chebR ℂ 3 (-Complex.I) = 4 * Complex.I`. -/
theorem chebR_three_neg_I : chebR ℂ 3 (-Complex.I) = 4 * Complex.I := by
  have h2 : chebS ℂ 2 (-Complex.I) = (-Complex.I) ^ 2 - 1 := chebS_two ℂ (-Complex.I)
  have h3 : chebS ℂ 3 (-Complex.I) =
      (-Complex.I) * chebS ℂ 2 (-Complex.I) - chebS ℂ 1 (-Complex.I) := by
    simpa using chebS_add_two ℂ 1 (-Complex.I)
  rw [chebR_def, show (3 : ℤ) - 2 = 1 by rfl, h3, h2, chebS_one]
  calc
    -Complex.I * ((-Complex.I) ^ 2 - 1) - -Complex.I - -Complex.I
      = -Complex.I * (Complex.I ^ 2 - 1) + 2 * Complex.I := by ring
    _ = -Complex.I * (-1 - 1) + 2 * Complex.I := by rw [Complex.I_sq]
    _ = 4 * Complex.I := by ring

/-- Evaluation `chebR ℂ 3 (1 / Complex.I) = 4 * Complex.I`. -/
theorem chebR_three_inv_I : chebR ℂ 3 (1 / Complex.I) = 4 * Complex.I := by
  have hinv : (1 : ℂ) / Complex.I = -Complex.I := by
    rw [one_div, Complex.inv_I]
  rw [hinv, chebR_three_neg_I]

private theorem fibSeq_three_mul_add (R : Type*) [CommRing R] (l n : ℕ) :
    fibSeq R (3 * n + l) =
      horadamSeq (fibSeq R l) (fibSeq R (3 + l)) 4 1 n := by
  rw [fibSeq_def, fibSeq_def, fibSeq_def, horadamSeq_def, horadamSeq_def, horadamSeq_def,
    horadamSeq_def, LinearRecurrence.horadam_mul_add 0 1 1 1 3 l n]
  have hsum : LinearRecurrence.horadamSum (1 : R) 1 3 = 4 := by
    rw [LinearRecurrence.horadamSum_eq_horadam, LinearRecurrence.horadam_add_two,
      LinearRecurrence.horadam_add_two, LinearRecurrence.horadam_one,
      LinearRecurrence.horadam_zero]
    norm_num
  have hneg : -((-1 : R) ^ 3) = 1 := by norm_num
  rw [hsum, hneg]

private theorem complex_I_zpow_sub_one (n : ℕ) :
    Complex.I ^ ((n : ℤ) - 1) = -Complex.I * Complex.I ^ (n : ℤ) := by
  rw [sub_eq_add_neg, zpow_add₀ Complex.I_ne_zero, zpow_neg_one, Complex.inv_I]
  ring

private theorem four_div_I : (4 : ℂ) / Complex.I = -4 * Complex.I := by
  rw [div_eq_mul_inv, Complex.inv_I]
  ring

/-- Fibonacci trisection, part `l = 0`:
`F(3n) = H(0, 2; 4, 1; n) = 2 * H01(4, 1; n) = 2 * i^(n - 1) * S(n - 1, -4i)`. -/
theorem fib_trisection_part0 (n : ℕ) :
    fibSeq ℂ (3 * n) = horadamSeq (0 : ℂ) 2 4 1 n ∧
      horadamSeq (0 : ℂ) 2 4 1 n = 2 * horadam01Seq (4 : ℂ) 1 n ∧
      2 * horadam01Seq (4 : ℂ) 1 n =
        2 * Complex.I ^ ((n : ℤ) - 1) * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I) := by
  have h1 : fibSeq ℂ (3 * n) = horadamSeq (0 : ℂ) 2 4 1 n := by
    have h := fibSeq_three_mul_add ℂ 0 n
    have hf2 : fibSeq ℂ 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 2 by rfl, fibSeq_add_two, fibSeq_zero, fibSeq_one, add_zero]
    have hf3 : fibSeq ℂ 3 = 2 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, fibSeq_add_two, hf2, fibSeq_one]
      norm_num
    rw [add_zero, fibSeq_zero, hf3] at h
    exact h
  have h2 : horadamSeq (0 : ℂ) 2 4 1 n = 2 * horadam01Seq (4 : ℂ) 1 n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [horadamSeq_succ_eq_horadam01Seq]
      ring
  have h3 :
      2 * horadam01Seq (4 : ℂ) 1 n =
        2 * Complex.I ^ ((n : ℤ) - 1) * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I) := by
    have hs := horadam01Seq_eq_chebS (K := ℂ) (r := 4) (s := 1) (σ := Complex.I)
      Complex.I_sq Complex.I_ne_zero n
    rw [hs, four_div_I]
    ring
  exact ⟨h1, h2, h3⟩

/-- Repaired Fibonacci trisection, part `l = 1`:
`F(3n + 1) = H(1, 3; 4, 1; n) = H01(4, 1; n + 1) - H01(4, 1; n)` and
`H01(4, 1; n + 1) - H01(4, 1; n) = i^n * (S(n, -4i) + i * S(n - 1, -4i))`. -/
theorem fib_trisection_part1 (n : ℕ) :
    fibSeq ℂ (3 * n + 1) = horadamSeq (1 : ℂ) 3 4 1 n ∧
      horadamSeq (1 : ℂ) 3 4 1 n = horadam01Seq (4 : ℂ) 1 (n + 1) - horadam01Seq (4 : ℂ) 1 n ∧
      horadam01Seq (4 : ℂ) 1 (n + 1) - horadam01Seq (4 : ℂ) 1 n =
        Complex.I ^ (n : ℤ) *
          (chebS ℂ n (-4 * Complex.I) + Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
  have h1 : fibSeq ℂ (3 * n + 1) = horadamSeq (1 : ℂ) 3 4 1 n := by
    have h := fibSeq_three_mul_add ℂ 1 n
    have hf2 : fibSeq ℂ 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 2 by rfl, fibSeq_add_two, fibSeq_zero, fibSeq_one, add_zero]
    have hf3 : fibSeq ℂ 3 = 2 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, fibSeq_add_two, hf2, fibSeq_one]
      norm_num
    have hf4 : fibSeq ℂ 4 = 3 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, fibSeq_add_two, hf3, hf2]
      norm_num
    rw [show (3 + 1 : ℕ) = 4 by rfl, fibSeq_one, hf4] at h
    exact h
  have h2 :
      horadamSeq (1 : ℂ) 3 4 1 n =
        horadam01Seq (4 : ℂ) 1 (n + 1) - horadam01Seq (4 : ℂ) 1 n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [horadamSeq_succ_eq_horadam01Seq, show k + 1 + 1 = k + 2 by rfl, horadam01Seq_add_two]
      ring
  have h3 :
      horadam01Seq (4 : ℂ) 1 (n + 1) - horadam01Seq (4 : ℂ) 1 n =
        Complex.I ^ (n : ℤ) *
          (chebS ℂ n (-4 * Complex.I) + Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
    have hs1 := horadam01Seq_eq_chebS (K := ℂ) (r := 4) (s := 1) (σ := Complex.I)
      Complex.I_sq Complex.I_ne_zero (n + 1)
    have hs0 := horadam01Seq_eq_chebS (K := ℂ) (r := 4) (s := 1) (σ := Complex.I)
      Complex.I_sq Complex.I_ne_zero n
    have hidx : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [hidx, four_div_I] at hs1
    rw [four_div_I] at hs0
    rw [hs1, hs0, complex_I_zpow_sub_one]
    ring
  exact ⟨h1, h2, h3⟩

/-- Erratum counterexample at `n = 0` for the printed sign in the `l = 1` Fibonacci trisection:
`fibSeq ℂ (3 * 0 + 1) = 1`, whereas `-Complex.I ^ (0 : ℤ) *`
`(chebS ℂ 0 (-4 * Complex.I) + Complex.I * chebS ℂ (-1) (-4 * Complex.I)) = -1 ≠ 1`. -/
theorem fib_trisection_part1_erratum_counterexample :
    fibSeq ℂ (3 * 0 + 1) = 1 ∧
      -Complex.I ^ (0 : ℤ) *
          (chebS ℂ 0 (-4 * Complex.I) + Complex.I * chebS ℂ (-1) (-4 * Complex.I)) =
        -1 ∧
      -Complex.I ^ (0 : ℤ) *
          (chebS ℂ 0 (-4 * Complex.I) + Complex.I * chebS ℂ (-1) (-4 * Complex.I)) ≠
        fibSeq ℂ (3 * 0 + 1) := by
  have hlhs : fibSeq ℂ (3 * 0 + 1) = 1 := by simp
  have hrhs :
      -Complex.I ^ (0 : ℤ) *
          (chebS ℂ 0 (-4 * Complex.I) + Complex.I * chebS ℂ (-1) (-4 * Complex.I)) =
        -1 := by
    simp
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Fibonacci trisection, part `l = 2`:
`F(3n + 2) = H(1, 5; 4, 1; n) = H01(4, 1; n + 1) + H01(4, 1; n)` and
`H01(4, 1; n + 1) + H01(4, 1; n) = i^n * (S(n, -4i) - i * S(n - 1, -4i))`. -/
theorem fib_trisection_part2 (n : ℕ) :
    fibSeq ℂ (3 * n + 2) = horadamSeq (1 : ℂ) 5 4 1 n ∧
      horadamSeq (1 : ℂ) 5 4 1 n = horadam01Seq (4 : ℂ) 1 (n + 1) + horadam01Seq (4 : ℂ) 1 n ∧
      horadam01Seq (4 : ℂ) 1 (n + 1) + horadam01Seq (4 : ℂ) 1 n =
        Complex.I ^ (n : ℤ) *
          (chebS ℂ n (-4 * Complex.I) - Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
  have h1 : fibSeq ℂ (3 * n + 2) = horadamSeq (1 : ℂ) 5 4 1 n := by
    have h := fibSeq_three_mul_add ℂ 2 n
    have hf2 : fibSeq ℂ 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 2 by rfl, fibSeq_add_two, fibSeq_zero, fibSeq_one, add_zero]
    have hf3 : fibSeq ℂ 3 = 2 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, fibSeq_add_two, hf2, fibSeq_one]
      norm_num
    have hf4 : fibSeq ℂ 4 = 3 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, fibSeq_add_two, hf3, hf2]
      norm_num
    have hf5 : fibSeq ℂ 5 = 5 := by
      rw [show (5 : ℕ) = 3 + 2 by rfl, fibSeq_add_two, hf4, hf3]
      norm_num
    rw [show (3 + 2 : ℕ) = 5 by rfl, hf2, hf5] at h
    exact h
  have h2 :
      horadamSeq (1 : ℂ) 5 4 1 n =
        horadam01Seq (4 : ℂ) 1 (n + 1) + horadam01Seq (4 : ℂ) 1 n := by
    cases n with
    | zero => simp
    | succ k =>
      rw [horadamSeq_succ_eq_horadam01Seq, show k + 1 + 1 = k + 2 by rfl, horadam01Seq_add_two]
      ring
  have h3 :
      horadam01Seq (4 : ℂ) 1 (n + 1) + horadam01Seq (4 : ℂ) 1 n =
        Complex.I ^ (n : ℤ) *
          (chebS ℂ n (-4 * Complex.I) - Complex.I * chebS ℂ ((n : ℤ) - 1) (-4 * Complex.I)) := by
    have hs1 := horadam01Seq_eq_chebS (K := ℂ) (r := 4) (s := 1) (σ := Complex.I)
      Complex.I_sq Complex.I_ne_zero (n + 1)
    have hs0 := horadam01Seq_eq_chebS (K := ℂ) (r := 4) (s := 1) (σ := Complex.I)
      Complex.I_sq Complex.I_ne_zero n
    have hidx : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [hidx, four_div_I] at hs1
    rw [four_div_I] at hs0
    rw [hs1, hs0, complex_I_zpow_sub_one]
    ring
  exact ⟨h1, h2, h3⟩

end FibonacciTrisection

/-! ### 3. Example 3: Ordinary Generating Function Fibonacci Trisection -/

section OgfFibonacciTrisection

/-- Ordinary generating function `∑ n ≥ 0, F(n) X^n` of the Fibonacci sequence over `R`. -/
noncomputable def ogfFib (R : Type*) [CommRing R] : PowerSeries R :=
  ogfHoradam 0 1 1 1

/-- Definitional formula for `ogfFib`. -/
theorem ogfFib_def (R : Type*) [CommRing R] :
    ogfFib R = ogfHoradam 0 1 1 1 :=
  rfl

/-- Coefficient extraction for `ogfFib`. -/
@[simp]
theorem coeff_ogfFib (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (ogfFib R) = fibSeq R n := by
  rw [ogfFib_def, coeff_ogfHoradam, fibSeq_def]

/-- The `l`-th part `GF3l(X) = ∑ n ≥ 0, F(3n + l) X^n` of the Fibonacci trisection o.g.f. -/
noncomputable def gf3l (R : Type*) [CommRing R] (l : ℕ) : PowerSeries R :=
  sectionOgf 3 l (ogfFib R)

/-- Definitional formula for `gf3l`. -/
theorem gf3l_def (R : Type*) [CommRing R] (l : ℕ) :
    gf3l R l = sectionOgf 3 l (ogfFib R) :=
  rfl

/-- Coefficient extraction for `gf3l`. -/
@[simp]
theorem coeff_gf3l (R : Type*) [CommRing R] (l n : ℕ) :
    PowerSeries.coeff n (gf3l R l) = fibSeq R (3 * n + l) := by
  rw [gf3l_def, coeff_sectionOgf, coeff_ogfFib]

/-- Invertibility of the Fibonacci trisection denominator series `1 - 4 * X - X ^ 2` in
`PowerSeries R`. -/
theorem isUnit_fibTrisectionDenom (R : Type*) [CommRing R] :
    IsUnit (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2 : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

private theorem gf3l_mul_denom (R : Type*) [CommRing R] (l : ℕ) :
    (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * gf3l R l =
      PowerSeries.C (LinearRecurrence.horadam (0 : R) 1 1 1 l) -
        PowerSeries.C
            (LinearRecurrence.horadam (0 : R) 1 1 1 l * 4 -
              LinearRecurrence.horadam (0 : R) 1 1 1 (3 + l)) *
          PowerSeries.X := by
  have hsum : LinearRecurrence.horadamSum (1 : R) 1 3 = 4 := by
    rw [LinearRecurrence.horadamSum_eq_horadam, LinearRecurrence.horadam_add_two,
      LinearRecurrence.horadam_add_two, LinearRecurrence.horadam_one,
      LinearRecurrence.horadam_zero]
    norm_num
  have hneg1 : (-1 : R) ^ 3 = -1 := by ring
  have hdenom :
      (1 - PowerSeries.C (LinearRecurrence.horadamSum (1 : R) 1 3) * PowerSeries.X +
          PowerSeries.C ((-1 : R) ^ 3) * PowerSeries.X ^ 2) =
        1 - 4 * PowerSeries.X - PowerSeries.X ^ 2 := by
    rw [hsum, hneg1]
    simp only [map_ofNat, map_neg, map_one, neg_mul, one_mul]
    ring
  have hmk :
      gf3l R l = PowerSeries.mk (fun n ↦ LinearRecurrence.horadam (0 : R) 1 1 1 (3 * n + l)) := by
    ext n
    rw [coeff_gf3l, fibSeq_def, horadamSeq_def, PowerSeries.coeff_mk]
  have h := LinearRecurrence.ogf_horadam_multisection (0 : R) 1 1 1 3 l
  rw [← hmk, hdenom, hsum] at h
  exact h

/-- Rational o.g.f. identities for the Fibonacci trisection:
`(1 - 4 * X - X ^ 2) * GF3l(X)` equals `2 * X`, `1 - X`, and `1 + X` for `l = 0, 1, 2`. -/
theorem example3_fib_trisection_ogf (R : Type*) [CommRing R] :
    (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * gf3l R 0 = 2 * PowerSeries.X ∧
      (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * gf3l R 1 = 1 - PowerSeries.X ∧
      (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * gf3l R 2 = 1 + PowerSeries.X := by
  have hf0 : LinearRecurrence.horadam (0 : R) 1 1 1 0 = 0 := rfl
  have hf1 : LinearRecurrence.horadam (0 : R) 1 1 1 1 = 1 := rfl
  have hf2 : LinearRecurrence.horadam (0 : R) 1 1 1 2 = 1 := by
    rw [LinearRecurrence.horadam_add_two, hf1, hf0]
    norm_num
  have hf3 : LinearRecurrence.horadam (0 : R) 1 1 1 3 = 2 := by
    rw [LinearRecurrence.horadam_add_two, hf2, hf1]
    norm_num
  have hf4 : LinearRecurrence.horadam (0 : R) 1 1 1 4 = 3 := by
    rw [LinearRecurrence.horadam_add_two, hf3, hf2]
    norm_num
  have hf5 : LinearRecurrence.horadam (0 : R) 1 1 1 5 = 5 := by
    rw [LinearRecurrence.horadam_add_two, hf4, hf3]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := gf3l_mul_denom R 0
    rw [add_zero, hf0, hf3] at h
    rw [h]
    simp [map_ofNat]
  · have h := gf3l_mul_denom R 1
    rw [show (3 + 1 : ℕ) = 4 by rfl, hf1, hf4] at h
    rw [h]
    have h43 : (1 : R) * 4 - 3 = 1 := by norm_num
    rw [h43]
    simp
  · have h := gf3l_mul_denom R 2
    rw [show (3 + 2 : ℕ) = 5 by rfl, hf2, hf5] at h
    rw [h]
    have h45 : (1 : R) * 4 - 5 = -1 := by norm_num
    rw [h45]
    simp [sub_neg_eq_add]

/-- Explicit unit-inverse fraction forms for the Fibonacci trisection o.g.f.s `gf3l R l`
(`l = 0, 1, 2`) in `PowerSeries R`. -/
theorem example3_fib_trisection_ogf_inv (R : Type*) [CommRing R] :
    gf3l R 0 = (2 * PowerSeries.X) * ((isUnit_fibTrisectionDenom R).unit⁻¹).val ∧
      gf3l R 1 = (1 - PowerSeries.X) * ((isUnit_fibTrisectionDenom R).unit⁻¹).val ∧
      gf3l R 2 = (1 + PowerSeries.X) * ((isUnit_fibTrisectionDenom R).unit⁻¹).val := by
  obtain ⟨h0, h1, h2⟩ := example3_fib_trisection_ogf R
  have hinv :
      ((isUnit_fibTrisectionDenom R).unit⁻¹).val *
        (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) = 1 :=
    (isUnit_fibTrisectionDenom R).unit.inv_mul
  refine ⟨?_, ?_, ?_⟩
  · rw [← one_mul (gf3l R 0)]
    nth_rw 1 [← hinv]
    rw [mul_assoc, h0, mul_comm]
  · rw [← one_mul (gf3l R 1)]
    nth_rw 1 [← hinv]
    rw [mul_assoc, h1, mul_comm]
  · rw [← one_mul (gf3l R 2)]
    nth_rw 1 [← hinv]
    rw [mul_assoc, h2, mul_comm]

end OgfFibonacciTrisection

/-! ### 4. Example 4: Trisection of Chebyshev `S`-Polynomials -/

section ChebyshevSTrisection

/-- Explicit polynomial evaluation `chebS R 2 y = y ^ 2 - 1`. -/
theorem chebS_two_eq (R : Type*) [CommRing R] (y : R) :
    chebS R 2 y = y ^ 2 - 1 :=
  chebS_two R y

/-- Explicit polynomial evaluation `chebS R 3 y = y * (y ^ 2 - 2)`. -/
theorem chebS_three_eq (R : Type*) [CommRing R] (y : R) :
    chebS R 3 y = y * (y ^ 2 - 2) := by
  have h := chebS_add_two R 1 y
  rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl, chebS_two, chebS_one] at h
  rw [h]
  ring

/-- Explicit polynomial evaluation `chebR R 3 y = y * (y ^ 2 - 3)`. -/
theorem chebR_three_eq (R : Type*) [CommRing R] (y : R) :
    chebR R 3 y = y * (y ^ 2 - 3) := by
  rw [chebR_def, show (3 : ℤ) - 2 = 1 by rfl, chebS_three_eq, chebS_one]
  ring

/-- Explicit polynomial evaluation `chebS R 4 y = 1 - 3 * y ^ 2 + y ^ 4`. -/
theorem chebS_four_eq (R : Type*) [CommRing R] (y : R) :
    chebS R 4 y = 1 - 3 * y ^ 2 + y ^ 4 := by
  have h := chebS_add_two R 2 y
  rw [show (2 : ℤ) + 2 = 4 by rfl, show (2 : ℤ) + 1 = 3 by rfl, chebS_three_eq, chebS_two] at h
  rw [h]
  ring

/-- Product factorization `chebS R 5 y = chebS R 2 y * chebR R 3 y`. -/
theorem chebS_five_eq (R : Type*) [CommRing R] (y : R) :
    chebS R 5 y = chebS R 2 y * chebR R 3 y := by
  have h := chebS_add_two R 3 y
  rw [show (3 : ℤ) + 2 = 5 by rfl, show (3 : ℤ) + 1 = 4 by rfl,
    chebS_four_eq, chebS_three_eq] at h
  rw [h, chebS_two_eq, chebR_three_eq]
  ring

/-- Chebyshev `S`-polynomial trisection, part `l = 0`:
`chebS R (3 * n) y = chebS R n (chebR R 3 y) + y * chebS R (n - 1) (chebR R 3 y)`. -/
theorem example4_chebS_trisection_part0 (R : Type*) [CommRing R] (n : ℤ) (y : R) :
    chebS R (3 * n) y = chebS R n (chebR R 3 y) + y * chebS R (n - 1) (chebR R 3 y) := by
  have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_mul R 3 n)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    show (3 : ℤ) - 2 = 1 by rfl, Polynomial.Chebyshev.S_one, Polynomial.eval_X,
    ← chebS_def, ← chebR_eq_chebyshevC] at h
  exact h

/-- Chebyshev `S`-polynomial trisection, part `l = 1`:
`chebS R (3 * n + 1) y =`
`chebS R 4 y * chebS R (n - 1) (chebR R 3 y) - y * chebS R (n - 2) (chebR R 3 y)`. -/
theorem example4_chebS_trisection_part1 (R : Type*) [CommRing R] (n : ℤ) (y : R) :
    chebS R (3 * n + 1) y =
      chebS R 4 y * chebS R (n - 1) (chebR R 3 y) -
        y * chebS R (n - 2) (chebR R 3 y) := by
  have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_mul_add R 3 n 1)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    show (3 : ℤ) + 1 = 4 by rfl, Polynomial.Chebyshev.S_one, Polynomial.eval_X,
    ← chebS_def, ← chebR_eq_chebyshevC] at h
  exact h

/-- Chebyshev `S`-polynomial trisection, part `l = 2`, in both expanded and factored forms. -/
theorem example4_chebS_trisection_part2 (R : Type*) [CommRing R] (n : ℤ) (y : R) :
    chebS R (3 * n + 2) y =
        chebS R 2 y *
          (chebR R 3 y * chebS R (n - 1) (chebR R 3 y) - chebS R (n - 2) (chebR R 3 y)) ∧
      chebS R (3 * n + 2) y = chebS R 2 y * chebS R n (chebR R 3 y) := by
  have h := congr_arg (Polynomial.eval y) (Polynomial.Chebyshev.S_mul_add R 3 n 2)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    show (3 : ℤ) + 2 = 5 by rfl, ← chebS_def, ← chebR_eq_chebyshevC] at h
  have hform1 :
      chebS R (3 * n + 2) y =
        chebS R 2 y *
          (chebR R 3 y * chebS R (n - 1) (chebR R 3 y) - chebS R (n - 2) (chebR R 3 y)) := by
    rw [h, chebS_five_eq]
    ring
  refine ⟨hform1, ?_⟩
  have hrec := chebS_add_one R (n - 1) (chebR R 3 y)
  have hidx1 : n - 1 + 1 = n := by ring
  have hidx2 : n - 1 - 1 = n - 2 := by ring
  rw [hidx1, hidx2] at hrec
  rw [hform1, hrec]

end ChebyshevSTrisection

/-! ### 5. Example 5: Ordinary Generating Functions for Trisection of Chebyshev `S`-Polynomials -/

section OgfChebyshevSTrisection

/-- The `l`-th part `GS3l(y, X) = ∑ n ≥ 0, S(3n + l, y) X^n` of the Chebyshev `S` trisection
ordinary generating function. -/
noncomputable def gs3l (R : Type*) [CommRing R] (l : ℕ) (y : R) : PowerSeries R :=
  sectionOgf 3 l (ogfChebS R y)

/-- Definitional formula for `gs3l`. -/
theorem gs3l_def (R : Type*) [CommRing R] (l : ℕ) (y : R) :
    gs3l R l y = sectionOgf 3 l (ogfChebS R y) :=
  rfl

/-- Coefficient extraction for `gs3l`. -/
@[simp]
theorem coeff_gs3l (R : Type*) [CommRing R] (l : ℕ) (y : R) (n : ℕ) :
    PowerSeries.coeff n (gs3l R l y) = chebS R (3 * n + l) y := by
  rw [gs3l_def, coeff_sectionOgf, coeff_ogfChebS, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private theorem gs3l_mul_denom (R : Type*) [CommRing R] (l : ℕ) (y : R) :
    (1 - PowerSeries.C (y * (y ^ 2 - 3)) * PowerSeries.X + PowerSeries.X ^ 2) * gs3l R l y =
      PowerSeries.C (chebS R l y) -
        PowerSeries.C (chebS R l y * (y * (y ^ 2 - 3)) - chebS R ((3 : ℤ) + l) y) *
          PowerSeries.X := by
  have hc3 : (Polynomial.Chebyshev.C R 3).eval y = y * (y ^ 2 - 3) := by
    rw [← chebR_eq_chebyshevC, chebR_three_eq]
  have hmk :
      gs3l R l y =
        PowerSeries.mk (fun n : ℕ ↦ (Polynomial.Chebyshev.S R (3 * n + l)).eval y) := by
    ext n
    rw [coeff_gs3l, chebS_def, PowerSeries.coeff_mk]
  have h := Polynomial.Chebyshev.chebyshevSSeries_multisection_eq (R := R) 3 l y
  simp only [Nat.cast_ofNat] at h
  rw [← hmk, hc3, ← chebS_def, ← chebS_def] at h
  exact h

/-- Rational o.g.f. identities for the Chebyshev `S`-polynomial trisection:
`(1 - C (y * (y ^ 2 - 3)) * X + X ^ 2) * GS3l(y, X)` equals `1 + C y * X`, `C y + X`, and
`C (y ^ 2 - 1)` for `l = 0, 1, 2`. -/
theorem example5_chebS_trisection_ogf (R : Type*) [CommRing R] (y : R) :
    (1 - PowerSeries.C (y * (y ^ 2 - 3)) * PowerSeries.X + PowerSeries.X ^ 2) * gs3l R 0 y =
        1 + PowerSeries.C y * PowerSeries.X ∧
      (1 - PowerSeries.C (y * (y ^ 2 - 3)) * PowerSeries.X + PowerSeries.X ^ 2) * gs3l R 1 y =
        PowerSeries.C y + PowerSeries.X ∧
      (1 - PowerSeries.C (y * (y ^ 2 - 3)) * PowerSeries.X + PowerSeries.X ^ 2) * gs3l R 2 y =
        PowerSeries.C (y ^ 2 - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := gs3l_mul_denom R 0 y
    rw [Nat.cast_zero, add_zero, chebS_zero, chebS_three_eq] at h
    rw [h]
    have hnum : 1 * (y * (y ^ 2 - 3)) - y * (y ^ 2 - 2) = -y := by ring
    rw [hnum, map_one, map_neg, neg_mul, sub_neg_eq_add]
  · have h := gs3l_mul_denom R 1 y
    rw [Nat.cast_one, show (3 : ℤ) + 1 = 4 by rfl, chebS_one, chebS_four_eq] at h
    rw [h]
    have hnum : y * (y * (y ^ 2 - 3)) - (1 - 3 * y ^ 2 + y ^ 4) = -1 := by ring
    rw [hnum, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add]
  · have h := gs3l_mul_denom R 2 y
    rw [Nat.cast_ofNat, show (3 : ℤ) + 2 = 5 by rfl, chebS_five_eq] at h
    rw [h]
    have hnum : chebS R 2 y * (y * (y ^ 2 - 3)) - chebS R 2 y * chebR R 3 y = 0 := by
      rw [chebR_three_eq]
      ring
    rw [hnum, chebS_two_eq, map_zero, zero_mul, sub_zero]

/-- Explicit unit-inverse fraction forms for the Chebyshev `S` trisection o.g.f.s `gs3l R l y`
(`l = 0, 1, 2`) in `PowerSeries R`. -/
theorem example5_chebS_trisection_ogf_inv (R : Type*) [CommRing R] (y : R) :
    gs3l R 0 y =
        (1 + PowerSeries.C y * PowerSeries.X) *
          ((isUnit_chebSDenomSeries R (y * (y ^ 2 - 3))).unit⁻¹).val ∧
      gs3l R 1 y =
        (PowerSeries.C y + PowerSeries.X) *
          ((isUnit_chebSDenomSeries R (y * (y ^ 2 - 3))).unit⁻¹).val ∧
      gs3l R 2 y =
        PowerSeries.C (y ^ 2 - 1) *
          ((isUnit_chebSDenomSeries R (y * (y ^ 2 - 3))).unit⁻¹).val := by
  obtain ⟨h0, h1, h2⟩ := example5_chebS_trisection_ogf R y
  have hinv :
      ((isUnit_chebSDenomSeries R (y * (y ^ 2 - 3))).unit⁻¹).val *
        (1 - PowerSeries.C (y * (y ^ 2 - 3)) * PowerSeries.X + PowerSeries.X ^ 2) = 1 :=
    (isUnit_chebSDenomSeries R (y * (y ^ 2 - 3))).unit.inv_mul
  refine ⟨?_, ?_, ?_⟩
  · rw [← one_mul (gs3l R 0 y)]
    nth_rw 1 [← hinv]
    rw [mul_assoc, h0, mul_comm]
  · rw [← one_mul (gs3l R 1 y)]
    nth_rw 1 [← hinv]
    rw [mul_assoc, h1, mul_comm]
  · rw [← one_mul (gs3l R 2 y)]
    nth_rw 1 [← hinv]
    rw [mul_assoc, h2, mul_comm]

end OgfChebyshevSTrisection

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness on non-degenerate integer and complex Horadam
signatures `(p, q, r, s) = (2, 5, 3, 4)` (`r ≠ 0`, `s ≠ 0`, `r ^ 2 + 4 * s = 25 ≠ 0`,
`σ = 2 * Complex.I`) and `(1, 2, 3, 1)` (`r ≠ 0`, `s ≠ 0`, `r ^ 2 + 4 * s = 13 ≠ 0`,
`σ = Complex.I`), verifying alternative bisections, Fibonacci trisections, Chebyshev `S`
trisections (over the polynomial ring `Polynomial ℤ` at `Polynomial.X`), and generating function
identities simultaneously. -/
theorem intended_domain_nonvacuity_witness :
    ((3 : ℤ) ≠ 0 ∧ (4 : ℤ) ≠ 0 ∧ (3 : ℤ) ^ 2 + 4 * 4 = 25 ∧ (25 : ℤ) ≠ 0) ∧
      ((3 : ℤ) ≠ 0 ∧ (1 : ℤ) ≠ 0 ∧ (3 : ℤ) ^ 2 + 4 * 1 = 13 ∧ (13 : ℤ) ≠ 0) ∧
      (horadam01Z (3 : ℂ) 4 (2 * 2 + 1) =
        (2 * Complex.I) ^ ((2 : ℤ) + 1) * horadam01Z (3 : ℂ) 4 2 *
          chebR ℂ (2 + 1) (3 / (2 * Complex.I)) + (-4 : ℂ) ^ (2 : ℤ)) ∧
      (horadam01Z (3 : ℂ) 4 (2 * 2) =
        (2 * Complex.I) ^ (2 : ℤ) * horadam01Z (3 : ℂ) 4 2 *
          chebR ℂ 2 (3 / (2 * Complex.I))) ∧
      (horadamZ (2 : ℂ) 5 3 4 (2 * 2 + 1) =
        (2 * Complex.I) ^ (2 : ℤ) *
          (horadam01Z (3 : ℂ) 4 2 *
              ((2 * Complex.I) * 5 * chebR ℂ (2 + 1) (3 / (2 * Complex.I)) +
                2 * 4 * chebR ℂ 2 (3 / (2 * Complex.I))) +
            (2 * Complex.I) ^ (2 : ℤ) * 5)) ∧
      (horadamZ (2 : ℂ) 5 3 4 (2 * 2) =
        (2 * Complex.I) ^ (2 : ℤ) *
          (chebR ℂ 2 (3 / (2 * Complex.I)) *
              (5 * horadam01Z (3 : ℂ) 4 2 + 4 * 2 * horadam01Z (3 : ℂ) 4 (2 - 1)) -
            (2 * Complex.I) ^ (2 : ℤ) * 2)) ∧
      (horadamZ (1 : ℂ) 2 3 1 (2 * (-1) + 1) =
        (-1 : ℂ) ^ (-1 : ℤ) *
          (chebS ℂ (-1 - 1) (3 / Complex.I) *
              (2 * chebR ℂ (-1 + 1) (3 / Complex.I) -
                Complex.I * 1 * chebR ℂ (-1) (3 / Complex.I)) +
            2)) ∧
      (horadamZ (1 : ℂ) 2 3 1 (2 * (-1)) =
        (-1 : ℂ) ^ (-1 - 1 : ℤ) *
          (chebR ℂ (-1) (3 / Complex.I) *
              (Complex.I * 2 * chebS ℂ (-1 - 1) (3 / Complex.I) +
                1 * 1 * chebS ℂ (-1 - 2) (3 / Complex.I)) +
            1 * 1)) ∧
      (fibSeq ℂ (3 * 2) = horadamSeq (0 : ℂ) 2 4 1 2 ∧
        fibSeq ℂ (3 * 2 + 1) = horadamSeq (1 : ℂ) 3 4 1 2 ∧
        fibSeq ℂ (3 * 2 + 2) = horadamSeq (1 : ℂ) 5 4 1 2) ∧
      ((1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * gf3l ℤ 0 = 2 * PowerSeries.X ∧
        (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * gf3l ℤ 1 = 1 - PowerSeries.X ∧
        (1 - 4 * PowerSeries.X - PowerSeries.X ^ 2) * gf3l ℤ 2 = 1 + PowerSeries.X) ∧
      (chebS (Polynomial ℤ) (3 * 2) Polynomial.X =
          chebS (Polynomial ℤ) 2 (chebR (Polynomial ℤ) 3 Polynomial.X) +
            Polynomial.X * chebS (Polynomial ℤ) (2 - 1) (chebR (Polynomial ℤ) 3 Polynomial.X) ∧
        chebS (Polynomial ℤ) (3 * 2 + 1) Polynomial.X =
          chebS (Polynomial ℤ) 4 Polynomial.X *
              chebS (Polynomial ℤ) (2 - 1) (chebR (Polynomial ℤ) 3 Polynomial.X) -
            Polynomial.X * chebS (Polynomial ℤ) (2 - 2) (chebR (Polynomial ℤ) 3 Polynomial.X) ∧
        chebS (Polynomial ℤ) (3 * 2 + 2) Polynomial.X =
          chebS (Polynomial ℤ) 2 Polynomial.X *
            chebS (Polynomial ℤ) 2 (chebR (Polynomial ℤ) 3 Polynomial.X)) ∧
      ((1 - PowerSeries.C (Polynomial.X * (Polynomial.X ^ 2 - 3)) * PowerSeries.X +
            PowerSeries.X ^ 2) *
          gs3l (Polynomial ℤ) 0 Polynomial.X =
        1 + PowerSeries.C Polynomial.X * PowerSeries.X) := by
  have hσ1 : (2 * Complex.I) ^ 2 = -(4 : ℂ) := by
    calc
      (2 * Complex.I) ^ 2 = 4 * Complex.I ^ 2 := by ring
      _ = -(4 : ℂ) := by rw [Complex.I_sq]; ring
  have hs1 : (4 : ℂ) ≠ 0 := by norm_num
  have hs2 : (1 : ℂ) ≠ 0 := one_ne_zero
  obtain ⟨hb1, hb1_alt⟩ := horadam01Z_two_mul_add_one hs1 hσ1 2
  obtain ⟨hb2, hb2_alt⟩ := horadam01Z_two_mul hs1 hσ1 2
  obtain ⟨hb3, hb3_alt⟩ := horadamZ_two_mul_add_one (2 : ℂ) 5 hs1 hσ1 2
  obtain ⟨hb4, hb4_alt⟩ := horadamZ_two_mul (2 : ℂ) 5 hs1 hσ1 2
  obtain ⟨hb5_alt, hb5⟩ := horadamZ_two_mul_add_one (1 : ℂ) 2 hs2 Complex.I_sq (-1)
  obtain ⟨hb6_alt, hb6⟩ := horadamZ_two_mul (1 : ℂ) 2 hs2 Complex.I_sq (-1)
  obtain ⟨hf0, hf0_a, hf0_b⟩ := fib_trisection_part0 2
  obtain ⟨hf1, hf1_a, hf1_b⟩ := fib_trisection_part1 2
  obtain ⟨hf2, hf2_a, hf2_b⟩ := fib_trisection_part2 2
  obtain ⟨hogf0, hogf1, hogf2⟩ := example3_fib_trisection_ogf ℤ
  have hc0 := example4_chebS_trisection_part0 (Polynomial ℤ) 2 Polynomial.X
  have hc1 := example4_chebS_trisection_part1 (Polynomial ℤ) 2 Polynomial.X
  obtain ⟨hc2_a, hc2⟩ := example4_chebS_trisection_part2 (Polynomial ℤ) 2 Polynomial.X
  obtain ⟨hgs0, hgs1, hgs2⟩ := example5_chebS_trisection_ogf (Polynomial ℤ) Polynomial.X
  exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    hb1, hb2, hb3, hb4, hb5, hb6,
    ⟨hf0, hf1, hf2⟩,
    ⟨hogf0, hogf1, hogf2⟩,
    ⟨hc0, hc1, hc2⟩,
    hgs0⟩

end NonVacuityWitness

end Papers.arxiv_2304_12937
