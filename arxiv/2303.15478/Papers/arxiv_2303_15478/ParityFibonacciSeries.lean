module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, and
   Taras Goy, "Series and sums involving the floor function", arXiv:2303.15478 (v1),
   https://arxiv.org/abs/2303.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import PaperLib.Data.Int.Lucas

import Papers.arxiv_2303_15478.FloorGenerating

/-!
# Even-Divisor Parity Fibonacci and Lucas Floor Series

This module formalizes the Fibonacci and Lucas parity floor series from Section 2 of Adegoke,
Frontczak, and Goy (`arXiv:2303.15478v1`, lines 553–610): Theorem 10, its
`p = 2` and `p = 3` Example specializations, Theorem 11 (even-step `L_m` denominators), and
Theorem 12 (odd-step `√5 F_m` denominators), together with exact `n ≥ 1` offset evaluations and
compiling counterexamples for the index-shift discrepancies in Theorems 11 and 12 and divergence
without summability in Theorem 10.

## Main declarations

* `hasSum_div_mul_sub_add_lucas_div_pow`, `tsum_div_mul_lucas_sub_eq`,
  `hasSum_div_mul_sub_add_fib_div_pow`, `tsum_div_mul_fib_sub_eq`,
  `not_summable_div_mul_lucas_sub_four_pow`:
  Theorem 10 for `1 ≤ k`, `Even k`,
  `m : ℤ`, `2 ≤ p`, under summability of `n ↦ a n * ((φ / p) ^ k) ^ n` and
  `n ↦ a n * ((ψ / p) ^ k) ^ n` (together with a divergence witness for `a n = 4 ^ n`).
* `hasSum_div_two_pow_lucas_sub_five_mul_fib`, `tsum_div_two_pow_lucas_sub_five_mul_fib`,
  `hasSum_div_two_pow_fib_sub_lucas`, `tsum_div_two_pow_fib_sub_lucas`,
  `hasSum_div_three_pow_lucas_sub_fib_add_lucas`,
  `tsum_div_three_pow_lucas_sub_fib_add_lucas`,
  `hasSum_div_three_pow_five_mul_fib_sub_lucas_add_five_mul_fib`,
  `tsum_div_three_pow_five_mul_fib_sub_lucas_add_five_mul_fib`:
  the four `p = 2` and `p = 3` series from Example 5 following Theorem 10 (`main.tex`
  lines 577–587).
* `hasSum_div_lucas_pow_lucas_sub_zero`, `tsum_div_lucas_pow_lucas_sub_zero`,
  `hasSum_div_lucas_pow_fib_sub_zero`, `tsum_div_lucas_pow_fib_sub_zero`,
  `hasSum_succ_div_lucas_pow_lucas_sub`, `tsum_succ_div_lucas_pow_lucas_sub`,
  `hasSum_succ_div_lucas_pow_fib_sub`, `tsum_succ_div_lucas_pow_fib_sub`,
  `tsum_succ_div_lucas_pow_lucas_sub_ne_zero`, `tsum_succ_div_lucas_pow_fib_sub_ne_zero`:
  Theorem 11 (`main.tex` lines 588–594) for `n ≥ 0` (`= 0`), exact `n ≥ 1` offset evaluations, and
  counterexamples at `k = 2, m = 2, r = 0, a = Pi.single 0 1`.
* `hasSum_odd_fib_parity_fib`, `tsum_odd_fib_parity_fib`,
  `hasSum_odd_fib_parity_fib_of_zero`, `tsum_odd_fib_parity_fib_of_zero`,
  `hasSum_odd_fib_parity_lucas`, `tsum_odd_fib_parity_lucas`,
  `hasSum_odd_fib_parity_lucas_of_zero`, `tsum_odd_fib_parity_lucas_of_zero`,
  `tsum_odd_fib_parity_fib_ne_zero`, `tsum_odd_fib_parity_lucas_ne_zero`:
  Theorem 12 (`main.tex` lines 598–606) with exact `-a 0 * F_{r + m}` and `-a 0 * L_{r + m}`
  evaluations, `a 0 = 0` vanishing corollaries, and counterexamples at
  `k = 2, m = 1, r = 0, a = Pi.single 0 1`.

## Source correspondence

* `main.tex` (`arXiv:2303.15478v1`):
  * Section 2, Theorem 10 (lines 553–562).
  * Section 2, Example 5 (`p = 2`, `p = 3`, lines 577–587).
  * Section 2, Theorem 11 (lines 588–594).
  * Section 2, Theorem 12 (lines 598–606).

## Formalization Notes

* Section 2, Theorems 10–12 and Example 5 (`main.tex` lines 553–609): the source states
  `(a_n)_{n ≥ 0}` is an arbitrary sequence, presupposing convergence when substituting the Binet
  ratios into Equation (19). Without summability at those geometric ratios, the series can
  diverge (e.g., for `a n = (4 : ℝ) ^ n`, `k = 2`, `p = 2`, `m = 0`, the series in Theorem 10
  diverges: `not_summable_div_mul_lucas_sub_four_pow`), so the theorems take explicit summability
  hypotheses `haφ`, `haψ`.
* Section 2, Theorem 11 (`main.tex` lines 588–594): both displayed sums start at `n = 1` and claim
  `= 0`, whereas the parity generating identity Equation (19) starts at `n = 0`. Starting at
  `n = 0` yields `0` (`hasSum_div_lucas_pow_lucas_sub_zero`, `hasSum_div_lucas_pow_fib_sub_zero`),
  while starting at `n = 1` drops the `n = 0` term and evaluates to
  `-a 0 * ((Int.lucas (r - m) : ℝ) - ((Int.lucas r : ℝ) * (Int.lucas m : ℝ) +
  (Int.lucas (m + r) : ℝ))) = 2 * a 0 * (Int.lucas (m + r) : ℝ)` (and the `Int.fib` analogue
  `2 * a 0 * (Int.fib (m + r) : ℝ)`), which is nonzero whenever `a 0 ≠ 0` (and for `Int.fib`,
  `m + r ≠ 0`) — e.g., at `k = 2, m = 2, r = 0, a = Pi.single 0 1`, the sums equal `6 ≠ 0` and
  `2 ≠ 0` (`tsum_succ_div_lucas_pow_lucas_sub_ne_zero`,
  `tsum_succ_div_lucas_pow_fib_sub_ne_zero`).
* Section 2, Theorem 12 (`main.tex` lines 598–606): grouping pairs `(2n - 1, 2n)` for `n ≥ 1` omits
  the `n = 0` term of Equation (19) (where `2 * 0 = 0` contributes `a 0 * F_{r+m}` resp.
  `a 0 * L_{r+m}`). Consequently, the `n ≥ 1` series evaluate to `-a 0 * (Int.fib (r + m) : ℝ)` and
  `-a 0 * (Int.lucas (r + m) : ℝ)` (`hasSum_odd_fib_parity_fib`, `hasSum_odd_fib_parity_lucas`),
  vanishing iff `a 0 * F_{r+m} = 0` (resp. `a 0 = 0` since `L_j ≠ 0`); at
  `k = 2, m = 1, r = 0, a = Pi.single 0 1`, both sums equal `-1 ≠ 0`
  (`tsum_odd_fib_parity_fib_ne_zero`, `tsum_odd_fib_parity_lucas_ne_zero`).
-/

public section

open PaperLib
open scoped goldenRatio

namespace Papers.arxiv_2303_15478

/-! ### Helper identities for parity generating specialization and Binet powers -/

private theorem hasSum_parity_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {z : ℝ}
    (hz : |z| < 1) {a : ℕ → ℝ} (ha : Summable (fun n : ℕ ↦ a n * (z ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ ((1 - z) - (1 + z) * (-1 : ℝ) ^ n) * a (n / k) * z ^ n) 0 := by
  have hzn : ‖z‖ < 1 := by simpa [Real.norm_eq_abs] using hz
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by linarith [abs_lt.mp hz]
  have hzp1 : 1 + z ≠ 0 := fun h0 ↦ by
    have hzn1 : z = -1 := eq_neg_of_add_eq_zero_right h0
    simp [hzn1] at hz
  have hk1 : (-1 : ℝ) ^ k = 1 := hk_even.neg_one_pow
  have h1 := (hasSum_div_mul_pow (𝕜 := ℝ) hk_pos hzn ha.hasSum).mul_left (1 - z)
  have hr1 : (1 - z) * ((1 - z ^ k) / (1 - z) * ∑' n : ℕ, a n * (z ^ k) ^ n) =
      (1 - z ^ k) * ∑' n : ℕ, a n * (z ^ k) ^ n := by field_simp
  rw [hr1] at h1
  have hS' : HasSum (fun n : ℕ ↦ a n * ((-1 : ℝ) ^ k * z ^ k) ^ n)
      (∑' n : ℕ, a n * (z ^ k) ^ n) := by
    simpa only [hk1, one_mul] using ha.hasSum
  have h2 := (hasSum_div_mul_neg_one_pow_mul_pow (𝕜 := ℝ) hk_pos hzn hS').mul_left (1 + z)
  have hr2 : (1 + z) * ((1 + (-1 : ℝ) ^ (k + 1) * z ^ k) / (1 + z) *
      ∑' n : ℕ, a n * (z ^ k) ^ n) = (1 - z ^ k) * ∑' n : ℕ, a n * (z ^ k) ^ n := by
    rw [pow_succ, hk1]
    field_simp
    ring
  rw [hr2] at h2
  simpa only [sub_self] using (h1.sub h2).congr_fun fun n ↦ by ring

private theorem hasSum_even_odd_pair {f : ℕ → ℝ} {S : ℝ} (h : HasSum f S) :
    HasSum (fun n : ℕ ↦ f (2 * n + 1) + f (2 * n + 2)) (S - f 0) := by
  have hshift : HasSum (fun j : ℕ ↦ f (j + 1)) (S - f 0) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr h
  have hinj1 : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by dsimp at hab; omega
  have hinj2 : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b hab ↦ by dsimp at hab; omega
  have hsumm : Summable (fun n : ℕ ↦ f (2 * n + 1) + f (2 * n + 2)) :=
    (hshift.summable.comp_injective hinj1).add (hshift.summable.comp_injective hinj2)
  refine hsumm.hasSum_iff_tendsto_nat.mpr ?_
  have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun n hn ↦ by omega⟩
  have htend := hshift.tendsto_sum_nat.comp h2N
  refine htend.congr fun N ↦ ?_
  dsimp [Function.comp_def]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-! ### Theorem 10 (lines 553–562) -/

private theorem hasSum_th10_phi_psi {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) (m : ℤ)
    {p : ℤ} (hp : 2 ≤ p) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / (p : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / (p : ℝ)) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ a (n / k) * (((p : ℝ) - φ) - ((p : ℝ) + φ) * (-1 : ℝ) ^ n) *
        (φ ^ (n + m) / (p : ℝ) ^ n)) 0 ∧
      HasSum (fun n : ℕ ↦ a (n / k) * (((p : ℝ) - ψ) - ((p : ℝ) + ψ) * (-1 : ℝ) ^ n) *
        (ψ ^ (n + m) / (p : ℝ) ^ n)) 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hφ_lt : |φ / (p : ℝ)| < 1 := by
    rw [abs_of_pos (div_pos Real.goldenRatio_pos hp_pos), div_lt_one hp_pos]
    linarith [Real.goldenRatio_lt_two]
  have hψ_lt : |ψ / (p : ℝ)| < 1 := by
    rw [abs_div, abs_of_pos hp_pos, div_lt_one hp_pos]
    have hψ_abs : |ψ| < 1 := by
      rw [abs_lt]
      exact ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩
    linarith
  have hφ0 := (hasSum_parity_zero hk_pos hk_even hφ_lt haφ).mul_left ((p : ℝ) * φ ^ m)
  have hψ0 := (hasSum_parity_zero hk_pos hk_even hψ_lt haψ).mul_left ((p : ℝ) * ψ ^ m)
  rw [mul_zero] at hφ0 hψ0
  refine ⟨hφ0.congr_fun fun n ↦ ?_, hψ0.congr_fun fun n ↦ ?_⟩
  · have hpow : φ ^ ((n : ℤ) + m) = φ ^ m * φ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast]
    have hdiv : (φ / (p : ℝ)) ^ n = φ ^ n / (p : ℝ) ^ n := div_pow φ (p : ℝ) n
    have hp_mul : (p : ℝ) * (1 - φ / (p : ℝ)) = (p : ℝ) - φ := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne']
    have hp_mul2 : (p : ℝ) * (1 + φ / (p : ℝ)) = (p : ℝ) + φ := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hp_pos.ne']
    rw [hpow, hdiv]
    symm
    calc
      (p : ℝ) * φ ^ m * ((1 - φ / (p : ℝ) - (1 + φ / (p : ℝ)) * (-1 : ℝ) ^ n) *
          a (n / k) * (φ ^ n / (p : ℝ) ^ n))
        = a (n / k) *
            ((p : ℝ) * (1 - φ / (p : ℝ)) -
              (p : ℝ) * (1 + φ / (p : ℝ)) * (-1 : ℝ) ^ n) *
            (φ ^ m * φ ^ n / (p : ℝ) ^ n) := by ring
      _ = a (n / k) * ((p : ℝ) - φ - ((p : ℝ) + φ) * (-1 : ℝ) ^ n) *
            (φ ^ m * φ ^ n / (p : ℝ) ^ n) := by rw [hp_mul, hp_mul2]
  · have hpow : ψ ^ ((n : ℤ) + m) = ψ ^ m * ψ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenConj_ne_zero, zpow_natCast]
    have hdiv : (ψ / (p : ℝ)) ^ n = ψ ^ n / (p : ℝ) ^ n := div_pow ψ (p : ℝ) n
    have hp_mul : (p : ℝ) * (1 - ψ / (p : ℝ)) = (p : ℝ) - ψ := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne']
    have hp_mul2 : (p : ℝ) * (1 + ψ / (p : ℝ)) = (p : ℝ) + ψ := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hp_pos.ne']
    rw [hpow, hdiv]
    symm
    calc
      (p : ℝ) * ψ ^ m * ((1 - ψ / (p : ℝ) - (1 + ψ / (p : ℝ)) * (-1 : ℝ) ^ n) *
          a (n / k) * (ψ ^ n / (p : ℝ) ^ n))
        = a (n / k) *
            ((p : ℝ) * (1 - ψ / (p : ℝ)) -
              (p : ℝ) * (1 + ψ / (p : ℝ)) * (-1 : ℝ) ^ n) *
            (ψ ^ m * ψ ^ n / (p : ℝ) ^ n) := by ring
      _ = a (n / k) * ((p : ℝ) - ψ - ((p : ℝ) + ψ) * (-1 : ℝ) ^ n) *
            (ψ ^ m * ψ ^ n / (p : ℝ) ^ n) := by rw [hp_mul, hp_mul2]

/-- Even-divisor Lucas parity difference identity (`HasSum` form): for `1 ≤ k`, `Even k`, `m : ℤ`,
`2 ≤ p`, and `a` summable against `((φ / p)^k)^n` and `((ψ / p)^k)^n`, the difference series
`a_{⌊n/k⌋} ((p L_{n+m} - L_{n+m+1})/p^n - (-1)^n (p L_{n+m} + L_{n+m+1})/p^n)` has sum `0`. -/
theorem hasSum_div_mul_sub_add_lucas_div_pow {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (m : ℤ) {p : ℤ} (hp : 2 ≤ p) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / (p : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / (p : ℝ)) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a (n / k) * (((p : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) -
        (Int.lucas ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n)) -
        ((-1 : ℝ) ^ n * a (n / k) * (((p : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) +
          (Int.lucas ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n))) 0 := by
  obtain ⟨hφ, hψ⟩ := hasSum_th10_phi_psi hk_pos hk_even m hp haφ haψ
  have h := hφ.add hψ
  rw [add_zero] at h
  refine h.congr_fun fun n ↦ ?_
  have h1 : φ ^ ((n : ℤ) + m + 1) = φ ^ ((n : ℤ) + m) * φ := by
    rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one]
  have h2 : ψ ^ ((n : ℤ) + m + 1) = ψ ^ ((n : ℤ) + m) * ψ := by
    rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one]
  rw [Real.coe_intLucas_eq ((n : ℤ) + m), Real.coe_intLucas_eq ((n : ℤ) + m + 1), h1, h2]
  ring

/-- Even-divisor Lucas parity identity (`tsum` form) for `2 ≤ p`. -/
theorem tsum_div_mul_lucas_sub_eq {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) (m : ℤ)
    {p : ℤ} (hp : 2 ≤ p) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / (p : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / (p : ℝ)) ^ k) ^ n)) :
    (∑' n : ℕ, a (n / k) * (((p : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) -
        (Int.lucas ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * a (n / k) * (((p : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) +
        (Int.lucas ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hφ_lt : |φ / (p : ℝ)| < 1 := by
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [abs_of_pos (div_pos Real.goldenRatio_pos hp_pos), div_lt_one hp_pos]
    linarith [Real.goldenRatio_lt_two]
  have hψ_lt : |ψ / (p : ℝ)| < 1 := by
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [abs_div, abs_of_pos hp_pos, div_lt_one hp_pos]
    have hψ_abs : |ψ| < 1 := by
      rw [abs_lt]
      exact ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩
    linarith
  have hsφ : Summable (fun n : ℕ ↦ a (n / k) * (φ / (p : ℝ)) ^ n) :=
    (summable_div_mul_pow_iff hk_pos (by rw [Real.norm_eq_abs]; exact hφ_lt) a).mpr haφ
  have hsψ : Summable (fun n : ℕ ↦ a (n / k) * (ψ / (p : ℝ)) ^ n) :=
    (summable_div_mul_pow_iff hk_pos (by rw [Real.norm_eq_abs]; exact hψ_lt) a).mpr haψ
  have hsφ' : Summable (fun n : ℕ ↦ a (n / k) * (-(φ / (p : ℝ))) ^ n) := by
    have hneg : |-(φ / (p : ℝ))| < 1 := by rw [abs_neg]; exact hφ_lt
    have hk1 : (-1 : ℝ) ^ k = 1 := hk_even.neg_one_pow
    have haφ' : Summable (fun n : ℕ ↦ a n * ((-(φ / (p : ℝ))) ^ k) ^ n) := by
      simpa only [neg_eq_neg_one_mul (φ / (p : ℝ)), mul_pow, hk1, one_mul] using haφ
    exact (summable_div_mul_pow_iff hk_pos (by rw [Real.norm_eq_abs]; exact hneg) a).mpr haφ'
  have hsψ' : Summable (fun n : ℕ ↦ a (n / k) * (-(ψ / (p : ℝ))) ^ n) := by
    have hneg : |-(ψ / (p : ℝ))| < 1 := by rw [abs_neg]; exact hψ_lt
    have hk1 : (-1 : ℝ) ^ k = 1 := hk_even.neg_one_pow
    have haψ' : Summable (fun n : ℕ ↦ a n * ((-(ψ / (p : ℝ))) ^ k) ^ n) := by
      simpa only [neg_eq_neg_one_mul (ψ / (p : ℝ)), mul_pow, hk1, one_mul] using haψ
    exact (summable_div_mul_pow_iff hk_pos (by rw [Real.norm_eq_abs]; exact hneg) a).mpr haψ'
  have hL : Summable (fun n : ℕ ↦ a (n / k) * (((p : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) -
      (Int.lucas ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n)) := by
    have hcomb := (hsφ.mul_left (((p : ℝ) - φ) * φ ^ m)).add
      (hsψ.mul_left (((p : ℝ) - ψ) * ψ ^ m))
    refine hcomb.congr fun n ↦ ?_
    have h1 : φ ^ ((n : ℤ) + m) = φ ^ m * φ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast]
    have h2 : ψ ^ ((n : ℤ) + m) = ψ ^ m * ψ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenConj_ne_zero, zpow_natCast]
    have h1' : φ ^ ((n : ℤ) + m + 1) = φ ^ m * φ ^ n * φ := by
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, h1]
    have h2' : ψ ^ ((n : ℤ) + m + 1) = ψ ^ m * ψ ^ n * ψ := by
      rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one, h2]
    have hdiv1 : (φ / (p : ℝ)) ^ n = φ ^ n / (p : ℝ) ^ n := div_pow φ (p : ℝ) n
    have hdiv2 : (ψ / (p : ℝ)) ^ n = ψ ^ n / (p : ℝ) ^ n := div_pow ψ (p : ℝ) n
    rw [Real.coe_intLucas_eq ((n : ℤ) + m), Real.coe_intLucas_eq ((n : ℤ) + m + 1),
      h1, h2, h1', h2', hdiv1, hdiv2]
    ring
  have hR : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * a (n / k) *
      (((p : ℝ) * (Int.lucas ((n : ℤ) + m) : ℝ) +
        (Int.lucas ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n)) := by
    have hcomb := (hsφ'.mul_left (((p : ℝ) + φ) * φ ^ m)).add
      (hsψ'.mul_left (((p : ℝ) + ψ) * ψ ^ m))
    refine hcomb.congr fun n ↦ ?_
    have h1 : φ ^ ((n : ℤ) + m) = φ ^ m * φ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast]
    have h2 : ψ ^ ((n : ℤ) + m) = ψ ^ m * ψ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenConj_ne_zero, zpow_natCast]
    have h1' : φ ^ ((n : ℤ) + m + 1) = φ ^ m * φ ^ n * φ := by
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, h1]
    have h2' : ψ ^ ((n : ℤ) + m + 1) = ψ ^ m * ψ ^ n * ψ := by
      rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one, h2]
    have hneg1 : (-(φ / (p : ℝ))) ^ n = (-1 : ℝ) ^ n * (φ ^ n / (p : ℝ) ^ n) := by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow]
    have hneg2 : (-(ψ / (p : ℝ))) ^ n = (-1 : ℝ) ^ n * (ψ ^ n / (p : ℝ) ^ n) := by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow]
    rw [Real.coe_intLucas_eq ((n : ℤ) + m), Real.coe_intLucas_eq ((n : ℤ) + m + 1),
      h1, h2, h1', h2', hneg1, hneg2]
    ring
  have hsub := (hL.hasSum.sub hR.hasSum).tsum_eq
  rw [(hasSum_div_mul_sub_add_lucas_div_pow hk_pos hk_even m hp haφ haψ).tsum_eq] at hsub
  exact sub_eq_zero.mp hsub.symm

/-- Even-divisor Fibonacci parity difference identity (`HasSum` form): for `1 ≤ k`, `Even k`,
`m : ℤ`, `2 ≤ p`, and `a` summable against `((φ / p)^k)^n` and `((ψ / p)^k)^n`, the difference
series `a_{⌊n/k⌋} ((p F_{n+m} - F_{n+m+1})/p^n - (-1)^n (p F_{n+m} + F_{n+m+1})/p^n)` has sum
`0`. -/
theorem hasSum_div_mul_sub_add_fib_div_pow {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (m : ℤ) {p : ℤ} (hp : 2 ≤ p) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / (p : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / (p : ℝ)) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a (n / k) * (((p : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) -
        (Int.fib ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n)) -
        ((-1 : ℝ) ^ n * a (n / k) * (((p : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) +
          (Int.fib ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n))) 0 := by
  obtain ⟨hφ, hψ⟩ := hasSum_th10_phi_psi hk_pos hk_even m hp haφ haψ
  have h := (hφ.sub hψ).mul_left (1 / √5)
  rw [sub_self, mul_zero] at h
  refine h.congr_fun fun n ↦ ?_
  have h1 : φ ^ ((n : ℤ) + m + 1) = φ ^ ((n : ℤ) + m) * φ := by
    rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one]
  have h2 : ψ ^ ((n : ℤ) + m + 1) = ψ ^ ((n : ℤ) + m) * ψ := by
    rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one]
  rw [Real.coe_intFib_eq ((n : ℤ) + m), Real.coe_intFib_eq ((n : ℤ) + m + 1), h1, h2]
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Even-divisor Fibonacci parity identity (`tsum` form) for `2 ≤ p`. -/
theorem tsum_div_mul_fib_sub_eq {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) (m : ℤ)
    {p : ℤ} (hp : 2 ≤ p) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / (p : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / (p : ℝ)) ^ k) ^ n)) :
    (∑' n : ℕ, a (n / k) * (((p : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) -
        (Int.fib ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * a (n / k) * (((p : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) +
        (Int.fib ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hφ_lt : |φ / (p : ℝ)| < 1 := by
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [abs_of_pos (div_pos Real.goldenRatio_pos hp_pos), div_lt_one hp_pos]
    linarith [Real.goldenRatio_lt_two]
  have hψ_lt : |ψ / (p : ℝ)| < 1 := by
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [abs_div, abs_of_pos hp_pos, div_lt_one hp_pos]
    have hψ_abs : |ψ| < 1 := by
      rw [abs_lt]
      exact ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩
    linarith
  have hsφ : Summable (fun n : ℕ ↦ a (n / k) * (φ / (p : ℝ)) ^ n) :=
    (summable_div_mul_pow_iff hk_pos (by rw [Real.norm_eq_abs]; exact hφ_lt) a).mpr haφ
  have hsψ : Summable (fun n : ℕ ↦ a (n / k) * (ψ / (p : ℝ)) ^ n) :=
    (summable_div_mul_pow_iff hk_pos (by rw [Real.norm_eq_abs]; exact hψ_lt) a).mpr haψ
  have hsφ' : Summable (fun n : ℕ ↦ a (n / k) * (-(φ / (p : ℝ))) ^ n) := by
    have hneg : |-(φ / (p : ℝ))| < 1 := by rw [abs_neg]; exact hφ_lt
    have hk1 : (-1 : ℝ) ^ k = 1 := hk_even.neg_one_pow
    have haφ' : Summable (fun n : ℕ ↦ a n * ((-(φ / (p : ℝ))) ^ k) ^ n) := by
      simpa only [neg_eq_neg_one_mul (φ / (p : ℝ)), mul_pow, hk1, one_mul] using haφ
    exact (summable_div_mul_pow_iff hk_pos (by rw [Real.norm_eq_abs]; exact hneg) a).mpr haφ'
  have hsψ' : Summable (fun n : ℕ ↦ a (n / k) * (-(ψ / (p : ℝ))) ^ n) := by
    have hneg : |-(ψ / (p : ℝ))| < 1 := by rw [abs_neg]; exact hψ_lt
    have hk1 : (-1 : ℝ) ^ k = 1 := hk_even.neg_one_pow
    have haψ' : Summable (fun n : ℕ ↦ a n * ((-(ψ / (p : ℝ))) ^ k) ^ n) := by
      simpa only [neg_eq_neg_one_mul (ψ / (p : ℝ)), mul_pow, hk1, one_mul] using haψ
    exact (summable_div_mul_pow_iff hk_pos (by rw [Real.norm_eq_abs]; exact hneg) a).mpr haψ'
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have hL : Summable (fun n : ℕ ↦ a (n / k) * (((p : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) -
      (Int.fib ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n)) := by
    have hcomb := (hsφ.mul_left (((p : ℝ) - φ) * φ ^ m / √5)).sub
      (hsψ.mul_left (((p : ℝ) - ψ) * ψ ^ m / √5))
    refine hcomb.congr fun n ↦ ?_
    have h1 : φ ^ ((n : ℤ) + m) = φ ^ m * φ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast]
    have h2 : ψ ^ ((n : ℤ) + m) = ψ ^ m * ψ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenConj_ne_zero, zpow_natCast]
    have h1' : φ ^ ((n : ℤ) + m + 1) = φ ^ m * φ ^ n * φ := by
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, h1]
    have h2' : ψ ^ ((n : ℤ) + m + 1) = ψ ^ m * ψ ^ n * ψ := by
      rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one, h2]
    have hdiv1 : (φ / (p : ℝ)) ^ n = φ ^ n / (p : ℝ) ^ n := div_pow φ (p : ℝ) n
    have hdiv2 : (ψ / (p : ℝ)) ^ n = ψ ^ n / (p : ℝ) ^ n := div_pow ψ (p : ℝ) n
    rw [Real.coe_intFib_eq ((n : ℤ) + m), Real.coe_intFib_eq ((n : ℤ) + m + 1),
      h1, h2, h1', h2', hdiv1, hdiv2]
    field_simp
    ring
  have hR : Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n * a (n / k) *
      (((p : ℝ) * (Int.fib ((n : ℤ) + m) : ℝ) +
        (Int.fib ((n : ℤ) + m + 1) : ℝ)) / (p : ℝ) ^ n)) := by
    have hcomb := (hsφ'.mul_left (((p : ℝ) + φ) * φ ^ m / √5)).sub
      (hsψ'.mul_left (((p : ℝ) + ψ) * ψ ^ m / √5))
    refine hcomb.congr fun n ↦ ?_
    have h1 : φ ^ ((n : ℤ) + m) = φ ^ m * φ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast]
    have h2 : ψ ^ ((n : ℤ) + m) = ψ ^ m * ψ ^ n := by
      rw [add_comm, zpow_add₀ Real.goldenConj_ne_zero, zpow_natCast]
    have h1' : φ ^ ((n : ℤ) + m + 1) = φ ^ m * φ ^ n * φ := by
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_one, h1]
    have h2' : ψ ^ ((n : ℤ) + m + 1) = ψ ^ m * ψ ^ n * ψ := by
      rw [zpow_add₀ Real.goldenConj_ne_zero, zpow_one, h2]
    have hneg1 : (-(φ / (p : ℝ))) ^ n = (-1 : ℝ) ^ n * (φ ^ n / (p : ℝ) ^ n) := by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow]
    have hneg2 : (-(ψ / (p : ℝ))) ^ n = (-1 : ℝ) ^ n * (ψ ^ n / (p : ℝ) ^ n) := by
      rw [neg_eq_neg_one_mul, mul_pow, div_pow]
    rw [Real.coe_intFib_eq ((n : ℤ) + m), Real.coe_intFib_eq ((n : ℤ) + m + 1),
      h1, h2, h1', h2', hneg1, hneg2]
    field_simp
    ring
  have hsub := (hL.hasSum.sub hR.hasSum).tsum_eq
  rw [(hasSum_div_mul_sub_add_fib_div_pow hk_pos hk_even m hp haφ haψ).tsum_eq] at hsub
  exact sub_eq_zero.mp hsub.symm

private theorem int_lucas_sub_two_eq (j : ℤ) :
    2 * Int.lucas j - Int.lucas (j + 1) = Int.lucas (j - 2) := by
  have h1 := Int.lucas_add_two (j - 2)
  have h2 := Int.lucas_add_two (j - 1)
  have hj1 : j - 2 + 2 = j := by omega
  have hj2 : j - 2 + 1 = j - 1 := by omega
  have hj3 : j - 1 + 2 = j + 1 := by omega
  have hj4 : j - 1 + 1 = j := by omega
  rw [hj1, hj2] at h1
  rw [hj3, hj4] at h2
  omega

/-- Divergence witness for Theorem 10 without the summability hypotheses: for `k = 2`, `p = 2`,
`m = 0`, and `a n = 4 ^ n`, the series `n ↦ a (n / 2) * ((2 L_n - L_{n+1}) / 2^n)` is not
summable because its `n = 2(q + 1)` subsequence equals `L_{2q} ≥ 1`. -/
theorem not_summable_div_mul_lucas_sub_four_pow :
    ¬ Summable (fun n : ℕ ↦ ((4 : ℝ) ^ (n / 2)) * (((2 : ℝ) * (Int.lucas (n : ℤ) : ℝ) -
        (Int.lucas ((n : ℤ) + 1) : ℝ)) / (2 : ℝ) ^ n)) := by
  intro hs
  have h2N : Filter.Tendsto (fun q : ℕ ↦ 2 * (q + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun q hq ↦ by omega⟩
  have h0 := hs.tendsto_atTop_zero.comp h2N
  have hge : ∀ q : ℕ, (1 : ℝ) ≤ ((4 : ℝ) ^ ((2 * (q + 1)) / 2)) *
      (((2 : ℝ) * (Int.lucas ((2 * (q + 1) : ℕ) : ℤ) : ℝ) -
        (Int.lucas (((2 * (q + 1) : ℕ) : ℤ) + 1) : ℝ)) / (2 : ℝ) ^ (2 * (q + 1))) := by
    intro q
    have hdiv : (2 * (q + 1)) / 2 = q + 1 := by omega
    have hpow : (4 : ℝ) ^ (q + 1) = (2 : ℝ) ^ (2 * (q + 1)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hl : (2 : ℝ) * (Int.lucas ((2 * (q + 1) : ℕ) : ℤ) : ℝ) -
        (Int.lucas (((2 * (q + 1) : ℕ) : ℤ) + 1) : ℝ) =
        (Int.lucas (((2 * (q + 1) : ℕ) : ℤ) - 2) : ℝ) := by
      exact_mod_cast int_lucas_sub_two_eq ((2 * (q + 1) : ℕ) : ℤ)
    have hsub : ((2 * (q + 1) : ℕ) : ℤ) - 2 = 2 * (q : ℤ) := by omega
    rw [hdiv, hpow, mul_div_assoc', mul_div_cancel_left₀ _ (by positivity), hl, hsub]
    have hpos : (1 : ℤ) ≤ Int.lucas (2 * (q : ℤ)) :=
      Int.add_one_le_of_lt (intLucas_pos_of_even ⟨(q : ℤ), by ring⟩)
    exact_mod_cast hpos
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds h0 hge
  linarith

/-! ### Example 5 following Theorem 10 (`p = 2` and `p = 3`, lines 577–587) -/

private theorem int_two_mul_lucas_add (j : ℤ) :
    2 * Int.lucas j + Int.lucas (j + 1) = 5 * Int.fib (j + 1) := by
  have h := five_mul_fib_eq_lucas_sub_one_add_lucas_add_one (j + 1)
  have hj : j + 1 - 1 = j := by omega
  have hj2 : j + 1 + 1 = j + 2 := by omega
  have hadd := Int.lucas_add_two j
  rw [hj, hj2] at h
  omega

private theorem int_fib_sub_two_eq (j : ℤ) :
    2 * Int.fib j - Int.fib (j + 1) = Int.fib (j - 2) := by
  have h1 := Int.fib_add_two (j - 2)
  have h2 := Int.fib_add_two (j - 1)
  have hj1 : j - 2 + 2 = j := by omega
  have hj2 : j - 2 + 1 = j - 1 := by omega
  have hj3 : j - 1 + 2 = j + 1 := by omega
  have hj4 : j - 1 + 1 = j := by omega
  rw [hj1, hj2] at h1
  rw [hj3, hj4] at h2
  omega

private theorem int_two_mul_fib_add (j : ℤ) :
    2 * Int.fib j + Int.fib (j + 1) = Int.lucas (j + 1) := by
  have h := Int.lucas_eq_fib_sub_one_add_fib_add_one (j + 1)
  have hj : j + 1 - 1 = j := by omega
  have hj2 : j + 1 + 1 = j + 2 := by omega
  have hadd := Int.fib_add_two j
  rw [hj, hj2] at h
  omega

private theorem int_three_mul_fib_sub (j : ℤ) :
    3 * Int.fib j - Int.fib (j + 1) = Int.lucas (j - 1) := by
  have h := Int.lucas_eq_fib_sub_one_add_fib_add_one (j - 1)
  have h1 := Int.fib_add_two (j - 2)
  have h2 := Int.fib_add_two (j - 1)
  have hj0 : j - 1 - 1 = j - 2 := by omega
  have hj1 : j - 1 + 1 = j := by omega
  have hj2 : j - 2 + 2 = j := by omega
  have hj3 : j - 2 + 1 = j - 1 := by omega
  have hj4 : j - 1 + 2 = j + 1 := by omega
  rw [hj0, hj1] at h
  rw [hj2, hj3] at h1
  rw [hj4, hj1] at h2
  omega

private theorem int_three_mul_fib_add (j : ℤ) :
    3 * Int.fib j + Int.fib (j + 1) = Int.fib j + Int.lucas (j + 1) := by
  have h := int_two_mul_fib_add j
  omega

private theorem int_three_mul_lucas_sub (j : ℤ) :
    3 * Int.lucas j - Int.lucas (j + 1) = 5 * Int.fib (j - 1) := by
  have h := five_mul_fib_eq_lucas_sub_one_add_lucas_add_one (j - 1)
  have h1 := Int.lucas_add_two (j - 2)
  have h2 := Int.lucas_add_two (j - 1)
  have hj0 : j - 1 - 1 = j - 2 := by omega
  have hj1 : j - 1 + 1 = j := by omega
  have hj2 : j - 2 + 2 = j := by omega
  have hj3 : j - 2 + 1 = j - 1 := by omega
  have hj4 : j - 1 + 2 = j + 1 := by omega
  rw [hj0, hj1] at h
  rw [hj2, hj3] at h1
  rw [hj4, hj1] at h2
  omega

private theorem int_three_mul_lucas_add (j : ℤ) :
    3 * Int.lucas j + Int.lucas (j + 1) = Int.lucas j + 5 * Int.fib (j + 1) := by
  have h := int_two_mul_lucas_add j
  omega

/-- Even-divisor parity series at `p = 2` (`HasSum` form):
`∑_{n = 0}^∞ (a_{⌊n/k⌋} / 2^n) (L_{n + m - 2} - 5 (-1)^n F_{n + m + 1}) = 0`. -/
theorem hasSum_div_two_pow_lucas_sub_five_mul_fib {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (m : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / 2) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / 2) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ a (n / k) / (2 : ℝ) ^ n *
        ((Int.lucas ((n : ℤ) + m - 2) : ℝ) - 5 * (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + m + 1) : ℝ)))
      0 := by
  have h := hasSum_div_mul_sub_add_lucas_div_pow hk_pos hk_even m (p := 2) (by omega)
    (by simpa using haφ) (by simpa using haψ)
  refine h.congr_fun fun n ↦ ?_
  have hsub := congrArg (Int.cast (R := ℝ)) (int_lucas_sub_two_eq ((n : ℤ) + m))
  have hadd := congrArg (Int.cast (R := ℝ)) (int_two_mul_lucas_add ((n : ℤ) + m))
  push_cast at hsub hadd
  rw [← hsub, show (5 : ℝ) * (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + m + 1) : ℝ) =
    (-1 : ℝ) ^ n * (5 * (Int.fib ((n : ℤ) + m + 1) : ℝ)) by ring, ← hadd]
  have h2cast : ((2 : ℤ) : ℝ) = (2 : ℝ) := by norm_num
  rw [h2cast]
  ring

/-- Even-divisor Lucas-Fibonacci parity series at `p = 2` (`tsum` form). -/
theorem tsum_div_two_pow_lucas_sub_five_mul_fib {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (m : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / 2) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / 2) ^ k) ^ n)) :
    ∑' n : ℕ, a (n / k) / (2 : ℝ) ^ n *
        ((Int.lucas ((n : ℤ) + m - 2) : ℝ) - 5 * (-1 : ℝ) ^ n * (Int.fib ((n : ℤ) + m + 1) : ℝ)) =
      0 :=
  (hasSum_div_two_pow_lucas_sub_five_mul_fib hk_pos hk_even m haφ haψ).tsum_eq

/-- Even-divisor Fibonacci-Lucas parity series at `p = 2` (`HasSum` form):
`∑_{n = 0}^∞ (a_{⌊n/k⌋} / 2^n) (F_{n + m - 2} - (-1)^n L_{n + m + 1}) = 0`. -/
theorem hasSum_div_two_pow_fib_sub_lucas {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (m : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / 2) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / 2) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ a (n / k) / (2 : ℝ) ^ n *
        ((Int.fib ((n : ℤ) + m - 2) : ℝ) - (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + m + 1) : ℝ)))
      0 := by
  have h := hasSum_div_mul_sub_add_fib_div_pow hk_pos hk_even m (p := 2) (by omega)
    (by simpa using haφ) (by simpa using haψ)
  refine h.congr_fun fun n ↦ ?_
  have hsub := congrArg (Int.cast (R := ℝ)) (int_fib_sub_two_eq ((n : ℤ) + m))
  have hadd := congrArg (Int.cast (R := ℝ)) (int_two_mul_fib_add ((n : ℤ) + m))
  push_cast at hsub hadd
  rw [← hadd, ← hsub]
  have h2cast : ((2 : ℤ) : ℝ) = (2 : ℝ) := by norm_num
  rw [h2cast]
  ring

/-- Even-divisor Fibonacci-Lucas parity series at `p = 2` (`tsum` form). -/
theorem tsum_div_two_pow_fib_sub_lucas {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (m : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / 2) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / 2) ^ k) ^ n)) :
    ∑' n : ℕ, a (n / k) / (2 : ℝ) ^ n *
        ((Int.fib ((n : ℤ) + m - 2) : ℝ) - (-1 : ℝ) ^ n * (Int.lucas ((n : ℤ) + m + 1) : ℝ)) =
      0 :=
  (hasSum_div_two_pow_fib_sub_lucas hk_pos hk_even m haφ haψ).tsum_eq

/-- Even-divisor Lucas-Fibonacci parity series at `p = 3` (`HasSum` form):
`∑_{n = 0}^∞ (a_{⌊n/k⌋} / 3^n) (L_{n + m - 1} - (-1)^n (F_{n + m} + L_{n + m + 1})) = 0`. -/
theorem hasSum_div_three_pow_lucas_sub_fib_add_lucas {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (m : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / 3) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / 3) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ a (n / k) / (3 : ℝ) ^ n *
        ((Int.lucas ((n : ℤ) + m - 1) : ℝ) -
          (-1 : ℝ) ^ n * ((Int.fib ((n : ℤ) + m) : ℝ) + (Int.lucas ((n : ℤ) + m + 1) : ℝ))))
      0 := by
  have h := hasSum_div_mul_sub_add_fib_div_pow hk_pos hk_even m (p := 3) (by omega)
    (by simpa using haφ) (by simpa using haψ)
  refine h.congr_fun fun n ↦ ?_
  have hsub := congrArg (Int.cast (R := ℝ)) (int_three_mul_fib_sub ((n : ℤ) + m))
  have hadd := congrArg (Int.cast (R := ℝ)) (int_three_mul_fib_add ((n : ℤ) + m))
  push_cast at hsub hadd
  rw [← hadd, ← hsub]
  have h3cast : ((3 : ℤ) : ℝ) = (3 : ℝ) := by norm_num
  rw [h3cast]
  ring

/-- Even-divisor Lucas-Fibonacci parity series at `p = 3` (`tsum` form). -/
theorem tsum_div_three_pow_lucas_sub_fib_add_lucas {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    (m : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / 3) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / 3) ^ k) ^ n)) :
    ∑' n : ℕ, a (n / k) / (3 : ℝ) ^ n *
        ((Int.lucas ((n : ℤ) + m - 1) : ℝ) -
          (-1 : ℝ) ^ n * ((Int.fib ((n : ℤ) + m) : ℝ) + (Int.lucas ((n : ℤ) + m + 1) : ℝ))) =
      0 :=
  (hasSum_div_three_pow_lucas_sub_fib_add_lucas hk_pos hk_even m haφ haψ).tsum_eq

/-- Even-divisor Fibonacci-Lucas parity series at `p = 3` (`HasSum` form):
`∑_{n = 0}^∞ (a_{⌊n/k⌋} / 3^n) (5 F_{n + m - 1} - (-1)^n (L_{n + m} + 5 F_{n + m + 1})) = 0`. -/
theorem hasSum_div_three_pow_five_mul_fib_sub_lucas_add_five_mul_fib {k : ℕ} (hk_pos : 1 ≤ k)
    (hk_even : Even k) (m : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / 3) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / 3) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ a (n / k) / (3 : ℝ) ^ n *
        (5 * (Int.fib ((n : ℤ) + m - 1) : ℝ) -
          (-1 : ℝ) ^ n * ((Int.lucas ((n : ℤ) + m) : ℝ) +
            5 * (Int.fib ((n : ℤ) + m + 1) : ℝ)))) 0 := by
  have h := hasSum_div_mul_sub_add_lucas_div_pow hk_pos hk_even m (p := 3) (by omega)
    (by simpa using haφ) (by simpa using haψ)
  refine h.congr_fun fun n ↦ ?_
  have hsub := congrArg (Int.cast (R := ℝ)) (int_three_mul_lucas_sub ((n : ℤ) + m))
  have hadd := congrArg (Int.cast (R := ℝ)) (int_three_mul_lucas_add ((n : ℤ) + m))
  push_cast at hsub hadd
  rw [← hadd, ← hsub]
  have h3cast : ((3 : ℤ) : ℝ) = (3 : ℝ) := by norm_num
  rw [h3cast]
  ring

/-- Even-divisor Fibonacci-Lucas parity series at `p = 3` (`tsum` form). -/
theorem tsum_div_three_pow_five_mul_fib_sub_lucas_add_five_mul_fib {k : ℕ} (hk_pos : 1 ≤ k)
    (hk_even : Even k) (m : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ / 3) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ / 3) ^ k) ^ n)) :
    ∑' n : ℕ, a (n / k) / (3 : ℝ) ^ n *
        (5 * (Int.fib ((n : ℤ) + m - 1) : ℝ) -
          (-1 : ℝ) ^ n * ((Int.lucas ((n : ℤ) + m) : ℝ) +
            5 * (Int.fib ((n : ℤ) + m + 1) : ℝ))) = 0 :=
  (hasSum_div_three_pow_five_mul_fib_sub_lucas_add_five_mul_fib hk_pos hk_even m haφ haψ).tsum_eq

/-! ### Theorem 11 (even-step `L_m` denominators, lines 588–594) -/

private theorem hasSum_th11_phi_psi {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a (n / k) / (Int.lucas m : ℝ) ^ n) *
        (φ ^ (m * (n : ℤ) + r - m) -
          (-1 : ℝ) ^ n * (φ ^ (m * (n : ℤ) + r) * (Int.lucas m : ℝ) +
            φ ^ (m * ((n : ℤ) + 1) + r)))) 0 ∧
      HasSum (fun n : ℕ ↦ (a (n / k) / (Int.lucas m : ℝ) ^ n) *
          (ψ ^ (m * (n : ℤ) + r - m) -
            (-1 : ℝ) ^ n * (ψ ^ (m * (n : ℤ) + r) * (Int.lucas m : ℝ) +
              ψ ^ (m * ((n : ℤ) + 1) + r)))) 0 := by
  have hφ_lt := abs_goldenRatio_zpow_div_lucas_lt_one hm
  have hψ_lt := abs_goldenConj_zpow_div_lucas_lt_one hm
  have hLm_ne : (Int.lucas m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.lucas_ne_zero m)
  have hφ0 := (hasSum_parity_zero hk_pos hk_even hφ_lt haφ).mul_left ((Int.lucas m : ℝ) * φ ^ r)
  have hψ0 := (hasSum_parity_zero hk_pos hk_even hψ_lt haψ).mul_left ((Int.lucas m : ℝ) * ψ ^ r)
  rw [mul_zero] at hφ0 hψ0
  have hm_even_pow : (-1 : ℝ) ^ m = 1 := by rw [hm.neg_one_zpow]
  refine ⟨hφ0.congr_fun fun n ↦ ?_, hψ0.congr_fun fun n ↦ ?_⟩
  · have hpow_n : (φ ^ m / (Int.lucas m : ℝ)) ^ n = φ ^ (m * (n : ℤ)) / (Int.lucas m : ℝ) ^ n := by
      rw [div_pow, ← zpow_natCast (φ ^ m), ← zpow_mul]
    have h1 : φ ^ (m * (n : ℤ) + r - m) = (Int.lucas m : ℝ) * φ ^ r * φ ^ (m * (n : ℤ)) -
        φ ^ r * φ ^ (m * (n : ℤ)) * φ ^ m := by
      have hprod : φ ^ m * ψ ^ m = 1 := by
        rw [← mul_zpow, Real.goldenRatio_mul_goldenConj, hm_even_pow]
      have hsub : φ ^ (m * (n : ℤ) + r - m) = φ ^ r * φ ^ (m * (n : ℤ)) * φ ^ (-m) := by
        rw [← zpow_add₀ Real.goldenRatio_ne_zero, ← zpow_add₀ Real.goldenRatio_ne_zero]
        congr 1; ring
      have hnegm : φ ^ (-m) = ψ ^ m := by
        rw [zpow_neg]
        exact inv_eq_of_mul_eq_one_right hprod
      rw [hsub, hnegm, Real.coe_intLucas_eq m]
      ring
    have h2 : φ ^ (m * (n : ℤ) + r) * (Int.lucas m : ℝ) + φ ^ (m * ((n : ℤ) + 1) + r) =
        (Int.lucas m : ℝ) * φ ^ r * φ ^ (m * (n : ℤ)) +
          φ ^ r * φ ^ (m * (n : ℤ)) * φ ^ m := by
      have ha : φ ^ (m * (n : ℤ) + r) = φ ^ r * φ ^ (m * (n : ℤ)) := by
        rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
      have hb : φ ^ (m * ((n : ℤ) + 1) + r) = φ ^ r * φ ^ (m * (n : ℤ)) * φ ^ m := by
        rw [← zpow_add₀ Real.goldenRatio_ne_zero, ← zpow_add₀ Real.goldenRatio_ne_zero]
        congr 1; ring
      rw [ha, hb]; ring
    have hm1 : (Int.lucas m : ℝ) * (1 - φ ^ m / (Int.lucas m : ℝ)) =
        (Int.lucas m : ℝ) - φ ^ m := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hLm_ne]
    have hm2 : (Int.lucas m : ℝ) * (1 + φ ^ m / (Int.lucas m : ℝ)) =
        (Int.lucas m : ℝ) + φ ^ m := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hLm_ne]
    rw [hpow_n, h1, h2]
    symm
    calc
      (Int.lucas m : ℝ) * φ ^ r * ((1 - φ ^ m / (Int.lucas m : ℝ) -
          (1 + φ ^ m / (Int.lucas m : ℝ)) * (-1 : ℝ) ^ n) * a (n / k) *
          (φ ^ (m * (n : ℤ)) / (Int.lucas m : ℝ) ^ n))
        = (a (n / k) / (Int.lucas m : ℝ) ^ n) *
            (((Int.lucas m : ℝ) * (1 - φ ^ m / (Int.lucas m : ℝ)) -
              (Int.lucas m : ℝ) * (1 + φ ^ m / (Int.lucas m : ℝ)) * (-1 : ℝ) ^ n) *
              φ ^ r * φ ^ (m * (n : ℤ))) := by ring
      _ = (a (n / k) / (Int.lucas m : ℝ) ^ n) *
            (((Int.lucas m : ℝ) * φ ^ r * φ ^ (m * (n : ℤ)) -
              φ ^ r * φ ^ (m * (n : ℤ)) * φ ^ m) -
              (-1 : ℝ) ^ n * ((Int.lucas m : ℝ) * φ ^ r * φ ^ (m * (n : ℤ)) +
                φ ^ r * φ ^ (m * (n : ℤ)) * φ ^ m)) := by rw [hm1, hm2]; ring
  · have hpow_n : (ψ ^ m / (Int.lucas m : ℝ)) ^ n = ψ ^ (m * (n : ℤ)) / (Int.lucas m : ℝ) ^ n := by
      rw [div_pow, ← zpow_natCast (ψ ^ m), ← zpow_mul]
    have h1 : ψ ^ (m * (n : ℤ) + r - m) = (Int.lucas m : ℝ) * ψ ^ r * ψ ^ (m * (n : ℤ)) -
        ψ ^ r * ψ ^ (m * (n : ℤ)) * ψ ^ m := by
      have hprod : φ ^ m * ψ ^ m = 1 := by
        rw [← mul_zpow, Real.goldenRatio_mul_goldenConj, hm_even_pow]
      have hsub : ψ ^ (m * (n : ℤ) + r - m) = ψ ^ r * ψ ^ (m * (n : ℤ)) * ψ ^ (-m) := by
        rw [← zpow_add₀ Real.goldenConj_ne_zero, ← zpow_add₀ Real.goldenConj_ne_zero]
        congr 1; ring
      have hnegm : ψ ^ (-m) = φ ^ m := by
        rw [zpow_neg]
        exact inv_eq_of_mul_eq_one_left hprod
      rw [hsub, hnegm, Real.coe_intLucas_eq m]
      ring
    have h2 : ψ ^ (m * (n : ℤ) + r) * (Int.lucas m : ℝ) + ψ ^ (m * ((n : ℤ) + 1) + r) =
        (Int.lucas m : ℝ) * ψ ^ r * ψ ^ (m * (n : ℤ)) +
          ψ ^ r * ψ ^ (m * (n : ℤ)) * ψ ^ m := by
      have ha : ψ ^ (m * (n : ℤ) + r) = ψ ^ r * ψ ^ (m * (n : ℤ)) := by
        rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; ring
      have hb : ψ ^ (m * ((n : ℤ) + 1) + r) = ψ ^ r * ψ ^ (m * (n : ℤ)) * ψ ^ m := by
        rw [← zpow_add₀ Real.goldenConj_ne_zero, ← zpow_add₀ Real.goldenConj_ne_zero]
        congr 1; ring
      rw [ha, hb]; ring
    have hm1 : (Int.lucas m : ℝ) * (1 - ψ ^ m / (Int.lucas m : ℝ)) =
        (Int.lucas m : ℝ) - ψ ^ m := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hLm_ne]
    have hm2 : (Int.lucas m : ℝ) * (1 + ψ ^ m / (Int.lucas m : ℝ)) =
        (Int.lucas m : ℝ) + ψ ^ m := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hLm_ne]
    rw [hpow_n, h1, h2]
    symm
    calc
      (Int.lucas m : ℝ) * ψ ^ r * ((1 - ψ ^ m / (Int.lucas m : ℝ) -
          (1 + ψ ^ m / (Int.lucas m : ℝ)) * (-1 : ℝ) ^ n) * a (n / k) *
          (ψ ^ (m * (n : ℤ)) / (Int.lucas m : ℝ) ^ n))
        = (a (n / k) / (Int.lucas m : ℝ) ^ n) *
            (((Int.lucas m : ℝ) * (1 - ψ ^ m / (Int.lucas m : ℝ)) -
              (Int.lucas m : ℝ) * (1 + ψ ^ m / (Int.lucas m : ℝ)) * (-1 : ℝ) ^ n) *
              ψ ^ r * ψ ^ (m * (n : ℤ))) := by ring
      _ = (a (n / k) / (Int.lucas m : ℝ) ^ n) *
            (((Int.lucas m : ℝ) * ψ ^ r * ψ ^ (m * (n : ℤ)) -
              ψ ^ r * ψ ^ (m * (n : ℤ)) * ψ ^ m) -
              (-1 : ℝ) ^ n * ((Int.lucas m : ℝ) * ψ ^ r * ψ ^ (m * (n : ℤ)) +
                ψ ^ r * ψ ^ (m * (n : ℤ)) * ψ ^ m)) := by rw [hm1, hm2]; ring

/-- Even-step `L_m^n`-denominator Lucas parity series over `n ≥ 0` (`HasSum` form). -/
theorem hasSum_div_lucas_pow_lucas_sub_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    {m : ℤ} (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a (n / k) / (Int.lucas m : ℝ) ^ n) *
        ((Int.lucas (m * (n : ℤ) + r - m) : ℝ) -
          (-1 : ℝ) ^ n * ((Int.lucas (m * (n : ℤ) + r) : ℝ) * (Int.lucas m : ℝ) +
            (Int.lucas (m * ((n : ℤ) + 1) + r) : ℝ)))) 0 := by
  obtain ⟨hφ, hψ⟩ := hasSum_th11_phi_psi hk_pos hk_even hm r haφ haψ
  have h := hφ.add hψ
  rw [add_zero] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Real.coe_intLucas_eq (m * (n : ℤ) + r - m), Real.coe_intLucas_eq (m * (n : ℤ) + r),
    Real.coe_intLucas_eq (m * ((n : ℤ) + 1) + r)]
  ring

/-- Even-step `L_m^n`-denominator Lucas parity series over `n ≥ 0` (`tsum` form). -/
theorem tsum_div_lucas_pow_lucas_sub_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    {m : ℤ} (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    ∑' n : ℕ, (a (n / k) / (Int.lucas m : ℝ) ^ n) *
        ((Int.lucas (m * (n : ℤ) + r - m) : ℝ) -
          (-1 : ℝ) ^ n * ((Int.lucas (m * (n : ℤ) + r) : ℝ) * (Int.lucas m : ℝ) +
            (Int.lucas (m * ((n : ℤ) + 1) + r) : ℝ))) = 0 :=
  (hasSum_div_lucas_pow_lucas_sub_zero hk_pos hk_even hm r haφ haψ).tsum_eq

/-- Even-step `L_m^n`-denominator Fibonacci parity series over `n ≥ 0` (`HasSum` form). -/
theorem hasSum_div_lucas_pow_fib_sub_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    {m : ℤ} (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a (n / k) / (Int.lucas m : ℝ) ^ n) *
        ((Int.fib (m * (n : ℤ) + r - m) : ℝ) -
          (-1 : ℝ) ^ n * ((Int.fib (m * (n : ℤ) + r) : ℝ) * (Int.lucas m : ℝ) +
            (Int.fib (m * ((n : ℤ) + 1) + r) : ℝ)))) 0 := by
  obtain ⟨hφ, hψ⟩ := hasSum_th11_phi_psi hk_pos hk_even hm r haφ haψ
  have h := (hφ.sub hψ).mul_left (1 / √5)
  rw [sub_self, mul_zero] at h
  refine h.congr_fun fun n ↦ ?_
  rw [Real.coe_intFib_eq (m * (n : ℤ) + r - m), Real.coe_intFib_eq (m * (n : ℤ) + r),
    Real.coe_intFib_eq (m * ((n : ℤ) + 1) + r)]
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Even-step `L_m^n`-denominator Fibonacci parity series over `n ≥ 0` (`tsum` form). -/
theorem tsum_div_lucas_pow_fib_sub_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    {m : ℤ} (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    ∑' n : ℕ, (a (n / k) / (Int.lucas m : ℝ) ^ n) *
        ((Int.fib (m * (n : ℤ) + r - m) : ℝ) -
          (-1 : ℝ) ^ n * ((Int.fib (m * (n : ℤ) + r) : ℝ) * (Int.lucas m : ℝ) +
            (Int.fib (m * ((n : ℤ) + 1) + r) : ℝ))) = 0 :=
  (hasSum_div_lucas_pow_fib_sub_zero hk_pos hk_even hm r haφ haψ).tsum_eq

/-- Exact evaluation of the `n ≥ 1` (`n + 1`-shifted) Lucas series with `L_m^{n + 1}` denominator
(`HasSum` form): omitting `n = 0` leaves
`-a 0 * ((Int.lucas (r - m) : ℝ) - ((Int.lucas r : ℝ) * (Int.lucas m : ℝ) +
(Int.lucas (m + r) : ℝ)))`. -/
theorem hasSum_succ_div_lucas_pow_lucas_sub {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    {m : ℤ} (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a ((n + 1) / k) / (Int.lucas m : ℝ) ^ (n + 1)) *
        ((Int.lucas (m * ((n : ℤ) + 1) + r - m) : ℝ) -
          (-1 : ℝ) ^ (n + 1) * ((Int.lucas (m * ((n : ℤ) + 1) + r) : ℝ) * (Int.lucas m : ℝ) +
            (Int.lucas (m * (((n : ℤ) + 1) + 1) + r) : ℝ))))
      (-a 0 * ((Int.lucas (r - m) : ℝ) -
        ((Int.lucas r : ℝ) * (Int.lucas m : ℝ) + (Int.lucas (m + r) : ℝ)))) := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (hasSum_div_lucas_pow_lucas_sub_zero hk_pos hk_even hm r haφ haψ)
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, zero_sub, pow_zero,
    div_one, Nat.zero_div, one_mul, mul_one] at h
  refine (h.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds (by ring))
  push_cast
  rfl

/-- Exact `tsum` evaluation of the `n ≥ 1` Lucas series with `L_m^{n + 1}` denominator. -/
theorem tsum_succ_div_lucas_pow_lucas_sub {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    {m : ℤ} (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    ∑' n : ℕ, (a ((n + 1) / k) / (Int.lucas m : ℝ) ^ (n + 1)) *
        ((Int.lucas (m * ((n : ℤ) + 1) + r - m) : ℝ) -
          (-1 : ℝ) ^ (n + 1) * ((Int.lucas (m * ((n : ℤ) + 1) + r) : ℝ) * (Int.lucas m : ℝ) +
            (Int.lucas (m * (((n : ℤ) + 1) + 1) + r) : ℝ))) =
      -a 0 * ((Int.lucas (r - m) : ℝ) -
        ((Int.lucas r : ℝ) * (Int.lucas m : ℝ) + (Int.lucas (m + r) : ℝ))) :=
  (hasSum_succ_div_lucas_pow_lucas_sub hk_pos hk_even hm r haφ haψ).tsum_eq

/-- Exact evaluation of the `n ≥ 1` (`n + 1`-shifted) Fibonacci series with `L_m^{n + 1}`
denominator (`HasSum` form): omitting `n = 0` leaves
`-a 0 * ((Int.fib (r - m) : ℝ) - ((Int.fib r : ℝ) * (Int.lucas m : ℝ) + (Int.fib (m + r) : ℝ)))`. -/
theorem hasSum_succ_div_lucas_pow_fib_sub {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    {m : ℤ} (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a ((n + 1) / k) / (Int.lucas m : ℝ) ^ (n + 1)) *
        ((Int.fib (m * ((n : ℤ) + 1) + r - m) : ℝ) -
          (-1 : ℝ) ^ (n + 1) * ((Int.fib (m * ((n : ℤ) + 1) + r) : ℝ) * (Int.lucas m : ℝ) +
            (Int.fib (m * (((n : ℤ) + 1) + 1) + r) : ℝ))))
      (-a 0 * ((Int.fib (r - m) : ℝ) -
        ((Int.fib r : ℝ) * (Int.lucas m : ℝ) + (Int.fib (m + r) : ℝ)))) := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (hasSum_div_lucas_pow_fib_sub_zero hk_pos hk_even hm r haφ haψ)
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, zero_sub, pow_zero,
    div_one, Nat.zero_div, one_mul, mul_one] at h
  refine (h.congr_fun fun n ↦ ?_).trans_eq (congrArg nhds (by ring))
  push_cast
  rfl

/-- Exact `tsum` evaluation of the `n ≥ 1` Fibonacci series with `L_m^{n + 1}` denominator. -/
theorem tsum_succ_div_lucas_pow_fib_sub {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k)
    {m : ℤ} (hm : Even m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (Int.lucas m : ℝ)) ^ k) ^ n)) :
    ∑' n : ℕ, (a ((n + 1) / k) / (Int.lucas m : ℝ) ^ (n + 1)) *
        ((Int.fib (m * ((n : ℤ) + 1) + r - m) : ℝ) -
          (-1 : ℝ) ^ (n + 1) * ((Int.fib (m * ((n : ℤ) + 1) + r) : ℝ) * (Int.lucas m : ℝ) +
            (Int.fib (m * (((n : ℤ) + 1) + 1) + r) : ℝ))) =
      -a 0 * ((Int.fib (r - m) : ℝ) -
        ((Int.fib r : ℝ) * (Int.lucas m : ℝ) + (Int.fib (m + r) : ℝ))) :=
  (hasSum_succ_div_lucas_pow_fib_sub hk_pos hk_even hm r haφ haψ).tsum_eq

private theorem summable_single_zero (c : ℝ) :
    Summable (fun n : ℕ ↦ (Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ) n : ℝ) * c ^ n) := by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
  have hn0 : n ≠ 0 := by simpa using hn
  simp [Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hn0 (1 : ℝ)]

/-- Counterexample for the `n ≥ 1` Lucas series with `L_m^{n + 1}` denominator at
`k = 2, m = 2, r = 0, a = Pi.single 0 1`: all standing hypotheses hold and the infinite sum equals
`6 ≠ 0`. -/
theorem tsum_succ_div_lucas_pow_lucas_sub_ne_zero :
    (∑' n : ℕ,
      ((Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ) ((n + 1) / 2) : ℝ) / (Int.lucas 2 : ℝ) ^ (n + 1)) *
        ((Int.lucas (2 * ((n : ℤ) + 1) + 0 - 2) : ℝ) -
          (-1 : ℝ) ^ (n + 1) * ((Int.lucas (2 * ((n : ℤ) + 1) + 0) : ℝ) * (Int.lucas 2 : ℝ) +
            (Int.lucas (2 * (((n : ℤ) + 1) + 1) + 0) : ℝ)))) ≠ 0 := by
  rw [tsum_succ_div_lucas_pow_lucas_sub (k := 2) (by omega) (by decide) (m := 2) (by decide) 0
    (a := Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ))
    (summable_single_zero _) (summable_single_zero _)]
  simp [Int.lucas_neg_two, Int.lucas_zero, Int.lucas_two]

/-- Counterexample for the `n ≥ 1` Fibonacci series with `L_m^{n + 1}` denominator at
`k = 2, m = 2, r = 0, a = Pi.single 0 1`: all standing hypotheses hold and the infinite sum equals
`2 ≠ 0`. -/
theorem tsum_succ_div_lucas_pow_fib_sub_ne_zero :
    (∑' n : ℕ,
      ((Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ) ((n + 1) / 2) : ℝ) / (Int.lucas 2 : ℝ) ^ (n + 1)) *
        ((Int.fib (2 * ((n : ℤ) + 1) + 0 - 2) : ℝ) -
          (-1 : ℝ) ^ (n + 1) * ((Int.fib (2 * ((n : ℤ) + 1) + 0) : ℝ) * (Int.lucas 2 : ℝ) +
            (Int.fib (2 * (((n : ℤ) + 1) + 1) + 0) : ℝ)))) ≠ 0 := by
  rw [tsum_succ_div_lucas_pow_fib_sub (k := 2) (by omega) (by decide) (m := 2) (by decide) 0
    (a := Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ))
    (summable_single_zero _) (summable_single_zero _)]
  simp [Int.fib_neg_two, Int.fib_zero, Int.fib_two, Int.lucas_two]

/-! ### Theorem 12 (odd-step `√5 F_m` denominators, lines 598–606) -/

private theorem hasSum_th12_phi_psi {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    HasSum (fun j : ℕ ↦ if Even j then
        a (j / k) * φ ^ (m * (j : ℤ) + r + m) / (5 ^ (j / 2) * (Int.fib m : ℝ) ^ j)
      else
        -a (j / k) * √5 * (Int.fib m : ℝ) *
          (φ ^ (m * ((j : ℤ) - 1) + r) + φ ^ (m * ((j : ℤ) + 1) + r)) /
            (5 ^ ((j + 1) / 2) * (Int.fib m : ℝ) ^ (j + 1))) 0 ∧
      HasSum (fun j : ℕ ↦ if Even j then
        a (j / k) * ψ ^ (m * (j : ℤ) + r + m) / (5 ^ (j / 2) * (Int.fib m : ℝ) ^ j)
      else
        a (j / k) * √5 * (Int.fib m : ℝ) *
          (ψ ^ (m * ((j : ℤ) - 1) + r) + ψ ^ (m * ((j : ℤ) + 1) + r)) /
            (5 ^ ((j + 1) / 2) * (Int.fib m : ℝ) ^ (j + 1))) 0 := by
  have hm_ne : m ≠ 0 := by rintro rfl; exact (Int.not_odd_zero hm).elim
  have hFm_ne : (Int.fib m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mt Int.fib_eq_zero.mp hm_ne)
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have h5sq : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hm_odd_pow : (-1 : ℝ) ^ m = -1 := hm.neg_one_zpow
  have hφ_lt := abs_goldenRatio_zpow_div_sqrt_five_mul_fib_lt_one hm
  have hψ_lt := abs_goldenConj_zpow_div_sqrt_five_mul_fib_lt_one hm
  have hφ0 := (hasSum_parity_zero hk_pos hk_even hφ_lt haφ).mul_left
    (-(φ ^ r * (√5 * (Int.fib m : ℝ)) / 2))
  have hψ0 := (hasSum_parity_zero hk_pos hk_even hψ_lt haψ).mul_left
    (-(ψ ^ r * (√5 * (Int.fib m : ℝ)) / 2))
  rw [mul_zero] at hφ0 hψ0
  refine ⟨hφ0.congr_fun fun j ↦ ?_, hψ0.congr_fun fun j ↦ ?_⟩
  · rcases j.even_or_odd' with ⟨n, rfl | rfl⟩
    · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
      have hneg1 : (-1 : ℝ) ^ (2 * n) = 1 := (even_two_mul n).neg_one_pow
      have hsqrt_pow : (√5 : ℝ) ^ (2 * n) = (5 : ℝ) ^ n := by rw [pow_mul, h5sq]
      have hpow_j : (φ ^ m / (√5 * (Int.fib m : ℝ))) ^ (2 * n) =
          φ ^ (m * ((2 * n : ℕ) : ℤ)) / (5 ^ n * (Int.fib m : ℝ) ^ (2 * n)) := by
        rw [div_pow, mul_pow, hsqrt_pow, ← zpow_natCast (φ ^ m), ← zpow_mul]
      have hnum : φ ^ r * φ ^ (m * ((2 * n : ℕ) : ℤ)) * φ ^ m =
          φ ^ (m * ((2 * n : ℕ) : ℤ) + r + m) := by
        rw [← zpow_add₀ Real.goldenRatio_ne_zero, ← zpow_add₀ Real.goldenRatio_ne_zero]
        congr 1; ring
      rw [hneg1, mul_one, hpow_j]
      have h1sub : 1 - φ ^ m / (√5 * (Int.fib m : ℝ)) - (1 + φ ^ m / (√5 * (Int.fib m : ℝ))) =
          -2 * (φ ^ m / (√5 * (Int.fib m : ℝ))) := by ring
      rw [h1sub]
      symm
      calc
        -(φ ^ r * (√5 * (Int.fib m : ℝ)) / 2) *
            (-2 * (φ ^ m / (√5 * (Int.fib m : ℝ))) * a (2 * n / k) *
              (φ ^ (m * ((2 * n : ℕ) : ℤ)) / (5 ^ n * (Int.fib m : ℝ) ^ (2 * n))))
          = a (2 * n / k) * (φ ^ r * φ ^ (m * ((2 * n : ℕ) : ℤ)) * φ ^ m) /
              (5 ^ n * (Int.fib m : ℝ) ^ (2 * n)) *
              ((√5 * (Int.fib m : ℝ)) / (√5 * (Int.fib m : ℝ))) := by ring
        _ = a (2 * n / k) * φ ^ (m * ((2 * n : ℕ) : ℤ) + r + m) /
              (5 ^ n * (Int.fib m : ℝ) ^ (2 * n)) := by
            rw [div_self (mul_ne_zero h5ne hFm_ne), mul_one, hnum]
    · have hnot : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
      simp only [hnot, ↓reduceIte]
      have hdiv2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
      have hneg1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
        rw [pow_succ, (even_two_mul n).neg_one_pow]; ring
      have hsqrt_pow : (√5 : ℝ) ^ (2 * n + 2) = (5 : ℝ) ^ (n + 1) := by
        rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, h5sq]
      have hpow_j : (φ ^ m / (√5 * (Int.fib m : ℝ))) ^ (2 * n + 1) =
          φ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) /
            ((√5 : ℝ) ^ (2 * n + 1) * (Int.fib m : ℝ) ^ (2 * n + 1)) := by
        rw [div_pow, mul_pow, ← zpow_natCast (φ ^ m), ← zpow_mul]
      have hF_rel : √5 * (Int.fib m : ℝ) * φ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) =
          φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1)) + φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) := by
        have hFm : √5 * (Int.fib m : ℝ) = φ ^ m - ψ ^ m := by
          rw [Real.coe_intFib_eq, mul_div_cancel₀ _ h5ne]
        have hprod : φ ^ m * ψ ^ m = -1 := by
          rw [← mul_zpow, Real.goldenRatio_mul_goldenConj, hm_odd_pow]
        have h1 : φ ^ m * φ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) =
            φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1)) := by
          rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
        have h2 : ψ ^ m * φ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) =
            -φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) := by
          have ha : φ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) =
              φ ^ m * φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) := by
            rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
          rw [ha, ← mul_assoc, mul_comm (ψ ^ m) (φ ^ m), hprod]; ring
        rw [hFm, sub_mul, h1, h2]; ring
      have hr1 : φ ^ r * φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1)) =
          φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1) + r) := by
        rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
      have hr2 : φ ^ r * φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) =
          φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1) + r) := by
        rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
      rw [hdiv2, hneg1, mul_neg_one, sub_neg_eq_add, show 2 * n + 1 + 1 = 2 * n + 2 from rfl]
      rw [hpow_j]
      have hfactor :
          (1 - φ ^ m / (√5 * (Int.fib m : ℝ)) + (1 + φ ^ m / (√5 * (Int.fib m : ℝ)))) = 2 := by
        ring
      rw [hfactor]
      have hnum : -(φ ^ r * (√5 * (Int.fib m : ℝ)) / 2) *
          (2 * a ((2 * n + 1) / k) *
            (φ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) /
              ((√5 : ℝ) ^ (2 * n + 1) * (Int.fib m : ℝ) ^ (2 * n + 1)))) =
          -a ((2 * n + 1) / k) * √5 * (Int.fib m : ℝ) *
            (φ ^ r * (√5 * (Int.fib m : ℝ) * φ ^ (m * ((2 * n + 1 : ℕ) : ℤ)))) /
            ((√5 : ℝ) ^ (2 * n + 2) * (Int.fib m : ℝ) ^ (2 * n + 2)) := by
        rw [pow_succ (√5 : ℝ) (2 * n + 1), pow_succ (Int.fib m : ℝ) (2 * n + 1)]
        field_simp [h5ne, hFm_ne]
      rw [hnum, hF_rel, mul_add, hsqrt_pow]
      have hadd1 :
          φ ^ r * (φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1)) +
            φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1))) =
          φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1) + r) +
            φ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1) + r) := by
        rw [mul_add, hr1, hr2]
      rw [hadd1]
      ring
  · rcases j.even_or_odd' with ⟨n, rfl | rfl⟩
    · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2)]
      have hneg1 : (-1 : ℝ) ^ (2 * n) = 1 := (even_two_mul n).neg_one_pow
      have hsqrt_pow : (√5 : ℝ) ^ (2 * n) = (5 : ℝ) ^ n := by rw [pow_mul, h5sq]
      have hpow_j : (ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ (2 * n) =
          ψ ^ (m * ((2 * n : ℕ) : ℤ)) / (5 ^ n * (Int.fib m : ℝ) ^ (2 * n)) := by
        rw [div_pow, mul_pow, hsqrt_pow, ← zpow_natCast (ψ ^ m), ← zpow_mul]
      have hnum : ψ ^ r * ψ ^ (m * ((2 * n : ℕ) : ℤ)) * ψ ^ m =
          ψ ^ (m * ((2 * n : ℕ) : ℤ) + r + m) := by
        rw [← zpow_add₀ Real.goldenConj_ne_zero, ← zpow_add₀ Real.goldenConj_ne_zero]
        congr 1; ring
      rw [hneg1, mul_one, hpow_j]
      have h1sub : 1 - ψ ^ m / (√5 * (Int.fib m : ℝ)) - (1 + ψ ^ m / (√5 * (Int.fib m : ℝ))) =
          -2 * (ψ ^ m / (√5 * (Int.fib m : ℝ))) := by ring
      rw [h1sub]
      symm
      calc
        -(ψ ^ r * (√5 * (Int.fib m : ℝ)) / 2) *
            (-2 * (ψ ^ m / (√5 * (Int.fib m : ℝ))) * a (2 * n / k) *
              (ψ ^ (m * ((2 * n : ℕ) : ℤ)) / (5 ^ n * (Int.fib m : ℝ) ^ (2 * n))))
          = a (2 * n / k) * (ψ ^ r * ψ ^ (m * ((2 * n : ℕ) : ℤ)) * ψ ^ m) /
              (5 ^ n * (Int.fib m : ℝ) ^ (2 * n)) *
              ((√5 * (Int.fib m : ℝ)) / (√5 * (Int.fib m : ℝ))) := by ring
        _ = a (2 * n / k) * ψ ^ (m * ((2 * n : ℕ) : ℤ) + r + m) /
              (5 ^ n * (Int.fib m : ℝ) ^ (2 * n)) := by
            rw [div_self (mul_ne_zero h5ne hFm_ne), mul_one, hnum]
    · have hnot : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
      simp only [hnot, ↓reduceIte]
      have hdiv2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
      have hneg1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
        rw [pow_succ, (even_two_mul n).neg_one_pow]; ring
      have hsqrt_pow : (√5 : ℝ) ^ (2 * n + 2) = (5 : ℝ) ^ (n + 1) := by
        rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul, h5sq]
      have hpow_j : (ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ (2 * n + 1) =
          ψ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) /
            ((√5 : ℝ) ^ (2 * n + 1) * (Int.fib m : ℝ) ^ (2 * n + 1)) := by
        rw [div_pow, mul_pow, ← zpow_natCast (ψ ^ m), ← zpow_mul]
      have hF_rel : √5 * (Int.fib m : ℝ) * ψ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) =
          -(ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) + ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1))) := by
        have hFm : √5 * (Int.fib m : ℝ) = φ ^ m - ψ ^ m := by
          rw [Real.coe_intFib_eq, mul_div_cancel₀ _ h5ne]
        have hprod : φ ^ m * ψ ^ m = -1 := by
          rw [← mul_zpow, Real.goldenRatio_mul_goldenConj, hm_odd_pow]
        have h1 : ψ ^ m * ψ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) =
            ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1)) := by
          rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; ring
        have h2 : φ ^ m * ψ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) =
            -ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) := by
          have ha : ψ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) =
              ψ ^ m * ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) := by
            rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; ring
          rw [ha, ← mul_assoc, hprod]; ring
        rw [hFm, sub_mul, h1, h2]; ring
      have hr1 : ψ ^ r * ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1)) =
          ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1) + r) := by
        rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; ring
      have hr2 : ψ ^ r * ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) =
          ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1) + r) := by
        rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; ring
      rw [hdiv2, hneg1, mul_neg_one, sub_neg_eq_add, show 2 * n + 1 + 1 = 2 * n + 2 from rfl]
      rw [hpow_j]
      have hfactor :
          (1 - ψ ^ m / (√5 * (Int.fib m : ℝ)) + (1 + ψ ^ m / (√5 * (Int.fib m : ℝ)))) = 2 := by
        ring
      rw [hfactor]
      have hnum : -(ψ ^ r * (√5 * (Int.fib m : ℝ)) / 2) *
          (2 * a ((2 * n + 1) / k) *
            (ψ ^ (m * ((2 * n + 1 : ℕ) : ℤ)) /
              ((√5 : ℝ) ^ (2 * n + 1) * (Int.fib m : ℝ) ^ (2 * n + 1)))) =
          -a ((2 * n + 1) / k) * √5 * (Int.fib m : ℝ) *
            (ψ ^ r * (√5 * (Int.fib m : ℝ) * ψ ^ (m * ((2 * n + 1 : ℕ) : ℤ)))) /
            ((√5 : ℝ) ^ (2 * n + 2) * (Int.fib m : ℝ) ^ (2 * n + 2)) := by
        rw [pow_succ (√5 : ℝ) (2 * n + 1), pow_succ (Int.fib m : ℝ) (2 * n + 1)]
        field_simp [h5ne, hFm_ne]
      rw [hnum, hF_rel, mul_neg, hsqrt_pow]
      have hadd1 :
          ψ ^ r * (ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1)) +
            ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1))) =
          ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) - 1) + r) +
            ψ ^ (m * (((2 * n + 1 : ℕ) : ℤ) + 1) + r) := by
        rw [mul_add, hr2, hr1]
      rw [hadd1]
      ring

/-- Odd-step `5^{n + 1} F_m^{2(n + 1)}`-denominator paired Fibonacci-Lucas series (`HasSum` form):
for `1 ≤ k`, `Even k`, `Odd m`, `r : ℤ`, the paired series over `n ≥ 1` evaluates to
`-a 0 * (Int.fib (r + m) : ℝ)`. -/
theorem hasSum_odd_fib_parity_fib {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a ((2 * (n + 1)) / k) * (Int.fib (2 * m * ((n : ℤ) + 1) + r + m) : ℝ) -
        a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
          ((Int.lucas (2 * m * (n : ℤ) + r) : ℝ) +
            (Int.lucas (2 * m * ((n : ℤ) + 1) + r) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))))
      (-a 0 * (Int.fib (r + m) : ℝ)) := by
  obtain ⟨hφ, hψ⟩ := hasSum_th12_phi_psi hk_pos hk_even hm r haφ haψ
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have hcomb := ((hφ.sub hψ).mul_left (1 / √5))
  rw [sub_self, mul_zero] at hcomb
  have hpair := hasSum_even_odd_pair hcomb
  have hzero : 0 - 1 / √5 *
      ((if Even (0 : ℕ) then
          a (0 / k) * φ ^ (m * ((0 : ℕ) : ℤ) + r + m) / (5 ^ (0 / 2) * (Int.fib m : ℝ) ^ 0)
        else -a (0 / k) * √5 * (Int.fib m : ℝ) *
          (φ ^ (m * (((0 : ℕ) : ℤ) - 1) + r) + φ ^ (m * (((0 : ℕ) : ℤ) + 1) + r)) /
            (5 ^ ((0 + 1) / 2) * (Int.fib m : ℝ) ^ (0 + 1))) -
       (if Even (0 : ℕ) then
          a (0 / k) * ψ ^ (m * ((0 : ℕ) : ℤ) + r + m) / (5 ^ (0 / 2) * (Int.fib m : ℝ) ^ 0)
        else a (0 / k) * √5 * (Int.fib m : ℝ) *
          (ψ ^ (m * (((0 : ℕ) : ℤ) - 1) + r) + ψ ^ (m * (((0 : ℕ) : ℤ) + 1) + r)) /
            (5 ^ ((0 + 1) / 2) * (Int.fib m : ℝ) ^ (0 + 1)))) =
      -a 0 * (Int.fib (r + m) : ℝ) := by
    simp only [Nat.even_iff, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero, mul_zero,
      zero_add, pow_zero, mul_one, div_one, Real.coe_intFib_eq (r + m)]
    field_simp
    ring
  rw [hzero] at hpair
  refine hpair.congr_fun fun n ↦ ?_
  have hnot : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  have heven : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  have hdiv_odd : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  simp only [hnot, ↓reduceIte, heven, hdiv_odd]
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  have he1 : m * (((2 * n + 1 : ℕ) : ℤ) - 1) + r = 2 * m * (n : ℤ) + r := by push_cast; ring
  have he2 : m * (((2 * n + 1 : ℕ) : ℤ) + 1) + r = 2 * m * ((n : ℤ) + 1) + r := by push_cast; ring
  have he3 : m * ((2 * (n + 1) : ℕ) : ℤ) + r + m = 2 * m * ((n : ℤ) + 1) + r + m := by
    push_cast; ring
  rw [he1, he2, he3, Real.coe_intFib_eq (2 * m * ((n : ℤ) + 1) + r + m),
    Real.coe_intLucas_eq (2 * m * (n : ℤ) + r),
    Real.coe_intLucas_eq (2 * m * ((n : ℤ) + 1) + r)]
  field_simp
  ring

/-- Odd-step `5^{n + 1} F_m^{2(n + 1)}`-denominator paired Fibonacci-Lucas series (`tsum` form). -/
theorem tsum_odd_fib_parity_fib {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    ∑' n : ℕ, (a ((2 * (n + 1)) / k) * (Int.fib (2 * m * ((n : ℤ) + 1) + r + m) : ℝ) -
        a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
          ((Int.lucas (2 * m * (n : ℤ) + r) : ℝ) +
            (Int.lucas (2 * m * ((n : ℤ) + 1) + r) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) =
      -a 0 * (Int.fib (r + m) : ℝ) :=
  (hasSum_odd_fib_parity_fib hk_pos hk_even hm r haφ haψ).tsum_eq

/-- The odd-step paired Fibonacci-Lucas series vanishes when `a 0 = 0` (`HasSum` form). -/
theorem hasSum_odd_fib_parity_fib_of_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a ((2 * (n + 1)) / k) * (Int.fib (2 * m * ((n : ℤ) + 1) + r + m) : ℝ) -
        a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
          ((Int.lucas (2 * m * (n : ℤ) + r) : ℝ) +
            (Int.lucas (2 * m * ((n : ℤ) + 1) + r) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1)))) 0 := by
  simpa [ha0] using hasSum_odd_fib_parity_fib hk_pos hk_even hm r haφ haψ

/-- The odd-step paired Fibonacci-Lucas series vanishes when `a 0 = 0` (`tsum` form). -/
theorem tsum_odd_fib_parity_fib_of_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    ∑' n : ℕ, (a ((2 * (n + 1)) / k) * (Int.fib (2 * m * ((n : ℤ) + 1) + r + m) : ℝ) -
        a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
          ((Int.lucas (2 * m * (n : ℤ) + r) : ℝ) +
            (Int.lucas (2 * m * ((n : ℤ) + 1) + r) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) = 0 :=
  (hasSum_odd_fib_parity_fib_of_zero hk_pos hk_even hm r ha0 haφ haψ).tsum_eq

/-- Odd-step `5^{n + 1} F_m^{2(n + 1)}`-denominator paired Lucas-Fibonacci series (`HasSum` form):
for `1 ≤ k`, `Even k`, `Odd m`, `r : ℤ`, the paired series over `n ≥ 1` evaluates to
`-a 0 * (Int.lucas (r + m) : ℝ)`. -/
theorem hasSum_odd_fib_parity_lucas {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a ((2 * (n + 1)) / k) * (Int.lucas (2 * m * ((n : ℤ) + 1) + r + m) : ℝ) -
        5 * a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
          ((Int.fib (2 * m * (n : ℤ) + r) : ℝ) +
            (Int.fib (2 * m * ((n : ℤ) + 1) + r) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))))
      (-a 0 * (Int.lucas (r + m) : ℝ)) := by
  obtain ⟨hφ, hψ⟩ := hasSum_th12_phi_psi hk_pos hk_even hm r haφ haψ
  have h5ne : (√5 : ℝ) ≠ 0 := by positivity
  have h5sq : (√5 : ℝ) * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hcomb := hφ.add hψ
  rw [add_zero] at hcomb
  have hpair := hasSum_even_odd_pair hcomb
  have hzero : 0 -
      ((if Even (0 : ℕ) then
          a (0 / k) * φ ^ (m * ((0 : ℕ) : ℤ) + r + m) / (5 ^ (0 / 2) * (Int.fib m : ℝ) ^ 0)
        else -a (0 / k) * √5 * (Int.fib m : ℝ) *
          (φ ^ (m * (((0 : ℕ) : ℤ) - 1) + r) + φ ^ (m * (((0 : ℕ) : ℤ) + 1) + r)) /
            (5 ^ ((0 + 1) / 2) * (Int.fib m : ℝ) ^ (0 + 1))) +
       (if Even (0 : ℕ) then
          a (0 / k) * ψ ^ (m * ((0 : ℕ) : ℤ) + r + m) / (5 ^ (0 / 2) * (Int.fib m : ℝ) ^ 0)
        else a (0 / k) * √5 * (Int.fib m : ℝ) *
          (ψ ^ (m * (((0 : ℕ) : ℤ) - 1) + r) + ψ ^ (m * (((0 : ℕ) : ℤ) + 1) + r)) /
            (5 ^ ((0 + 1) / 2) * (Int.fib m : ℝ) ^ (0 + 1)))) =
      -a 0 * (Int.lucas (r + m) : ℝ) := by
    simp only [Nat.even_iff, Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero, mul_zero,
      zero_add, pow_zero, mul_one, div_one, Real.coe_intLucas_eq (r + m)]
    ring
  rw [hzero] at hpair
  refine hpair.congr_fun fun n ↦ ?_
  have hnot : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
  have heven : Even (2 * n + 2) := ⟨n + 1, by omega⟩
  have hdiv_odd : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  simp only [hnot, ↓reduceIte, heven, hdiv_odd]
  rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
  have he1 : m * (((2 * n + 1 : ℕ) : ℤ) - 1) + r = 2 * m * (n : ℤ) + r := by push_cast; ring
  have he2 : m * (((2 * n + 1 : ℕ) : ℤ) + 1) + r = 2 * m * ((n : ℤ) + 1) + r := by push_cast; ring
  have he3 : m * ((2 * (n + 1) : ℕ) : ℤ) + r + m = 2 * m * ((n : ℤ) + 1) + r + m := by
    push_cast; ring
  rw [he1, he2, he3, Real.coe_intLucas_eq (2 * m * ((n : ℤ) + 1) + r + m),
    Real.coe_intFib_eq (2 * m * (n : ℤ) + r),
    Real.coe_intFib_eq (2 * m * ((n : ℤ) + 1) + r)]
  symm
  calc
    -a ((2 * n + 1) / k) * √5 * (Int.fib m : ℝ) *
          (φ ^ (2 * m * (n : ℤ) + r) + φ ^ (2 * m * ((n : ℤ) + 1) + r)) /
          (5 ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) +
        a ((2 * n + 1) / k) * √5 * (Int.fib m : ℝ) *
          (ψ ^ (2 * m * (n : ℤ) + r) + ψ ^ (2 * m * ((n : ℤ) + 1) + r)) /
          (5 ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) +
        (a (2 * (n + 1) / k) * φ ^ (2 * m * ((n : ℤ) + 1) + r + m) /
            (5 ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) +
          a (2 * (n + 1) / k) * ψ ^ (2 * m * ((n : ℤ) + 1) + r + m) /
            (5 ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))))
      = (a (2 * (n + 1) / k) * (φ ^ (2 * m * ((n : ℤ) + 1) + r + m) +
            ψ ^ (2 * m * ((n : ℤ) + 1) + r + m)) -
          (√5 * √5) * a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
            ((φ ^ (2 * m * (n : ℤ) + r) - ψ ^ (2 * m * (n : ℤ) + r)) / √5 +
              (φ ^ (2 * m * ((n : ℤ) + 1) + r) - ψ ^ (2 * m * ((n : ℤ) + 1) + r)) / √5)) /
          ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) := by
        field_simp
        ring
    _ = (a (2 * (n + 1) / k) * (φ ^ (2 * m * ((n : ℤ) + 1) + r + m) +
            ψ ^ (2 * m * ((n : ℤ) + 1) + r + m)) -
          5 * a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
            ((φ ^ (2 * m * (n : ℤ) + r) - ψ ^ (2 * m * (n : ℤ) + r)) / √5 +
              (φ ^ (2 * m * ((n : ℤ) + 1) + r) - ψ ^ (2 * m * ((n : ℤ) + 1) + r)) / √5)) /
          ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) := by
        rw [h5sq]

/-- Odd-step `5^{n + 1} F_m^{2(n + 1)}`-denominator paired Lucas-Fibonacci series (`tsum` form). -/
theorem tsum_odd_fib_parity_lucas {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ}
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    ∑' n : ℕ, (a ((2 * (n + 1)) / k) * (Int.lucas (2 * m * ((n : ℤ) + 1) + r + m) : ℝ) -
        5 * a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
          ((Int.fib (2 * m * (n : ℤ) + r) : ℝ) +
            (Int.fib (2 * m * ((n : ℤ) + 1) + r) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) =
      -a 0 * (Int.lucas (r + m) : ℝ) :=
  (hasSum_odd_fib_parity_lucas hk_pos hk_even hm r haφ haψ).tsum_eq

/-- The odd-step paired Lucas-Fibonacci series vanishes when `a 0 = 0` (`HasSum` form). -/
theorem hasSum_odd_fib_parity_lucas_of_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    HasSum (fun n : ℕ ↦ (a ((2 * (n + 1)) / k) * (Int.lucas (2 * m * ((n : ℤ) + 1) + r + m) : ℝ) -
        5 * a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
          ((Int.fib (2 * m * (n : ℤ) + r) : ℝ) +
            (Int.fib (2 * m * ((n : ℤ) + 1) + r) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1)))) 0 := by
  simpa [ha0] using hasSum_odd_fib_parity_lucas hk_pos hk_even hm r haφ haψ

/-- The odd-step paired Lucas-Fibonacci series vanishes when `a 0 = 0` (`tsum` form). -/
theorem tsum_odd_fib_parity_lucas_of_zero {k : ℕ} (hk_pos : 1 ≤ k) (hk_even : Even k) {m : ℤ}
    (hm : Odd m) (r : ℤ) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (haφ : Summable (fun n : ℕ ↦ a n * ((φ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n))
    (haψ : Summable (fun n : ℕ ↦ a n * ((ψ ^ m / (√5 * (Int.fib m : ℝ))) ^ k) ^ n)) :
    ∑' n : ℕ, (a ((2 * (n + 1)) / k) * (Int.lucas (2 * m * ((n : ℤ) + 1) + r + m) : ℝ) -
        5 * a ((2 * n + 1) / k) * (Int.fib m : ℝ) *
          ((Int.fib (2 * m * (n : ℤ) + r) : ℝ) +
            (Int.fib (2 * m * ((n : ℤ) + 1) + r) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib m : ℝ) ^ (2 * (n + 1))) = 0 :=
  (hasSum_odd_fib_parity_lucas_of_zero hk_pos hk_even hm r ha0 haφ haψ).tsum_eq

/-- Counterexample for the odd-step paired Fibonacci-Lucas series at
`k = 2, m = 1, r = 0, a = Pi.single 0 1`: all standing hypotheses hold and the infinite sum equals
`-1 ≠ 0`. -/
theorem tsum_odd_fib_parity_fib_ne_zero :
    (∑' n : ℕ, ((Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ) ((2 * (n + 1)) / 2) : ℝ) *
          (Int.fib (2 * 1 * ((n : ℤ) + 1) + 0 + 1) : ℝ) -
        (Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ) ((2 * n + 1) / 2) : ℝ) * (Int.fib 1 : ℝ) *
          ((Int.lucas (2 * 1 * (n : ℤ) + 0) : ℝ) +
            (Int.lucas (2 * 1 * ((n : ℤ) + 1) + 0) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib 1 : ℝ) ^ (2 * (n + 1)))) ≠ 0 := by
  rw [tsum_odd_fib_parity_fib (k := 2) (by omega) (by decide) (m := 1) (by decide) 0
    (a := Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ))
    (summable_single_zero _) (summable_single_zero _)]
  simp [Int.fib_one]

/-- Counterexample for the odd-step paired Lucas-Fibonacci series at
`k = 2, m = 1, r = 0, a = Pi.single 0 1`: all standing hypotheses hold and the infinite sum equals
`-1 ≠ 0`. -/
theorem tsum_odd_fib_parity_lucas_ne_zero :
    (∑' n : ℕ, ((Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ) ((2 * (n + 1)) / 2) : ℝ) *
          (Int.lucas (2 * 1 * ((n : ℤ) + 1) + 0 + 1) : ℝ) -
        5 * (Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ) ((2 * n + 1) / 2) : ℝ) * (Int.fib 1 : ℝ) *
          ((Int.fib (2 * 1 * (n : ℤ) + 0) : ℝ) +
            (Int.fib (2 * 1 * ((n : ℤ) + 1) + 0) : ℝ))) /
        ((5 : ℝ) ^ (n + 1) * (Int.fib 1 : ℝ) ^ (2 * (n + 1)))) ≠ 0 := by
  rw [tsum_odd_fib_parity_lucas (k := 2) (by omega) (by decide) (m := 1) (by decide) 0
    (a := Pi.single (M := fun _ ↦ ℝ) 0 (1 : ℝ))
    (summable_single_zero _) (summable_single_zero _)]
  simp [Int.lucas_one]

end Papers.arxiv_2303_15478
