module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. R. Mane, "Factorial moments of the Poisson distribution of order k", arXiv:2311.15184 (v1),
https://arxiv.org/abs/2311.15184. Original paper copyright (c) 2023 S. R. Mane, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_15184.PolynomialProperties

/-!
# Support Intervals and Closed-Form Coefficient Formulas for Factorial Moments of Order k

This module formalizes the monomial support, unboundedness of the number of nonzero terms for
`k > 1`, trailing-degree intervals, and closed-form coefficient expressions `[\lambda^m] M_{(n)}`
for the factorial moment polynomial `poissonOrderFactorialPoly k n`, following S. R. Mane
(`arXiv:2311.15184v1`, `main.tex`, lines 262–272, 299–349):

1. **Support, term count, and trailing degree**: exact support `Finset.Icc ((n + k - 1) / k) n`,
   unbounded term count for `1 < k` (bounded iff `k = 1`), and lowest-power intervals
   `natTrailingDegree = j ↔ j * k - k + 1 ≤ n ∧ n ≤ j * k`.
2. **Explicit coefficients `[\lambda^m] M_{(n)}`**: `κ_j`, falling-factorial, and closed polynomial
   formulas in `(k, n)` for `X ^ (n - 1)`, `X ^ (n - 2)`, `X ^ (n - 3)`, and `X ^ 1`.

## Main declarations

- **Support & trailing degree**:
  `Papers.arxiv_2311_15184.coeff_poissonOrderFactorialPoly_nonneg`,
  `Papers.arxiv_2311_15184.coeff_poissonOrderFactorialPoly_pos_iff`,
  `Papers.arxiv_2311_15184.support_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.support_poissonOrderFactorialPoly_two`,
  `Papers.arxiv_2311_15184.card_support_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.tendsto_card_support_poissonOrderFactorialPoly_atTop`,
  `Papers.arxiv_2311_15184.bddAbove_range_card_support_poissonOrderFactorialPoly_iff`,
  `Papers.arxiv_2311_15184.natTrailingDegree_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.natTrailingDegree_poissonOrderFactorialPoly_eq_iff`,
  `Papers.arxiv_2311_15184.natTrailingDegree_poissonOrderFactorialPoly_eq_one_iff`,
  `Papers.arxiv_2311_15184.natTrailingDegree_poissonOrderFactorialPoly_eq_two_iff`.
- **Explicit coefficients**:
  `Papers.arxiv_2311_15184.coeff_sub_one_poissonOrderFactorialPoly_eq_kappa`,
  `Papers.arxiv_2311_15184.coeff_sub_one_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.coeff_sub_two_poissonOrderFactorialPoly_eq_descFactorial`,
  `Papers.arxiv_2311_15184.coeff_sub_two_poissonOrderFactorialPoly_eq_kappa`,
  `Papers.arxiv_2311_15184.coeff_sub_two_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.coeff_sub_three_poissonOrderFactorialPoly_eq_descFactorial`,
  `Papers.arxiv_2311_15184.coeff_sub_three_poissonOrderFactorialPoly_eq_kappa`,
  `Papers.arxiv_2311_15184.coeff_sub_three_poissonOrderFactorialPoly`,
  `Papers.arxiv_2311_15184.coeff_one_poissonOrderFactorialPoly_eq_kappa`,
  `Papers.arxiv_2311_15184.coeff_one_poissonOrderFactorialPoly_eq_choose`,
  `Papers.arxiv_2311_15184.coeff_one_poissonOrderFactorialPoly_eq_prod`,
  `Papers.arxiv_2311_15184.coeff_one_poissonOrderFactorialPoly_eq_zero_of_lt`,
  `Papers.arxiv_2311_15184.coeff_one_poissonOrderFactorialPoly_two`.

## Source correspondence

Source file: `main.tex` (`arXiv:2311.15184v1`, lines 262–272,
299–349)

- Lines 262–272:
  `Papers.arxiv_2311_15184.coeff_poissonOrderFactorialPoly_nonneg` through
  `Papers.arxiv_2311_15184.natTrailingDegree_poissonOrderFactorialPoly_eq_one_iff`
  and `Papers.arxiv_2311_15184.natTrailingDegree_poissonOrderFactorialPoly_eq_two_iff`.
- Lines 299–349 (`[\lambda^m] M_{(n)}`):
  `Papers.arxiv_2311_15184.coeff_sub_one_poissonOrderFactorialPoly_eq_kappa` through
  `Papers.arxiv_2311_15184.coeff_one_poissonOrderFactorialPoly_two`.
-/

@[expose] public section

namespace Papers.arxiv_2311_15184

open ProbabilityTheory Polynomial
open scoped NNReal Nat

/-! ### Support intervals, unbounded term count for `k > 1`, and lowest power -/

section SupportAndTrailingDegree

/-- Every coefficient of `poissonOrderFactorialPoly k n` is nonnegative. -/
theorem coeff_poissonOrderFactorialPoly_nonneg (k n j : ℕ) :
    0 ≤ (poissonOrderFactorialPoly k n).coeff j := by
  rw [coeff_poissonOrderFactorialPoly]
  exact mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- For `0 < k` and `0 < n`, the `X ^ j` coefficient of `poissonOrderFactorialPoly k n` is strictly
positive if and only if `(n + k - 1) / k ≤ j ∧ j ≤ n`. -/
theorem coeff_poissonOrderFactorialPoly_pos_iff {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (j : ℕ) :
    0 < (poissonOrderFactorialPoly k n).coeff j ↔ (n + k - 1) / k ≤ j ∧ j ≤ n := by
  rw [coeff_poissonOrderFactorialPoly]
  have hnfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hprod_pos : ∀ v : Fin k → ℕ,
      0 < ∏ i : Fin k, (Nat.choose (k + 1) (i.1 + 2) : ℝ) ^ v i / ((v i)! : ℝ) := fun v ↦ by
    refine Finset.prod_pos fun i _ ↦ ?_
    have hc : 0 < Nat.choose (k + 1) (i.1 + 2) := Nat.choose_pos (by omega)
    have hf : 0 < (v i)! := Nat.factorial_pos (v i)
    positivity
  constructor
  · intro hpos
    have hsum_pos := pos_of_mul_pos_right hpos hnfac.le
    obtain ⟨v, hv, -⟩ := (Finset.sum_pos_iff_of_nonneg fun u _ ↦ (hprod_pos u).le).mp hsum_pos
    rcases Finset.mem_filter.mp hv with ⟨hvw, rfl⟩
    exact ⟨div_le_sum_of_mem_poissonOrderPartitionFinset hvw hk,
      sum_le_of_mem_poissonOrderPartitionFinset hvw⟩
  · rintro ⟨hj_low, hj_high⟩
    obtain ⟨v, hvw, hvs⟩ := exists_mem_poissonOrderPartitionFinset_sum_eq hk hn hj_low hj_high
    exact mul_pos hnfac (Finset.sum_pos' (fun u _ ↦ (hprod_pos u).le)
      ⟨v, Finset.mem_filter.mpr ⟨hvw, hvs⟩, hprod_pos v⟩)

/-- For `0 < k` and `0 < n`, the support of `poissonOrderFactorialPoly k n` is the contiguous
interval `Finset.Icc ((n + k - 1) / k) n`. -/
theorem support_poissonOrderFactorialPoly {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    (poissonOrderFactorialPoly k n).support = Finset.Icc ((n + k - 1) / k) n := by
  ext j
  rw [mem_support_iff, Finset.mem_Icc, ← coeff_poissonOrderFactorialPoly_pos_iff hk hn j]
  exact ⟨fun hne ↦ lt_of_le_of_ne (coeff_poissonOrderFactorialPoly_nonneg k n j) hne.symm, ne_of_gt⟩

/-- For `0 < n`, the support of `poissonOrderFactorialPoly 2 n` is `Finset.Icc ((n + 1) / 2) n`. -/
theorem support_poissonOrderFactorialPoly_two {n : ℕ} (hn : 0 < n) :
    (poissonOrderFactorialPoly 2 n).support = Finset.Icc ((n + 1) / 2) n := by
  simpa using support_poissonOrderFactorialPoly zero_lt_two hn

/-- For `0 < k` and `0 < n`, the number of nonzero terms in `poissonOrderFactorialPoly k n` equals
`n + 1 - (n + k - 1) / k`. -/
theorem card_support_poissonOrderFactorialPoly {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    (poissonOrderFactorialPoly k n).support.card = n + 1 - (n + k - 1) / k := by
  rw [support_poissonOrderFactorialPoly hk hn, Nat.card_Icc]

private lemma half_le_card_support_poissonOrderFactorialPoly {k n : ℕ} (hk : 1 < k) (hn : 0 < n) :
    n / 2 ≤ (poissonOrderFactorialPoly k n).support.card := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  rw [card_support_poissonOrderFactorialPoly hk0 hn]
  have hdiv_lt : (n + k - 1) / k < n / 2 + 2 := by
    rw [Nat.div_lt_iff_lt_mul hk0]
    have h1 : 2 * (n / 2 + 1) ≤ k * (n / 2 + 1) := Nat.mul_le_mul_right (n / 2 + 1) hk
    have h2 : k * (n / 2 + 1) + k = (n / 2 + 2) * k := by ring
    omega
  omega

/-- For `1 < k`, the number of nonzero terms in `poissonOrderFactorialPoly k n` diverges to `+∞` as
`n → ∞`. -/
theorem tendsto_card_support_poissonOrderFactorialPoly_atTop {k : ℕ} (hk : 1 < k) :
    Filter.Tendsto (fun n : ℕ ↦ (poissonOrderFactorialPoly k n).support.card)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun b ↦ ⟨max 1 (2 * b), fun n hn ↦ ?_⟩
  have hle := half_le_card_support_poissonOrderFactorialPoly hk ((le_max_left _ _).trans hn)
  have hnb : 2 * b ≤ n := (le_max_right _ _).trans hn
  omega

/-- For `0 < k`, the number of nonzero terms in `poissonOrderFactorialPoly k n` is bounded above as
a function of `n : ℕ` if and only if `k = 1`. -/
theorem bddAbove_range_card_support_poissonOrderFactorialPoly_iff {k : ℕ} (hk : 0 < k) :
    BddAbove (Set.range fun n : ℕ ↦ (poissonOrderFactorialPoly k n).support.card) ↔ k = 1 := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra hk1
    let n : ℕ := 2 * (B + 1)
    have hlow :=
      half_le_card_support_poissonOrderFactorialPoly (by omega : 1 < k) (by omega : 0 < n)
    have hhigh : (poissonOrderFactorialPoly k n).support.card ≤ B := hB ⟨n, rfl⟩
    omega
  · rintro rfl
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [poissonOrderFactorialPoly_zero_right, ← C_1, support_C one_ne_zero]; simp
    · rw [card_support_poissonOrderFactorialPoly zero_lt_one hn]; omega

/-- For `0 < k` and `0 < n`, the lowest power `natTrailingDegree` of
`poissonOrderFactorialPoly k n` equals `(n + k - 1) / k`. -/
theorem natTrailingDegree_poissonOrderFactorialPoly {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    (poissonOrderFactorialPoly k n).natTrailingDegree = (n + k - 1) / k := by
  have hne : poissonOrderFactorialPoly k n ≠ 0 := fun h0 ↦
    coeff_self_poissonOrderFactorialPoly_ne_zero hk n (by simp [h0])
  have hsupp := support_poissonOrderFactorialPoly hk hn
  have hmem := hsupp ▸ natTrailingDegree_mem_support_of_ne_zero hne
  have hlt_n : (n + k - 1) / k < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul hk]
    have hkn : n ≤ n * k := Nat.le_mul_of_pos_right n hk
    have h1 : (n + 1) * k = n * k + k := Nat.succ_mul n k
    omega
  have hlow_mem : (n + k - 1) / k ∈ (poissonOrderFactorialPoly k n).support :=
    hsupp ▸ Finset.mem_Icc.mpr ⟨le_rfl, Nat.lt_succ_iff.mp hlt_n⟩
  exact le_antisymm (natTrailingDegree_le_of_mem_supp _ hlow_mem) (Finset.mem_Icc.mp hmem).1

/-- For `0 < k`, `0 < n`, and `0 < j`, the lowest power of `poissonOrderFactorialPoly k n` equals
`j` if and only if `j * k - k + 1 ≤ n ∧ n ≤ j * k`. -/
theorem natTrailingDegree_poissonOrderFactorialPoly_eq_iff {k n j : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hj : 0 < j) :
    (poissonOrderFactorialPoly k n).natTrailingDegree = j ↔ j * k - k + 1 ≤ n ∧ n ≤ j * k := by
  rw [natTrailingDegree_poissonOrderFactorialPoly hk hn]
  rcases Nat.exists_eq_succ_of_ne_zero hj.ne' with ⟨m, rfl⟩
  have hiff : (n + k - 1) / k = m + 1 ↔
      m + 1 ≤ (n + k - 1) / k ∧ (n + k - 1) / k < m + 2 := by omega
  rw [hiff, Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk]
  have hm1 : (m + 1) * k = m * k + k := Nat.succ_mul m k
  have hm2 : (m + 2) * k = m * k + k + k := by
    rw [show m + 2 = (m + 1) + 1 from rfl, Nat.succ_mul, hm1]
  rw [hm1, hm2]
  omega

/-- For `0 < k` and `0 < n`, `(poissonOrderFactorialPoly k n).natTrailingDegree = 1` iff
`1 ≤ n ∧ n ≤ k`. -/
theorem natTrailingDegree_poissonOrderFactorialPoly_eq_one_iff {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    (poissonOrderFactorialPoly k n).natTrailingDegree = 1 ↔ 1 ≤ n ∧ n ≤ k := by
  simpa using natTrailingDegree_poissonOrderFactorialPoly_eq_iff hk hn zero_lt_one

/-- For `0 < k` and `0 < n`, `(poissonOrderFactorialPoly k n).natTrailingDegree = 2` iff
`k + 1 ≤ n ∧ n ≤ 2 * k`. -/
theorem natTrailingDegree_poissonOrderFactorialPoly_eq_two_iff {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    (poissonOrderFactorialPoly k n).natTrailingDegree = 2 ↔ k + 1 ≤ n ∧ n ≤ 2 * k := by
  rw [natTrailingDegree_poissonOrderFactorialPoly_eq_iff hk hn zero_lt_two]
  omega

end SupportAndTrailingDegree

/-! ### Explicit coefficient formulas `[\lambda^m] M_{(n)}` -/

section ExplicitCoefficients

private lemma factorial_div_sub_factorial_eq_descFactorial {n r : ℕ} (hrn : r ≤ n) :
    (n ! : ℝ) / ((n - r)! : ℝ) = (Nat.descFactorial n r : ℝ) := by
  have hne : ((n - r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_eq_iff hne, mul_comm]
  exact_mod_cast (Nat.factorial_mul_descFactorial hrn).symm

private lemma cast_descFactorial_eq_descPochhammer (n r : ℕ) :
    (Nat.descFactorial n r : ℝ) = (descPochhammer ℝ r).eval (n : ℝ) :=
  (descPochhammer_eval_eq_descFactorial ℝ n r).symm

private lemma cast_choose_eq_descPochhammer_div (n r : ℕ) :
    (Nat.choose n r : ℝ) = (descPochhammer ℝ r).eval (n : ℝ) / (r ! : ℝ) := by
  have hr : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [eq_div_iff hr, mul_comm, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    cast_descFactorial_eq_descPochhammer]

private lemma descFactorial_mul_pow_sub {n d : ℕ} (r : ℕ) (hdr : d ≤ r) (hdn : d ≤ n) (x : ℝ) :
    (Nat.descFactorial n r : ℝ) * x ^ (n - r) * x ^ (r - d) =
      (descPochhammer ℝ r).eval (n : ℝ) * x ^ (n - d) := by
  rcases lt_or_ge n r with hlt | hge
  · rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul,
      ← cast_descFactorial_eq_descPochhammer, Nat.descFactorial_of_lt hlt, Nat.cast_zero, zero_mul]
  · rw [cast_descFactorial_eq_descPochhammer, mul_assoc, ← pow_add,
      show n - r + (r - d) = n - d by omega]

private lemma poissonOrderKappa_two_eq_mul_one (k : ℕ) :
    (poissonOrderKappa k 2 : ℝ) = (1 / 3 : ℝ) * (poissonOrderKappa k 1 : ℝ) * ((k : ℝ) - 1) := by
  rw [poissonOrderKappa_one_cast, poissonOrderKappa_two_cast]; ring

private lemma poissonOrderKappa_three_eq_mul_one (k : ℕ) :
    (poissonOrderKappa k 3 : ℝ) =
      (1 / 12 : ℝ) * (poissonOrderKappa k 1 : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  rw [poissonOrderKappa_one_cast, poissonOrderKappa_three_cast]; ring

private lemma coeff_add_two_sub_one_aux (p k : ℕ) :
    (poissonOrderFactorialPoly k (p + 2)).coeff (p + 1) =
      ((p + 2 : ℝ) * (p + 1 : ℝ)) * (poissonOrderKappa k 1 : ℝ) ^ p *
        (poissonOrderKappa k 2 : ℝ) := by
  induction p with
  | zero =>
    rw [poissonOrderFactorialPoly_two_right]
    simp only [zero_add, pow_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num
  | succ p ih =>
    rw [show p + 1 + 2 = (p + 2) + 1 from rfl, show p + 1 + 1 = (p + 1) + 1 from rfl,
      coeff_succ_poissonOrderFactorialPoly_eq_sum_range k (d := 1) (by omega) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.factorial]
    rw [Nat.sub_zero, show p + 2 - 1 = p + 1 from rfl, ih, coeff_self_poissonOrderFactorialPoly]
    push_cast; ring

/-- Coefficient of `X ^ (n - 1)` in `poissonOrderFactorialPoly k n` (`2 ≤ n`) in `κ_1, κ_2` form. -/
theorem coeff_sub_one_poissonOrderFactorialPoly_eq_kappa {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff (n - 1) =
      (n ! : ℝ) / (((n - 2)! : ℝ) * (1 ! : ℝ)) *
        (poissonOrderKappa k 1 : ℝ) ^ (n - 2) * (poissonOrderKappa k 2 : ℝ) := by
  rw [Nat.factorial_one, Nat.cast_one, mul_one, factorial_div_sub_factorial_eq_descFactorial hn,
    cast_descFactorial_eq_descPochhammer]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show p + 2 - 1 = p + 1 from rfl, show p + 2 - 2 = p from rfl, coeff_add_two_sub_one_aux p k]
  simp only [descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero, eval_one]
  push_cast; ring

/-- Closed-form coefficient of `X ^ (n - 1)` in `poissonOrderFactorialPoly k n` (`2 ≤ n`). -/
theorem coeff_sub_one_poissonOrderFactorialPoly {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff (n - 1) =
      (n * (n - 1 : ℕ) : ℝ) / 3 * ((k * (k + 1) : ℝ) / 2) ^ (n - 1) * ((k : ℝ) - 1) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show p + 2 - 1 = p + 1 from rfl, coeff_add_two_sub_one_aux p k,
    poissonOrderKappa_two_eq_mul_one, poissonOrderKappa_one_cast]
  push_cast; ring

private lemma coeff_add_four_sub_two_aux (p k : ℕ) :
    (poissonOrderFactorialPoly k (p + 4)).coeff (p + 2) =
      (descPochhammer ℝ 4).eval ((p + 4 : ℕ) : ℝ) / (2 ! : ℝ) *
          (poissonOrderKappa k 1 : ℝ) ^ p * (poissonOrderKappa k 2 : ℝ) ^ 2 +
        (descPochhammer ℝ 3).eval ((p + 4 : ℕ) : ℝ) / (1 ! : ℝ) *
          (poissonOrderKappa k 1 : ℝ) ^ (p + 1) * (poissonOrderKappa k 3 : ℝ) := by
  induction p with
  | zero =>
    rw [poissonOrderFactorialPoly_four_right]
    simp only [zero_add, pow_zero, pow_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
      descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero, eval_one, Nat.factorial]
    norm_num
  | succ p ih =>
    rw [show p + 1 + 4 = (p + 4) + 1 from rfl, show p + 1 + 2 = (p + 2) + 1 from rfl,
      coeff_succ_poissonOrderFactorialPoly_eq_sum_range k (d := 2) (by omega) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.factorial]
    rw [Nat.sub_zero, show p + 4 - 1 = (p + 1) + 2 from rfl, show p + 4 - 2 = p + 2 from rfl, ih,
      coeff_add_two_sub_one_aux (p + 1) k, coeff_self_poissonOrderFactorialPoly,
      cast_choose_eq_descPochhammer_div (p + 4) 2]
    simp only [descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero, eval_one, Nat.factorial]
    push_cast; ring

/-- Falling-factorial `X ^ (n - 2)` coefficient of `poissonOrderFactorialPoly k n` (`3 ≤ n`). -/
theorem coeff_sub_two_poissonOrderFactorialPoly_eq_descFactorial {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff (n - 2) =
      (Nat.descFactorial n 4 : ℝ) / (2 ! : ℝ) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 4) * (poissonOrderKappa k 2 : ℝ) ^ 2 +
        (Nat.descFactorial n 3 : ℝ) / (1 ! : ℝ) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 3) * (poissonOrderKappa k 3 : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [poissonOrderFactorialPoly_three_right]
    simp only [Nat.reduceSub, pow_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num [Nat.descFactorial, Nat.factorial]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn4)
    simpa only [show p + 4 - 2 = p + 2 from rfl, show p + 4 - 3 = p + 1 from rfl,
      show p + 4 - 4 = p from rfl, cast_descFactorial_eq_descPochhammer] using
      coeff_add_four_sub_two_aux p k

/-- Coefficient of `X ^ (n - 2)` in `poissonOrderFactorialPoly k n` (`4 ≤ n`) in `κ_1 .. κ_3`. -/
theorem coeff_sub_two_poissonOrderFactorialPoly_eq_kappa {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff (n - 2) =
      (n ! : ℝ) / (((n - 4)! : ℝ) * (2 ! : ℝ)) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 4) * (poissonOrderKappa k 2 : ℝ) ^ 2 +
        (n ! : ℝ) / (((n - 3)! : ℝ) * (1 ! : ℝ)) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 3) * (poissonOrderKappa k 3 : ℝ) := by
  rw [coeff_sub_two_poissonOrderFactorialPoly_eq_descFactorial (by omega) k, ← div_div (n ! : ℝ),
    ← div_div (n ! : ℝ), factorial_div_sub_factorial_eq_descFactorial hn,
    factorial_div_sub_factorial_eq_descFactorial (by omega)]

/-- Closed-form coefficient of `X ^ (n - 2)` in `poissonOrderFactorialPoly k n` (`3 ≤ n`). -/
theorem coeff_sub_two_poissonOrderFactorialPoly {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff (n - 2) =
      (1 / 6 : ℝ) * (Nat.choose n 3 : ℝ) * ((k * (k + 1) : ℝ) / 2) ^ (n - 2) *
        ((k : ℝ) - 1) * ((2 * (n : ℝ) - 3) * (k : ℝ) - 2 * (n : ℝ)) := by
  have hd : 2 ≤ n := by omega
  have ht1 := descFactorial_mul_pow_sub 4 (d := 2) (by decide) hd ((k * (k + 1) : ℝ) / 2)
  have ht2 := descFactorial_mul_pow_sub 3 (d := 2) (by decide) hd ((k * (k + 1) : ℝ) / 2)
  rw [coeff_sub_two_poissonOrderFactorialPoly_eq_descFactorial hn k,
    cast_choose_eq_descPochhammer_div n 3, poissonOrderKappa_two_eq_mul_one,
    poissonOrderKappa_three_eq_mul_one, poissonOrderKappa_one_cast]
  simp only [descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero, eval_one, Nat.factorial,
    Nat.reduceSub] at ht1 ht2 ⊢
  push_cast at ht1 ht2 ⊢
  linear_combination (((k : ℝ) - 1) ^ 2 / 18) * ht1 + (((k : ℝ) - 1) * ((k : ℝ) - 2) / 12) * ht2

private lemma coeff_add_six_sub_three_aux (p k : ℕ) :
    (poissonOrderFactorialPoly k (p + 6)).coeff (p + 3) =
      (descPochhammer ℝ 6).eval ((p + 6 : ℕ) : ℝ) / (3 ! : ℝ) *
          (poissonOrderKappa k 1 : ℝ) ^ p * (poissonOrderKappa k 2 : ℝ) ^ 3 +
        (descPochhammer ℝ 5).eval ((p + 6 : ℕ) : ℝ) / ((1 ! : ℝ) * (1 ! : ℝ)) *
          (poissonOrderKappa k 1 : ℝ) ^ (p + 1) * (poissonOrderKappa k 2 : ℝ) *
          (poissonOrderKappa k 3 : ℝ) +
        (descPochhammer ℝ 4).eval ((p + 6 : ℕ) : ℝ) / (1 ! : ℝ) *
          (poissonOrderKappa k 1 : ℝ) ^ (p + 2) * (poissonOrderKappa k 4 : ℝ) := by
  induction p with
  | zero =>
    rw [poissonOrderFactorialPoly_six_right]
    simp only [zero_add, pow_zero, pow_one, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X,
      descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero, eval_one, Nat.factorial]
    norm_num; ring
  | succ p ih =>
    rw [show p + 1 + 6 = (p + 6) + 1 from rfl, show p + 1 + 3 = (p + 3) + 1 from rfl,
      coeff_succ_poissonOrderFactorialPoly_eq_sum_range k (d := 3) (by omega) (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.factorial]
    rw [Nat.sub_zero, show p + 6 - 1 = (p + 1) + 4 from rfl,
      show p + 6 - 2 = (p + 2) + 2 from rfl, show p + 6 - 3 = p + 3 from rfl, ih,
      coeff_add_four_sub_two_aux (p + 1) k, coeff_add_two_sub_one_aux (p + 2) k,
      coeff_self_poissonOrderFactorialPoly, cast_choose_eq_descPochhammer_div (p + 6) 2,
      cast_choose_eq_descPochhammer_div (p + 6) 3]
    simp only [descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero, eval_one, Nat.factorial]
    push_cast; ring

/-- Falling-factorial `X ^ (n - 3)` coefficient of `poissonOrderFactorialPoly k n` (`4 ≤ n`). -/
theorem coeff_sub_three_poissonOrderFactorialPoly_eq_descFactorial {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff (n - 3) =
      (Nat.descFactorial n 6 : ℝ) / (3 ! : ℝ) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 6) * (poissonOrderKappa k 2 : ℝ) ^ 3 +
        (Nat.descFactorial n 5 : ℝ) / ((1 ! : ℝ) * (1 ! : ℝ)) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 5) * (poissonOrderKappa k 2 : ℝ) *
          (poissonOrderKappa k 3 : ℝ) +
        (Nat.descFactorial n 4 : ℝ) / (1 ! : ℝ) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 4) * (poissonOrderKappa k 4 : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · rw [poissonOrderFactorialPoly_four_right]
    simp only [Nat.reduceSub, pow_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
    norm_num [Nat.descFactorial, Nat.factorial]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn5) with rfl | hn6
    · rw [poissonOrderFactorialPoly_five_right]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
      norm_num [Nat.descFactorial, Nat.factorial]; ring
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hn6)
      simpa only [show p + 6 - 3 = p + 3 from rfl, show p + 6 - 4 = p + 2 from rfl,
        show p + 6 - 5 = p + 1 from rfl, show p + 6 - 6 = p from rfl,
        cast_descFactorial_eq_descPochhammer] using coeff_add_six_sub_three_aux p k

/-- Coefficient of `X ^ (n - 3)` in `poissonOrderFactorialPoly k n` (`6 ≤ n`) in `κ_1 .. κ_4`. -/
theorem coeff_sub_three_poissonOrderFactorialPoly_eq_kappa {n : ℕ} (hn : 6 ≤ n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff (n - 3) =
      (n ! : ℝ) / (((n - 6)! : ℝ) * (3 ! : ℝ)) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 6) * (poissonOrderKappa k 2 : ℝ) ^ 3 +
        (n ! : ℝ) / (((n - 5)! : ℝ) * (1 ! : ℝ) * (1 ! : ℝ)) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 5) * (poissonOrderKappa k 2 : ℝ) *
          (poissonOrderKappa k 3 : ℝ) +
        (n ! : ℝ) / (((n - 4)! : ℝ) * (1 ! : ℝ)) *
          (poissonOrderKappa k 1 : ℝ) ^ (n - 4) * (poissonOrderKappa k 4 : ℝ) := by
  rw [coeff_sub_three_poissonOrderFactorialPoly_eq_descFactorial (by omega) k,
    mul_assoc ((n - 5)! : ℝ), ← div_div (n ! : ℝ), ← div_div (n ! : ℝ), ← div_div (n ! : ℝ),
    factorial_div_sub_factorial_eq_descFactorial hn,
    factorial_div_sub_factorial_eq_descFactorial (by omega),
    factorial_div_sub_factorial_eq_descFactorial (by omega)]

/-- Closed-form coefficient of `X ^ (n - 3)` in `poissonOrderFactorialPoly k n` (`4 ≤ n`). -/
theorem coeff_sub_three_poissonOrderFactorialPoly {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff (n - 3) =
      (2 / 135 : ℝ) * (Nat.choose n 4 : ℝ) * ((k * (k + 1) : ℝ) / 2) ^ (n - 3) *
        ((k : ℝ) - 1) * ((10 * (n : ℝ) ^ 2 - 45 * (n : ℝ) + 47) * (k : ℝ) ^ 2 -
          5 * (4 * (n : ℝ) ^ 2 - 9 * (n : ℝ) - 1) * (k : ℝ) + 2 * (5 * (n : ℝ) ^ 2 + 1)) := by
  have hd : 3 ≤ n := by omega
  have ht1 := descFactorial_mul_pow_sub 6 (d := 3) (by decide) hd ((k * (k + 1) : ℝ) / 2)
  have ht2 := descFactorial_mul_pow_sub 5 (d := 3) (by decide) hd ((k * (k + 1) : ℝ) / 2)
  have ht3 := descFactorial_mul_pow_sub 4 (d := 3) (by decide) hd ((k * (k + 1) : ℝ) / 2)
  have hk4 : (poissonOrderKappa k 4 : ℝ) = (1 / 60 : ℝ) * ((k * (k + 1) : ℝ) / 2) *
      ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by rw [poissonOrderKappa_four_cast]; ring
  rw [coeff_sub_three_poissonOrderFactorialPoly_eq_descFactorial hn k,
    cast_choose_eq_descPochhammer_div n 4, poissonOrderKappa_two_eq_mul_one,
    poissonOrderKappa_three_eq_mul_one, hk4, poissonOrderKappa_one_cast]
  simp only [descPochhammer_succ_eval_eq_sub_mul, descPochhammer_zero, eval_one, Nat.factorial,
    Nat.reduceSub] at ht1 ht2 ht3 ⊢
  push_cast at ht1 ht2 ht3 ⊢
  linear_combination (((k : ℝ) - 1) ^ 3 / 162) * ht1 +
    (((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 2) / 36) * ht2 +
    (((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) / 60) * ht3

private lemma descPochhammer_eval_eq_prod_range (m : ℕ) (x : ℝ) :
    (descPochhammer ℝ m).eval x = ∏ i ∈ Finset.range m, (x - (i : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [descPochhammer_succ_eval_eq_sub_mul, ih, Finset.prod_range_succ, mul_comm]

/-- Coefficient of `X` in `poissonOrderFactorialPoly k n` (`0 < n`) via `poissonOrderKappa k n`. -/
theorem coeff_one_poissonOrderFactorialPoly_eq_kappa {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff 1 = (n ! : ℝ) * (poissonOrderKappa k n : ℝ) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [coeff_succ_poissonOrderFactorialPoly k m 0]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (Nat.choose m i : ℝ) * ((i + 1)! : ℝ) * (poissonOrderKappa k (i + 1) : ℝ) *
          (poissonOrderFactorialPoly k (m - i)).coeff 0 =
        if i = m then ((m + 1)! : ℝ) * (poissonOrderKappa k (m + 1) : ℝ) else 0 := fun i hi ↦ by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with rfl | hlt
    · simp
    · simp only [hlt.ne, ↓reduceIte]
      rw [coeff_zero_poissonOrderFactorialPoly_of_pos k (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]

/-- Coefficient of `X` in `poissonOrderFactorialPoly k n` (`0 < n`) in binomial-coefficient form. -/
theorem coeff_one_poissonOrderFactorialPoly_eq_choose {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff 1 = (n ! : ℝ) * (Nat.choose (k + 1) (n + 1) : ℝ) := by
  rw [coeff_one_poissonOrderFactorialPoly_eq_kappa hn k, poissonOrderKappa_def]

/-- Falling-product formula for the `X` coefficient of `poissonOrderFactorialPoly k n` (`0 < n`). -/
theorem coeff_one_poissonOrderFactorialPoly_eq_prod {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (poissonOrderFactorialPoly k n).coeff 1 =
      (∏ i ∈ Finset.range (n + 1), ((k + 1 : ℝ) - (i : ℝ))) / ((n + 1 : ℝ)) := by
  have hn1 : ((n + 1 : ℝ)) ≠ 0 := by positivity
  have hfac : (((n + 1)! : ℕ) : ℝ) = ((n + 1 : ℝ)) * (n ! : ℝ) := by exact_mod_cast n.factorial_succ
  rw [coeff_one_poissonOrderFactorialPoly_eq_choose hn k, ← descPochhammer_eval_eq_prod_range,
    eq_div_iff hn1]
  have hdesc : (descPochhammer ℝ (n + 1)).eval ((k + 1 : ℝ)) =
      (((n + 1)! : ℕ) : ℝ) * (Nat.choose (k + 1) (n + 1) : ℝ) := by
    rw [show ((k + 1 : ℝ)) = (((k + 1 : ℕ) : ℝ)) by push_cast; rfl,
      ← cast_descFactorial_eq_descPochhammer]
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (k + 1) (n + 1)
  rw [hdesc, hfac]; ring

/-- When `k < n` (`0 < n`), the linear coefficient of `poissonOrderFactorialPoly k n` vanishes. -/
theorem coeff_one_poissonOrderFactorialPoly_eq_zero_of_lt {k n : ℕ} (hn : 0 < n) (hkn : k < n) :
    (poissonOrderFactorialPoly k n).coeff 1 = 0 := by
  simp [coeff_one_poissonOrderFactorialPoly_eq_kappa hn k, poissonOrderKappa_eq_zero_of_lt hkn]

/-- At `n = 2`, `(poissonOrderFactorialPoly k 2).coeff 1 = (k - 1) * k * (k + 1) / 3`. -/
theorem coeff_one_poissonOrderFactorialPoly_two (k : ℕ) :
    (poissonOrderFactorialPoly k 2).coeff 1 = ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) / 3 := by
  rw [coeff_one_poissonOrderFactorialPoly_eq_kappa zero_lt_two k, poissonOrderKappa_two_cast]
  norm_num [Nat.factorial]; ring

end ExplicitCoefficients

end Papers.arxiv_2311_15184
