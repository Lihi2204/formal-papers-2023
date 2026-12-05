module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Liu, Xinhua Xiong, "Values and
   recurrence relations for integrals of powers of arctan and logarithm and associated
   Euler-like sums", arXiv:2308.01583, https://arxiv.org/abs/2308.01583. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01583/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ArctanSeries
public import Papers.arxiv_2308_01583.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Series Expansions and Euler-Like Sums Involving $h_n$ and $t_n$

Formalization of Section 4 of Xiaoyu Liu and Xinhua Xiong, *Values and recurrence relations for
integrals of powers of arctan and logarithm and associated Euler-like sums*
(`1-6.05.tex`, `arXiv:2308.01583v1`, lines 1414–1506;
public-domain dedication `CC0 1.0`):

* Equations `\eqref{QZ1}`–`\eqref{QZ5}` (`eq_QZ1`–`eq_QZ5`, `tendsto_sum_eq_QZ1`–
  `tendsto_sum_eq_QZ5`): Milgram power series expansions for $(\arctan x / x)^p$
  ($p = 2, 3, 4, 5, 6$) on $0 < |x| < 1$ (`HasSum`) and endpoint-inclusive partial-sum
  convergence on $0 < |x| \le 1$.
* Special evaluations at $x = 1$ (convergent alternating series) and $x = \sqrt{3}/3$
  (exponentially convergent series) for $p = 2, 3, 4, 5, 6$.
* Radial Abel limits as $r \to 1^-$ for the termwise differentiated series at $x = 1$ for
  $p = 2, 3, 4, 5, 6$.
* Divergence theorems at $x = \sqrt{3}$ ($x^2 = 3 > 1$) for the $p = 2, 3, 4, 5, 6$ series and at
  $x = 1$ and $x = \sqrt{3}$ for the termwise differentiated series, which the source writes as
  formal series identities.
* Proposition `\label{HDS}` (`proposition_HDS_1`, `proposition_HDS_2` and their `HasSum` /
  partial-sum forms): odd-harmonic series expansions `\eqref{HD1}` and `\eqref{HD2}` and their
  specializations at $x = 1$, $x = \sqrt{3}$ (divergence), and $x = \sqrt{3}/3$ (convergence).

## Main declarations

- `Papers.arxiv_2308_01583.eq_QZ1`, `Papers.arxiv_2308_01583.tendsto_sum_eq_QZ1`,
  `Papers.arxiv_2308_01583.eq_QZ2`, `Papers.arxiv_2308_01583.tendsto_sum_eq_QZ2`,
  `Papers.arxiv_2308_01583.eq_QZ3`, `Papers.arxiv_2308_01583.tendsto_sum_eq_QZ3`,
  `Papers.arxiv_2308_01583.eq_QZ4`, `Papers.arxiv_2308_01583.tendsto_sum_eq_QZ4`,
  `Papers.arxiv_2308_01583.eq_QZ5`, `Papers.arxiv_2308_01583.tendsto_sum_eq_QZ5`
- `Papers.arxiv_2308_01583.tendsto_sum_milgram_one_eval_one`,
  `Papers.arxiv_2308_01583.hasSum_milgram_one_eval_sqrt_three_div_three`,
  `Papers.arxiv_2308_01583.tendsto_sum_milgram_two_eval_one`,
  `Papers.arxiv_2308_01583.hasSum_milgram_two_eval_sqrt_three_div_three`,
  `Papers.arxiv_2308_01583.tendsto_sum_milgram_three_eval_one`,
  `Papers.arxiv_2308_01583.hasSum_milgram_three_eval_sqrt_three_div_three`,
  `Papers.arxiv_2308_01583.tendsto_sum_milgram_four_eval_one`,
  `Papers.arxiv_2308_01583.hasSum_milgram_four_eval_sqrt_three_div_three`,
  `Papers.arxiv_2308_01583.tendsto_sum_milgram_five_eval_one`,
  `Papers.arxiv_2308_01583.hasSum_milgram_five_eval_sqrt_three_div_three`
- `Papers.arxiv_2308_01583.tendsto_abel_diff_milgram_one`,
  `Papers.arxiv_2308_01583.tendsto_abel_diff_milgram_two`,
  `Papers.arxiv_2308_01583.tendsto_abel_diff_milgram_three`,
  `Papers.arxiv_2308_01583.tendsto_abel_diff_milgram_four`,
  `Papers.arxiv_2308_01583.tendsto_abel_diff_milgram_five`
- `Papers.arxiv_2308_01583.not_tendsto_sum_milgram_one_neg_three`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_milgram_two_neg_three`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_milgram_three_neg_three`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_milgram_four_neg_three`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_milgram_five_neg_three`
- `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_one_at_one`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_two_at_one`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_three_at_one`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_four_at_one`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_five_at_one`
- `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_one_at_sqrt_three`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_two_at_sqrt_three`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_three_at_sqrt_three`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_four_at_sqrt_three`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_diff_milgram_five_at_sqrt_three`
- `Papers.arxiv_2308_01583.proposition_HDS_1_hasSum`,
  `Papers.arxiv_2308_01583.proposition_HDS_1`,
  `Papers.arxiv_2308_01583.proposition_HDS_1_tendsto`,
  `Papers.arxiv_2308_01583.proposition_HDS_2_hasSum`,
  `Papers.arxiv_2308_01583.proposition_HDS_2`,
  `Papers.arxiv_2308_01583.proposition_HDS_2_tendsto`
- `Papers.arxiv_2308_01583.tendsto_sum_oddHarmonic_div_one_add`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_oddHarmonic_mul_three_pow_div`,
  `Papers.arxiv_2308_01583.hasSum_oddHarmonic_div_three_pow_mul`,
  `Papers.arxiv_2308_01583.tsum_oddHarmonic_div_three_pow_mul_eq`,
  `Papers.arxiv_2308_01583.tendsto_sum_nested_oddHarmonic_at_one`,
  `Papers.arxiv_2308_01583.not_tendsto_sum_nested_oddHarmonic_mul_three_pow`,
  `Papers.arxiv_2308_01583.hasSum_three_mul_nested_oddHarmonic_div_three_pow`,
  `Papers.arxiv_2308_01583.tsum_three_mul_nested_oddHarmonic_div_three_pow_eq`

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 4 (lines 1414–1506):
  - Lines 1416–1429 (`\eqref{QZ1}`–`\eqref{QZ5}`): `eq_QZ1`–`eq_QZ5`,
    `tendsto_sum_eq_QZ1`–`tendsto_sum_eq_QZ5`.
  - Lines 1432, 1434, 1440, 1442, 1447, 1449, 1454, 1456, 1461, 1463: special evaluations at
    $x = 1$ and $x = \sqrt{3}/3$.
  - Lines 1437, 1444, 1451, 1458, 1465: radial Abel limits at $x = 1$ for differentiated series
    (`tendsto_abel_diff_milgram_one`–`tendsto_abel_diff_milgram_five`).
  - Lines 1433, 1437–1438, 1441, 1444–1445, 1448, 1451–1452, 1455, 1458–1459, 1462, 1465–1466:
    divergence of series at $x = \sqrt{3}$ and differentiated series at $x = 1, \sqrt{3}$.
  - Lines 1469–1477 (Proposition `\label{HDS}`, `\eqref{HD1}`–`\eqref{HD2}`):
    `proposition_HDS_1_hasSum`, `proposition_HDS_1`, `proposition_HDS_1_tendsto`,
    `proposition_HDS_2_hasSum`, `proposition_HDS_2`, `proposition_HDS_2_tendsto`.
  - Lines 1488–1505 (unlabelled Proposition): `tendsto_sum_oddHarmonic_div_one_add`,
    `not_tendsto_sum_oddHarmonic_mul_three_pow_div`, `hasSum_oddHarmonic_div_three_pow_mul`,
    `tsum_oddHarmonic_div_three_pow_mul_eq`, `tendsto_sum_nested_oddHarmonic_at_one`,
    `not_tendsto_sum_nested_oddHarmonic_mul_three_pow`,
    `hasSum_three_mul_nested_oddHarmonic_div_three_pow`,
    `tsum_three_mul_nested_oddHarmonic_div_three_pow_eq`.

## Formalization Notes

- On lines 1433, 1441, 1448, 1455, and 1462 of `1-6.05.tex`, setting $x = \sqrt{3}$ ($x^2 = 3 > 1$)
  in `\eqref{QZ1}`–`\eqref{QZ5}` yields divergent series $\sum_{n=0}^\infty (-3)^n t_n(p-1) /
  (n + p/2)$ whose $n$-th term grows exponentially; similarly, on lines 1492 and 1499, setting
  $x = \sqrt{3}$ in `\eqref{HD1}` and `\eqref{HD2}` yields divergent series. The source values are
  analytic continuations of $(\arctan x / x)^p$ to $x = \sqrt{3}$.
- On lines 1437–1438, 1444–1445, 1451–1452, 1458–1459, and 1465–1466 of `1-6.05.tex`, termwise
  differentiating `\eqref{QZ1}`–`\eqref{QZ5}` and setting $x = 1$ or $x = \sqrt{3}$ yields divergent
  series $\sum_{n=0}^\infty (-1)^n n t_n(p-1) / (n + p/2)$ and
  $\sum_{n=0}^\infty (-1)^n 3^n n t_n(p-1) / (n + p/2)$; at $x = 1$ the source values hold as
  radial Abel limits $\lim_{r \to 1^-}$.
- On line 1502 of `1-6.05.tex`, the prefactor $3$ outside the sum cancels one factor of $3$ in
  $3^j$ ($j = n + 1$), giving $\frac{1}{4}\sum_{n=0}^\infty \frac{(-1)^n}{(n + 3/2)3^n} t_n(2) =
  \frac{\sqrt{3}\pi^3}{216}$.
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter Finset
open scoped Nat Topology

/-! ### Helper Lemmas for Special Points and Scaling -/

private lemma arctan_sqrt_three_div_three :
    Real.arctan (Real.sqrt 3 / 3) = Real.pi / 6 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : Real.sqrt 3 / 3 = (Real.sqrt 3)⁻¹ := by
    field_simp [hs]
    linarith
  rw [heq, Real.arctan_inv_sqrt_three]

private lemma arctan_div_sqrt_three_div_three :
    Real.arctan (Real.sqrt 3 / 3) / (Real.sqrt 3 / 3) = Real.sqrt 3 * Real.pi / 6 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [arctan_sqrt_three_div_three]
  field_simp [hs]
  linarith

private lemma sqrt_three_div_three_ne_zero : Real.sqrt 3 / 3 ≠ 0 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  positivity

private lemma abs_sqrt_three_div_three_lt_one : |Real.sqrt 3 / 3| < 1 := by
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [abs_of_pos (by positivity)]
  have hs_lt : Real.sqrt 3 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma one_lt_abs_sqrt_three : 1 < |Real.sqrt 3| := by
  rw [abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

private lemma tendsto_eval_milgram_one {p : ℕ} (hp : 1 ≤ p) {c L : ℝ}
    (hc : ((p ! : ℝ) / 2 ^ p) * c = 1)
    (hL : (Real.pi / 4) ^ p * c = L) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))
      atTop (𝓝 L) := by
  have h := (Real.tendsto_sum_arctan_div_pow_of_abs_le_one hp one_ne_zero
    (by norm_num : |(1 : ℝ)| ≤ 1)).mul_const c
  rw [Real.arctan_one, div_one, hL] at h
  refine h.congr fun N ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun n _ ↦ ?_
  have h1 : (-(1 : ℝ) ^ 2) ^ n = (-1 : ℝ) ^ n := by norm_num
  rw [h1]
  calc
    ((p ! : ℝ) / 2 ^ p) *
        ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) * c =
      (((p ! : ℝ) / 2 ^ p) * c) *
        ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) := by ring
    _ = (-1 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) := by
        rw [hc, one_mul]

private lemma hasSum_eval_milgram_sqrt_three_div_three {p : ℕ} (hp : 1 ≤ p) {c L : ℝ}
    (hc : ((p ! : ℝ) / 2 ^ p) * c = 1)
    (hL : (Real.sqrt 3 * Real.pi / 6) ^ p * c = L) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n * Real.milgramConst n (p - 1) /
          (((n : ℝ) + (p : ℝ) / 2) * (3 : ℝ) ^ n))
      L := by
  have h := (Real.hasSum_arctan_div_pow hp sqrt_three_div_three_ne_zero
    abs_sqrt_three_div_three_lt_one).mul_right c
  rw [arctan_div_sqrt_three_div_three, hL] at h
  refine h.congr_fun fun n ↦ ?_
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hx2 : (-(Real.sqrt 3 / 3) ^ 2) ^ n = (-1 : ℝ) ^ n / (3 : ℝ) ^ n := by
    have hbase : -(Real.sqrt 3 / 3) ^ 2 = (-1 : ℝ) / 3 := by
      calc
        -(Real.sqrt 3 / 3) ^ 2 = -(Real.sqrt 3 * Real.sqrt 3) / 9 := by ring
        _ = -3 / 9 := by rw [hsq]
        _ = (-1 : ℝ) / 3 := by norm_num
    rw [hbase, div_pow]
  rw [hx2]
  calc
    (-1 : ℝ) ^ n * Real.milgramConst n (p - 1) /
        (((n : ℝ) + (p : ℝ) / 2) * (3 : ℝ) ^ n) =
      (((p ! : ℝ) / 2 ^ p) * c) *
        ((-1 : ℝ) ^ n * Real.milgramConst n (p - 1) /
          (((n : ℝ) + (p : ℝ) / 2) * (3 : ℝ) ^ n)) := by rw [hc, one_mul]
    _ = ((p ! : ℝ) / 2 ^ p) *
          ((-1 : ℝ) ^ n / (3 : ℝ) ^ n * Real.milgramConst n (p - 1) /
            ((n : ℝ) + (p : ℝ) / 2)) * c := by
        have hden : (n : ℝ) + (p : ℝ) / 2 ≠ 0 := by positivity
        have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
        field_simp

private lemma tendsto_abel_diff_milgram {p : ℕ} (hp : 1 ≤ p) {L : ℝ}
    (hL : (2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ) *
      (1 / 2 * (Real.pi / 4) ^ (p - 1) - (Real.pi / 4) ^ p) = L) :
    Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ n * (n : ℝ) * r ^ n * Real.milgramConst n (p - 1) /
          ((n : ℝ) + (p : ℝ) / 2))
      (𝓝[<] 1) (𝓝 L) := by
  have h := Real.tendsto_tsum_diff_milgram_series_nhdsWithin_lt hp
  rw [hL] at h
  refine h.congr fun r ↦ tsum_congr fun n ↦ ?_
  rw [neg_pow r n]
  ring

private lemma not_tendsto_milgram_neg_three {p : ℕ} (hp : 1 ≤ p) :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-3 : ℝ) ^ n * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))
      atTop (𝓝 L) := by
  have h := Real.not_tendsto_milgram_series_of_one_lt hp one_lt_abs_sqrt_three
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine fun ⟨L, hL⟩ ↦ h ⟨L, hL.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_⟩
  rw [hsq]

private lemma not_tendsto_diff_milgram_one {p : ℕ} (hp : 1 ≤ p) :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))
      atTop (𝓝 L) := by
  have h := Real.not_tendsto_diff_milgram_series_of_one_le hp (by norm_num : (1 : ℝ) ≤ |(1 : ℝ)|)
  refine fun ⟨L, hL⟩ ↦ h ⟨L, hL.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_⟩
  have h1 : (-(1 : ℝ) ^ 2) ^ n = (-1 : ℝ) ^ n := by norm_num
  rw [h1]
  ring

private lemma not_tendsto_diff_milgram_three {p : ℕ} (hp : 1 ≤ p) :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (3 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n (p - 1) /
          ((n : ℝ) + (p : ℝ) / 2))
      atTop (𝓝 L) := by
  have h := Real.not_tendsto_diff_milgram_series_of_one_le hp one_lt_abs_sqrt_three.le
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine fun ⟨L, hL⟩ ↦ h ⟨L, hL.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_⟩
  rw [hsq, neg_pow (3 : ℝ) n]
  ring

/-! ### Equations `\eqref{QZ1}`–`\eqref{QZ5}` -/

/-- Equation `\eqref{QZ1}` (`1-6.05.tex`, line 1417): for $0 < |x| < 1$,
$$\left(\frac{\arctan x}{x}\right)^2
  = \frac{1}{2} \sum_{n=0}^\infty \frac{(-x^2)^n}{n + 1} t_n(1).$$ -/
theorem eq_QZ1 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (1 / 2 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 1 / ((n : ℝ) + 1)))
      ((Real.arctan x / x) ^ 2) := by
  refine (Real.hasSum_arctan_div_pow (p := 2) (by decide) hx0 hx).congr_fun fun n ↦ ?_
  norm_num [Nat.factorial]

/-- Endpoint-inclusive partial-sum convergence for `\eqref{QZ1}` (`1-6.05.tex`, line 1417):
for $0 < |x| \le 1$. -/
theorem tendsto_sum_eq_QZ1 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (1 / 2 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 1 / ((n : ℝ) + 1)))
      atTop (𝓝 ((Real.arctan x / x) ^ 2)) := by
  refine (Real.tendsto_sum_arctan_div_pow_of_abs_le_one (p := 2) (by decide) hx0 hx).congr
    fun N ↦ sum_congr rfl fun n _ ↦ ?_
  norm_num [Nat.factorial]

/-- Equation `\eqref{QZ2}` (`1-6.05.tex`, line 1419): for $0 < |x| < 1$,
$$\left(\frac{\arctan x}{x}\right)^3
  = \frac{3}{4} \sum_{n=0}^\infty \frac{(-x^2)^n}{n + \frac{3}{2}} t_n(2).$$ -/
theorem eq_QZ2 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (3 / 4 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2)))
      ((Real.arctan x / x) ^ 3) := by
  refine (Real.hasSum_arctan_div_pow (p := 3) (by decide) hx0 hx).congr_fun fun n ↦ ?_
  norm_num [Nat.factorial]

/-- Endpoint-inclusive partial-sum convergence for `\eqref{QZ2}` (`1-6.05.tex`, line 1419):
for $0 < |x| \le 1$. -/
theorem tendsto_sum_eq_QZ2 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (3 / 4 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2)))
      atTop (𝓝 ((Real.arctan x / x) ^ 3)) := by
  refine (Real.tendsto_sum_arctan_div_pow_of_abs_le_one (p := 3) (by decide) hx0 hx).congr
    fun N ↦ sum_congr rfl fun n _ ↦ ?_
  norm_num [Nat.factorial]

/-- Equation `\eqref{QZ3}` (`1-6.05.tex`, line 1422): for $0 < |x| < 1$,
$$\left(\frac{\arctan x}{x}\right)^4
  = \frac{3}{2} \sum_{n=0}^\infty \frac{(-x^2)^n}{n + 2} t_n(3).$$ -/
theorem eq_QZ3 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (3 / 2 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 3 / ((n : ℝ) + 2)))
      ((Real.arctan x / x) ^ 4) := by
  refine (Real.hasSum_arctan_div_pow (p := 4) (by decide) hx0 hx).congr_fun fun n ↦ ?_
  norm_num [Nat.factorial]

/-- Endpoint-inclusive partial-sum convergence for `\eqref{QZ3}` (`1-6.05.tex`, line 1422):
for $0 < |x| \le 1$. -/
theorem tendsto_sum_eq_QZ3 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (3 / 2 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 3 / ((n : ℝ) + 2)))
      atTop (𝓝 ((Real.arctan x / x) ^ 4)) := by
  refine (Real.tendsto_sum_arctan_div_pow_of_abs_le_one (p := 4) (by decide) hx0 hx).congr
    fun N ↦ sum_congr rfl fun n _ ↦ ?_
  norm_num [Nat.factorial]

/-- Equation `\eqref{QZ4}` (`1-6.05.tex`, line 1425): for $0 < |x| < 1$,
$$\left(\frac{\arctan x}{x}\right)^5
  = \frac{15}{4} \sum_{n=0}^\infty \frac{(-x^2)^n}{n + \frac{5}{2}} t_n(4).$$ -/
theorem eq_QZ4 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (15 / 4 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 4 / ((n : ℝ) + 5 / 2)))
      ((Real.arctan x / x) ^ 5) := by
  refine (Real.hasSum_arctan_div_pow (p := 5) (by decide) hx0 hx).congr_fun fun n ↦ ?_
  norm_num [Nat.factorial]

/-- Endpoint-inclusive partial-sum convergence for `\eqref{QZ4}` (`1-6.05.tex`, line 1425):
for $0 < |x| \le 1$. -/
theorem tendsto_sum_eq_QZ4 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (15 / 4 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 4 / ((n : ℝ) + 5 / 2)))
      atTop (𝓝 ((Real.arctan x / x) ^ 5)) := by
  refine (Real.tendsto_sum_arctan_div_pow_of_abs_le_one (p := 5) (by decide) hx0 hx).congr
    fun N ↦ sum_congr rfl fun n _ ↦ ?_
  norm_num [Nat.factorial]

/-- Equation `\eqref{QZ5}` (`1-6.05.tex`, line 1428): for $0 < |x| < 1$,
$$\left(\frac{\arctan x}{x}\right)^6
  = \frac{45}{4} \sum_{n=0}^\infty \frac{(-x^2)^n}{n + 3} t_n(5).$$ -/
theorem eq_QZ5 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (45 / 4 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 5 / ((n : ℝ) + 3)))
      ((Real.arctan x / x) ^ 6) := by
  refine (Real.hasSum_arctan_div_pow (p := 6) (by decide) hx0 hx).congr_fun fun n ↦ ?_
  norm_num [Nat.factorial]

/-- Endpoint-inclusive partial-sum convergence for `\eqref{QZ5}` (`1-6.05.tex`, line 1428):
for $0 < |x| \le 1$. -/
theorem tendsto_sum_eq_QZ5 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (45 / 4 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 5 / ((n : ℝ) + 3)))
      atTop (𝓝 ((Real.arctan x / x) ^ 6)) := by
  refine (Real.tendsto_sum_arctan_div_pow_of_abs_le_one (p := 6) (by decide) hx0 hx).congr
    fun N ↦ sum_congr rfl fun n _ ↦ ?_
  norm_num [Nat.factorial]

/-! ### Special Evaluations at $x = 1$ and $x = \sqrt{3}/3$ -/

/-- Evaluation of `\eqref{QZ1}` at $x = 1$ (`1-6.05.tex`, line 1432):
$\sum_{n=0}^\infty \frac{(-1)^n}{n+1} t_n(1) = \frac{\pi^2}{8}$. -/
theorem tendsto_sum_milgram_one_eval_one :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Real.milgramConst n 1 / ((n : ℝ) + 1))
      atTop (𝓝 (Real.pi ^ 2 / 8)) := by
  simpa using tendsto_eval_milgram_one (p := 2) (by decide) (c := 2)
    (by norm_num [Nat.factorial]) (by ring)

/-- Evaluation of `\eqref{QZ1}` at $x = \sqrt{3}/3$ (`1-6.05.tex`, line 1434):
$\sum_{n=0}^\infty \frac{(-1)^n}{(n+1)3^n} t_n(1) = \frac{\pi^2}{6}$. -/
theorem hasSum_milgram_one_eval_sqrt_three_div_three :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 1 / (((n : ℝ) + 1) * (3 : ℝ) ^ n))
      (Real.pi ^ 2 / 6) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simpa using hasSum_eval_milgram_sqrt_three_div_three (p := 2) (by decide) (c := 2)
    (by norm_num [Nat.factorial]) (by
      calc
        (Real.sqrt 3 * Real.pi / 6) ^ 2 * 2 = (Real.sqrt 3 * Real.sqrt 3) * Real.pi ^ 2 / 18 := by
          ring
        _ = 3 * Real.pi ^ 2 / 18 := by rw [hsq]
        _ = Real.pi ^ 2 / 6 := by ring)

/-- Evaluation of `\eqref{QZ2}` at $x = 1$ (`1-6.05.tex`, line 1440):
$\sum_{n=0}^\infty \frac{(-1)^n}{n + \frac{3}{2}} t_n(2) = \frac{\pi^3}{48}$. -/
theorem tendsto_sum_milgram_two_eval_one :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2))
      atTop (𝓝 (Real.pi ^ 3 / 48)) := by
  simpa using tendsto_eval_milgram_one (p := 3) (by decide) (c := 4 / 3)
    (by norm_num [Nat.factorial]) (by ring)

/-- Evaluation of `\eqref{QZ2}` at $x = \sqrt{3}/3$ (`1-6.05.tex`, line 1442):
$\sum_{n=0}^\infty \frac{(-1)^n}{(n + \frac{3}{2})3^n} t_n(2) = \frac{\sqrt{3}\pi^3}{54}$. -/
theorem hasSum_milgram_two_eval_sqrt_three_div_three :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (3 : ℝ) ^ n))
      (Real.sqrt 3 * Real.pi ^ 3 / 54) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simpa using hasSum_eval_milgram_sqrt_three_div_three (p := 3) (by decide) (c := 4 / 3)
    (by norm_num [Nat.factorial]) (by
      calc
        (Real.sqrt 3 * Real.pi / 6) ^ 3 * (4 / 3) =
            (Real.sqrt 3 * Real.sqrt 3) * Real.sqrt 3 * Real.pi ^ 3 / 162 := by ring
        _ = 3 * Real.sqrt 3 * Real.pi ^ 3 / 162 := by rw [hsq]
        _ = Real.sqrt 3 * Real.pi ^ 3 / 54 := by ring)

/-- Evaluation of `\eqref{QZ3}` at $x = 1$ (`1-6.05.tex`, line 1447):
$\sum_{n=0}^\infty \frac{(-1)^n}{n + 2} t_n(3) = \frac{\pi^4}{384}$. -/
theorem tendsto_sum_milgram_three_eval_one :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Real.milgramConst n 3 / ((n : ℝ) + 2))
      atTop (𝓝 (Real.pi ^ 4 / 384)) := by
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using
    tendsto_eval_milgram_one (p := 4) (by decide) (c := 2 / 3)
      (by norm_num [Nat.factorial]) (by ring)

/-- Evaluation of `\eqref{QZ3}` at $x = \sqrt{3}/3$ (`1-6.05.tex`, line 1449):
$\sum_{n=0}^\infty \frac{(-1)^n}{(n + 2)3^n} t_n(3) = \frac{\pi^4}{216}$. -/
theorem hasSum_milgram_three_eval_sqrt_three_div_three :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 3 / (((n : ℝ) + 2) * (3 : ℝ) ^ n))
      (Real.pi ^ 4 / 216) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using
    hasSum_eval_milgram_sqrt_three_div_three (p := 4) (by decide) (c := 2 / 3)
      (by norm_num [Nat.factorial]) (by
        calc
          (Real.sqrt 3 * Real.pi / 6) ^ 4 * (2 / 3) =
              (Real.sqrt 3 * Real.sqrt 3) ^ 2 * Real.pi ^ 4 / 1944 := by ring
          _ = 3 ^ 2 * Real.pi ^ 4 / 1944 := by rw [hsq]
          _ = Real.pi ^ 4 / 216 := by ring)

/-- Evaluation of `\eqref{QZ4}` at $x = 1$ (`1-6.05.tex`, line 1454):
$\sum_{n=0}^\infty \frac{(-1)^n}{n + \frac{5}{2}} t_n(4) = \frac{\pi^5}{3840}$. -/
theorem tendsto_sum_milgram_four_eval_one :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Real.milgramConst n 4 / ((n : ℝ) + 5 / 2))
      atTop (𝓝 (Real.pi ^ 5 / 3840)) := by
  simpa using tendsto_eval_milgram_one (p := 5) (by decide) (c := 4 / 15)
    (by norm_num [Nat.factorial]) (by ring)

/-- Evaluation of `\eqref{QZ4}` at $x = \sqrt{3}/3$ (`1-6.05.tex`, line 1456):
$\sum_{n=0}^\infty \frac{(-1)^n}{(n + \frac{5}{2})3^n} t_n(4) = \frac{\sqrt{3}\pi^5}{3240}$. -/
theorem hasSum_milgram_four_eval_sqrt_three_div_three :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 4 / (((n : ℝ) + 5 / 2) * (3 : ℝ) ^ n))
      (Real.sqrt 3 * Real.pi ^ 5 / 3240) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simpa using hasSum_eval_milgram_sqrt_three_div_three (p := 5) (by decide) (c := 4 / 15)
    (by norm_num [Nat.factorial]) (by
      calc
        (Real.sqrt 3 * Real.pi / 6) ^ 5 * (4 / 15) =
            (Real.sqrt 3 * Real.sqrt 3) ^ 2 * Real.sqrt 3 * Real.pi ^ 5 / 29160 := by ring
        _ = 3 ^ 2 * Real.sqrt 3 * Real.pi ^ 5 / 29160 := by rw [hsq]
        _ = Real.sqrt 3 * Real.pi ^ 5 / 3240 := by ring)

/-- Evaluation of `\eqref{QZ5}` at $x = 1$ (`1-6.05.tex`, line 1461):
$\sum_{n=0}^\infty \frac{(-1)^n}{n + 3} t_n(5) = \frac{\pi^6}{46080}$. -/
theorem tendsto_sum_milgram_five_eval_one :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Real.milgramConst n 5 / ((n : ℝ) + 3))
      atTop (𝓝 (Real.pi ^ 6 / 46080)) := by
  simpa [show (6 : ℝ) / 2 = 3 by norm_num] using
    tendsto_eval_milgram_one (p := 6) (by decide) (c := 4 / 45)
      (by norm_num [Nat.factorial]) (by ring)

/-- Evaluation of `\eqref{QZ5}` at $x = \sqrt{3}/3$ (`1-6.05.tex`, line 1463):
$\sum_{n=0}^\infty \frac{(-1)^n}{(n + 3)3^n} t_n(5) = \frac{\pi^6}{19440}$. -/
theorem hasSum_milgram_five_eval_sqrt_three_div_three :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.milgramConst n 5 / (((n : ℝ) + 3) * (3 : ℝ) ^ n))
      (Real.pi ^ 6 / 19440) := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  simpa [show (6 : ℝ) / 2 = 3 by norm_num] using
    hasSum_eval_milgram_sqrt_three_div_three (p := 6) (by decide) (c := 4 / 45)
      (by norm_num [Nat.factorial]) (by
        calc
          (Real.sqrt 3 * Real.pi / 6) ^ 6 * (4 / 45) =
              (Real.sqrt 3 * Real.sqrt 3) ^ 3 * Real.pi ^ 6 / 524880 := by ring
          _ = 3 ^ 3 * Real.pi ^ 6 / 524880 := by rw [hsq]
          _ = Real.pi ^ 6 / 19440 := by ring)

/-! ### Radial Abel Limits for Differentiated Series at $x = 1$ -/

/-- Radial Abel limit as $r \to 1^-$ for the differentiated `\eqref{QZ1}` series at $x = 1$
(`1-6.05.tex`, line 1437): $\lim_{r \to 1^-} \sum_{n=0}^\infty \frac{(-1)^n n r^n}{n+1} t_n(1) =
\frac{\pi}{4} - \frac{\pi^2}{8}$. -/
theorem tendsto_abel_diff_milgram_one :
    Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ n * (n : ℝ) * r ^ n * Real.milgramConst n 1 / ((n : ℝ) + 1))
      (𝓝[<] 1) (𝓝 (Real.pi / 4 - Real.pi ^ 2 / 8)) := by
  simpa using tendsto_abel_diff_milgram (p := 2) (by decide)
    (by norm_num [Nat.factorial]; ring)

/-- Radial Abel limit as $r \to 1^-$ for the differentiated `\eqref{QZ2}` series at $x = 1$
(`1-6.05.tex`, line 1444): $\lim_{r \to 1^-} \sum_{n=0}^\infty \frac{(-1)^n n r^n}{n+\frac{3}{2}}
t_n(2) = \frac{\pi^2}{16} - \frac{\pi^3}{32}$. -/
theorem tendsto_abel_diff_milgram_two :
    Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ n * (n : ℝ) * r ^ n * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2))
      (𝓝[<] 1) (𝓝 (Real.pi ^ 2 / 16 - Real.pi ^ 3 / 32)) := by
  simpa using tendsto_abel_diff_milgram (p := 3) (by decide)
    (by norm_num [Nat.factorial]; ring)

/-- Radial Abel limit as $r \to 1^-$ for the differentiated `\eqref{QZ3}` series at $x = 1$
(`1-6.05.tex`, line 1451): $\lim_{r \to 1^-} \sum_{n=0}^\infty \frac{(-1)^n n r^n}{n+2} t_n(3) =
\frac{\pi^3}{96} - \frac{\pi^4}{192}$. -/
theorem tendsto_abel_diff_milgram_three :
    Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ n * (n : ℝ) * r ^ n * Real.milgramConst n 3 / ((n : ℝ) + 2))
      (𝓝[<] 1) (𝓝 (Real.pi ^ 3 / 96 - Real.pi ^ 4 / 192)) := by
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using
    tendsto_abel_diff_milgram (p := 4) (by decide)
      (by norm_num [Nat.factorial]; ring)

/-- Radial Abel limit as $r \to 1^-$ for the differentiated `\eqref{QZ4}` series at $x = 1$
(`1-6.05.tex`, line 1458): $\lim_{r \to 1^-} \sum_{n=0}^\infty \frac{(-1)^n n r^n}{n+\frac{5}{2}}
t_n(4) = \frac{\pi^4}{768} - \frac{\pi^5}{1536}$. -/
theorem tendsto_abel_diff_milgram_four :
    Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ n * (n : ℝ) * r ^ n * Real.milgramConst n 4 / ((n : ℝ) + 5 / 2))
      (𝓝[<] 1) (𝓝 (Real.pi ^ 4 / 768 - Real.pi ^ 5 / 1536)) := by
  simpa using tendsto_abel_diff_milgram (p := 5) (by decide)
    (by norm_num [Nat.factorial]; ring)

/-- Radial Abel limit as $r \to 1^-$ for the differentiated `\eqref{QZ5}` series at $x = 1$
(`1-6.05.tex`, line 1465): $\lim_{r \to 1^-} \sum_{n=0}^\infty \frac{(-1)^n n r^n}{n+3} t_n(5) =
\frac{(2 - \pi)\pi^5}{15360}$. -/
theorem tendsto_abel_diff_milgram_five :
    Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ,
        (-1 : ℝ) ^ n * (n : ℝ) * r ^ n * Real.milgramConst n 5 / ((n : ℝ) + 3))
      (𝓝[<] 1) (𝓝 ((2 - Real.pi) * Real.pi ^ 5 / 15360)) := by
  simpa [show (6 : ℝ) / 2 = 3 by norm_num] using
    tendsto_abel_diff_milgram (p := 6) (by decide)
      (by norm_num [Nat.factorial]; ring)

/-! ### Divergence Theorems at $x = \sqrt{3}$ and for Differentiated Series -/

/-- Divergence of the $x = \sqrt{3}$ series on line 1433 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-3)^n}{n+1} t_n(1)$ diverges. -/
theorem not_tendsto_sum_milgram_one_neg_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-3 : ℝ) ^ n * Real.milgramConst n 1 / ((n : ℝ) + 1))
      atTop (𝓝 L) := by
  simpa using not_tendsto_milgram_neg_three (p := 2) (by decide)

/-- Divergence of the $x = \sqrt{3}$ series on line 1441 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-3)^n}{n+\frac{3}{2}} t_n(2)$ diverges. -/
theorem not_tendsto_sum_milgram_two_neg_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-3 : ℝ) ^ n * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2))
      atTop (𝓝 L) := by
  simpa using not_tendsto_milgram_neg_three (p := 3) (by decide)

/-- Divergence of the $x = \sqrt{3}$ series on line 1448 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-3)^n}{n+2} t_n(3)$ diverges. -/
theorem not_tendsto_sum_milgram_three_neg_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-3 : ℝ) ^ n * Real.milgramConst n 3 / ((n : ℝ) + 2))
      atTop (𝓝 L) := by
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using
    not_tendsto_milgram_neg_three (p := 4) (by decide)

/-- Divergence of the $x = \sqrt{3}$ series on line 1455 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-3)^n}{n+\frac{5}{2}} t_n(4)$ diverges. -/
theorem not_tendsto_sum_milgram_four_neg_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-3 : ℝ) ^ n * Real.milgramConst n 4 / ((n : ℝ) + 5 / 2))
      atTop (𝓝 L) := by
  simpa using not_tendsto_milgram_neg_three (p := 5) (by decide)

/-- Divergence of the $x = \sqrt{3}$ series on line 1462 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-3)^n}{n+3} t_n(5)$ diverges. -/
theorem not_tendsto_sum_milgram_five_neg_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-3 : ℝ) ^ n * Real.milgramConst n 5 / ((n : ℝ) + 3))
      atTop (𝓝 L) := by
  simpa [show (6 : ℝ) / 2 = 3 by norm_num] using
    not_tendsto_milgram_neg_three (p := 6) (by decide)

/-- Divergence of the differentiated series at $x = 1$ on line 1437 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n n}{n+1} t_n(1)$ diverges as an ordinary sum. -/
theorem not_tendsto_sum_diff_milgram_one_at_one :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 1 / ((n : ℝ) + 1))
      atTop (𝓝 L) := by
  simpa using not_tendsto_diff_milgram_one (p := 2) (by decide)

/-- Divergence of the differentiated series at $x = 1$ on line 1444 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n n}{n+\frac{3}{2}} t_n(2)$ diverges as an ordinary sum. -/
theorem not_tendsto_sum_diff_milgram_two_at_one :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2))
      atTop (𝓝 L) := by
  simpa using not_tendsto_diff_milgram_one (p := 3) (by decide)

/-- Divergence of the differentiated series at $x = 1$ on line 1451 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n n}{n+2} t_n(3)$ diverges as an ordinary sum. -/
theorem not_tendsto_sum_diff_milgram_three_at_one :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 3 / ((n : ℝ) + 2))
      atTop (𝓝 L) := by
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using
    not_tendsto_diff_milgram_one (p := 4) (by decide)

/-- Divergence of the differentiated series at $x = 1$ on line 1458 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n n}{n+\frac{5}{2}} t_n(4)$ diverges as an ordinary sum. -/
theorem not_tendsto_sum_diff_milgram_four_at_one :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 4 / ((n : ℝ) + 5 / 2))
      atTop (𝓝 L) := by
  simpa using not_tendsto_diff_milgram_one (p := 5) (by decide)

/-- Divergence of the differentiated series at $x = 1$ on line 1465 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n n}{n+3} t_n(5)$ diverges as an ordinary sum. -/
theorem not_tendsto_sum_diff_milgram_five_at_one :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 5 / ((n : ℝ) + 3))
      atTop (𝓝 L) := by
  simpa [show (6 : ℝ) / 2 = 3 by norm_num] using
    not_tendsto_diff_milgram_one (p := 6) (by decide)

/-- Divergence of the differentiated series at $x = \sqrt{3}$ on line 1438 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n 3^n n}{n+1} t_n(1)$ diverges. -/
theorem not_tendsto_sum_diff_milgram_one_at_sqrt_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (3 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 1 / ((n : ℝ) + 1))
      atTop (𝓝 L) := by
  simpa using not_tendsto_diff_milgram_three (p := 2) (by decide)

/-- Divergence of the differentiated series at $x = \sqrt{3}$ on line 1445 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n 3^n n}{n+\frac{3}{2}} t_n(2)$ diverges. -/
theorem not_tendsto_sum_diff_milgram_two_at_sqrt_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (3 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2))
      atTop (𝓝 L) := by
  simpa using not_tendsto_diff_milgram_three (p := 3) (by decide)

/-- Divergence of the differentiated series at $x = \sqrt{3}$ on line 1452 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n 3^n n}{n+2} t_n(3)$ diverges. -/
theorem not_tendsto_sum_diff_milgram_three_at_sqrt_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (3 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 3 / ((n : ℝ) + 2))
      atTop (𝓝 L) := by
  simpa [show (4 : ℝ) / 2 = 2 by norm_num] using
    not_tendsto_diff_milgram_three (p := 4) (by decide)

/-- Divergence of the differentiated series at $x = \sqrt{3}$ on line 1459 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n 3^n n}{n+\frac{5}{2}} t_n(4)$ diverges. -/
theorem not_tendsto_sum_diff_milgram_four_at_sqrt_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (3 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 4 / ((n : ℝ) + 5 / 2))
      atTop (𝓝 L) := by
  simpa using not_tendsto_diff_milgram_three (p := 5) (by decide)

/-- Divergence of the differentiated series at $x = \sqrt{3}$ on line 1466 of `1-6.05.tex`:
$\sum_{n=0}^\infty \frac{(-1)^n 3^n n}{n+3} t_n(5)$ diverges. -/
theorem not_tendsto_sum_diff_milgram_five_at_sqrt_three :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (3 : ℝ) ^ n * (n : ℝ) * Real.milgramConst n 5 / ((n : ℝ) + 3))
      atTop (𝓝 L) := by
  simpa [show (6 : ℝ) / 2 = 3 by norm_num] using
    not_tendsto_diff_milgram_three (p := 6) (by decide)

/-! ### Proposition `\label{HDS}` (`\eqref{HD1}` and `\eqref{HD2}`) -/

/-- `HasSum` form of `\eqref{HD1}` in Proposition `\label{HDS}` (`1-6.05.tex`, line 1471, indexed
from $n = 0$ via $n \mapsto n + 1$): for $0 < |x| < 1$,
$$\sum_{n=0}^\infty \frac{(-1)^n h_{n+1} x^{2n}}{n + 1} = \left(\frac{\arctan x}{x}\right)^2.$$ -/
theorem proposition_HDS_1_hasSum {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * x ^ (2 * n) / ((n : ℝ) + 1))
      ((Real.arctan x / x) ^ 2) := by
  refine (eq_QZ1 hx0 hx).congr_fun fun n ↦ ?_
  rw [Real.milgramConst_one_right, neg_pow (x ^ 2) n, ← pow_mul]
  ring

/-- Proposition `\label{HDS}`, equation `\eqref{HD1}` (`1-6.05.tex`, line 1471): for $0 < |x| < 1$,
$$\sum_{n=0}^\infty \frac{(-1)^n h_{n+1} x^{2n}}{n + 1}
  = \frac{1}{2} \sum_{n=0}^\infty \frac{(-x^2)^n t_n(1)}{n + 1}.$$ -/
theorem proposition_HDS_1 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * x ^ (2 * n) / ((n : ℝ) + 1)) =
      (1 / 2 : ℝ) * ∑' n : ℕ, (-x ^ 2) ^ n * Real.milgramConst n 1 / ((n : ℝ) + 1) := by
  rw [(proposition_HDS_1_hasSum hx0 hx).tsum_eq, ← tsum_mul_left, (eq_QZ1 hx0 hx).tsum_eq]

/-- Endpoint-inclusive partial-sum convergence for `\eqref{HD1}` (`1-6.05.tex`, line 1471):
for $0 < |x| \le 1$. -/
theorem proposition_HDS_1_tendsto {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * x ^ (2 * n) / ((n : ℝ) + 1))
      atTop (𝓝 ((Real.arctan x / x) ^ 2)) := by
  refine (tendsto_sum_eq_QZ1 hx0 hx).congr fun N ↦ sum_congr rfl fun n _ ↦ ?_
  rw [Real.milgramConst_one_right, neg_pow (x ^ 2) n, ← pow_mul]
  ring

/-- `HasSum` form of `\eqref{HD2}` in Proposition `\label{HDS}` (`1-6.05.tex`, line 1474, indexed
from $n = 0$ via $j \mapsto n + 1$): for $0 < |x| < 1$,
$$\sum_{n=0}^\infty \frac{(-1)^n}{2n + 3} \left(\sum_{i=1}^{n+1} \frac{h_i}{i}\right) x^{2n}
  = \frac{1}{3} \left(\frac{\arctan x}{x}\right)^3.$$ -/
theorem proposition_HDS_2_hasSum {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / (2 * (n : ℝ) + 3) *
          (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) * x ^ (2 * n))
      ((1 / 3 : ℝ) * (Real.arctan x / x) ^ 3) := by
  refine ((eq_QZ2 hx0 hx).mul_left (1 / 3 : ℝ)).congr_fun fun n ↦ ?_
  rw [Real.milgramConst_two_right, neg_pow (x ^ 2) n, ← pow_mul]
  have hn1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Proposition `\label{HDS}`, equation `\eqref{HD2}` (`1-6.05.tex`, line 1474): for $0 < |x| < 1$,
$$\sum_{n=0}^\infty \frac{(-1)^n}{2n + 3} \left(\sum_{i=1}^{n+1} \frac{h_i}{i}\right) x^{2n}
  = \frac{1}{4} \sum_{n=0}^\infty \frac{(-x^2)^n t_n(2)}{n + \frac{3}{2}}.$$ -/
theorem proposition_HDS_2 {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n / (2 * (n : ℝ) + 3) *
        (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) * x ^ (2 * n)) =
      (1 / 4 : ℝ) * ∑' n : ℕ, (-x ^ 2) ^ n * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2) := by
  rw [(proposition_HDS_2_hasSum hx0 hx).tsum_eq, ← tsum_mul_left]
  have h4 : HasSum
      (fun n : ℕ ↦ (1 / 4 : ℝ) * ((-x ^ 2) ^ n * Real.milgramConst n 2 / ((n : ℝ) + 3 / 2)))
      ((1 / 3 : ℝ) * (Real.arctan x / x) ^ 3) := by
    refine ((eq_QZ2 hx0 hx).mul_left (1 / 3 : ℝ)).congr_fun fun n ↦ ?_
    ring
  exact h4.tsum_eq.symm

/-- Endpoint-inclusive partial-sum convergence for `\eqref{HD2}` (`1-6.05.tex`, line 1474):
for $0 < |x| \le 1$. -/
theorem proposition_HDS_2_tendsto {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (2 * (n : ℝ) + 3) *
          (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) * x ^ (2 * n))
      atTop (𝓝 ((1 / 3 : ℝ) * (Real.arctan x / x) ^ 3)) := by
  refine ((tendsto_sum_eq_QZ2 hx0 hx).const_mul (1 / 3 : ℝ)).congr fun N ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Real.milgramConst_two_right, neg_pow (x ^ 2) n, ← pow_mul]
  have hn1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Final Proposition: Evaluations of `\eqref{HD1}` and `\eqref{HD2}` -/

/-- Evaluation of `\eqref{HD1}` at $x = 1$ (`1-6.05.tex`, lines 1490–1491):
$$\sum_{n=0}^\infty \frac{(-1)^n h_{n+1}}{n + 1} = \frac{\pi^2}{16}.$$ -/
theorem tendsto_sum_oddHarmonic_div_one_add :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 / ((n : ℝ) + 1))
      atTop (𝓝 (Real.pi ^ 2 / 16)) := by
  have h := proposition_HDS_1_tendsto one_ne_zero (by norm_num : |(1 : ℝ)| ≤ 1)
  rw [Real.arctan_one, div_one, show (Real.pi / 4) ^ 2 = Real.pi ^ 2 / 16 by ring] at h
  refine h.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_
  simp

/-- Divergence of `\eqref{HD1}` at $x = \sqrt{3}$ (`1-6.05.tex`, lines 1492–1493):
$\sum_{n=0}^\infty \frac{(-1)^n h_{n+1} 3^n}{n + 1}$ diverges. -/
theorem not_tendsto_sum_oddHarmonic_mul_three_pow_div :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * (3 : ℝ) ^ n / ((n : ℝ) + 1))
      atTop (𝓝 L) := by
  refine fun ⟨L, hL⟩ ↦ not_tendsto_sum_milgram_one_neg_three ⟨2 * L, ?_⟩
  have h2 := hL.const_mul 2
  refine h2.congr fun N ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Real.milgramConst_one_right, neg_pow (3 : ℝ) n]
  ring

/-- Evaluation of `\eqref{HD1}` at $x = \sqrt{3}/3$ (`1-6.05.tex`, lines 1494–1495):
$$\sum_{n=0}^\infty \frac{(-1)^n h_{n+1}}{3^n (n + 1)} = \frac{\pi^2}{12}.$$ -/
theorem hasSum_oddHarmonic_div_three_pow_mul :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 / ((3 : ℝ) ^ n * ((n : ℝ) + 1)))
      (Real.pi ^ 2 / 12) := by
  rw [show Real.pi ^ 2 / 12 = (1 / 2 : ℝ) * (Real.pi ^ 2 / 6) by ring]
  refine (hasSum_milgram_one_eval_sqrt_three_div_three.mul_left (1 / 2 : ℝ)).congr_fun fun n ↦ ?_
  rw [Real.milgramConst_one_right]
  ring

/-- `tsum` equality on lines 1494–1495 of `1-6.05.tex`:
$$\sum_{n=0}^\infty \frac{(-1)^n h_{n+1}}{3^n (n + 1)}
  = \frac{1}{2} \sum_{n=0}^\infty \frac{(-1)^n}{(n + 1) 3^n} t_n(1).$$ -/
theorem tsum_oddHarmonic_div_three_pow_mul_eq :
    (∑' n : ℕ, (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 / ((3 : ℝ) ^ n * ((n : ℝ) + 1))) =
      (1 / 2 : ℝ) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 1 / (((n : ℝ) + 1) * (3 : ℝ) ^ n) := by
  rw [hasSum_oddHarmonic_div_three_pow_mul.tsum_eq,
    hasSum_milgram_one_eval_sqrt_three_div_three.tsum_eq]
  ring

/-- Evaluation of `\eqref{HD2}` at $x = 1$ (`1-6.05.tex`, lines 1496–1497):
$$\sum_{n=0}^\infty \frac{(-1)^n}{2n + 3} \sum_{i=1}^{n+1} \frac{h_i}{i} = \frac{\pi^3}{192}.$$ -/
theorem tendsto_sum_nested_oddHarmonic_at_one :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (2 * (n : ℝ) + 3) *
          ∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ))
      atTop (𝓝 (Real.pi ^ 3 / 192)) := by
  have h := proposition_HDS_2_tendsto one_ne_zero (by norm_num : |(1 : ℝ)| ≤ 1)
  rw [Real.arctan_one, div_one,
    show (1 / 3 : ℝ) * (Real.pi / 4) ^ 3 = Real.pi ^ 3 / 192 by ring] at h
  refine h.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_
  simp

/-- Divergence of `\eqref{HD2}` at $x = \sqrt{3}$ (`1-6.05.tex`, lines 1499–1500):
$\sum_{n=0}^\infty \frac{(-1)^n}{2n + 3} \left(\sum_{i=1}^{n+1} \frac{h_i}{i}\right) 3^{n+1}$
diverges. -/
theorem not_tendsto_sum_nested_oddHarmonic_mul_three_pow :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / (2 * (n : ℝ) + 3) *
          (∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) * (3 : ℝ) ^ (n + 1))
      atTop (𝓝 L) := by
  refine fun ⟨L, hL⟩ ↦ not_tendsto_sum_milgram_two_neg_three ⟨(4 / 3 : ℝ) * L, ?_⟩
  have h4 := hL.const_mul (4 / 3 : ℝ)
  refine h4.congr fun N ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [Real.milgramConst_two_right, neg_pow (3 : ℝ) n, pow_succ]
  have hn1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Evaluation of `\eqref{HD2}` at $x = \sqrt{3}/3$ (`1-6.05.tex`, lines 1502–1503):
$$3 \sum_{n=0}^\infty \frac{(-1)^n}{2n + 3} \sum_{i=1}^{n+1} \frac{h_i}{i \cdot 3^{n+1}}
  = \frac{\sqrt{3}\pi^3}{216}.$$ -/
theorem hasSum_three_mul_nested_oddHarmonic_div_three_pow :
    HasSum
      (fun n : ℕ ↦
        3 * ((-1 : ℝ) ^ n / (2 * (n : ℝ) + 3) *
          ∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / ((i : ℝ) * (3 : ℝ) ^ (n + 1))))
      (Real.sqrt 3 * Real.pi ^ 3 / 216) := by
  rw [show Real.sqrt 3 * Real.pi ^ 3 / 216 = (1 / 4 : ℝ) * (Real.sqrt 3 * Real.pi ^ 3 / 54) by
    ring]
  refine (hasSum_milgram_two_eval_sqrt_three_div_three.mul_left (1 / 4 : ℝ)).congr_fun fun n ↦ ?_
  simp_rw [← div_div]
  rw [Real.milgramConst_two_right, ← sum_div, pow_succ]
  have hn1 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 3 / 2 ≠ 0 := by positivity
  have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

/-- `tsum` equality on lines 1502–1503 of `1-6.05.tex`:
$$3 \sum_{n=0}^\infty \frac{(-1)^n}{2n + 3} \sum_{i=1}^{n+1} \frac{h_i}{i \cdot 3^{n+1}}
  = \frac{1}{4} \sum_{n=0}^\infty \frac{(-1)^n}{(n + \frac{3}{2}) 3^n} t_n(2).$$ -/
theorem tsum_three_mul_nested_oddHarmonic_div_three_pow_eq :
    3 * (∑' n : ℕ,
      (-1 : ℝ) ^ n / (2 * (n : ℝ) + 3) *
        ∑ i ∈ Finset.Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / ((i : ℝ) * (3 : ℝ) ^ (n + 1))) =
      (1 / 4 : ℝ) *
        ∑' n : ℕ, (-1 : ℝ) ^ n * Real.milgramConst n 2 / (((n : ℝ) + 3 / 2) * (3 : ℝ) ^ n) := by
  rw [← tsum_mul_left, hasSum_three_mul_nested_oddHarmonic_div_three_pow.tsum_eq,
    hasSum_milgram_two_eval_sqrt_three_div_three.tsum_eq]
  ring

end Papers.arxiv_2308_01583
