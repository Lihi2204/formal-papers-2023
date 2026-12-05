module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andoni Zozaya, "A remark on Ado's Theorem
   for principal ideal domains", arXiv:2310.09867, https://arxiv.org/abs/2310.09867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CentralBinomial
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import Mathlib.Data.Finsupp.Weight

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Burde's Constant and the Weighted PBW Monomial Bound

This module formalizes the analytic and combinatorial bounds underlying the quantitative nilpotent
and principal ideal domain Ado bounds in Andoni Zozaya's *"A remark on Ado's Theorem for principal
ideal domains"* (`arXiv:2310.09867`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09867.burdeEta`, `Papers.arxiv_2310_09867.burdeEta_def`:
  Burde's constant $\eta = \sqrt{2 / \pi} \prod_{l = 0}^\infty 2^{l + 1} / (2^{l + 1} - 1)$.
- `Papers.arxiv_2310_09867.multipliable_burdeProduct`,
  `Papers.arxiv_2310_09867.tsum_partition_half_eq_burdeProduct`: unconditional convergence of the
  infinite product and equality with $\sum_{j = 0}^\infty p(j) (1 / 2)^j$.
- `Papers.arxiv_2310_09867.burdeEta_pos`, `Papers.arxiv_2310_09867.burdeEta_lt`,
  `Papers.arxiv_2310_09867.burdeEta_gt`: positivity and enclosure $2.762 < \eta < 2.763$.
- `Papers.arxiv_2310_09867.burdeBound`, `Papers.arxiv_2310_09867.burdeBound_def`,
  `Papers.arxiv_2310_09867.burdeBound_pos`, `Papers.arxiv_2310_09867.burdeBound_mono`:
  Burde's rank bound $\eta \cdot 2^r / \sqrt{r}$, positivity, and monotonicity on $r \ge 1$.
- `Papers.arxiv_2310_09867.choose_le_sqrt_two_div_pi_mul_two_pow_div_sqrt`: uniform upper bound
  $\binom{r}{k} \le \sqrt{2 / \pi} \cdot 2^r / \sqrt{r}$ for $r \ge 1$.
- `Papers.arxiv_2310_09867.card_finsupp_weight_le_burdeBound`: Burde's upper bound
  $|\{\alpha \in \mathbb{N}_0^r \mid \sum_i \alpha_i w_i \le c\}| \le \eta \cdot 2^r / \sqrt{r}$.

## Source correspondence

Source file: `main.tex`:
- Lines 166–168, 298–300: `burdeEta`, `burdeBound`,
  `multipliable_burdeProduct`, `tsum_partition_half_eq_burdeProduct`, `burdeEta_lt`, `burdeEta_gt`,
  `choose_le_sqrt_two_div_pi_mul_two_pow_div_sqrt`, `card_finsupp_weight_le_burdeBound`.
- Lines 177–182, 498–503: `burdeBound_pos`, `burdeBound_mono`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Topology

namespace Papers.arxiv_2310_09867

/-! ### Section 1: Burde's constant `burdeEta` and `burdeBound` -/

private noncomputable def burdeFactor (l : ℕ) : ℝ := (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1)

private lemma burdeFactor_eq_inv_one_sub (l : ℕ) :
    (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1) = ((1 - (1 / 2 : ℝ) ^ (l + 1)) ^ 1)⁻¹ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (l + 1) := by positivity
  have hsub : (0 : ℝ) < (2 : ℝ) ^ (l + 1) - 1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero l))
  rw [pow_one, one_div, inv_pow]; field_simp [h2pos.ne', hsub.ne']

private lemma one_le_burdeFactor (l : ℕ) : 1 ≤ burdeFactor l := by
  dsimp only [burdeFactor]
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (l + 1) :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (Nat.succ_ne_zero l)
  rw [le_div_iff₀ (sub_pos.mpr h2gt1)]; linarith

/-- Burde's constant $\eta = \sqrt{2 / \pi} \prod_{l = 0}^\infty \frac{2^{l + 1}}{2^{l + 1} - 1}$
governing the quantitative nilpotent and principal ideal domain Ado representation degree bounds. -/
noncomputable def burdeEta : ℝ :=
  Real.sqrt (2 / Real.pi) * ∏' l : ℕ, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1)

/-- Definitional unfolding of `burdeEta`. -/
theorem burdeEta_def :
    burdeEta = Real.sqrt (2 / Real.pi) * ∏' l : ℕ, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1) :=
  rfl

/-- The Euler product $\prod_{l = 0}^\infty \frac{2^{l + 1}}{2^{l + 1} - 1}$ appearing in
`burdeEta` is unconditionally multipliable over $\mathbb{R}$. -/
theorem multipliable_burdeProduct :
    Multipliable (fun l : ℕ ↦ (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1)) :=
  (Combinatorics.multipliable_real_inv_one_sub_pow
    (Combinatorics.hasPolyWeightGrowth_const 1) (q := (1 / 2 : ℝ)) (by norm_num)).congr
    fun l ↦ (burdeFactor_eq_inv_one_sub l).symm

/-- Euler's partition generating series evaluated at $q = 1 / 2$ equals the infinite product in
`burdeEta`. -/
theorem tsum_partition_half_eq_burdeProduct :
    (∑' j : ℕ, (Combinatorics.weightedPartitionCount (fun _ ↦ 1) j : ℝ) * (1 / 2 : ℝ) ^ j) =
      ∏' l : ℕ, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1) := by
  rw [Combinatorics.tsum_real_weightedPartitionCount_eq_tprod
    (Combinatorics.hasPolyWeightGrowth_const 1) (q := (1 / 2 : ℝ)) (by norm_num)]
  exact tprod_congr fun l ↦ (burdeFactor_eq_inv_one_sub l).symm

/-- Burde's constant `burdeEta` is strictly positive. -/
theorem burdeEta_pos : 0 < burdeEta := by
  rw [burdeEta_def, ← tsum_partition_half_eq_burdeProduct]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos))
    (Combinatorics.tsum_real_weightedPartitionCount_pos
      (Combinatorics.hasPolyWeightGrowth_const 1) (by norm_num))

private lemma prod_range_mono_burdeFactor {N M : ℕ} (hNM : N ≤ M) :
    (∏ l ∈ Finset.range N, burdeFactor l) ≤ ∏ l ∈ Finset.range M, burdeFactor l := by
  induction hNM with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Finset.prod_range_succ]
    exact ih.trans (le_mul_of_one_le_right
      (Finset.prod_nonneg fun l _ ↦ (zero_lt_one.trans_le (one_le_burdeFactor l)).le)
      (one_le_burdeFactor m))

private lemma prod_range_le_burdeProduct (N : ℕ) :
    (∏ l ∈ Finset.range N, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1)) ≤
      ∏' l : ℕ, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1) := by
  have hprod : HasProd burdeFactor (∏' l : ℕ, burdeFactor l) := multipliable_burdeProduct.hasProd
  refine ge_of_tendsto hprod.tendsto_prod_nat ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hM using prod_range_mono_burdeFactor hM

private lemma two_le_burdeProduct :
    (2 : ℝ) ≤ ∏' l : ℕ, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1) := by
  have h1 := prod_range_le_burdeProduct 1; norm_num [Finset.prod_range_one] at h1; exact h1

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} (ha0 : ∀ m, 0 ≤ a m) (ha1 : ∀ m, a m ≤ 1) :
    ∀ M : ℕ, 1 - (∑ m ∈ Finset.range M, a m) ≤ ∏ m ∈ Finset.range M, (1 - a m)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hmul := mul_le_mul_of_nonneg_right
      (one_sub_sum_le_prod_one_sub ha0 ha1 M) (sub_nonneg.mpr (ha1 M))
    have hquad := mul_nonneg (Finset.sum_nonneg fun m _ ↦ ha0 m : 0 ≤ ∑ m ∈ Finset.range M, a m)
      (ha0 M)
    nlinarith

private lemma sum_half_pow_eight_add :
    ∀ M : ℕ, (∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (8 + m)) = (1 / 128 : ℝ) - (1 / 2 : ℝ) ^ (7 + M)
  | 0 => by norm_num
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_half_pow_eight_add M,
      show 8 + M = 7 + M + 1 by omega, show 7 + (M + 1) = 7 + M + 1 by omega, pow_succ]; ring

private lemma burdeProduct_le_prod_seven :
    (∏' l : ℕ, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1)) ≤
      (∏ l ∈ Finset.range 7, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1)) * (128 / 127 : ℝ) := by
  have hprod : HasProd burdeFactor (∏' l : ℕ, burdeFactor l) := multipliable_burdeProduct.hasProd
  refine le_of_tendsto (hprod.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 7))
    (Filter.Eventually.of_forall fun M ↦ ?_)
  dsimp only [Function.comp_apply]; rw [add_comm M 7, Finset.prod_range_add]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun l _ ↦ (zero_lt_one.trans_le (one_le_burdeFactor l)).le)
  have htail_inv : (∏ m ∈ Finset.range M, burdeFactor (7 + m))⁻¹ =
      ∏ m ∈ Finset.range M, (1 - (1 / 2 : ℝ) ^ (8 + m)) := by
    rw [← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    dsimp only [burdeFactor]; rw [burdeFactor_eq_inv_one_sub, pow_one, inv_inv]; congr 2; omega
  have hweier := one_sub_sum_le_prod_one_sub (a := fun m ↦ (1 / 2 : ℝ) ^ (8 + m))
    (fun _ ↦ by positivity) (fun _ ↦ pow_le_one₀ (by norm_num) (by norm_num)) M
  rw [sum_half_pow_eight_add M] at hweier
  have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 + M) := by positivity
  have h127 : (127 / 128 : ℝ) ≤ ∏ m ∈ Finset.range M, (1 - (1 / 2 : ℝ) ^ (8 + m)) := by linarith
  have htail_pos : 0 < ∏ m ∈ Finset.range M, burdeFactor (7 + m) :=
    Finset.prod_pos fun _ _ ↦ zero_lt_one.trans_le (one_le_burdeFactor _)
  rw [← htail_inv, le_inv_comm₀ (by norm_num) htail_pos] at h127; norm_num at h127; exact h127

/-- Sharp numerical upper bound $\eta < 2.763$ on Burde's constant. -/
theorem burdeEta_lt : burdeEta < 2.763 := by
  let U : ℝ :=
    (∏ l ∈ Finset.range 7, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1)) * (128 / 127 : ℝ)
  have hle : burdeEta ≤ Real.sqrt (2 / Real.pi) * U := by
    rw [burdeEta_def]
    exact mul_le_mul_of_nonneg_left burdeProduct_le_prod_seven (Real.sqrt_nonneg _)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hU_pos : 0 < U := by dsimp only [U]; norm_num [Finset.prod_range_succ]
  have hdiv : 2 / Real.pi < 2 / (3.141592 : ℝ) := by
    rw [div_lt_div_iff₀ hpi_pos (by norm_num)]; linarith [Real.pi_gt_d6]
  have hsq : (Real.sqrt (2 / Real.pi) * U) ^ 2 < (2.763 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_two hpi_pos.le)]
    exact (mul_lt_mul_of_pos_right hdiv (sq_pos_of_pos hU_pos)).trans
      (by dsimp only [U]; norm_num [Finset.prod_range_succ])
  exact hle.trans_lt (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq)

/-- Sharp numerical lower bound $2.762 < \eta$ on Burde's constant. -/
theorem burdeEta_gt : 2.762 < burdeEta := by
  let L : ℝ := ∏ l ∈ Finset.range 12, (2 : ℝ) ^ (l + 1) / ((2 : ℝ) ^ (l + 1) - 1)
  have hle : Real.sqrt (2 / Real.pi) * L ≤ burdeEta := by
    rw [burdeEta_def]
    exact mul_le_mul_of_nonneg_left (prod_range_le_burdeProduct 12) (Real.sqrt_nonneg _)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hL_pos : 0 < L := by dsimp only [L]; norm_num [Finset.prod_range_succ]
  have hdiv : 2 / (3.141593 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) hpi_pos]; linarith [Real.pi_lt_d6]
  have hsq : (2.762 : ℝ) ^ 2 < (Real.sqrt (2 / Real.pi) * L) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg zero_le_two hpi_pos.le)]
    exact (by dsimp only [L]; norm_num [Finset.prod_range_succ] :
      (2.762 : ℝ) ^ 2 < (2 / (3.141593 : ℝ)) * L ^ 2).trans
      (mul_lt_mul_of_pos_right hdiv (sq_pos_of_pos hL_pos))
  exact (lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg _) hL_pos.le) hsq).trans_le hle

/-- Burde's nilpotent representation degree upper bound function
$r \mapsto \eta \frac{2^r}{\sqrt{r}}$. -/
noncomputable def burdeBound (r : ℕ) : ℝ := burdeEta * (2 : ℝ) ^ r / Real.sqrt r

/-- Definitional unfolding of `burdeBound`. -/
theorem burdeBound_def (r : ℕ) : burdeBound r = burdeEta * (2 : ℝ) ^ r / Real.sqrt r := rfl

/-- `burdeBound r` is strictly positive for every positive rank $r \ge 1$. -/
theorem burdeBound_pos {r : ℕ} (hr : 1 ≤ r) : 0 < burdeBound r := by
  rw [burdeBound_def]
  exact div_pos (mul_pos burdeEta_pos (by positivity))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))

private lemma burdeBound_le_succ {r : ℕ} (hr : 1 ≤ r) : burdeBound r ≤ burdeBound (r + 1) := by
  rw [burdeBound_def, burdeBound_def, pow_succ]
  have hsq_r : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsq_r1 : 0 < Real.sqrt (r + 1 : ℕ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have heta : 0 < burdeEta * (2 : ℝ) ^ r := mul_pos burdeEta_pos (by positivity)
  rw [div_le_div_iff₀ hsq_r hsq_r1]
  have h4 : (2 : ℝ) * Real.sqrt r = Real.sqrt (4 * (r : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hsqrt : Real.sqrt (r + 1 : ℕ) ≤ 2 * Real.sqrt r := by
    rw [h4]; exact Real.sqrt_le_sqrt (by push_cast; linarith)
  nlinarith

/-- `burdeBound` is non-decreasing on positive ranks $1 \le r_1 \le r_2$. -/
theorem burdeBound_mono {r₁ r₂ : ℕ} (h₁ : 1 ≤ r₁) (h₁₂ : r₁ ≤ r₂) :
    burdeBound r₁ ≤ burdeBound r₂ := by
  induction h₁₂ with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (burdeBound_le_succ (h₁.trans hm))

/-! ### Section 2: Uniform central binomial upper bound -/

private lemma sqrt_two_div_pi_div_sqrt_two_mul {y : ℝ} (hy : 0 < y) :
    Real.sqrt (2 / Real.pi) / Real.sqrt (2 * y) = 1 / Real.sqrt (Real.pi * y) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.sqrt_div (div_nonneg zero_le_two hpi.le)]
  have harg : 2 / Real.pi / (2 * y) = (Real.pi * y)⁻¹ := by field_simp [hpi.ne', hy.ne']
  rw [harg, Real.sqrt_inv, one_div]

/-- For every $r \ge 1$ and every $k \in \mathbb{N}$,
$\binom{r}{k} \le \sqrt{\frac{2}{\pi}} \frac{2^r}{\sqrt{r}}$. -/
theorem choose_le_sqrt_two_div_pi_mul_two_pow_div_sqrt {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (r.choose k : ℝ) ≤ Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ r / Real.sqrt r := by
  have hmid : (r.choose k : ℝ) ≤ (r.choose (r / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k r
  refine hmid.trans ?_
  rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [Nat.mul_div_cancel_left m zero_lt_two]
    have hcb := (Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul hm).le
    rw [Nat.centralBinom_eq_two_mul_choose] at hcb; refine hcb.trans_eq ?_
    have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hsq := sqrt_two_div_pi_div_sqrt_two_mul (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < m)
    push_cast; rw [h4, mul_div_right_comm, hsq, one_div, div_eq_inv_mul, mul_comm]
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hdouble : 2 * (2 * m + 1).choose m = (m + 1).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Nat.choose_succ_succ, Nat.choose_symm_half]; omega
    have hcb := Nat.centralBinom_lt_four_pow_div_sqrt_pi_mul (Nat.succ_pos m)
    have hcb' : 2 * ((2 * m + 1).choose m : ℝ) <
        (4 : ℝ) ^ (m + 1) / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
      rwa [show (2 : ℝ) * ((2 * m + 1).choose m : ℝ) = ((m + 1).centralBinom : ℝ) by
        exact_mod_cast hdouble]
    have h4 : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
        show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ']
    have hsq := sqrt_two_div_pi_div_sqrt_two_mul (Nat.cast_pos.mpr (Nat.succ_pos m))
    have hlt1 : ((2 * m + 1).choose m : ℝ) <
        Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ (2 * m + 1) / Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) := by
      rw [mul_div_right_comm, hsq, one_div, inv_mul_eq_div]
      rw [h4, mul_div_assoc] at hcb'; linarith
    exact hlt1.le.trans (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
      (Real.sqrt_le_sqrt (by push_cast; linarith)))

/-! ### Section 3: Partition-binomial convolution `partChooseSum` and Burde's inequality -/

private noncomputable def partCount : ℕ → ℕ := Combinatorics.weightedPartitionCount (fun _ ↦ 1)
private lemma partCount_zero : partCount 0 = 1 := Combinatorics.weightedPartitionCount_zero _
private lemma partCount_eq_compute (n : ℕ) :
    partCount n = Combinatorics.weightedPartitionCompute (fun _ ↦ 1) n :=
  (Combinatorics.weightedPartitionCompute_eq (fun _ ↦ 1) n).symm

private noncomputable def partChooseSum (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), partCount j * (n - j).choose k
private lemma partChooseSum_succ_zero (n : ℕ) :
    partChooseSum (n + 1) 0 = partChooseSum n 0 + partCount (n + 1) := by
  simp only [partChooseSum, Nat.choose_zero_right, mul_one, Finset.sum_range_succ]
private lemma partChooseSum_succ_succ (n k : ℕ) :
    partChooseSum (n + 1) (k + 1) = partChooseSum n (k + 1) + partChooseSum n k := by
  dsimp only [partChooseSum]
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [show n + 1 - j = n - j + 1 by omega, Nat.choose_succ_succ, mul_add, add_comm]

private lemma two_mul_choose_le_succ {m k : ℕ} (h : m + 1 ≤ 2 * k) :
    2 * m.choose k ≤ (m + 1).choose k := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos m); rw [mul_assoc, Nat.choose_mul_succ_eq]
  calc 2 * ((m + 1).choose k * (m + 1 - k)) = (m + 1).choose k * (2 * (m + 1 - k)) := by ring
    _ ≤ (m + 1).choose k * (m + 1) := Nat.mul_le_mul_left _ (by omega)

private lemma choose_sub_mul_two_pow_le {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ 2 * k) :
    ∀ j : ℕ, (n - j).choose k * 2 ^ j ≤ n.choose k
  | 0 => by simp
  | j + 1 => by
    rcases le_or_gt n j with hnj | hjn
    · rw [show n - (j + 1) = 0 by omega, Nat.choose_eq_zero_of_lt hk, zero_mul]; exact Nat.zero_le _
    · calc (n - (j + 1)).choose k * 2 ^ (j + 1)
          = (2 * (n - (j + 1)).choose k) * 2 ^ j := by rw [pow_succ']; ring
        _ ≤ (n - j).choose k * 2 ^ j := by
            rw [show n - j = (n - (j + 1)) + 1 by omega]
            exact Nat.mul_le_mul_right _ (two_mul_choose_le_succ (by omega))
        _ ≤ n.choose k := choose_sub_mul_two_pow_le hk hnk j

private lemma choose_sub_real_le_mul_half_pow {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ 2 * k) (j : ℕ) :
    ((n - j).choose k : ℝ) ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ j := by
  have hnat : (((n - j).choose k * 2 ^ j : ℕ) : ℝ) ≤ (n.choose k : ℝ) := by
    exact_mod_cast choose_sub_mul_two_pow_le hk hnk j
  push_cast at hnat
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact hnat

private lemma summable_partCount_half :
    Summable (fun j : ℕ ↦ (partCount j : ℝ) * (1 / 2 : ℝ) ^ j) :=
  Combinatorics.summable_real_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_const 1) (by norm_num)

private lemma partChooseSum_le_of_le_two_mul {r k : ℕ} (hk : 1 ≤ k) (hrk : r ≤ 2 * k) :
    (partChooseSum r k : ℝ) ≤
      (r.choose (r / 2) : ℝ) * ∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j := by
  have hsum_le : (partChooseSum r k : ℝ) ≤
      (r.choose k : ℝ) * ∑ j ∈ Finset.range (r + 1), (partCount j : ℝ) * (1 / 2 : ℝ) ^ j := by
    rw [partChooseSum, Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Nat.cast_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (choose_sub_real_le_mul_half_pow hk hrk j) (Nat.cast_nonneg _)
  have htsum := summable_partCount_half.sum_le_tsum (Finset.range (r + 1)) fun _ _ ↦ by positivity
  have hmid : (r.choose k : ℝ) ≤ (r.choose (r / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k r
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left htsum (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hmid (tsum_nonneg fun _ ↦ by positivity)))

/-! #### Partition subadditivity and exponential upper bound -/

private lemma partCount_add_two_le (n : ℕ) :
    partCount (n + 2) ≤ partCount (n + 1) + partCount n := by
  classical
  simp only [partCount, Combinatorics.weightedPartitionCount_const_one]
  have hex : ∀ π : (n + 2).Partition, ∃ t, t ∈ π.parts := fun π ↦ by
    by_contra h; push Not at h; have hs := π.parts_sum
    rw [Multiset.eq_zero_of_forall_notMem h, Multiset.sum_zero] at hs; omega
  let f : (n + 2).Partition → (n + 1).Partition ⊕ n.Partition := fun π ↦
    if h1 : 1 ∈ π.parts then
      Sum.inl ⟨π.parts.erase 1, fun hx ↦ π.parts_pos (Multiset.mem_of_mem_erase hx), by
        have := Multiset.sum_erase h1; have := π.parts_sum; omega⟩
    else
      let t := Classical.choose (hex π)
      have ht : t ∈ π.parts := Classical.choose_spec (hex π)
      Sum.inr ⟨π.parts.erase t + Multiset.replicate (t - 2) 1,
        fun hx ↦ (Multiset.mem_add.mp hx).elim (fun h ↦ π.parts_pos (Multiset.mem_of_mem_erase h))
          (fun h ↦ by rw [Multiset.eq_of_mem_replicate h]; exact zero_lt_one),
        by
          rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          have := Multiset.sum_erase ht; have hp := π.parts_sum; have := π.parts_pos ht
          have : t ≠ 1 := fun heq ↦ h1 (heq ▸ ht)
          have : t ≤ n + 2 := hp ▸ Multiset.le_sum_of_mem ht; omega⟩
  have hinj : Function.Injective f := by
    intro π₁ π₂ hEq
    by_cases h1₁ : 1 ∈ π₁.parts <;> by_cases h1₂ : 1 ∈ π₂.parts <;>
      simp only [f, h1₁, h1₂, ↓reduceDIte] at hEq
    · injection hEq with hEq'
      have hm : π₁.parts.erase 1 = π₂.parts.erase 1 := congrArg Nat.Partition.parts hEq'
      exact Nat.Partition.ext (by rw [← Multiset.cons_erase h1₁, ← Multiset.cons_erase h1₂, hm])
    · cases hEq
    · cases hEq
    · injection hEq with hEq'
      set t₁ := Classical.choose (hex π₁); set t₂ := Classical.choose (hex π₂)
      have hm : π₁.parts.erase t₁ + Multiset.replicate (t₁ - 2) 1 =
          π₂.parts.erase t₂ + Multiset.replicate (t₂ - 2) 1 := congrArg Nat.Partition.parts hEq'
      have ht₁ : t₁ ∈ π₁.parts := Classical.choose_spec (hex π₁)
      have ht₂ : t₂ ∈ π₂.parts := Classical.choose_spec (hex π₂)
      have ht₁2 : 2 ≤ t₁ := by
        have := π₁.parts_pos ht₁; have : t₁ ≠ 1 := fun e ↦ h1₁ (e ▸ ht₁); omega
      have ht₂2 : 2 ≤ t₂ := by
        have := π₂.parts_pos ht₂; have : t₂ ≠ 1 := fun e ↦ h1₂ (e ▸ ht₂); omega
      have hc₁ : Multiset.count 1 (π₁.parts.erase t₁) = 0 :=
        Multiset.count_eq_zero.mpr fun hm1 ↦ h1₁ (Multiset.mem_of_mem_erase hm1)
      have hc₂ : Multiset.count 1 (π₂.parts.erase t₂) = 0 :=
        Multiset.count_eq_zero.mpr fun hm2 ↦ h1₂ (Multiset.mem_of_mem_erase hm2)
      have hcnt := congrArg (Multiset.count 1) hm
      simp only [Multiset.count_add, hc₁, hc₂, zero_add, Multiset.count_replicate_self] at hcnt
      have hteq : t₁ = t₂ := by omega
      have herase : π₁.parts.erase t₁ = π₂.parts.erase t₂ := by
        rw [hteq] at hm ⊢; exact add_right_cancel hm
      exact Nat.Partition.ext
        (by rw [← Multiset.cons_erase ht₁, ← Multiset.cons_erase ht₂, herase, hteq])
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective f hinj

private lemma two_mul_weightedDivisorSum_const_one_le (m : ℕ) :
    2 * Combinatorics.weightedDivisorSum (fun _ ↦ 1) m ≤ m * (m + 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Combinatorics.weightedDivisorSum_def]; simp only [mul_one]
    have hle : ∑ d ∈ m.divisors, d ≤ ∑ d ∈ Finset.range (m + 1), d :=
      Finset.sum_le_sum_of_subset fun d hd ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)))
    have hgauss := Finset.sum_range_id_mul_two (m + 1)
    rw [Nat.add_sub_cancel, mul_comm (m + 1) m] at hgauss; omega

private lemma sum_quad_five_div_seven_eq :
    ∀ n : ℕ, (∑ m ∈ Finset.Icc 1 n, ((m * (m + 1) : ℝ) / 2) * (5 / 7 : ℝ) ^ m) =
      245 / 8 - ((5 / 4 : ℝ) * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 245 / 8) * (5 / 7 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), sum_quad_five_div_seven_eq n, pow_succ]
    push_cast; ring

private lemma sum_quad_five_div_seven_lt (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, ((m * (m + 1) : ℝ) / 2) * (5 / 7 : ℝ) ^ m) ≤ 245 / 8 := by
  rw [sum_quad_five_div_seven_eq n]
  have hnn : 0 ≤ ((5 / 4 : ℝ) * (n : ℝ) ^ 2 + 10 * (n : ℝ) + 245 / 8) * (5 / 7 : ℝ) ^ n := by
    positivity
  linarith

private lemma partCount_small_exp_nat :
    ∀ n ∈ Finset.range 31,
      2 * Combinatorics.weightedPartitionCompute (fun _ ↦ 1) n * 5 ^ n ≤ 3 * 7 ^ n := by decide

private lemma partCount_le_exp (n : ℕ) :
    (partCount n : ℝ) ≤ (3 / 2 : ℝ) * (7 / 5 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 31
    · have hnat := partCount_small_exp_nat n (Finset.mem_range.mpr hn)
      rw [← partCount_eq_compute] at hnat
      have hcast : (2 : ℝ) * (partCount n : ℝ) * (5 : ℝ) ^ n ≤ 3 * (7 : ℝ) ^ n := by
        exact_mod_cast hnat
      rw [div_pow, show (3 / 2 : ℝ) * ((7 : ℝ) ^ n / (5 : ℝ) ^ n) =
        (3 * (7 : ℝ) ^ n) / (2 * (5 : ℝ) ^ n) by ring, le_div_iff₀ (by positivity)]
      linarith
    · push Not at hn
      have hrecR : (n : ℝ) * (partCount n : ℝ) =
          ∑ m ∈ Finset.Icc 1 n,
            (Combinatorics.weightedDivisorSum (fun _ ↦ 1) m : ℝ) * (partCount (n - m) : ℝ) := by
        dsimp only [partCount]
        exact_mod_cast Combinatorics.mul_weightedPartitionCount_eq_sum_Icc (fun _ ↦ 1) n
      have hbound : (n : ℝ) * (partCount n : ℝ) ≤
          ((3 / 2 : ℝ) * (7 / 5 : ℝ) ^ n) *
            ∑ m ∈ Finset.Icc 1 n, ((m * (m + 1) : ℝ) / 2) * (5 / 7 : ℝ) ^ m := by
        rw [hrecR, Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have h2 : (2 : ℝ) * (Combinatorics.weightedDivisorSum (fun _ ↦ 1) m : ℝ) ≤
            (m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast two_mul_weightedDivisorSum_const_one_le m
        have hpow_eq : (7 / 5 : ℝ) ^ (n - m) = (7 / 5 : ℝ) ^ n * (5 / 7 : ℝ) ^ m := by
          conv_rhs => rw [show n = (n - m) + m by omega, pow_add, mul_assoc]
          rw [← mul_pow, show (7 / 5 : ℝ) * (5 / 7 : ℝ) = 1 by norm_num, one_pow, mul_one]
        calc _ ≤ ((m * (m + 1) : ℝ) / 2) * ((3 / 2 : ℝ) * (7 / 5 : ℝ) ^ (n - m)) :=
              mul_le_mul (by linarith) (ih (n - m) (by omega)) (Nat.cast_nonneg _) (by positivity)
          _ = _ := by rw [hpow_eq]; ring
      have hsum_le := sum_quad_five_div_seven_lt n
      have hn31 : (31 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos : 0 ≤ (3 / 2 : ℝ) * (7 / 5 : ℝ) ^ n := by positivity
      exact le_of_mul_le_mul_left (by nlinarith) (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < n)

/-! #### Top odd boundary and monotonicity of `partChooseSum` -/

private def zipAdj : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: zipAdj (y :: rest)

private lemma zipAdj_length : ∀ l : List ℕ, (zipAdj l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by simp [zipAdj, zipAdj_length (y :: rest)]

private lemma zipAdj_getD :
    ∀ (l : List ℕ), l ≠ [] → ∀ i < l.length, (zipAdj l).getD i 0 = l.getD i 0 + l.getD (i + 1) 0
  | [], h, _, _ => absurd rfl h
  | [_], _, i, hi => by
    obtain rfl : i = 0 := by simp only [List.length_singleton, Nat.lt_one_iff] at hi; exact hi
    simp [zipAdj]
  | _ :: _ :: _, _, 0, _ => by simp [zipAdj]
  | _ :: y :: rest, _, i + 1, hi =>
    zipAdj_getD (y :: rest) (List.cons_ne_nil y rest) i
      (by simp only [List.length_cons] at hi ⊢; omega)

private def tRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let prev := tRow n
    (prev.headD 0 + Combinatorics.weightedPartitionCompute (fun _ ↦ 1) (n + 1)) :: zipAdj prev

private lemma tRow_spec (n : ℕ) :
    (tRow n).length = n + 1 ∧ ∀ k, (tRow n).getD k 0 = partChooseSum n k := by
  induction n with
  | zero => refine ⟨rfl, fun k ↦ by cases k <;> simp [tRow, partChooseSum, partCount_zero]⟩
  | succ n ih =>
    obtain ⟨hlen, hget⟩ := ih
    have hne : tRow n ≠ [] := fun h ↦ by rw [h] at hlen; simp at hlen
    refine ⟨by simp [tRow, zipAdj_length, hlen], fun k ↦ ?_⟩
    cases k with
    | zero =>
      have hhead : (tRow n).headD 0 = (tRow n).getD 0 0 := by
        cases h : tRow n with | nil => exact absurd h hne | cons _ _ => rfl
      rw [tRow, List.getD_cons_zero, hhead, hget 0, ← partCount_eq_compute, partChooseSum_succ_zero]
    | succ k =>
      rw [tRow, List.getD_cons_succ]
      rcases lt_or_ge k (n + 1) with hk | hk
      · rw [zipAdj_getD (tRow n) hne k (hlen ▸ hk), hget k, hget (k + 1),
          partChooseSum_succ_succ, add_comm]
      · rw [List.getD_eq_default _ _ (by rw [zipAdj_length, hlen]; exact hk), partChooseSum]
        exact (Finset.sum_eq_zero fun j _ ↦ by
          rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]).symm

private lemma tRow_odd_top_small :
    ∀ m ∈ Finset.Icc 3 35,
      (tRow (2 * m - 1)).getD (m - 3) 0 ≤ (tRow (2 * m - 1)).getD (m - 1) 0 := by decide

private lemma ballot_choose_diff (N k : ℕ) :
    ((k + 2 : ℝ)) * ((N.choose (k + 2) : ℝ) - (N.choose k : ℝ)) =
      ((N : ℝ) - (2 * (k : ℝ) + 2)) * ((N + 1).choose (k + 1) : ℝ) := by
  rcases lt_or_ge N k with hlt | hge
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < k + 2), Nat.choose_eq_zero_of_lt hlt,
      Nat.choose_eq_zero_of_lt (by omega : N + 1 < k + 1)]; simp
  · rcases eq_or_lt_of_le hge with hNk | hgt
    · rw [hNk, Nat.choose_eq_zero_of_lt (by omega : N < N + 2), Nat.choose_self, Nat.choose_self]
      push_cast; ring
    · have h1 : ((N.choose (k + 2) : ℝ)) * ((k : ℝ) + 2) =
          (N.choose (k + 1) : ℝ) * ((N : ℝ) - ((k : ℝ) + 1)) := by
        rw [show (N : ℝ) - ((k : ℝ) + 1) = ((N - (k + 1) : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : k + 1 ≤ N)]; push_cast; rfl]
        exact_mod_cast Nat.choose_succ_right_eq N (k + 1)
      have h2 : ((N : ℝ) + 1) * (N.choose k : ℝ) =
          ((N + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq N k
      have h3 : ((N + 1).choose (k + 1) : ℝ) = (N.choose k : ℝ) + (N.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ N k
      rw [show (N.choose (k + 1) : ℝ) = ((N + 1).choose (k + 1) : ℝ) - (N.choose k : ℝ) by
        linarith] at h1
      nlinarith

private lemma sum_linear_seven_div_ten (M : ℕ) :
    (∑ s ∈ Finset.range M, ((s + 1 : ℕ) : ℝ) * (7 / 10 : ℝ) ^ s) ≤ 100 / 9 := by
  let h : ℕ → ℝ := fun s ↦ ((10 / 3 : ℝ) * (s : ℝ) + 100 / 9) * (7 / 10 : ℝ) ^ s
  have hstep : ∀ s : ℕ, h s - h (s + 1) = ((s + 1 : ℕ) : ℝ) * (7 / 10 : ℝ) ^ s := fun s ↦ by
    dsimp only [h]; rw [pow_succ]; push_cast; ring
  simp_rw [← hstep]; rw [Finset.sum_range_sub' h M]
  have hhM : 0 ≤ h M := by dsimp only [h]; positivity
  have hh0 : h 0 = 100 / 9 := by dsimp only [h]; norm_num
  linarith

private lemma sub_mul_choose_succ_real {a b : ℕ} (hb : b ≤ a + 1) :
    (((a + 1 : ℕ) : ℝ) - (b : ℝ)) * ((a + 1).choose b : ℝ) =
      ((a + 1 : ℕ) : ℝ) * (a.choose b : ℝ) := by
  have hcast : (a.choose b : ℝ) * ((a + 1 : ℕ) : ℝ) =
      ((a + 1).choose b : ℝ) * (((a + 1 - b : ℕ) : ℝ)) := by
    exact_mod_cast Nat.choose_mul_succ_eq a b
  rw [Nat.cast_sub hb] at hcast; linarith

private lemma choose_two_mul_sub_m_sub {m d a : ℕ} (ha : a ≤ m) (hk : m - a ≤ 2 * m - d)
    (hd : d + 1 ≤ 2 * m) :
    ((m : ℝ) + (a : ℝ) - (d : ℝ)) * ((2 * m - d).choose (m - a) : ℝ) =
      (2 * (m : ℝ) - (d : ℝ)) * ((2 * m - (d + 1)).choose (m - a) : ℝ) := by
  have h := sub_mul_choose_succ_real (a := 2 * m - (d + 1)) (b := m - a) (by omega)
  rw [show 2 * m - (d + 1) + 1 = 2 * m - d by omega, Nat.cast_sub (by omega : d ≤ 2 * m),
    Nat.cast_sub ha] at h; push_cast at h; linarith

private lemma nonneg_of_pos_mul_eq {D X P C : ℝ} (hD : 0 < D) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hEq : D * X = P * C) : 0 ≤ X :=
  nonneg_of_mul_nonneg_right (hEq ▸ mul_nonneg hP hC) hD

private lemma odd_top_head_ge_tail_const {m : ℕ} (hm : 36 ≤ m) :
    (4802 / 75 : ℝ) * ((2 * m - 4).choose (m - 2) : ℝ) ≤
      3 * ((2 * m).choose (m - 2) : ℝ) + 2 * ((2 * m - 1).choose (m - 2) : ℝ) +
        2 * ((2 * m - 2).choose (m - 2) : ℝ) := by
  set C : ℝ := ((2 * m - 4).choose (m - 2) : ℝ); set C₃ : ℝ := ((2 * m - 3).choose (m - 2) : ℝ)
  set C₂ : ℝ := ((2 * m - 2).choose (m - 2) : ℝ); set C₁ : ℝ := ((2 * m - 1).choose (m - 2) : ℝ)
  set C₀ : ℝ := ((2 * m).choose (m - 2) : ℝ); set x : ℝ := (m : ℝ)
  have hx : (36 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hm
  have e3 : (x - 1) * C₃ = (2 * x - 3) * C := by
    have h := choose_two_mul_sub_m_sub (m := m) (d := 3) (a := 2) (by omega) (by omega) (by omega)
    push_cast at h; dsimp only [C₃, C, x]; linarith
  have e2 : x * C₂ = (2 * x - 2) * C₃ := by
    have h := choose_two_mul_sub_m_sub (m := m) (d := 2) (a := 2) (by omega) (by omega) (by omega)
    push_cast at h; dsimp only [C₂, C₃, x]; linarith
  have e1 : (x + 1) * C₁ = (2 * x - 1) * C₂ := by
    have h := choose_two_mul_sub_m_sub (m := m) (d := 1) (a := 2) (by omega) (by omega) (by omega)
    push_cast at h; dsimp only [C₁, C₂, x]; linarith
  have e0 : (x + 2) * C₀ = 2 * x * C₁ := by
    have h := choose_two_mul_sub_m_sub (m := m) (d := 0) (a := 2) (by omega) (by omega) (by omega)
    rw [Nat.sub_zero] at h; push_cast at h; dsimp only [C₀, C₁, x]; linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx0 : 0 < x := by linarith
  let D : ℝ := 75 * (x - 1) * x * (x + 1) * (x + 2); let u : ℝ := x - 36
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hcomb : D * (3 * C₀ + 2 * C₁ + 2 * C₂ - (4802 / 75 : ℝ) * C) =
      (21782880 + 29388448 * u + 2357618 * u ^ 2 + 64808 * u ^ 3 + 598 * u ^ 4) * C := by
    dsimp only [D, u]
    linear_combination
      225 * (x - 1) * x * (x + 1) * e0 + (600 * x + 300) * (x - 1) * x * e1
      + (150 * (x + 1) * (x + 2) + (600 * x + 300) * (2 * x - 1)) * (x - 1) * e2
      + (150 * (x + 1) * (x + 2) + (600 * x + 300) * (2 * x - 1)) * (2 * x - 2) * e3
  linarith [nonneg_of_pos_mul_eq (by dsimp only [D]; positivity) (by positivity)
    (Nat.cast_nonneg _) hcomb]

private lemma partCount_small_vals :
    partCount 0 = 1 ∧ partCount 1 = 1 ∧ partCount 2 = 2 ∧
      partCount 3 = 3 ∧ partCount 4 = 5 ∧ partCount 5 = 7 := by
  simp only [partCount_eq_compute]; decide

private lemma partChooseSum_odd_top_le {m : ℕ} (hm : 3 ≤ m) :
    partChooseSum (2 * m - 1) (m - 3) ≤ partChooseSum (2 * m - 1) (m - 1) := by
  by_cases hm35 : m ≤ 35
  · have hdec := tRow_odd_top_small m (Finset.mem_Icc.mpr ⟨hm, hm35⟩)
    rwa [(tRow_spec (2 * m - 1)).2 (m - 3), (tRow_spec (2 * m - 1)).2 (m - 1)] at hdec
  · push Not at hm35; have hm36 : 36 ≤ m := by omega
    suffices hR : (partChooseSum (2 * m - 1) (m - 3) : ℝ) ≤
        (partChooseSum (2 * m - 1) (m - 1) : ℝ) by exact_mod_cast hR
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr (by omega) :
      (0 : ℝ) < ((m - 1 : ℕ) : ℝ))]
    let term : ℕ → ℝ := fun j ↦
      (3 - (j : ℝ)) * (partCount j : ℝ) * ((2 * m - j).choose (m - 2) : ℝ)
    have hsum_diff : (((m - 1 : ℕ) : ℝ)) * ((partChooseSum (2 * m - 1) (m - 1) : ℝ) -
        (partChooseSum (2 * m - 1) (m - 3) : ℝ)) = ∑ j ∈ Finset.range (2 * m), term j := by
      rw [partChooseSum, partChooseSum, show 2 * m - 1 + 1 = 2 * m by omega, Nat.cast_sum,
        Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; rw [Nat.cast_mul, Nat.cast_mul, ← mul_sub]
      have hb := ballot_choose_diff (2 * m - 1 - j) (m - 3)
      have hm1_eq : ((m - 1 : ℕ) : ℝ) = ((m - 3 : ℕ) : ℝ) + 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 3 ≤ m)]; push_cast; ring
      have hcoef : ((2 * m - 1 - j : ℕ) : ℝ) - (2 * ((m - 3 : ℕ) : ℝ) + 2) = 3 - (j : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ 2 * m - 1),
          Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_sub (by omega : 3 ≤ m)]; push_cast; ring
      rw [show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega,
        show 2 * m - 1 - j + 1 = 2 * m - j by omega, hcoef] at hb
      dsimp only [term]
      calc _ = (partCount j : ℝ) * ((((m - 3 : ℕ) : ℝ) + 2) *
            (((2 * m - 1 - j).choose (m - 1) : ℝ) - ((2 * m - 1 - j).choose (m - 3) : ℝ))) := by
            rw [hm1_eq]; ring
        _ = _ := by rw [hb]; ring
    have hsplit : (∑ j ∈ Finset.range (2 * m), term j) =
        (∑ j ∈ Finset.range 4, term j) + ∑ s ∈ Finset.range (2 * m - 4), term (4 + s) := by
      conv_lhs => rw [show 2 * m = 4 + (2 * m - 4) by omega]
      exact Finset.sum_range_add term 4 (2 * m - 4)
    rw [hsum_diff, hsplit]
    obtain ⟨hp0, hp1, hp2, hp3, _, _⟩ := partCount_small_vals
    have hhead : (∑ j ∈ Finset.range 4, term j) =
        3 * ((2 * m).choose (m - 2) : ℝ) + 2 * ((2 * m - 1).choose (m - 2) : ℝ) +
          2 * ((2 * m - 2).choose (m - 2) : ℝ) := by
      dsimp only [term]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, hp0, hp1, hp2, hp3, Nat.sub_zero]; push_cast; ring
    have htail : -(∑ s ∈ Finset.range (2 * m - 4), term (4 + s)) ≤
        (4802 / 75 : ℝ) * ((2 * m - 4).choose (m - 2) : ℝ) := by
      let K : ℝ := (3 / 2 : ℝ) * (7 / 5 : ℝ) ^ 4 * ((2 * m - 4).choose (m - 2) : ℝ)
      have hterm : ∀ s ∈ Finset.range (2 * m - 4),
          -term (4 + s) ≤ K * (((s + 1 : ℕ) : ℝ) * (7 / 10 : ℝ) ^ s) := fun s _ ↦ by
        dsimp only [term, K]
        have hsign : -(3 - ((4 + s : ℕ) : ℝ)) = ((s + 1 : ℕ) : ℝ) := by push_cast; ring
        have hch := choose_sub_real_le_mul_half_pow
          (n := 2 * m - 4) (k := m - 2) (by omega) (by omega) s
        have h710 :
            (7 / 5 : ℝ) ^ (4 + s) * (1 / 2 : ℝ) ^ s = (7 / 5 : ℝ) ^ 4 * (7 / 10 : ℝ) ^ s := by
          rw [pow_add, mul_assoc, ← mul_pow]; norm_num
        calc _ = ((s + 1 : ℕ) : ℝ) * ((partCount (4 + s) : ℝ) *
                (((2 * m - 4 - s).choose (m - 2) : ℝ))) := by
              rw [show 2 * m - (4 + s) = (2 * m - 4) - s by omega, ← neg_mul, ← neg_mul,
                hsign, mul_assoc]
          _ ≤ ((s + 1 : ℕ) : ℝ) * (((3 / 2 : ℝ) * (7 / 5 : ℝ) ^ (4 + s)) *
                (((2 * m - 4).choose (m - 2) : ℝ) * (1 / 2 : ℝ) ^ s)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (partCount_le_exp (4 + s)) hch
                (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)
          _ = _ := by linear_combination ((s + 1 : ℕ) : ℝ) * (3 / 2 : ℝ) *
              ((2 * m - 4).choose (m - 2) : ℝ) * h710
      calc -(∑ s ∈ Finset.range (2 * m - 4), term (4 + s))
          = ∑ s ∈ Finset.range (2 * m - 4), -term (4 + s) := by rw [Finset.sum_neg_distrib]
        _ ≤ K * ∑ s ∈ Finset.range (2 * m - 4), ((s + 1 : ℕ) : ℝ) * (7 / 10 : ℝ) ^ s := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ K * (100 / 9 : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_linear_seven_div_ten _) (by dsimp only [K]; positivity)
        _ = (4802 / 75 : ℝ) * ((2 * m - 4).choose (m - 2) : ℝ) := by dsimp only [K]; norm_num; ring
    rw [hhead]; linarith [odd_top_head_ge_tail_const hm36]

private lemma partChooseSum_small_eval :
    partChooseSum 3 1 = 7 ∧ partChooseSum 4 0 = 12 ∧ partChooseSum 4 1 = 14 ∧
      partChooseSum 5 1 = 26 ∧ partChooseSum 5 2 = 25 := by
  rw [← (tRow_spec 3).2 1, ← (tRow_spec 4).2 0, ← (tRow_spec 4).2 1,
    ← (tRow_spec 5).2 1, ← (tRow_spec 5).2 2]; decide

private lemma partChooseSum_mono_step {n : ℕ} (hn : 4 ≤ n) :
    ∀ k : ℕ, 1 ≤ k → 2 * k + 2 ≤ n → partChooseSum n (k - 1) ≤ partChooseSum n k := by
  induction hn with
  | refl =>
    intro k _hk1 hk2; obtain rfl : k = 1 := by omega
    rw [partChooseSum_small_eval.2.1, partChooseSum_small_eval.2.2.1]; omega
  | @step n hn4 ih =>
    have hn4' : 4 ≤ n := hn4
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk1 with rfl | hk2_ge
    · rw [Nat.sub_self, partChooseSum_succ_zero, partChooseSum_succ_succ, zero_add]
      have h10 : partChooseSum n 0 ≤ partChooseSum n 1 := ih 1 le_rfl (by omega)
      have hp_le : partCount (n + 1) ≤ partCount n + partCount (n - 1) := by
        simpa [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] using
          partCount_add_two_le (n - 1)
      have hpair : partCount n + partCount (n - 1) ≤ partChooseSum n 0 := by
        dsimp only [partChooseSum]; simp only [Nat.choose_zero_right, mul_one]
        conv_rhs =>
          rw [show n + 1 = (n - 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            show (n - 1) + 1 = n by omega]
        omega
      omega
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
      rw [show l + 2 - 1 = l + 1 by omega, partChooseSum_succ_succ n (l + 1),
        partChooseSum_succ_succ n l]
      change partChooseSum n (l + 1) + partChooseSum n l ≤
        partChooseSum n (l + 2) + partChooseSum n (l + 1)
      suffices hll2 : partChooseSum n l ≤ partChooseSum n (l + 2) by omega
      rcases le_or_gt (2 * (l + 2) + 2) n with hle_n | hgt_n
      · exact (ih (l + 1) (by omega) (by omega)).trans (ih (l + 2) (by omega) hle_n)
      · have htop := partChooseSum_odd_top_le (m := l + 3) (by omega)
        rwa [show 2 * (l + 3) - 1 = n by omega, show l + 3 - 3 = l by omega,
          show l + 3 - 1 = l + 2 by omega] at htop

private lemma partChooseSum_le_of_le {r k K : ℕ} (hr : 4 ≤ r) (hkK : k ≤ K) (hKr : 2 * K + 2 ≤ r) :
    partChooseSum r k ≤ partChooseSum r K := by
  induction hkK with
  | refl => exact le_rfl
  | @step m _hm ih =>
    exact (ih (by omega)).trans (by simpa using partChooseSum_mono_step hr (m + 1) (by omega) hKr)

/-! #### Evaluating `partChooseSum` at `r / 2` and `r / 2 - 1` -/

private lemma sum_five_le_partition_half :
    (43 / 16 : ℝ) ≤ ∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j := by
  have hle := summable_partCount_half.sum_le_tsum (Finset.range 5) fun _ _ ↦ by positivity
  obtain ⟨hp0, hp1, hp2, hp3, hp4, _⟩ := partCount_small_vals
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1, hp2, hp3, hp4] at hle
  norm_num at hle; exact hle

private lemma summable_partCount_shift (K : ℕ) :
    Summable (fun s : ℕ ↦ (partCount (K + s) : ℝ) * (1 / 2 : ℝ) ^ s) := by
  have hshift := ((summable_nat_add_iff K).mpr summable_partCount_half).mul_left ((2 : ℝ) ^ K)
  refine hshift.congr fun s ↦ ?_
  rw [add_comm s K, pow_add]
  have h1 : (2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K = 1 := by rw [← mul_pow]; norm_num
  calc _ = ((2 : ℝ) ^ K * (1 / 2 : ℝ) ^ K) * ((partCount (K + s) : ℝ) * (1 / 2 : ℝ) ^ s) := by ring
    _ = _ := by rw [h1, one_mul]

private lemma tsum_partCount_split_six :
    (∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j) =
      (93 / 32 : ℝ) + (1 / 64 : ℝ) * ∑' s : ℕ, (partCount (6 + s) : ℝ) * (1 / 2 : ℝ) ^ s := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := partCount_small_vals
  rw [← summable_partCount_half.sum_add_tsum_nat_add 6]
  have h6 : (∑ j ∈ Finset.range 6, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j) = 93 / 32 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hp0, hp1, hp2, hp3, hp4, hp5]; norm_num
  rw [h6, ← tsum_mul_left]; congr 1
  exact tsum_congr fun s ↦ by rw [add_comm s 6, pow_add]; norm_num; ring

private lemma partCount_tail_sum_le (K M N k : ℕ) (hk : 1 ≤ k) (hNk : N ≤ 2 * k) :
    (∑ s ∈ Finset.range M, (partCount (K + s) : ℝ) * ((N - s).choose k : ℝ)) ≤
      (N.choose k : ℝ) * ∑' s : ℕ, (partCount (K + s) : ℝ) * (1 / 2 : ℝ) ^ s := by
  have h1 : (∑ s ∈ Finset.range M, (partCount (K + s) : ℝ) * ((N - s).choose k : ℝ)) ≤
      (N.choose k : ℝ) * ∑ s ∈ Finset.range M, (partCount (K + s) : ℝ) * (1 / 2 : ℝ) ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    calc _ ≤ (partCount (K + s) : ℝ) * ((N.choose k : ℝ) * (1 / 2 : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left (choose_sub_real_le_mul_half_pow hk hNk s) (Nat.cast_nonneg _)
      _ = _ := by ring
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((summable_partCount_shift K).sum_le_tsum _ fun _ _ ↦ by positivity) (Nat.cast_nonneg _))

private lemma partChooseSum_odd_six_le {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    (h2m5 : 2 * m - 5 ≤ 2 * k)
    (hhead : ((2 * m + 1).choose k : ℝ) + ((2 * m).choose k : ℝ) +
      2 * ((2 * m - 1).choose k : ℝ) + 3 * ((2 * m - 2).choose k : ℝ) +
      5 * ((2 * m - 3).choose k : ℝ) + 7 * ((2 * m - 4).choose k : ℝ) ≤
      (93 / 32 : ℝ) * ((2 * m + 1).choose m : ℝ))
    (h6 : ((2 * m - 5).choose k : ℝ) ≤ (1 / 64 : ℝ) * ((2 * m + 1).choose m : ℝ)) :
    (partChooseSum (2 * m + 1) k : ℝ) ≤
      ((2 * m + 1).choose m : ℝ) * ∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := partCount_small_vals
  rw [partChooseSum, show 2 * m + 1 + 1 = 6 + (2 * m - 4) by omega, Finset.sum_range_add]; push_cast
  have hhead_eq : (∑ j ∈ Finset.range 6, (partCount j : ℝ) * ((2 * m + 1 - j).choose k : ℝ)) =
      ((2 * m + 1).choose k : ℝ) + ((2 * m).choose k : ℝ) + 2 * ((2 * m - 1).choose k : ℝ) +
        3 * ((2 * m - 2).choose k : ℝ) + 5 * ((2 * m - 3).choose k : ℝ) +
        7 * ((2 * m - 4).choose k : ℝ) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hp0, hp1, hp2, hp3, hp4, hp5, Nat.sub_zero, Nat.add_sub_cancel,
      show 2 * m + 1 - 2 = 2 * m - 1 by omega, show 2 * m + 1 - 3 = 2 * m - 2 by omega,
      show 2 * m + 1 - 4 = 2 * m - 3 by omega, show 2 * m + 1 - 5 = 2 * m - 4 by omega]
    push_cast; ring
  have htail_le : (∑ s ∈ Finset.range (2 * m - 4),
        (partCount (6 + s) : ℝ) * ((2 * m + 1 - (6 + s)).choose k : ℝ)) ≤
      ((2 * m - 5).choose k : ℝ) * ∑' s : ℕ, (partCount (6 + s) : ℝ) * (1 / 2 : ℝ) ^ s := by
    rw [Finset.sum_congr rfl fun s _ ↦ by rw [show 2 * m + 1 - (6 + s) = (2 * m - 5) - s by omega]]
    exact partCount_tail_sum_le 6 (2 * m - 4) (2 * m - 5) k hk h2m5
  have hS6_nn : 0 ≤ ∑' s : ℕ, (partCount (6 + s) : ℝ) * (1 / 2 : ℝ) ^ s :=
    tsum_nonneg fun _ ↦ by positivity
  rw [hhead_eq, tsum_partCount_split_six]; nlinarith

private lemma choose_m_sub {m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m + 1) :
    (m : ℝ) * ((2 * m - d).choose m : ℝ) =
      ((m : ℝ) + 1 - (d : ℝ)) * ((2 * m - d).choose (m - 1) : ℝ) := by
  have h := Nat.choose_succ_right_eq (2 * m - d) (m - 1)
  rw [show m - 1 + 1 = m by omega, show 2 * m - d - (m - 1) = m + 1 - d by omega] at h
  have hc : ((2 * m - d).choose m : ℝ) * (m : ℝ) =
      ((2 * m - d).choose (m - 1) : ℝ) * (((m + 1 - d : ℕ) : ℝ)) := by exact_mod_cast h
  rw [Nat.cast_sub hd] at hc; push_cast at hc; linarith

private lemma partChooseSum_odd_bounds {m : ℕ} (hm : 2 ≤ m) :
    (partChooseSum (2 * m + 1) (m - 1) : ℝ) ≤
      ((2 * m + 1).choose m : ℝ) * (∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j) ∧
    (partChooseSum (2 * m + 1) m : ℝ) ≤
      ((2 * m + 1).choose m : ℝ) * (∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j) := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have h52 : ((5 : ℕ).choose 2 : ℝ) = 10 := by exact_mod_cast (by decide : (5 : ℕ).choose 2 = 10)
    refine ⟨by rw [show 2 - 1 = 1 by rfl, show 2 * 2 + 1 = 5 by rfl,
      partChooseSum_small_eval.2.2.2.1, h52]; linarith [sum_five_le_partition_half],
      by rw [show 2 * 2 + 1 = 5 by rfl, partChooseSum_small_eval.2.2.2.2, h52]
         linarith [sum_five_le_partition_half]⟩
  · set E : ℝ := ((2 * m + 1).choose m : ℝ); set C : ℝ := ((2 * m).choose m : ℝ)
    set E₀ : ℝ := ((2 * m + 1).choose (m - 1) : ℝ); set C₀ : ℝ := ((2 * m).choose (m - 1) : ℝ)
    set C₁ : ℝ := ((2 * m - 1).choose (m - 1) : ℝ); set C₂ : ℝ := ((2 * m - 2).choose (m - 1) : ℝ)
    set C₃ : ℝ := ((2 * m - 3).choose (m - 1) : ℝ); set C₄ : ℝ := ((2 * m - 4).choose (m - 1) : ℝ)
    set C₅ : ℝ := ((2 * m - 5).choose (m - 1) : ℝ); set x : ℝ := (m : ℝ)
    have hx : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hm3
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < 2 * x - 1 := by linarith
    have hx3 : 0 < 2 * x - 3 := by linarith
    have eCE : (2 * x + 1) * C = (x + 1) * E := by
      have h := sub_mul_choose_succ_real (a := 2 * m) (b := m) (by omega)
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
      dsimp only [C, E, x]; linarith
    have eE0 : (x + 2) * E₀ = x * E := by
      have h := Nat.choose_succ_right_eq (2 * m + 1) (m - 1)
      rw [show m - 1 + 1 = m by omega, show 2 * m + 1 - (m - 1) = m + 2 by omega] at h
      have hc : E * x = E₀ * (x + 2) := by dsimp only [E, E₀, x]; exact_mod_cast h
      linarith
    have eh0 : (x + 1) * C₀ = x * C := by
      have h := choose_m_sub (m := m) (d := 0) (by omega) (by omega)
      rw [Nat.sub_zero] at h; push_cast at h; dsimp only [C, C₀, x]; linarith
    have e0 : (2 * x + 1) * C₀ = x * E := mul_left_cancel₀ (by positivity : x + 1 ≠ 0)
      (by linear_combination (2 * x + 1) * eh0 + x * eCE)
    have e1 : 2 * (2 * x + 1) * C₁ = (x + 1) * E := by
      have h := choose_two_mul_sub_m_sub (m := m) (d := 0) (a := 1) (by omega) (by omega) (by omega)
      rw [Nat.sub_zero] at h; push_cast at h; dsimp only [C₀, C₁, x] at e0 h ⊢
      exact mul_left_cancel₀ hx0.ne' (by linear_combination -(2 * x + 1) * h + (x + 1) * e0)
    have e2 : 2 * (2 * x + 1) * (2 * x - 1) * C₂ = (x + 1) * x * E := by
      have h := choose_two_mul_sub_m_sub (m := m) (d := 1) (a := 1) (by omega) (by omega) (by omega)
      push_cast at h; dsimp only [C₁, C₂, x] at e1 h ⊢
      linear_combination -2 * (2 * x + 1) * h + x * e1
    have e3 : 4 * (2 * x + 1) * (2 * x - 1) * C₃ = (x + 1) * x * E := by
      have h := choose_two_mul_sub_m_sub (m := m) (d := 2) (a := 1) (by omega) (by omega) (by omega)
      push_cast at h; dsimp only [C₂, C₃, x] at e2 h ⊢
      exact mul_left_cancel₀ (by linarith : x - 1 ≠ 0)
        (by linear_combination -2 * (2 * x + 1) * (2 * x - 1) * h + (x - 1) * e2)
    have e4 : 4 * (2 * x + 1) * (2 * x - 1) * (2 * x - 3) * C₄ = (x + 1) * x * (x - 2) * E := by
      have h := choose_two_mul_sub_m_sub (m := m) (d := 3) (a := 1) (by omega) (by omega) (by omega)
      push_cast at h; dsimp only [C₃, C₄, x] at e3 h ⊢
      linear_combination -4 * (2 * x + 1) * (2 * x - 1) * h + (x - 2) * e3
    have e5 : 8 * (2 * x + 1) * (2 * x - 1) * (2 * x - 3) * C₅ = (x + 1) * x * (x - 3) * E := by
      have h := choose_two_mul_sub_m_sub (m := m) (d := 4) (a := 1) (by omega) (by omega) (by omega)
      push_cast at h; dsimp only [C₄, C₅, x] at e4 h ⊢
      exact mul_left_cancel₀ (by linarith : x - 2 ≠ 0)
        (by linear_combination -4 * (2 * x + 1) * (2 * x - 1) * (2 * x - 3) * h + (x - 3) * e4)
    have hC5 : C₅ ≤ (1 / 64 : ℝ) * E := by
      let D5 : ℝ := 8 * (2 * x + 1) * (2 * x - 1) * (2 * x - 3)
      have hcomb : D5 * ((1 / 64 : ℝ) * E - C₅) = ((4 * x ^ 2 + 22 * x + 3) / 8) * E := by
        dsimp only [D5]; linear_combination -e5
      linarith [nonneg_of_pos_mul_eq (by dsimp only [D5]; positivity) (by positivity)
        (Nat.cast_nonneg _) hcomb]
    let u : ℝ := x - 3; have hu : 0 ≤ u := by dsimp only [u]; linarith
    refine ⟨partChooseSum_odd_six_le hm3 (by omega) (by omega) ?_ hC5, ?_⟩
    · let D : ℝ := 32 * (x + 2) * (2 * x + 1) * (2 * x - 1) * (2 * x - 3)
      have hcomb : D * ((93 / 32 : ℝ) * E - (E₀ + C₀ + 2 * C₁ + 3 * C₂ + 5 * C₃ + 7 * C₄)) =
          (2745 + 3763 * u + 1914 * u ^ 2 + 308 * u ^ 3) * E := by
        dsimp only [D, u]
        linear_combination
          -32 * (2 * x + 1) * (2 * x - 1) * (2 * x - 3) * eE0
          - 32 * (x + 2) * (2 * x - 1) * (2 * x - 3) * e0
          - 32 * (x + 2) * (2 * x - 1) * (2 * x - 3) * e1 - 48 * (x + 2) * (2 * x - 3) * e2
          - 40 * (x + 2) * (2 * x - 3) * e3 - 56 * (x + 2) * e4
      linarith [nonneg_of_pos_mul_eq (by dsimp only [D]; positivity) (by positivity)
        (Nat.cast_nonneg _) hcomb]
    · have hM6 : ((2 * m - 5).choose m : ℝ) ≤ (1 / 64 : ℝ) * E := by
        have hnat : (2 * m - 5).choose m ≤ (2 * m - 5).choose (m - 1) := by
          refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < m)
          have h := Nat.choose_succ_right_eq (2 * m - 5) (m - 1)
          rw [show m - 1 + 1 = m by omega] at h; rw [h]; exact Nat.mul_le_mul_left _ (by omega)
        have hnatR : ((2 * m - 5).choose m : ℝ) ≤ C₅ := by dsimp only [C₅]; exact_mod_cast hnat
        exact hnatR.trans hC5
      refine partChooseSum_odd_six_le hm3 (by omega) (by omega) ?_ hM6
      set M₂ : ℝ := ((2 * m - 1).choose m : ℝ); set M₃ : ℝ := ((2 * m - 2).choose m : ℝ)
      set M₄ : ℝ := ((2 * m - 3).choose m : ℝ); set M₅ : ℝ := ((2 * m - 4).choose m : ℝ)
      have m2_eq : 2 * (2 * x + 1) * M₂ = (x + 1) * E := by
        have h := choose_m_sub (m := m) (d := 1) (by omega) (by omega); push_cast at h
        refine mul_left_cancel₀ hx0.ne' ?_
        dsimp only [M₂, C₁, x] at e1 h ⊢; linear_combination 2 * (2 * x + 1) * h + x * e1
      have m3_eq : 2 * (2 * x + 1) * (2 * x - 1) * M₃ = (x + 1) * (x - 1) * E := by
        have h := choose_m_sub (m := m) (d := 2) (by omega) (by omega); push_cast at h
        refine mul_left_cancel₀ hx0.ne' ?_
        dsimp only [M₃, C₂, x] at e2 h ⊢
        linear_combination 2 * (2 * x + 1) * (2 * x - 1) * h + (x - 1) * e2
      have m4_eq : 4 * (2 * x + 1) * (2 * x - 1) * M₄ = (x + 1) * (x - 2) * E := by
        have h := choose_m_sub (m := m) (d := 3) (by omega) (by omega); push_cast at h
        refine mul_left_cancel₀ hx0.ne' ?_
        dsimp only [M₄, C₃, x] at e3 h ⊢
        linear_combination 4 * (2 * x + 1) * (2 * x - 1) * h + (x - 2) * e3
      have m5_eq : 4 * (2 * x + 1) * (2 * x - 1) * (2 * x - 3) * M₅ =
          (x + 1) * (x - 2) * (x - 3) * E := by
        have h := choose_m_sub (m := m) (d := 4) (by omega) (by omega); push_cast at h
        refine mul_left_cancel₀ hx0.ne' ?_
        dsimp only [M₅, C₄, x] at e4 h ⊢
        linear_combination 4 * (2 * x + 1) * (2 * x - 1) * (2 * x - 3) * h + (x - 3) * e4
      let D : ℝ := 32 * (2 * x + 1) * (2 * x - 1) * (2 * x - 3)
      have hcomb : D * ((93 / 32 : ℝ) * E - (E + C + 2 * M₂ + 3 * M₃ + 5 * M₄ + 7 * M₅)) =
          (933 + 830 * u + 92 * u ^ 2) * E := by
        dsimp only [D, u]
        linear_combination
          -32 * (2 * x - 1) * (2 * x - 3) * eCE - 32 * (2 * x - 1) * (2 * x - 3) * m2_eq
          - 48 * (2 * x - 3) * m3_eq - 40 * (2 * x - 3) * m4_eq - 56 * m5_eq
      linarith [nonneg_of_pos_mul_eq (by dsimp only [D]; positivity) (by positivity)
        (Nat.cast_nonneg _) hcomb]

private lemma partChooseSum_le_central_mul_tsum {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    (partChooseSum r k : ℝ) ≤
      (r.choose (r / 2) : ℝ) * ∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j := by
  rcases le_or_gt r (2 * k) with hrk | hkr
  · exact partChooseSum_le_of_le_two_mul hk hrk
  · by_cases hr3 : r = 3
    · subst hr3; obtain rfl : k = 1 := by omega
      rw [partChooseSum_small_eval.1, show 3 / 2 = 1 by rfl,
        show ((3 : ℕ).choose 1 : ℝ) = 3 by exact_mod_cast (by decide : (3 : ℕ).choose 1 = 3)]
      linarith [sum_five_le_partition_half]
    · have hr4 : 4 ≤ r := by omega
      rcases lt_or_ge k (r / 2) with hlt | hge
      · have hmono : (partChooseSum r k : ℝ) ≤ (partChooseSum r (r / 2 - 1) : ℝ) := by
          exact_mod_cast partChooseSum_le_of_le hr4 (by omega) (by omega)
        refine hmono.trans ?_
        rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
        · have hm2 : 2 ≤ m := by omega
          rw [Nat.mul_div_cancel_left m zero_lt_two]
          rcases eq_or_lt_of_le hm2 with rfl | hm3
          · rw [show 2 - 1 = 1 by rfl, show 2 * 2 = 4 by rfl, partChooseSum_small_eval.2.2.1,
              show ((4 : ℕ).choose 2 : ℝ) = 6 by exact_mod_cast (by decide : (4 : ℕ).choose 2 = 6)]
            linarith [sum_five_le_partition_half]
          · obtain ⟨b1, b2⟩ := partChooseSum_odd_bounds (m := m - 1) (by omega)
            have h2m : 2 * m = (2 * (m - 1) + 1) + 1 := by omega
            have hpas := partChooseSum_succ_succ (2 * (m - 1) + 1) (m - 1 - 1)
            rw [← h2m, show m - 1 - 1 + 1 = m - 1 by omega] at hpas
            have hbin : (2 * m).choose m = 2 * (2 * (m - 1) + 1).choose (m - 1) := by
              have hs : ((2 * (m - 1) + 1) + 1).choose ((m - 1) + 1) =
                  (2 * (m - 1) + 1).choose (m - 1) + (2 * (m - 1) + 1).choose ((m - 1) + 1) :=
                Nat.choose_succ_succ (2 * (m - 1) + 1) (m - 1)
              rw [Nat.choose_symm_half (m - 1), ← h2m, show (m - 1) + 1 = m by omega] at hs; omega
            rw [hpas, Nat.cast_add, show ((2 * m).choose m : ℝ) =
              2 * ((2 * (m - 1) + 1).choose (m - 1) : ℝ) by exact_mod_cast hbin]; linarith
        · rw [show (2 * m + 1) / 2 = m by omega]; exact (partChooseSum_odd_bounds (by omega)).1
      · rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
        · exfalso; omega
        · rw [show k = m by omega, show (2 * m + 1) / 2 = m by omega]
          exact (partChooseSum_odd_bounds (by omega)).2

/-! ### Section 4: Combinatorial reduction of weighted `Finsupp`s to `partChooseSum` -/

private lemma sum_range_add_choose (k : ℕ) :
    ∀ M : ℕ, (∑ b ∈ Finset.range (M + 1), (k + b).choose k) = (k + M + 1).choose (k + 1)
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_choose k M, show k + (M + 1) = k + M + 1 by omega,
      show k + M + 1 + 1 = (k + M + 1) + 1 by rfl, Nat.choose_succ_succ (k + M + 1) k, add_comm]

private def degLeFinset : ∀ (k : ℕ), ℕ → Finset (Fin k → ℕ)
  | 0, _ => {Fin.elim0}
  | k + 1, M => (Finset.range (M + 1)).biUnion fun a ↦ (degLeFinset k (M - a)).image (Fin.cons a)

private lemma mem_degLeFinset :
    ∀ {k M : ℕ} {v : Fin k → ℕ}, v ∈ degLeFinset k M ↔ (∑ i : Fin k, v i) ≤ M
  | 0, _M, v => by
    simp only [degLeFinset, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty,
      Nat.zero_le, iff_true]; exact Subsingleton.elim v Fin.elim0
  | k + 1, M, v => by
    simp only [degLeFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨?_, fun hsum ↦ ?_⟩
    · rintro ⟨a, ha, u, hu, rfl⟩; rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]; have hu' := mem_degLeFinset.mp hu; omega
    · rw [Fin.sum_univ_succ] at hsum
      exact ⟨v 0, by omega, Fin.tail v, mem_degLeFinset.mpr (by dsimp only [Fin.tail]; omega),
        Fin.cons_self_tail v⟩

private lemma card_degLeFinset : ∀ (k M : ℕ), (degLeFinset k M).card = (k + M).choose k
  | 0, _ => by simp [degLeFinset]
  | k + 1, M => by
    rw [degLeFinset, Finset.card_biUnion]
    · have hinj : ∀ a : ℕ, Function.Injective (@Fin.cons k (fun _ ↦ ℕ) a) :=
        fun a u v h ↦ funext fun i ↦ by simpa only [Fin.cons_succ] using congrFun h i.succ
      simp_rw [Finset.card_image_of_injective _ (hinj _), card_degLeFinset k]
      have hrev : (∑ a ∈ Finset.range (M + 1), (k + (M - a)).choose k) =
          ∑ b ∈ Finset.range (M + 1), (k + b).choose k :=
        Finset.sum_bij (fun a _ ↦ M - a) (fun _ _ ↦ Finset.mem_range.mpr (by omega))
          (fun _ ha₁ _ ha₂ h ↦ by rw [Finset.mem_range] at ha₁ ha₂; omega)
          (fun b hb ↦ ⟨M - b, Finset.mem_range.mpr (by omega),
            by rw [Finset.mem_range] at hb; omega⟩) (fun _ _ ↦ rfl)
      rw [hrev, sum_range_add_choose, show k + 1 + M = k + M + 1 by omega]
    · intro a₁ _ a₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨_, _, heq⟩
      have h0 := congrFun heq 0; rw [Fin.cons_zero, Fin.cons_zero] at h0; exact hne h0.symm

private lemma card_finsupp_degree_le (k M : ℕ) :
    Nat.card { γ : Fin k →₀ ℕ // γ.degree ≤ M } = (k + M).choose k := by
  have heq : { γ : Fin k →₀ ℕ // γ.degree ≤ M } ≃ { v : Fin k → ℕ // v ∈ degLeFinset k M } :=
    { toFun := fun γ ↦ ⟨γ.1, mem_degLeFinset.mpr (by simpa [Finsupp.degree_eq_sum] using γ.2)⟩
      invFun := fun v ↦ ⟨Finsupp.equivFunOnFinite.symm v.1, by
        simpa [Finsupp.degree_eq_sum] using mem_degLeFinset.mp v.2⟩
      left_inv := fun γ ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm_apply_apply γ.1)
      right_inv := fun v ↦ Subtype.ext (Finsupp.equivFunOnFinite.apply_symm_apply v.1) }
  rw [Nat.card_congr heq, Nat.card_eq_finsetCard, card_degLeFinset]

private lemma card_finsupp_stdWeight_le_partCount (c j : ℕ) :
    Nat.card { β : Fin c →₀ ℕ // Finsupp.weight (fun m : Fin c ↦ m.val + 1) β = j } ≤
      partCount j := by
  let wJ : (k : Fin j) × Fin 1 → ℕ+ := fun p ↦ ⟨p.1.val + 1, Nat.succ_pos _⟩
  have hcardS : (Finset.univ.weightedFinsuppAntidiag wJ j).card = partCount j := rfl
  rw [← hcardS, ← Nat.card_eq_finsetCard]
  have hsmall : ∀ (β : Fin c →₀ ℕ),
      Finsupp.weight (fun m : Fin c ↦ m.val + 1) β = j → ∀ m : Fin c, j ≤ m.val → β m = 0 := by
    intro β hβ m hmj; by_contra hne
    have hle := Finsupp.le_weight_of_ne_zero' (fun m : Fin c ↦ m.val + 1) hne; rw [hβ] at hle; omega
  let toAntidiag :
      { β : Fin c →₀ ℕ // Finsupp.weight (fun m : Fin c ↦ m.val + 1) β = j } →
        Finset.univ.weightedFinsuppAntidiag wJ j := fun β ↦
    ⟨Finsupp.equivFunOnFinite.symm fun p : (k : Fin j) × Fin 1 ↦
        if hk : p.1.val < c then β.1 ⟨p.1.val, hk⟩ else 0, by
      rw [Finset.mem_weightedFinsuppAntidiag]; refine ⟨Finset.subset_univ _, ?_⟩
      rw [Fintype.sum_sigma]
      simp only [wJ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Finsupp.coe_equivFunOnFinite_symm, PNat.mk_coe]
      have hβsum : (∑ m : Fin c, (m.val + 1) * β.1 m) = j :=
        (Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm, ← smul_eq_mul]).trans
          ((Finsupp.weight_eq_sum _ _).symm.trans β.2)
      refine Eq.trans ?_ hβsum; symm
      let term : ℕ → ℕ := fun t ↦ (t + 1) * (if hk : t < c then β.1 ⟨t, hk⟩ else 0)
      calc (∑ m : Fin c, (m.val + 1) * β.1 m) = ∑ t ∈ Finset.range c, term t := by
            rw [← Fin.sum_univ_eq_sum_range term c]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp only [term]; split_ifs with hm
            · rfl
            · exact absurd m.isLt hm
        _ = ∑ t ∈ Finset.range j, term t := by
            rcases le_or_gt c j with hcj | hjc
            · refine Finset.sum_subset (Finset.range_mono hcj) fun t _ htc ↦ ?_
              rw [Finset.mem_range] at htc; dsimp only [term]; rw [dite_eq_right htc, mul_zero]
            · symm; refine Finset.sum_subset (Finset.range_mono hjc.le) fun t htc htj ↦ ?_
              rw [Finset.mem_range] at htc htj; dsimp only [term]
              rw [dite_eq_left htc, hsmall β.1 β.2 ⟨t, htc⟩ (by dsimp only; omega), mul_zero]
        _ = ∑ k : Fin j, term k.val := (Fin.sum_univ_eq_sum_range term j).symm⟩
  have hinj : Function.Injective toAntidiag := by
    intro β₁ β₂ hEq; apply Subtype.ext; ext m
    rcases lt_or_ge m.val j with hmj | hmj
    · simpa [toAntidiag, m.isLt] using
        DFunLike.congr_fun (congrArg Subtype.val hEq) ⟨⟨m.val, hmj⟩, 0⟩
    · rw [hsmall β₁.1 β₁.2 m hmj, hsmall β₂.1 β₂.2 m hmj]
  have _ : Finite (Finset.univ.weightedFinsuppAntidiag wJ j) := Finset.finite_toSet _
  exact Nat.card_le_card_of_injective toAntidiag hinj

/-- **Burde's Weighted PBW Monomial Bound**: for any nilpotent filtration weight `w : Fin r → ℕ`
on `r ≥ 1` basis elements of nilpotency class `c ≥ 1` taking every value in `{1, ..., c}` and (when
`c ≥ 2`) assigning weight `1` to at least two generators, the number of exponent tuples of total
weight at most `c` is bounded above by `burdeBound r = burdeEta * 2 ^ r / √r`. -/
theorem card_finsupp_weight_le_burdeBound {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) (w : Fin r → ℕ)
    (hw_bounds : ∀ i, 1 ≤ w i ∧ w i ≤ c) (hw_surj : ∀ m, 1 ≤ m → m ≤ c → ∃ i, w i = m)
    (hw_class : 2 ≤ c → 2 ≤ (Finset.univ.filter fun i ↦ w i = 1).card) :
    (Nat.card { α : Fin r →₀ ℕ // Finsupp.weight w α ≤ c } : ℝ) ≤ burdeBound r := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hc2
  · have hw1 : ∀ i : Fin r, w i = 1 := fun i ↦ by have := hw_bounds i; omega
    have hweq : ∀ α : Fin r →₀ ℕ, Finsupp.weight w α = α.degree := fun α ↦ by
      rw [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hw1 i, smul_eq_mul, mul_one]
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun α ↦ by rw [hweq α]),
      card_finsupp_degree_le r 1, Nat.choose_succ_self_right]
    have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r.choose (r / 2) : ℝ) := by
      rcases eq_or_lt_of_le hr with rfl | hr2
      · norm_num
      · have h0 : 1 ≤ r.choose (r / 2) := Nat.choose_pos (Nat.div_le_self r 2)
        have h1 : r ≤ r.choose (r / 2) := by simpa using Nat.choose_le_middle 1 r
        exact_mod_cast (by omega : r + 1 ≤ 2 * r.choose (r / 2))
    rw [burdeBound_def, burdeEta_def]
    exact (hr1_le.trans (mul_le_mul_of_nonneg_left
      (choose_le_sqrt_two_div_pi_mul_two_pow_div_sqrt hr (r / 2)) zero_le_two)).trans
      ((mul_le_mul_of_nonneg_right two_le_burdeProduct (by positivity)).trans_eq (by ring))
  · have hc2' : 2 ≤ c := hc2
    let g : Fin c → Fin r := fun m ↦
      Classical.choose (hw_surj (m.val + 1) (Nat.succ_pos m.val) (by omega))
    have hwg : ∀ m : Fin c, w (g m) = m.val + 1 := fun m ↦
      Classical.choose_spec (hw_surj (m.val + 1) (Nat.succ_pos m.val) (by omega))
    have hg_inj : Function.Injective g := fun m₁ m₂ hm ↦ by
      have h := congrArg w hm; rw [hwg m₁, hwg m₂] at h; exact Fin.ext (by omega)
    let U : Finset (Fin r) := Finset.univ \ Finset.univ.image g
    have hUcard : U.card = r - c := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    have hcr : c + 1 ≤ r := by
      let S₁ := Finset.univ.filter fun i : Fin r ↦ w i = 1; have hS₁ : 2 ≤ S₁.card := hw_class hc2'
      let m0 : Fin c := ⟨0, by omega⟩
      have hle := Finset.le_card_sdiff {g m0} S₁; rw [Finset.card_singleton] at hle
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < (S₁ \ {g m0}).card)
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton] at hi₁
      have hi₁U : i₁ ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₁, fun himg ↦ by
        rcases Finset.mem_image.mp himg with ⟨m, _, rfl⟩
        have hwm := hwg m; rw [hi₁.1.2] at hwm
        exact hi₁.2 (congrArg g (Fin.ext (by dsimp only [m0]; omega) : m = m0))⟩
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨i₁, hi₁U⟩; omega
    let eU : U ≃ Fin (r - c) := U.equivFinOfCardEq hUcard
    let wStd : Fin c → ℕ := fun m ↦ m.val + 1
    let _ : ∀ j : Fin (c + 1), Fintype { β : Fin c →₀ ℕ // Finsupp.weight wStd β = j.val } :=
      fun j ↦ @Fintype.ofFinite _
        (Finsupp.finite_of_nat_weight_eq wStd (fun m ↦ Nat.succ_ne_zero m.val) j.val).to_subtype
    let _ : ∀ j : Fin (c + 1), Fintype { γ : Fin (r - c) →₀ ℕ // γ.degree ≤ c - j.val } :=
      fun j ↦ @Fintype.ofFinite _ (Finsupp.finite_of_degree_le (c - j.val)).to_subtype
    let Target := Σ j : Fin (c + 1),
      { β : Fin c →₀ ℕ // Finsupp.weight wStd β = j.val } ×
        { γ : Fin (r - c) →₀ ℕ // γ.degree ≤ c - j.val }
    let proj : Target → (Fin c →₀ ℕ) × (Fin (r - c) →₀ ℕ) := fun s ↦ (s.2.1.1, s.2.2.1)
    let splitMap : { α : Fin r →₀ ℕ // Finsupp.weight w α ≤ c } → Target := fun α ↦
      let β : Fin c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m ↦ α.1 (g m)
      let γ : Fin (r - c) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun t ↦ α.1 (eU.symm t).1
      have hsum_split : Finsupp.weight wStd β + γ.degree ≤ Finsupp.weight w α.1 := by
        have hβ : Finsupp.weight wStd β = ∑ i ∈ Finset.univ.image g, α.1 i * w i := by
          rw [Finset.sum_image fun _ _ _ _ h ↦ hg_inj h, Finsupp.weight_eq_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by simp [β, wStd, hwg m, smul_eq_mul]
        have hγ : γ.degree ≤ ∑ i ∈ U, α.1 i * w i := by
          have hdeg : γ.degree = ∑ i : U, α.1 i.1 := by
            rw [Finsupp.degree_eq_sum]; exact Fintype.sum_equiv eU.symm _ _ fun t ↦ by simp [γ]
          rw [hdeg, Finset.sum_coe_sort U]
          exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hw_bounds i).1
        have hunion : (∑ i ∈ Finset.univ.image g, α.1 i * w i) + (∑ i ∈ U, α.1 i * w i) =
            Finsupp.weight w α.1 := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff),
            Finset.union_sdiff_of_subset (Finset.subset_univ _), Finsupp.weight_eq_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul]
        omega
      ⟨⟨Finsupp.weight wStd β, by have := α.2; omega⟩, ⟨β, rfl⟩,
        ⟨γ, by dsimp only; have := α.2; omega⟩⟩
    have hsplit_inj : Function.Injective splitMap := by
      intro α₁ α₂ hEq; apply Subtype.ext; ext i
      by_cases hi : i ∈ Finset.univ.image g
      · rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩
        simpa [splitMap, proj] using DFunLike.congr_fun (congrArg Prod.fst (congrArg proj hEq)) m
      · have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        let t := eU ⟨i, hiU⟩; have ht : (eU.symm t).1 = i := by simp [t]
        simpa [splitMap, proj, ht] using
          DFunLike.congr_fun (congrArg Prod.snd (congrArg proj hEq)) t
    have htarget_le_T : Nat.card Target ≤ partChooseSum r (r - c) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hterm : ∀ j : Fin (c + 1),
          Fintype.card ({ β : Fin c →₀ ℕ // Finsupp.weight wStd β = j.val } ×
              { γ : Fin (r - c) →₀ ℕ // γ.degree ≤ c - j.val }) ≤
            partCount j.val * (r - j.val).choose (r - c) := fun j ↦ by
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          card_finsupp_degree_le, show (r - c) + (c - j.val) = r - j.val by have := j.isLt; omega]
        exact Nat.mul_le_mul_right _ (card_finsupp_stdWeight_le_partCount c j.val)
      calc _ ≤ ∑ j : Fin (c + 1), partCount j.val * (r - j.val).choose (r - c) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ∑ j ∈ Finset.range (c + 1), partCount j * (r - j).choose (r - c) :=
            Fin.sum_univ_eq_sum_range (fun j ↦ partCount j * (r - j).choose (r - c)) (c + 1)
        _ ≤ partChooseSum r (r - c) := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega : c + 1 ≤ r + 1)) fun _ _ _ ↦ Nat.zero_le _
    have hcard_le : (Nat.card { α : Fin r →₀ ℕ // Finsupp.weight w α ≤ c } : ℝ) ≤
        (partChooseSum r (r - c) : ℝ) := by
      exact_mod_cast (Nat.card_le_card_of_injective splitMap hsplit_inj).trans htarget_le_T
    calc _ ≤ (r.choose (r / 2) : ℝ) * ∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j :=
          hcard_le.trans (partChooseSum_le_central_mul_tsum (by omega) (by omega))
      _ ≤ (Real.sqrt (2 / Real.pi) * (2 : ℝ) ^ r / Real.sqrt r) *
            ∑' j : ℕ, (partCount j : ℝ) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right (choose_le_sqrt_two_div_pi_mul_two_pow_div_sqrt hr (r / 2))
            (tsum_nonneg fun _ ↦ by positivity)
      _ = burdeBound r := by
          dsimp only [partCount]
          rw [tsum_partition_half_eq_burdeProduct, burdeBound_def, burdeEta_def]; ring

end Papers.arxiv_2310_09867
