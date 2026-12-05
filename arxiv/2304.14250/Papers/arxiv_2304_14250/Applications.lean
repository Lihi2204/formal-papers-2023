module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. H. Saker, A. I. Saied, R. P. Agarwal,
   "Discrete Rubio de Francia extrapolation theorem via factorization of weights and iterated
   algorithms", arXiv:2304.14250 (v1), https://arxiv.org/abs/2304.14250. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2304_14250.Extrapolation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Log

/-!
# Extrapolation Corollaries, Dyadic $\mathcal{A}_\infty$ Factorization, and Source Discrepancies

This file establishes dyadic-shell factorization of discrete prefix $\mathcal{A}_\infty$ weights,
rescaled $\mathcal{A}_{p/r}$ and unconditional $\mathcal{A}_\infty$ Rubio de Francia extrapolation
corollaries across $0 < p_0, p < \infty$, source-errata counterexamples, and concrete operator and
weight benchmarks on `ℕ+` ($\mathbb{Z}_+$) under standard Lean axioms:

1. **Dyadic-shell factorization of `IsPrefixAInfty` weights (`w = v * σ`)**: Jensen doubling and
   reverse-doubling bounds on dyadic prefix sums, dyadic-shell truncation yielding an explicit
   `IsPrefixAp q` factor `v` and a `(0, 1]`-valued factor `σ` with bounded prefix-average
   logarithmic trough (`aInftyFactorExponent`, `aInftyFactorBound`,
   `IsPrefixAInfty.exists_factorization_isPrefixAp`), and stability of `IsPrefixAInfty` under
   multiplication by `σ ^ α` (`IsPrefixAInfty.mul_rpow_of_le_one_of_avg_log_le`).
2. **Rescaled $\mathcal{A}_{p/r}$ and full $\mathcal{A}_\infty$ extrapolation corollaries**:
   operator-norm-free upper bound `extrapolationPowerBound`, explicit $\mathcal{A}_\infty$
   extrapolation constant `aInftyExtrapolationConst`, rescaled $\mathcal{A}_{p/r}$ extrapolation
   (`corollary3_1_weightedPowerSum_le`, `corollary3_1_const_weightedPowerSum_le`,
   `corollary3_1_tsum_weighted_rpow_le`), and full $\mathcal{A}_\infty$ extrapolation on every
   `IsPrefixAInfty w` weight (`corollary3_2_weightedPowerSum_le_of_isPrefixAp`,
   `corollary3_2_weightedPowerSum_le`, `corollary3_2_const_weightedPowerSum_le`,
   `corollary3_2_tsum_weighted_rpow_le`).
3. **Source discrepancy counterexamples and benchmarks**: counterexamples for $p = 1$, power-sum
   constant rescaling, operator target exponent, and constant preservation, together with
   `benchmark_extrapolation_geometricMeanMaximalOp` and
   `benchmark_corollary3_2_dyadicExpSpikeWeight`.

## Main declarations

- `aInftyFactorExponent`, `aInftyFactorBound`, `IsPrefixAInfty.exists_factorization_isPrefixAp`,
  `IsPrefixAInfty.mul_rpow_of_le_one_of_avg_log_le`
- `extrapolationPowerBound`, `aInftyExtrapolationConst`, `corollary3_1_weightedPowerSum_le`,
  `corollary3_1_const_weightedPowerSum_le`, `corollary3_1_tsum_weighted_rpow_le`
- `corollary3_2_weightedPowerSum_le_of_isPrefixAp`, `corollary3_2_weightedPowerSum_le`,
  `corollary3_2_const_weightedPowerSum_le`, `corollary3_2_tsum_weighted_rpow_le`
- `counterexample_theorem3_3_endpoint_one`, `counterexample_theorem3_3_power_const_up`,
  `counterexample_theorem3_3_power_const_down`, `counterexample_theorem3_4_printed_exponent`,
  `counterexample_corollary3_1_same_const`, `counterexample_corollary3_2_same_const`,
  `counterexample_corollary3_1_endpoint`
- `geometricMeanMaximalOp`, `not_subadditive_geometricMeanMaximalOp`,
  `geometricMeanMaximalOp_weightedPowerSum_two_le`,
  `benchmark_extrapolation_geometricMeanMaximalOp`, `benchmark_corollary3_2_dyadicExpSpikeWeight`

## Source correspondence

- Section 3 (`main.tex`, lines 1467–1639): Theorem 3.3
  (`\label{T3}`) and Theorem 3.4 errata counterexamples, Corollary 3.1 (`\label{Cv1}`), and
  Corollary 3.2.

## Statement notes

- Theorem 3.3 (`main.tex`, lines 1467–1497): the endpoint $p = 1$ fails when $p_0 > 1$
  (`counterexample_theorem3_3_endpoint_one`), and un-exponentiated norm constants fail in power-sum
  extrapolation (`counterexample_theorem3_3_power_const_up`,
  `counterexample_theorem3_3_power_const_down`).
- Theorem 3.4 (`main.tex`, lines 1512–1517): retaining exponent $p_0$ instead of $p$ in the
  conclusion fails (`counterexample_theorem3_4_printed_exponent`).
- Corollary 3.1 (`main.tex`, lines 1566–1578) and Corollary 3.2 (`main.tex`, lines 1600–1638):
  preserving the identical constant $C$ fails (`counterexample_corollary3_1_same_const`,
  `counterexample_corollary3_2_same_const`), the endpoint $p = r$ in Corollary 3.1 fails for
  weight-dependent bounds (`counterexample_corollary3_1_endpoint`), and although the source proof of
  Corollary 3.2 invokes $\mathcal{A}_\infty = \bigcup_{q > 1} \mathcal{A}_q$ from Theorem 3.5
  part 3 (which fails on `ℕ+`, `counterexample_theorem3_5_part3`), Corollary 3.2 itself holds on all
  $w \in \mathcal{A}_\infty$ via dyadic-shell factorization (`corollary3_2_weightedPowerSum_le`).
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2304_14250

/-! ### Section 1: Dyadic-Shell Factorization of `IsPrefixAInfty` Weights (`w = v * σ`) -/

private def pow2 (m : ℕ) : ℕ+ := ⟨2 ^ m, pow_pos zero_lt_two m⟩

private theorem pow2_coe (m : ℕ) : ((pow2 m : ℕ+) : ℕ) = 2 ^ m := rfl

private theorem pow2_cast_real (m : ℕ) : ((pow2 m : ℕ+) : ℝ) = (2 : ℝ) ^ m := by
  change ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m; push_cast; rfl

private theorem pow2_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : pow2 m₁ ≤ pow2 m₂ :=
  Nat.pow_le_pow_right zero_lt_two h

private def dyadicPrefixSum (w : ℕ+ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ prefixInterval (pow2 m), w j

private theorem dyadicPrefixSum_pos {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) (m : ℕ) :
    0 < dyadicPrefixSum w m := hw.sum_prefixInterval_pos (pow2 m)

private theorem le_mul_exp_avg_log_inv {T : Finset ℕ+} {N : ℝ} (hN : 0 < N)
    (hcard : (T.card : ℝ) = N) {w : ℕ+ → ℝ} (hw : IsPositiveWeight w) :
    N ≤ (∑ j ∈ T, w j) * Real.exp ((∑ j ∈ T, Real.log (1 / w j)) / N) := by
  have hjensen := convexOn_exp.map_sum_le (t := T)
    (w := fun _ ↦ (1 : ℝ) / N) (p := fun j ↦ Real.log (w j)) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div_cancel hN.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, one_div_mul_eq_div] at hjensen
  rw [← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_congr rfl fun j _ ↦ Real.exp_log (hw j)] at hjensen
  have hlog_neg : (∑ j ∈ T, Real.log (1 / w j)) / N = -((∑ j ∈ T, Real.log (w j)) / N) := by
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [one_div, Real.log_inv]
  rw [hlog_neg, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith [(le_div_iff₀ hN).mp hjensen]

private theorem dyadicPrefixSum_sq_le {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) (m : ℕ) :
    (dyadicPrefixSum w (m + 1)) ^ 2 ≤
      4 * (prefixAInftyNorm w) ^ 2 * dyadicPrefixSum w m *
        (dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m) := by
  let L : Finset ℕ+ := prefixInterval (pow2 m)
  let U : Finset ℕ+ := prefixInterval (pow2 (m + 1))
  let R : Finset ℕ+ := U \ L
  have hsub : L ⊆ U := prefixInterval_mono (pow2_mono (Nat.le_succ m))
  have hN_pos : 0 < (2 : ℝ) ^ m := pow_pos two_pos m
  have hcardL : (L.card : ℝ) = (2 : ℝ) ^ m := by
    rw [card_prefixInterval, pow2_coe]; push_cast; rfl
  have hcardR : (R.card : ℝ) = (2 : ℝ) ^ m := by
    have hadd : R.card + L.card = U.card := Finset.card_sdiff_add_card_eq_card hsub
    rw [card_prefixInterval, card_prefixInterval, pow2_coe, pow2_coe, pow_succ'] at hadd
    have hR : R.card = 2 ^ m := by omega
    rw [hR]; push_cast; rfl
  have hsum_w : ∑ j ∈ R, w j = dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m := by
    have h := Finset.sum_sdiff hsub (f := w)
    change ∑ j ∈ R, w j + dyadicPrefixSum w m = dyadicPrefixSum w (m + 1) at h; linarith
  have hSm_nn : 0 ≤ dyadicPrefixSum w m := (dyadicPrefixSum_pos hw.isPositiveWeight m).le
  have hdiff_nn : 0 ≤ dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m := by
    rw [← hsum_w]; exact Finset.sum_nonneg fun j _ ↦ hw.isPositiveWeight.nonneg j
  let a : ℝ := (∑ j ∈ L, Real.log (1 / w j)) / (2 : ℝ) ^ m
  let b : ℝ := (∑ j ∈ R, Real.log (1 / w j)) / (2 : ℝ) ^ m
  have hL := le_mul_exp_avg_log_inv hN_pos hcardL hw.isPositiveWeight
  have hR : (2 : ℝ) ^ m ≤ (dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m) * Real.exp b := by
    simpa only [hsum_w] using le_mul_exp_avg_log_inv hN_pos hcardR hw.isPositiveWeight
  have hLR_prod : ((2 : ℝ) ^ m) ^ 2 ≤
      (dyadicPrefixSum w m * Real.exp a) *
        ((dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m) * Real.exp b) := by
    rw [sq]; exact mul_le_mul hL hR hN_pos.le (mul_nonneg hSm_nn (Real.exp_pos a).le)
  have hlog_avg :
      (∑ j ∈ U, Real.log (1 / w j)) / ((pow2 (m + 1) : ℕ+) : ℝ) = (a + b) / 2 := by
    have hs := (Finset.sum_sdiff hsub (f := fun j ↦ Real.log (1 / w j))).symm
    change ∑ j ∈ U, Real.log (1 / w j) =
      ∑ j ∈ R, Real.log (1 / w j) + ∑ j ∈ L, Real.log (1 / w j) at hs
    rw [hs, pow2_cast_real, pow_succ']; dsimp [a, b]; field_simp [hN_pos.ne']; ring
  have hterm := hw.term_le_norm (pow2 (m + 1))
  change (dyadicPrefixSum w (m + 1) / ((pow2 (m + 1) : ℕ+) : ℝ)) *
    Real.exp ((∑ j ∈ U, Real.log (1 / w j)) / ((pow2 (m + 1) : ℕ+) : ℝ)) ≤
      prefixAInftyNorm w at hterm
  rw [hlog_avg, pow2_cast_real, pow_succ', div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at hterm
  have hpow := pow_le_pow_left₀
    (mul_nonneg (dyadicPrefixSum_pos hw.isPositiveWeight (m + 1)).le (Real.exp_pos _).le) hterm 2
  have hexp_sq : (Real.exp ((a + b) / 2)) ^ 2 = Real.exp a * Real.exp b := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsq_term : (dyadicPrefixSum w (m + 1)) ^ 2 * (Real.exp a * Real.exp b) ≤
      4 * (prefixAInftyNorm w) ^ 2 * ((2 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, hexp_sq] at hpow
    linarith [show (prefixAInftyNorm w * (2 * (2 : ℝ) ^ m)) ^ 2 =
      4 * (prefixAInftyNorm w) ^ 2 * ((2 : ℝ) ^ m) ^ 2 by ring]
  have hkey : (dyadicPrefixSum w (m + 1)) ^ 2 * ((2 : ℝ) ^ m) ^ 2 ≤
      (4 * (prefixAInftyNorm w) ^ 2 * dyadicPrefixSum w m *
        (dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m)) * ((2 : ℝ) ^ m) ^ 2 :=
    (mul_le_mul_of_nonneg_left hLR_prod (sq_nonneg _)).trans
      (((by ring : (dyadicPrefixSum w (m + 1)) ^ 2 * ((dyadicPrefixSum w m * Real.exp a) *
          ((dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m) * Real.exp b)) =
        ((dyadicPrefixSum w (m + 1)) ^ 2 * (Real.exp a * Real.exp b)) *
          (dyadicPrefixSum w m * (dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m))) ▸
        mul_le_mul_of_nonneg_right hsq_term (mul_nonneg hSm_nn hdiff_nn)).trans_eq (by ring))
  exact le_of_mul_le_mul_right hkey (sq_pos_of_pos hN_pos)

private theorem dyadicPrefixSum_succ_le {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) (m : ℕ) :
    dyadicPrefixSum w (m + 1) ≤ 4 * (prefixAInftyNorm w) ^ 2 * dyadicPrefixSum w m := by
  have hSm_pos : 0 < dyadicPrefixSum w m := dyadicPrefixSum_pos hw.isPositiveWeight m
  have hS1_pos : 0 < dyadicPrefixSum w (m + 1) := dyadicPrefixSum_pos hw.isPositiveWeight (m + 1)
  exact le_of_mul_le_mul_right ((sq _).symm.trans_le ((dyadicPrefixSum_sq_le hw m).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))) hS1_pos

private theorem dyadicPrefixSum_le_succ {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) (m : ℕ) :
    dyadicPrefixSum w m ≤
      (1 - 1 / (4 * (prefixAInftyNorm w) ^ 2)) * dyadicPrefixSum w (m + 1) := by
  have hA_pos : 0 < 4 * (prefixAInftyNorm w) ^ 2 := by have := hw.one_le_norm; positivity
  have hS1_pos : 0 < dyadicPrefixSum w (m + 1) := dyadicPrefixSum_pos hw.isPositiveWeight (m + 1)
  have hSm_le : dyadicPrefixSum w m ≤ dyadicPrefixSum w (m + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (prefixInterval_mono (pow2_mono (Nat.le_succ m)))
      fun _ _ _ ↦ hw.isPositiveWeight.nonneg _
  have hmul : dyadicPrefixSum w (m + 1) * dyadicPrefixSum w (m + 1) ≤
      (4 * (prefixAInftyNorm w) ^ 2 * (dyadicPrefixSum w (m + 1) - dyadicPrefixSum w m)) *
        dyadicPrefixSum w (m + 1) :=
    (sq _).symm.trans_le ((dyadicPrefixSum_sq_le hw m).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSm_le hA_pos.le)
        (sub_nonneg.mpr hSm_le)).trans_eq (by ring)))
  have hstep := le_of_mul_le_mul_right hmul hS1_pos
  have hlin : dyadicPrefixSum w m * (4 * (prefixAInftyNorm w) ^ 2) ≤
      (4 * (prefixAInftyNorm w) ^ 2 - 1) * dyadicPrefixSum w (m + 1) := by linarith
  exact ((le_div_iff₀ hA_pos).mpr hlin).trans_eq
    (by rw [mul_div_right_comm, sub_div, div_self hA_pos.ne'])

private theorem dyadicPrefixSum_le_pow_mul {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) {m M : ℕ}
    (hm : m ≤ M) :
    dyadicPrefixSum w M ≤ (4 * (prefixAInftyNorm w) ^ 2) ^ (M - m) * dyadicPrefixSum w m := by
  let C : ℝ := 4 * (prefixAInftyNorm w) ^ 2
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hiter : ∀ d : ℕ, dyadicPrefixSum w (m + d) ≤ C ^ d * dyadicPrefixSum w m := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      exact (by omega : m + (d + 1) = (m + d) + 1) ▸ (dyadicPrefixSum_succ_le hw (m + d)).trans
        ((mul_le_mul_of_nonneg_left ih hC_nn).trans_eq (by rw [pow_succ']; ring))
  simpa only [Nat.add_sub_of_le hm] using hiter (M - m)

private theorem dyadicPrefixSum_le_decay_pow_mul {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) {m M : ℕ}
    (hm : m ≤ M) :
    dyadicPrefixSum w m ≤
      (1 - 1 / (4 * (prefixAInftyNorm w) ^ 2)) ^ (M - m) * dyadicPrefixSum w M := by
  let θ : ℝ := 1 - 1 / (4 * (prefixAInftyNorm w) ^ 2)
  have hθ_nn : 0 ≤ θ := by
    have hinv : 1 / (4 * (prefixAInftyNorm w) ^ 2) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [hw.one_le_norm])
    dsimp [θ]; linarith
  have hiter : ∀ d : ℕ, dyadicPrefixSum w m ≤ θ ^ d * dyadicPrefixSum w (m + d) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep : dyadicPrefixSum w (m + d) ≤ θ * dyadicPrefixSum w ((m + d) + 1) :=
        dyadicPrefixSum_le_succ hw (m + d)
      exact ih.trans ((mul_le_mul_of_nonneg_left hstep (pow_nonneg hθ_nn d)).trans_eq
        (by rw [pow_succ', show m + (d + 1) = (m + d) + 1 by omega]; ring))
  simpa only [Nat.add_sub_of_le hm] using hiter (M - m)

private def dyadicFiber (n : ℕ+) (m : ℕ) : Finset ℕ+ :=
  (prefixInterval n).filter (fun k ↦ Nat.log 2 (k : ℕ) = m)

private theorem sum_dyadicFiber (n : ℕ+) (F : ℕ+ → ℝ) :
    ∑ m ∈ Finset.range (Nat.log 2 (n : ℕ) + 1), ∑ k ∈ dyadicFiber n m, F k =
      ∑ k ∈ prefixInterval n, F k :=
  Finset.sum_fiberwise_of_maps_to
    (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
      (mem_prefixInterval.mp hk)))) F

private theorem dyadicFiber_subset_pow2_succ (n : ℕ+) (m : ℕ) :
    dyadicFiber n m ⊆ prefixInterval (pow2 (m + 1)) := fun k hk ↦ by
  have hlog : Nat.log 2 (k : ℕ) = m := (Finset.mem_filter.mp hk).2
  exact mem_prefixInterval.mpr (hlog ▸ Nat.lt_pow_succ_log_self Nat.one_lt_two (k : ℕ)).le

private theorem card_dyadicFiber_le (n : ℕ+) (m : ℕ) :
    (dyadicFiber n m).card ≤ 2 ^ m := by
  have hsub : (dyadicFiber n m).image (fun k : ℕ+ ↦ (k : ℕ)) ⊆
      Finset.Ico (2 ^ m) (2 ^ (m + 1)) := fun x hx ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hlog : Nat.log 2 (k : ℕ) = m := (Finset.mem_filter.mp hk).2
    exact Finset.mem_Ico.mpr ⟨hlog ▸ Nat.pow_log_le_self 2 k.ne_zero,
      hlog ▸ Nat.lt_pow_succ_log_self Nat.one_lt_two (k : ℕ)⟩
  have hcard := (Finset.card_image_of_injective (dyadicFiber n m) PNat.coe_injective).symm.trans_le
    (Finset.card_le_card hsub)
  rw [Nat.card_Ico, pow_succ'] at hcard; omega

/-- Explicit $\mathcal{A}_q$ target exponent $q(A) = 2 + \frac{\log(4 A^2)}{\log(3/2)}$ for the
dyadic-shell factorization of a discrete $\mathcal{A}_\infty$ weight with norm $A$. -/
noncomputable def aInftyFactorExponent (A : ℝ) : ℝ :=
  2 + Real.log (4 * A ^ 2) / Real.log (3 / 2)

/-- Definitional unfolding of `aInftyFactorExponent`. -/
theorem aInftyFactorExponent_def (A : ℝ) :
    aInftyFactorExponent A = 2 + Real.log (4 * A ^ 2) / Real.log (3 / 2) := rfl

/-- Strict lower bound `2 < aInftyFactorExponent A` whenever `1 ≤ A`. -/
theorem two_lt_aInftyFactorExponent {A : ℝ} (hA : 1 ≤ A) : 2 < aInftyFactorExponent A := by
  rw [aInftyFactorExponent_def]
  have h4 : (1 : ℝ) < 4 * A ^ 2 := by nlinarith
  linarith [div_pos (Real.log_pos h4) (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))]

/-- Strict lower bound `1 < aInftyFactorExponent A` whenever `1 ≤ A`. -/
theorem one_lt_aInftyFactorExponent {A : ℝ} (hA : 1 ≤ A) : 1 < aInftyFactorExponent A :=
  one_lt_two.trans (two_lt_aInftyFactorExponent hA)

/-- Explicit upper bound $(1 + 8 A^4) \cdot 8^{q(A) - 1}$ on the $\mathcal{A}_{q(A)}$ norm of the
dyadic-shell majorant factor $v$ for a discrete $\mathcal{A}_\infty$ weight with norm $A$. -/
noncomputable def aInftyFactorBound (A : ℝ) : ℝ :=
  (1 + 8 * A ^ 4) * (8 : ℝ) ^ (aInftyFactorExponent A - 1)

/-- Definitional unfolding of `aInftyFactorBound`. -/
theorem aInftyFactorBound_def (A : ℝ) :
    aInftyFactorBound A = (1 + 8 * A ^ 4) * (8 : ℝ) ^ (aInftyFactorExponent A - 1) := rfl

/-- Lower bound `1 ≤ aInftyFactorBound A` whenever `1 ≤ A`. -/
theorem one_le_aInftyFactorBound {A : ℝ} (hA : 1 ≤ A) : 1 ≤ aInftyFactorBound A := by
  rw [aInftyFactorBound_def]
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
    (Real.one_le_rpow (by norm_num) (sub_pos.mpr (one_lt_aInftyFactorExponent hA)).le)

/-- Quantitative dyadic-shell factorization of any discrete prefix $\mathcal{A}_\infty$ weight:
every `IsPrefixAInfty w` factors as `w k = v k * σ k` where `v` belongs to
`IsPrefixAp (aInftyFactorExponent (prefixAInftyNorm w))` with norm at most
`aInftyFactorBound (prefixAInftyNorm w)` and `σ` takes values in `(0, 1]` with prefix-average
logarithmic trough bounded by `4 * (Real.log (prefixAInftyNorm w) + 1)`. -/
theorem IsPrefixAInfty.exists_factorization_isPrefixAp {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) :
    ∃ v σ : ℕ+ → ℝ,
      IsPositiveWeight v ∧ IsPositiveWeight σ ∧
      (∀ k : ℕ+, σ k ≤ 1) ∧ (∀ k : ℕ+, w k = v k * σ k) ∧
      IsPrefixAp (aInftyFactorExponent (prefixAInftyNorm w)) v ∧
      prefixApNorm (aInftyFactorExponent (prefixAInftyNorm w)) v ≤
        aInftyFactorBound (prefixAInftyNorm w) ∧
      ∀ n : ℕ+,
        (∑ k ∈ prefixInterval n, Real.log (1 / σ k)) / (n : ℝ) ≤
          4 * (Real.log (prefixAInftyNorm w) + 1) := by
  let A : ℝ := prefixAInftyNorm w
  have hA1 : 1 ≤ A := hw.one_le_norm
  have h4A_pos : 0 < 4 * A ^ 2 := by positivity
  let μ : ℕ → ℝ := fun m ↦ dyadicPrefixSum w (m + 1) / (2 : ℝ) ^ (m + 1)
  have hμ_pos : ∀ m : ℕ, 0 < μ m := fun m ↦
    div_pos (dyadicPrefixSum_pos hw.isPositiveWeight (m + 1)) (pow_pos two_pos (m + 1))
  let v : ℕ+ → ℝ := fun k ↦ max (w k) (μ (Nat.log 2 (k : ℕ)))
  let σ : ℕ+ → ℝ := fun k ↦ w k / v k
  have hv_pos : IsPositiveWeight v := fun k ↦
    lt_of_lt_of_le (hw.isPositiveWeight k) (le_max_left _ _)
  have hσ_pos : IsPositiveWeight σ := hw.isPositiveWeight.div hv_pos
  have hσ_le1 : ∀ k : ℕ+, σ k ≤ 1 := fun k ↦ (div_le_one (hv_pos k)).mpr (le_max_left _ _)
  have hw_eq : ∀ k : ℕ+, w k = v k * σ k := fun k ↦ (mul_div_cancel₀ (w k) (hv_pos k).ne').symm
  let q : ℝ := aInftyFactorExponent A
  have hq_gt2 : 2 < q := two_lt_aInftyFactorExponent hA1
  have hq_gt1 : 1 < q := one_lt_aInftyFactorExponent hA1
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
  let β : ℝ := 1 / (q - 1)
  have hβ_pos : 0 < β := one_div_pos.mpr hq1_pos
  have hβ_le1 : β ≤ 1 := (div_le_one hq1_pos).mpr (by linarith)
  have h4A_rpow : (4 * A ^ 2) ^ β ≤ 3 / 2 := by
    have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hq_eq : Real.log (3 / 2) * (q - 1) = Real.log (3 / 2) + Real.log (4 * A ^ 2) := by
      dsimp [q]; rw [aInftyFactorExponent_def]; field_simp [hlog32_pos.ne']; ring
    have hmul_log : β * Real.log (4 * A ^ 2) ≤ Real.log (3 / 2) := by
      dsimp [β]; rw [one_div_mul_eq_div, div_le_iff₀ hq1_pos]; linarith
    rw [Real.rpow_def_of_pos h4A_pos, mul_comm (Real.log (4 * A ^ 2)) β]
    exact (Real.exp_le_exp.mpr hmul_log).trans_eq (Real.exp_log (by norm_num))
  have hv_ap_and_norm : IsPrefixAp q v ∧ prefixApNorm q v ≤ aInftyFactorBound A := by
    refine prefixApNorm_le_of_forall_le hq_gt1 hv_pos
      (zero_le_one.trans (one_le_aInftyFactorBound hA1)) fun n ↦ ?_
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
    let M : ℕ := Nat.log 2 (n : ℕ)
    have h2M_le : (2 : ℝ) ^ M ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 n.ne_zero
    let W : ℝ := ∑ k ∈ prefixInterval n, w k
    have hW_pos : 0 < W := hw.isPositiveWeight.sum_prefixInterval_pos n
    have hSM_le_W : dyadicPrefixSum w M ≤ W :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (prefixInterval_mono (Nat.pow_log_le_self 2 n.ne_zero))
        fun _ _ _ ↦ hw.isPositiveWeight.nonneg _
    have hW_le_SM1 : W ≤ dyadicPrefixSum w (M + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (prefixInterval_mono (Nat.lt_pow_succ_log_self Nat.one_lt_two (n : ℕ)).le)
        fun _ _ _ ↦ hw.isPositiveWeight.nonneg _
    have hSM1_le_W : dyadicPrefixSum w (M + 1) ≤ 4 * A ^ 2 * W :=
      (dyadicPrefixSum_succ_le hw M).trans (mul_le_mul_of_nonneg_left hSM_le_W h4A_pos.le)
    let θ : ℝ := 1 - 1 / (4 * A ^ 2)
    have hθ_nn : 0 ≤ θ := by
      have hinv : 1 / (4 * A ^ 2) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      dsimp [θ]; linarith
    have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith [one_div_pos.mpr h4A_pos]
    have hgeom_θ : ∑ m ∈ Finset.range (M + 1), θ ^ (M - m) ≤ 4 * A ^ 2 := by
      have hrefl := Finset.sum_range_reflect (fun j ↦ θ ^ j) (M + 1)
      simp only [Nat.add_sub_cancel] at hrefl
      rw [hrefl, geom_sum_eq hθ_lt1.ne (M + 1),
        show (θ ^ (M + 1) - 1) / (θ - 1) = (1 - θ ^ (M + 1)) / (1 - θ) by ring,
        show 1 - θ = 1 / (4 * A ^ 2) by dsimp [θ]; ring, one_div, div_inv_eq_mul]
      linarith [mul_nonneg (pow_nonneg hθ_nn (M + 1)) h4A_pos.le]
    have hsum_v : ∑ k ∈ prefixInterval n, v k ≤ (1 + 8 * A ^ 4) * W := by
      have hv_le_add : ∑ k ∈ prefixInterval n, v k ≤
          W + ∑ k ∈ prefixInterval n, μ (Nat.log 2 (k : ℕ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ ↦ max_le
          (le_add_of_nonneg_right (hμ_pos (Nat.log 2 (k : ℕ))).le)
          (le_add_of_nonneg_left (hw.isPositiveWeight.nonneg k))
      have hμ_sum : ∑ k ∈ prefixInterval n, μ (Nat.log 2 (k : ℕ)) ≤ 8 * A ^ 4 * W := by
        rw [← sum_dyadicFiber n (fun k ↦ μ (Nat.log 2 (k : ℕ)))]
        have hfiber_μ : ∀ m ∈ Finset.range (M + 1),
            ∑ k ∈ dyadicFiber n m, μ (Nat.log 2 (k : ℕ)) ≤
              ((1 / 2 : ℝ) * dyadicPrefixSum w (M + 1)) * θ ^ (M - m) := fun m hm ↦ by
          have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hcongr : ∑ k ∈ dyadicFiber n m, μ (Nat.log 2 (k : ℕ)) =
              ((dyadicFiber n m).card : ℝ) * μ m := by
            rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
              Finset.sum_const, nsmul_eq_mul]
          have hcard_r : ((dyadicFiber n m).card : ℝ) ≤ (2 : ℝ) ^ m := by
            exact_mod_cast card_dyadicFiber_le n m
          have hSm1 : dyadicPrefixSum w (m + 1) ≤ θ ^ (M - m) * dyadicPrefixSum w (M + 1) := by
            simpa only [Nat.succ_sub_succ_eq_sub] using
              dyadicPrefixSum_le_decay_pow_mul hw (Nat.succ_le_succ hm_le)
          have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          calc
            ∑ k ∈ dyadicFiber n m, μ (Nat.log 2 (k : ℕ)) ≤
                (2 : ℝ) ^ m * (dyadicPrefixSum w (m + 1) / (2 : ℝ) ^ (m + 1)) :=
              hcongr.trans_le (mul_le_mul_of_nonneg_right hcard_r (hμ_pos m).le)
            _ = (1 / 2 : ℝ) * dyadicPrefixSum w (m + 1) := by rw [pow_succ']; field_simp [h2m_ne]
            _ ≤ ((1 / 2 : ℝ) * dyadicPrefixSum w (M + 1)) * θ ^ (M - m) :=
              (mul_le_mul_of_nonneg_left hSm1 (by norm_num)).trans_eq (by ring)
        have hs1 : ∑ m ∈ Finset.range (M + 1), ∑ k ∈ dyadicFiber n m, μ (Nat.log 2 (k : ℕ)) ≤
            ((1 / 2 : ℝ) * dyadicPrefixSum w (M + 1)) *
              ∑ m ∈ Finset.range (M + 1), θ ^ (M - m) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hfiber_μ
        exact (hs1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSM1_le_W (by norm_num)) hgeom_θ
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hθ_nn _) (by positivity))).trans_eq (by ring)
      linarith
    have havg_v1 : (∑ k ∈ prefixInterval n, v k) / (n : ℝ) ≤ (1 + 8 * A ^ 4) * (W / (n : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsum_v hn_pos.le
    have hWn_pos : 0 < W / (n : ℝ) := div_pos hW_pos hn_pos
    have hsum_v_dual :
        (∑ k ∈ prefixInterval n, (v k) ^ (-β)) / (n : ℝ) ≤ 8 * (W / (n : ℝ)) ^ (-β) := by
      rw [← sum_dyadicFiber n (fun k ↦ (v k) ^ (-β))]
      have hfiber_dual : ∀ m ∈ Finset.range (M + 1),
          ∑ k ∈ dyadicFiber n m, (v k) ^ (-β) ≤
            (2 * (W / (n : ℝ)) ^ (-β)) * ((2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (M - m)) := fun m hm ↦ by
        have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 2 * (n : ℝ) :=
          (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ hm_le)).trans
            (by rw [pow_succ']; linarith)
        have hW_le_pow : W ≤ (4 * A ^ 2) ^ (M - m) * dyadicPrefixSum w (m + 1) :=
          hW_le_SM1.trans (by
            simpa only [Nat.succ_sub_succ_eq_sub] using
              dyadicPrefixSum_le_pow_mul hw (Nat.succ_le_succ hm_le))
        have hlow_pos : 0 < (W / (2 * (n : ℝ))) / (4 * A ^ 2) ^ (M - m) := by positivity
        have hpt : ∀ k ∈ dyadicFiber n m,
            (v k) ^ (-β) ≤ 2 * (W / (n : ℝ)) ^ (-β) * (3 / 2 : ℝ) ^ (M - m) := fun k hk ↦ by
          have hlog : Nat.log 2 (k : ℕ) = m := (Finset.mem_filter.mp hk).2
          have hv_ge : (W / (2 * (n : ℝ))) / (4 * A ^ 2) ^ (M - m) ≤ v k := by
            have h1 : W / (4 * A ^ 2) ^ (M - m) ≤ dyadicPrefixSum w (m + 1) :=
              (div_le_iff₀' (pow_pos h4A_pos _)).mpr hW_le_pow
            have h2 : (W / (2 * (n : ℝ))) / (4 * A ^ 2) ^ (M - m) ≤ μ m := by
              rw [div_right_comm]
              exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
                (div_le_div_of_nonneg_left (dyadicPrefixSum_pos hw.isPositiveWeight (m + 1)).le
                  (pow_pos two_pos (m + 1)) h2m1_le)
            exact h2.trans (hlog ▸ le_max_right (w k) (μ (Nat.log 2 (k : ℕ))))
          have hrpow := Real.rpow_le_rpow_of_nonpos hlow_pos hv_ge (neg_nonpos.mpr hβ_pos.le)
          have h2β : (2 : ℝ) ^ β ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two hβ_le1).trans_eq (Real.rpow_one 2)
          have hpow_C : ((4 * A ^ 2) ^ (M - m)) ^ β ≤ (3 / 2 : ℝ) ^ (M - m) := by
            have hcomm : ((4 * A ^ 2) ^ (M - m)) ^ β = ((4 * A ^ 2) ^ β) ^ (M - m) := by
              rw [← Real.rpow_natCast (4 * A ^ 2) (M - m), ← Real.rpow_mul h4A_pos.le,
                mul_comm ((M - m : ℕ) : ℝ) β, Real.rpow_mul h4A_pos.le,
                Real.rpow_natCast ((4 * A ^ 2) ^ β) (M - m)]
            exact hcomm ▸ pow_le_pow_left₀ (Real.rpow_nonneg h4A_pos.le β) h4A_rpow (M - m)
          have hrhs_eq : ((W / (2 * (n : ℝ))) / (4 * A ^ 2) ^ (M - m)) ^ (-β) =
              (2 : ℝ) ^ β * (W / (n : ℝ)) ^ (-β) * (((4 * A ^ 2) ^ (M - m)) ^ β) := by
            rw [show W / (2 * (n : ℝ)) = (W / (n : ℝ)) / 2 by ring,
              Real.div_rpow (div_nonneg hWn_pos.le two_pos.le) (pow_nonneg h4A_pos.le _),
              Real.div_rpow hWn_pos.le two_pos.le, div_eq_mul_inv, div_eq_mul_inv,
              ← Real.rpow_neg two_pos.le, ← Real.rpow_neg (pow_nonneg h4A_pos.le _), neg_neg]
            ring
          rw [hrhs_eq] at hrpow
          exact hrpow.trans (mul_le_mul
            (mul_le_mul_of_nonneg_right h2β (Real.rpow_nonneg hWn_pos.le _)) hpow_C
            (Real.rpow_nonneg (pow_nonneg h4A_pos.le _) _)
            (mul_nonneg two_pos.le (Real.rpow_nonneg hWn_pos.le _)))
        have hcard_r : ((dyadicFiber n m).card : ℝ) ≤ (2 : ℝ) ^ m := by
          exact_mod_cast card_dyadicFiber_le n m
        have hs_pt : ∑ k ∈ dyadicFiber n m, (v k) ^ (-β) ≤
            ((dyadicFiber n m).card : ℝ) *
              (2 * (W / (n : ℝ)) ^ (-β) * (3 / 2 : ℝ) ^ (M - m)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hpt
        exact (hs_pt.trans (mul_le_mul_of_nonneg_right hcard_r (by positivity))).trans_eq (by ring)
      have hgeom34 : ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (M - m) ≤
          4 * (n : ℝ) := by
        have hrew : ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (M - m) =
            (2 : ℝ) ^ M * ∑ m ∈ Finset.range (M + 1), (3 / 4 : ℝ) ^ (M - m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [show (3 / 2 : ℝ) = 2 * (3 / 4 : ℝ) by norm_num, mul_pow, ← mul_assoc,
            ← pow_add, Nat.add_sub_of_le hm_le]
        have hrefl := Finset.sum_range_reflect (fun j ↦ (3 / 4 : ℝ) ^ j) (M + 1)
        simp only [Nat.add_sub_cancel] at hrefl
        have hsum4 : ∑ j ∈ Finset.range (M + 1), (3 / 4 : ℝ) ^ j ≤ 4 := by
          rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1) (M + 1)]
          have heq : ((3 / 4 : ℝ) ^ (M + 1) - 1) / (3 / 4 - 1) =
              4 - 4 * (3 / 4 : ℝ) ^ (M + 1) := by ring
          linarith [heq, (by positivity : 0 ≤ (3 / 4 : ℝ) ^ (M + 1))]
        rw [hrew, hrefl]
        exact (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans (by linarith)
      have htot : ∑ m ∈ Finset.range (M + 1), ∑ k ∈ dyadicFiber n m, (v k) ^ (-β) ≤
          (2 * (W / (n : ℝ)) ^ (-β)) * (4 * (n : ℝ)) := by
        have hs1 : ∑ m ∈ Finset.range (M + 1), ∑ k ∈ dyadicFiber n m, (v k) ^ (-β) ≤
            (2 * (W / (n : ℝ)) ^ (-β)) *
              ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m * (3 / 2 : ℝ) ^ (M - m) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hfiber_dual
        exact hs1.trans (mul_le_mul_of_nonneg_left hgeom34 (by positivity))
      exact (div_le_div_of_nonneg_right htot hn_pos.le).trans_eq (by field_simp [hn_pos.ne']; ring)
    have havg_v2_nn : 0 ≤ (∑ k ∈ prefixInterval n, (v k) ^ (-β)) / (n : ℝ) :=
      div_nonneg ((hv_pos.rpow _).sum_prefixInterval_nonneg n) hn_pos.le
    have havg_v2 : ((∑ k ∈ prefixInterval n, (v k) ^ (-(1 / (q - 1)))) / (n : ℝ)) ^ (q - 1) ≤
        (8 : ℝ) ^ (q - 1) * (W / (n : ℝ)) ^ (-1 : ℝ) := by
      have hr := Real.rpow_le_rpow havg_v2_nn hsum_v_dual hq1_pos.le
      rwa [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hWn_pos.le _),
        ← Real.rpow_mul hWn_pos.le,
        show -β * (q - 1) = -1 by dsimp [β]; field_simp [hq1_pos.ne']] at hr
    have hprod := mul_le_mul havg_v1 havg_v2
      (Real.rpow_nonneg havg_v2_nn _) (mul_nonneg (by positivity) hWn_pos.le)
    have hcancel : (W / (n : ℝ)) * (W / (n : ℝ)) ^ (-1 : ℝ) = 1 := by
      rw [Real.rpow_neg_one, mul_inv_cancel₀ hWn_pos.ne']
    rw [aInftyFactorBound_def]
    exact hprod.trans_eq (by
      rw [show ((1 + 8 * A ^ 4) * (W / (n : ℝ))) * ((8 : ℝ) ^ (q - 1) * (W / (n : ℝ)) ^ (-1 : ℝ)) =
        (1 + 8 * A ^ 4) * (8 : ℝ) ^ (q - 1) * ((W / (n : ℝ)) * (W / (n : ℝ)) ^ (-1 : ℝ)) by ring,
        hcancel, mul_one])
  refine ⟨v, σ, hv_pos, hσ_pos, hσ_le1, hw_eq, hv_ap_and_norm.1, hv_ap_and_norm.2, fun n ↦ ?_⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  let M : ℕ := Nat.log 2 (n : ℕ)
  have h2M_le : (2 : ℝ) ^ M ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 n.ne_zero
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hshell_log : ∀ m : ℕ, ∑ j ∈ prefixInterval (pow2 (m + 1)), max 0 (Real.log (μ m / w j)) ≤
      (2 : ℝ) ^ (m + 1) * (Real.log A + 1) := fun m ↦ by
    let U : Finset ℕ+ := prefixInterval (pow2 (m + 1))
    let N : ℝ := (2 : ℝ) ^ (m + 1)
    have hN_pos : 0 < N := pow_pos two_pos (m + 1)
    have hN_eq : ((pow2 (m + 1) : ℕ+) : ℝ) = N := pow2_cast_real (m + 1)
    have hpt : ∀ j ∈ U, max 0 (Real.log (μ m / w j)) ≤ Real.log (μ m / w j) + w j / μ m :=
      fun j _ ↦ max_le (by
        have := Real.log_le_sub_one_of_pos (div_pos (hw.isPositiveWeight j) (hμ_pos m))
        have : Real.log (μ m / w j) = -Real.log (w j / μ m) := by rw [← inv_div, Real.log_inv]
        linarith)
        (le_add_of_nonneg_right (div_nonneg (hw.isPositiveWeight.nonneg j) (hμ_pos m).le))
    have hsum_ratio : ∑ j ∈ U, w j / μ m = N := by
      rw [← Finset.sum_div]
      change dyadicPrefixSum w (m + 1) / (dyadicPrefixSum w (m + 1) / N) = N
      field_simp [(dyadicPrefixSum_pos hw.isPositiveWeight (m + 1)).ne', hN_pos.ne']
    have hsum_log : ∑ j ∈ U, Real.log (μ m / w j) ≤ N * Real.log A := by
      have hcongr : ∀ j ∈ U, Real.log (μ m / w j) = Real.log (μ m) + Real.log (1 / w j) :=
        fun j _ ↦ by rw [div_eq_mul_one_div, Real.log_mul (hμ_pos m).ne'
          (one_div_pos.mpr (hw.isPositiveWeight j)).ne']
      have hsplit : ∑ j ∈ U, Real.log (μ m / w j) =
          N * Real.log (μ m) + ∑ j ∈ U, Real.log (1 / w j) := by
        rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, sum_const_prefixInterval, hN_eq]
      have hterm := hw.term_le_norm (pow2 (m + 1)); rw [hN_eq] at hterm
      have hlog_le := Real.log_le_log (mul_pos (hμ_pos m) (Real.exp_pos _)) hterm
      rw [Real.log_mul (hμ_pos m).ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hN_pos.le
      rw [mul_add, mul_div_cancel₀ _ hN_pos.ne'] at hmul; linarith [hsplit]
    have hs_add : ∑ j ∈ U, max 0 (Real.log (μ m / w j)) ≤
        (∑ j ∈ U, Real.log (μ m / w j)) + ∑ j ∈ U, w j / μ m := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpt
    exact (hs_add.trans (add_le_add hsum_log hsum_ratio.le)).trans_eq (by ring)
  have hfiber_σ : ∀ m ∈ Finset.range (M + 1), ∑ k ∈ dyadicFiber n m, Real.log (1 / σ k) ≤
      (2 * (Real.log A + 1)) * (2 : ℝ) ^ m := fun m _ ↦ by
    have hcongr : ∀ k ∈ dyadicFiber n m, Real.log (1 / σ k) = max 0 (Real.log (μ m / w k)) :=
      fun k hk ↦ by
        have hlog : Nat.log 2 (k : ℕ) = m := (Finset.mem_filter.mp hk).2
        rw [show 1 / σ k = max (w k) (μ m) / w k by dsimp [σ, v]; rw [hlog, one_div_div]]
        rcases le_total (μ m) (w k) with hle | hle
        · rw [max_eq_left hle, div_self (hw.isPositiveWeight.ne_zero k), Real.log_one,
            eq_comm, max_eq_left_iff]
          exact Real.log_nonpos (div_nonneg (hμ_pos m).le (hw.isPositiveWeight.nonneg k))
            ((div_le_one (hw.isPositiveWeight k)).mpr hle)
        · rw [max_eq_right hle, eq_comm, max_eq_right_iff]
          exact Real.log_nonneg ((one_le_div (hw.isPositiveWeight k)).mpr hle)
    exact ((Finset.sum_congr rfl hcongr).trans_le
      ((Finset.sum_le_sum_of_subset_of_nonneg (dyadicFiber_subset_pow2_succ n m)
        fun _ _ _ ↦ le_max_left 0 _).trans (hshell_log m))).trans_eq (by rw [pow_succ']; ring)
  have hgeom2 : ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m ≤ 2 * (n : ℝ) := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (M + 1), pow_succ']; linarith
  have htot_σ : ∑ k ∈ prefixInterval n, Real.log (1 / σ k) ≤ 4 * (Real.log A + 1) * (n : ℝ) := by
    rw [← sum_dyadicFiber n (fun k ↦ Real.log (1 / σ k))]
    have hs1 : ∑ m ∈ Finset.range (M + 1), ∑ k ∈ dyadicFiber n m, Real.log (1 / σ k) ≤
        (2 * (Real.log A + 1)) * ∑ m ∈ Finset.range (M + 1), (2 : ℝ) ^ m := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hfiber_σ
    exact (hs1.trans (mul_le_mul_of_nonneg_left hgeom2 (by positivity))).trans_eq (by ring)
  exact (div_le_iff₀ hn_pos).mpr htot_σ

/-- Stability of `IsPrefixAInfty` under multiplying by `(σ k) ^ α` (`0 ≤ α`) when `σ` is a
positive `(0, 1]`-valued weight with prefix-average logarithmic trough bounded by `L`. -/
theorem IsPrefixAInfty.mul_rpow_of_le_one_of_avg_log_le {u₀ σ : ℕ+ → ℝ} (hu₀ : IsPrefixAInfty u₀)
    (hσ_pos : IsPositiveWeight σ) (hσ_le : ∀ k : ℕ+, σ k ≤ 1) {L : ℝ}
    (hσ_log : ∀ n : ℕ+, (∑ k ∈ prefixInterval n, Real.log (1 / σ k)) / (n : ℝ) ≤ L)
    {α : ℝ} (hα : 0 ≤ α) :
    IsPrefixAInfty (fun k ↦ u₀ k * (σ k) ^ α) ∧
      prefixAInftyNorm (fun k ↦ u₀ k * (σ k) ^ α) ≤
        Real.exp (α * L) * prefixAInftyNorm u₀ := by
  let w₀ : ℕ+ → ℝ := fun k ↦ u₀ k * (σ k) ^ α
  have hw₀_pos : IsPositiveWeight w₀ := hu₀.isPositiveWeight.mul (hσ_pos.rpow α)
  refine prefixAInftyNorm_le_of_forall_le hw₀_pos
    (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans hu₀.one_le_norm)) fun n ↦ ?_
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hsum_le : (∑ k ∈ prefixInterval n, w₀ k) / (n : ℝ) ≤
      (∑ k ∈ prefixInterval n, u₀ k) / (n : ℝ) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦
      mul_le_of_le_one_right (hu₀.isPositiveWeight.nonneg k)
        (Real.rpow_le_one (hσ_pos.nonneg k) (hσ_le k) hα)) hn_pos.le
  have hlog_eq : (∑ k ∈ prefixInterval n, Real.log (1 / w₀ k)) / (n : ℝ) =
      (∑ k ∈ prefixInterval n, Real.log (1 / u₀ k)) / (n : ℝ) +
        α * ((∑ k ∈ prefixInterval n, Real.log (1 / σ k)) / (n : ℝ)) := by
    have hpt : ∀ k ∈ prefixInterval n,
        Real.log (1 / w₀ k) = Real.log (1 / u₀ k) + α * Real.log (1 / σ k) := fun k _ ↦ by
      dsimp [w₀]
      rw [one_div, mul_inv,
        Real.log_mul (inv_ne_zero (hu₀.isPositiveWeight.ne_zero k))
          (inv_ne_zero (Real.rpow_pos_of_pos (hσ_pos k) α).ne'),
        Real.log_inv, Real.log_inv, Real.log_rpow (hσ_pos k), one_div (u₀ k), Real.log_inv,
        one_div (σ k), Real.log_inv, mul_neg]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  have hexp_le : Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / w₀ k)) / (n : ℝ)) ≤
      Real.exp ((∑ k ∈ prefixInterval n, Real.log (1 / u₀ k)) / (n : ℝ)) * Real.exp (α * L) := by
    rw [hlog_eq, Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hσ_log n) hα)) (Real.exp_pos _).le
  exact ((mul_le_mul hsum_le hexp_le (Real.exp_pos _).le
    (div_nonneg (hu₀.isPositiveWeight.sum_prefixInterval_nonneg n) hn_pos.le)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_left (hu₀.term_le_norm n) (Real.exp_pos _).le)

/-! ### Section 2: Rescaled $\mathcal{A}_{p/r}$ and Full $\mathcal{A}_\infty$ Extrapolation -/

private theorem weightedPowerSum_rpow_of_nonneg {q α : ℝ} (hα : 0 < α) (v : ℕ+ → ℝ)
    {u : ℕ+ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    weightedPowerSum (q / α) v (fun k ↦ (u k) ^ α) = weightedPowerSum q v u := by
  have hfn : (fun k ↦ (u k) ^ α) = fun k ↦ |u k| ^ α := funext fun k ↦ by rw [abs_of_nonneg (hu k)]
  rw [hfn, weightedPowerSum_rpow hα]

private theorem memWeightedLp_and_tsum_le_of_powerSum_le {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    {w f g : ℕ+ → ℝ} (hw : IsPositiveWeight w) (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hg_lp : MemWeightedLp p w g)
    (hpow : weightedPowerSum p w f ≤ ENNReal.ofReal C * weightedPowerSum p w g) :
    MemWeightedLp p w f ∧ (∑' k : ℕ+, w k * (f k) ^ p) ≤ C * ∑' k : ℕ+, w k * (g k) ^ p := by
  have hrhs_lt : ENNReal.ofReal C * weightedPowerSum p w g < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((memWeightedLp_iff_weightedPowerSum_lt_top hp).mp hg_lp)
  have hf_lp : MemWeightedLp p w f :=
    (memWeightedLp_iff_weightedPowerSum_lt_top hp).mpr (lt_of_le_of_lt hpow hrhs_lt)
  refine ⟨hf_lp, ?_⟩
  have htsum_eq : ∀ {u : ℕ+ → ℝ}, (∀ k, 0 ≤ u k) → MemWeightedLp p w u →
      (∑' k : ℕ+, w k * (u k) ^ p) = (weightedPowerSum p w u).toReal := fun {u} hu hu_lp ↦ by
    have hc : (∑' k : ℕ+, w k * (u k) ^ p) = ∑' k : ℕ+, w k * |u k| ^ p :=
      tsum_congr fun k ↦ by rw [abs_of_nonneg (hu k)]
    rw [hc, hu_lp.tsum_weighted_rpow hp hw, weightedLpNorm_rpow_eq_toReal_weightedPowerSum hp]
  rw [htsum_eq hf hf_lp, htsum_eq hg hg_lp]
  have htr := ENNReal.toReal_mono hrhs_lt.ne hpow
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htr

private theorem one_le_prefixMaximalBound {p B : ℝ} (hp : 1 < p) (hB : 1 ≤ B) :
    1 ≤ prefixMaximalBound p B := by
  have hw1 : IsPrefixAp p (fun _ ↦ 1) := isPrefixAp_const hp.le one_pos
  have hop1 := one_le_prefixMaximalOpNorm (zero_lt_one.trans hp) hw1.isPositiveWeight
    (hw1.prefixMaximalOpENorm_lt_top hp)
  have hle1 : prefixMaximalOpNorm p (fun _ ↦ 1) ≤ prefixMaximalBound p 1 := by
    simpa only [prefixApNorm_const hp.le one_pos] using hw1.prefixMaximalOpNorm_le hp
  exact hop1.trans (hle1.trans (prefixMaximalBound_mono_right hp
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hB) hB))

/-- Explicit operator-norm-free upper bound on `extrapolationPowerConst p₀ p φ w` purely in terms
of an upper bound `B ≥ prefixApNorm p w` (via `prefixMaximalBound`). -/
noncomputable def extrapolationPowerBound (p₀ p : ℝ) (φ : ℝ → ℝ) (B : ℝ) : ℝ :=
  if p < p₀ then
    ((2 : ℝ) ^ ((p₀ - p) / p₀) *
      (φ ((2 * prefixMaximalBound p B) ^ (p₀ - p) * B)) ^ (1 / p₀)) ^ p
  else if p = p₀ then φ B
  else
    ((2 : ℝ) ^ ((p - p₀) / ((p - 1) * p₀)) *
      (φ ((2 * prefixMaximalBound (p / (p - 1)) (B ^ (p / (p - 1) - 1))) ^ ((p - p₀) / (p - 1)) *
        B ^ ((p₀ - 1) / (p - 1)))) ^ (1 / p₀)) ^ p

/-- Definitional unfolding of `extrapolationPowerBound`. -/
theorem extrapolationPowerBound_def (p₀ p : ℝ) (φ : ℝ → ℝ) (B : ℝ) :
    extrapolationPowerBound p₀ p φ B =
      if p < p₀ then
        ((2 : ℝ) ^ ((p₀ - p) / p₀) *
          (φ ((2 * prefixMaximalBound p B) ^ (p₀ - p) * B)) ^ (1 / p₀)) ^ p
      else if p = p₀ then φ B
      else
        ((2 : ℝ) ^ ((p - p₀) / ((p - 1) * p₀)) *
          (φ ((2 * prefixMaximalBound (p / (p - 1)) (B ^ (p / (p - 1) - 1))) ^
              ((p - p₀) / (p - 1)) *
            B ^ ((p₀ - 1) / (p - 1)))) ^ (1 / p₀)) ^ p := rfl

/-- Nonnegativity of `extrapolationPowerBound p₀ p φ B` when `1 ≤ p₀`, `1 < p`, `1 ≤ B`, and `φ`
is nonnegative on `[1, ∞)`. -/
theorem extrapolationPowerBound_nonneg {p₀ p B : ℝ} (hp₀ : 1 ≤ p₀) (hp : 1 < p) (hB : 1 ≤ B)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) :
    0 ≤ extrapolationPowerBound p₀ p φ B := by
  rw [extrapolationPowerBound_def]; split_ifs with hlt heq
  · have hM1 := one_le_prefixMaximalBound hp hB
    have harg : 1 ≤ (2 * prefixMaximalBound p B) ^ (p₀ - p) * B :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) (sub_pos.mpr hlt).le) hB
    exact Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (hφ_nn _ harg) _)) p
  · exact hφ_nn B hB
  · have hgt : p₀ < p := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hp' : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
    have hM1 := one_le_prefixMaximalBound hp' (Real.one_le_rpow hB (sub_pos.mpr hp').le)
    have harg : 1 ≤
        (2 * prefixMaximalBound (p / (p - 1)) (B ^ (p / (p - 1) - 1))) ^ ((p - p₀) / (p - 1)) *
          B ^ ((p₀ - 1) / (p - 1)) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by linarith) (div_nonneg (sub_pos.mpr hgt).le hp1.le))
        (Real.one_le_rpow hB (div_nonneg (sub_nonneg.mpr hp₀) hp1.le))
    exact Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (hφ_nn _ harg) _)) p

/-- Quantitative upper bound `extrapolationPowerConst p₀ p φ w ≤ extrapolationPowerBound p₀ p φ B`
whenever `IsPrefixAp p w` and `prefixApNorm p w ≤ B`. -/
theorem extrapolationPowerConst_le_extrapolationPowerBound {p₀ p B : ℝ} (hp₀ : 1 ≤ p₀)
    (hp : 1 < p) {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {w : ℕ+ → ℝ} (hw : IsPrefixAp p w) (hB : prefixApNorm p w ≤ B) :
    extrapolationPowerConst p₀ p φ w ≤ extrapolationPowerBound p₀ p φ B := by
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hB1 : 1 ≤ B := hw.one_le_norm.trans hB
  rcases lt_trichotomy p p₀ with hlt | rfl | hgt
  · rw [extrapolationPowerConst_of_lt hlt, extrapolationPowerBound_def]
    split_ifs <;> [skip; linarith]
    have hop1 := one_le_prefixMaximalOpNorm hp_pos hw.isPositiveWeight
      (hw.prefixMaximalOpENorm_lt_top hp)
    have hop_le := (hw.prefixMaximalOpNorm_le hp).trans (prefixMaximalBound_mono_right hp
      (Set.mem_Ici.mpr hw.one_le_norm) (Set.mem_Ici.mpr hB1) hB)
    have hX1 : 1 ≤ (2 * prefixMaximalOpNorm p w) ^ (p₀ - p) * prefixApNorm p w :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by linarith) (sub_pos.mpr hlt).le) hw.one_le_norm
    have hX_le : (2 * prefixMaximalOpNorm p w) ^ (p₀ - p) * prefixApNorm p w ≤
        (2 * prefixMaximalBound p B) ^ (p₀ - p) * B :=
      mul_le_mul (Real.rpow_le_rpow (by linarith) (by linarith) (sub_pos.mpr hlt).le) hB
        (zero_le_one.trans hw.one_le_norm)
        (Real.rpow_nonneg (by linarith [prefixMaximalBound_pos hp B]) _)
    have hφ_le := hφ_mono (Set.mem_Ici.mpr hX1) (Set.mem_Ici.mpr (hX1.trans hX_le)) hX_le
    rw [extrapolationNormConstDown_def]
    exact Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (hφ_nn _ hX1) _))
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hφ_nn _ hX1) hφ_le (one_div_pos.mpr hp₀_pos).le)
        (Real.rpow_nonneg two_pos.le _)) hp_pos.le
  · rw [extrapolationPowerConst_of_eq rfl, extrapolationPowerBound_def]
    split_ifs <;> [linarith; exact hφ_mono (Set.mem_Ici.mpr hw.one_le_norm)
      (Set.mem_Ici.mpr hB1) hB; contradiction]
  · rw [extrapolationPowerConst_of_gt hgt, extrapolationPowerBound_def]
    split_ifs <;> [linarith; linarith; skip]
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    let p' : ℝ := p / (p - 1)
    have hp' : 1 < p' := (one_lt_div hp1).mpr (by linarith)
    let w' : ℕ+ → ℝ := fun k ↦ (w k) ^ (1 - p')
    have hw' : IsPrefixAp p' w' := (isPrefixAp_dual_iff hp hw.isPositiveWeight).mp hw
    have hw'_norm : prefixApNorm p' w' ≤ B ^ (p' - 1) :=
      (prefixApNorm_dual hp hw).trans_le
        (Real.rpow_le_rpow (zero_le_one.trans hw.one_le_norm) hB (sub_pos.mpr hp').le)
    have hop1 := one_le_prefixMaximalOpNorm (zero_lt_one.trans hp') hw'.isPositiveWeight
      (hw'.prefixMaximalOpENorm_lt_top hp')
    have hop_le := (hw'.prefixMaximalOpNorm_le hp').trans (prefixMaximalBound_mono_right hp'
      (Set.mem_Ici.mpr hw'.one_le_norm) (Set.mem_Ici.mpr (hw'.one_le_norm.trans hw'_norm))
      hw'_norm)
    have hX1 : 1 ≤ (2 * prefixMaximalOpNorm p' w') ^ ((p - p₀) / (p - 1)) *
        (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by linarith) (div_nonneg (sub_pos.mpr hgt).le hp1.le))
        (Real.one_le_rpow hw.one_le_norm (div_nonneg (sub_nonneg.mpr hp₀) hp1.le))
    have hX_le : (2 * prefixMaximalOpNorm p' w') ^ ((p - p₀) / (p - 1)) *
          (prefixApNorm p w) ^ ((p₀ - 1) / (p - 1)) ≤
        (2 * prefixMaximalBound p' (B ^ (p' - 1))) ^ ((p - p₀) / (p - 1)) *
          B ^ ((p₀ - 1) / (p - 1)) :=
      mul_le_mul
        (Real.rpow_le_rpow (by linarith) (by linarith) (div_nonneg (sub_pos.mpr hgt).le hp1.le))
        (Real.rpow_le_rpow (zero_le_one.trans hw.one_le_norm) hB
          (div_nonneg (sub_nonneg.mpr hp₀) hp1.le))
        (Real.rpow_nonneg (zero_le_one.trans hw.one_le_norm) _)
        (Real.rpow_nonneg (by linarith [prefixMaximalBound_pos hp' (B ^ (p' - 1))]) _)
    have hφ_le := hφ_mono (Set.mem_Ici.mpr hX1) (Set.mem_Ici.mpr (hX1.trans hX_le)) hX_le
    rw [extrapolationNormConstUp_def]
    exact Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (hφ_nn _ hX1) _))
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hφ_nn _ hX1) hφ_le (one_div_pos.mpr hp₀_pos).le)
        (Real.rpow_nonneg two_pos.le _)) hp_pos.le

/-- Rescaled $\mathcal{A}_{p/r}$ extrapolation in `ℝ≥0∞`: for $0 < r \le p_0$ and $r < p$, a
weighted $p_0$-th power-sum bound over all $w_0 \in \mathcal{A}_{p_0/r}$ extrapolates to every
$w \in \mathcal{A}_{p/r}$ with constant `extrapolationPowerConst (p₀ / r) (p / r) φ w`. -/
theorem corollary3_1_weightedPowerSum_le {r p₀ p : ℝ} (hr : 0 < r) (hp₀ : r ≤ p₀) (hp : r < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp (p₀ / r) w₀ →
      weightedPowerSum p₀ w₀ f ≤
        ENNReal.ofReal (φ (prefixApNorm (p₀ / r) w₀)) * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp (p / r) w) :
    weightedPowerSum p w f ≤
      ENNReal.ofReal (extrapolationPowerConst (p₀ / r) (p / r) φ w) * weightedPowerSum p w g := by
  have h := weightedPowerSum_le_extrapolationPowerConst
    ((one_le_div hr).mpr hp₀) ((one_lt_div hr).mpr hp) hφ_nn hφ_mono
    (f := fun k ↦ (f k) ^ r) (g := fun k ↦ (g k) ^ r)
    (fun k ↦ Real.rpow_nonneg (hf k) r) (fun k ↦ Real.rpow_nonneg (hg k) r)
    (fun w₀ hw₀ ↦ by
      rw [weightedPowerSum_rpow_of_nonneg hr w₀ hf, weightedPowerSum_rpow_of_nonneg hr w₀ hg]
      exact hinit w₀ hw₀) hw
  rwa [weightedPowerSum_rpow_of_nonneg hr w hf, weightedPowerSum_rpow_of_nonneg hr w hg] at h

/-- Specialization of `corollary3_1_weightedPowerSum_le` to a constant initial bound `C ≥ 0`. -/
theorem corollary3_1_const_weightedPowerSum_le {r p₀ p : ℝ} (hr : 0 < r) (hp₀ : r ≤ p₀)
    (hp : r < p) {C : ℝ} (hC : 0 ≤ C) {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp (p₀ / r) w₀ →
      weightedPowerSum p₀ w₀ f ≤ ENNReal.ofReal C * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp (p / r) w) :
    weightedPowerSum p w f ≤
      ENNReal.ofReal (extrapolationPowerConst (p₀ / r) (p / r) (fun _ ↦ C) w) *
        weightedPowerSum p w g :=
  corollary3_1_weightedPowerSum_le hr hp₀ hp (fun _ _ ↦ hC) monotoneOn_const hf hg hinit hw

/-- Real series companion for rescaled $\mathcal{A}_{p/r}$ extrapolation when
`MemWeightedLp p w g`. -/
theorem corollary3_1_tsum_weighted_rpow_le {r p₀ p : ℝ} (hr : 0 < r) (hp₀ : r ≤ p₀)
    (hp : r < p) {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAp (p₀ / r) w₀ →
      weightedPowerSum p₀ w₀ f ≤
        ENNReal.ofReal (φ (prefixApNorm (p₀ / r) w₀)) * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp (p / r) w) (hg_lp : MemWeightedLp p w g) :
    MemWeightedLp p w f ∧ (∑' k : ℕ+, w k * (f k) ^ p) ≤
      extrapolationPowerConst (p₀ / r) (p / r) φ w * ∑' k : ℕ+, w k * (g k) ^ p :=
  memWeightedLp_and_tsum_le_of_powerSum_le (hr.trans hp)
    (extrapolationPowerConst_nonneg ((one_le_div hr).mpr hp₀) ((one_lt_div hr).mpr hp) hφ_nn hw)
    hw.isPositiveWeight hf hg hg_lp
    (corollary3_1_weightedPowerSum_le hr hp₀ hp hφ_nn hφ_mono hf hg hinit hw)

/-- Quantitative $\mathcal{A}_\infty$-to-$\mathcal{A}_q$ ($q > 1$) extrapolation helper across all
$0 < p_0, p < \infty$ via intermediate exponents $s = \max(q, p/p_0) + 1$ and $r_0 = p_0 s / p$. -/
theorem corollary3_2_weightedPowerSum_le_of_isPrefixAp {p₀ p q : ℝ} (hp₀ : 0 < p₀) (hp : 0 < p)
    (hq : 1 < q) {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAInfty w₀ →
      weightedPowerSum p₀ w₀ f ≤
        ENNReal.ofReal (φ (prefixAInftyNorm w₀)) * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAp q w) :
    weightedPowerSum p w f ≤
      ENNReal.ofReal
        (extrapolationPowerConst (p₀ * (max q (p / p₀) + 1) / p) (max q (p / p₀) + 1) φ w) *
        weightedPowerSum p w g := by
  let s : ℝ := max q (p / p₀) + 1
  let r₀ : ℝ := p₀ * s / p
  have hqs : q ≤ s := (le_max_left q (p / p₀)).trans (le_add_of_nonneg_right zero_le_one)
  have hs_pos : 0 < s := zero_lt_one.trans (lt_of_lt_of_le hq hqs)
  have hp_lt_p₀s : p < p₀ * s := by
    have := (div_lt_iff₀ hp₀).mp (lt_add_of_le_of_pos (le_max_right q (p / p₀)) one_pos); linarith
  have hr₀_gt : 1 < r₀ := (one_lt_div hp).mpr hp_lt_p₀s
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  let α : ℝ := p₀ / r₀
  have hα_pos : 0 < α := div_pos hp₀ hr₀_pos
  have hr₀_eq : r₀ = p₀ / α := by dsimp [α]; field_simp [hp₀.ne', hr₀_pos.ne']
  have hs_eq : s = p / α := by dsimp [α, r₀]; field_simp [hp₀.ne', hp.ne', hs_pos.ne']
  have h := weightedPowerSum_le_extrapolationPowerConst hr₀_gt.le (lt_of_lt_of_le hq hqs)
    hφ_nn hφ_mono (fun k ↦ Real.rpow_nonneg (hf k) α) (fun k ↦ Real.rpow_nonneg (hg k) α)
    (fun w₀ hw₀ ↦ by
      rw [hr₀_eq, weightedPowerSum_rpow_of_nonneg hα_pos w₀ hf,
        weightedPowerSum_rpow_of_nonneg hα_pos w₀ hg, ← hr₀_eq]
      exact (hinit w₀ hw₀.isPrefixAInfty).trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (hφ_mono (Set.mem_Ici.mpr hw₀.isPrefixAInfty.one_le_norm)
          (Set.mem_Ici.mpr hw₀.one_le_norm) (prefixAInftyNorm_le_prefixApNorm hw₀))) zero_le))
    (hw.mono hqs)
  rwa [hs_eq, weightedPowerSum_rpow_of_nonneg hα_pos w hf,
    weightedPowerSum_rpow_of_nonneg hα_pos w hg, ← hs_eq] at h

/-- Explicit closed-form $\mathcal{A}_\infty$ extrapolation constant depending solely on
`(p₀, p, φ, A)` where `A = prefixAInftyNorm w`. -/
noncomputable def aInftyExtrapolationConst (p₀ p : ℝ) (φ : ℝ → ℝ) (A : ℝ) : ℝ :=
  let q := aInftyFactorExponent A; let s := max q (p / p₀) + 1
  extrapolationPowerBound (p₀ * s / p) s
    (fun x ↦ φ (Real.exp ((4 * p₀ / p) * (Real.log A + 1)) * x)) (aInftyFactorBound A)

/-- Definitional unfolding of `aInftyExtrapolationConst`. -/
theorem aInftyExtrapolationConst_def (p₀ p : ℝ) (φ : ℝ → ℝ) (A : ℝ) :
    aInftyExtrapolationConst p₀ p φ A =
      let q := aInftyFactorExponent A; let s := max q (p / p₀) + 1
      extrapolationPowerBound (p₀ * s / p) s
        (fun x ↦ φ (Real.exp ((4 * p₀ / p) * (Real.log A + 1)) * x)) (aInftyFactorBound A) := rfl

/-- Nonnegativity of `aInftyExtrapolationConst p₀ p φ A` for `0 < p₀`, `0 < p`, `1 ≤ A`, and `φ`
nonnegative on `[1, ∞)`. -/
theorem aInftyExtrapolationConst_nonneg {p₀ p A : ℝ} (hp₀ : 0 < p₀) (hp : 0 < p) (hA : 1 ≤ A)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) :
    0 ≤ aInftyExtrapolationConst p₀ p φ A := by
  rw [aInftyExtrapolationConst_def]
  let q := aInftyFactorExponent A; let s := max q (p / p₀) + 1
  let K := Real.exp ((4 * p₀ / p) * (Real.log A + 1))
  have hs : 1 < s := lt_of_lt_of_le (one_lt_aInftyFactorExponent hA)
    ((le_max_left q (p / p₀)).trans (le_add_of_nonneg_right zero_le_one))
  have hp_lt : p < p₀ * s := by
    have := (div_lt_iff₀ hp₀).mp (lt_add_of_le_of_pos (le_max_right q (p / p₀)) one_pos); linarith
  have hK1 : 1 ≤ K := Real.one_le_exp (by have := Real.log_nonneg hA; positivity)
  exact extrapolationPowerBound_nonneg ((one_lt_div hp).mpr hp_lt).le hs
    (one_le_aInftyFactorBound hA) fun x hx ↦ hφ_nn (K * x) (one_le_mul_of_one_le_of_one_le hK1 hx)

/-- Full quantitative discrete $\mathcal{A}_\infty$ Rubio de Francia extrapolation across all
$0 < p_0, p < \infty$: if nonnegative sequences `f, g` satisfy a weighted $p_0$-th power-sum bound
with weight-dependent constant `φ ([w₀]_{A_∞})` for all `IsPrefixAInfty w₀`, then for every
`IsPrefixAInfty w` they satisfy the weighted $p$-th power-sum bound with explicit constant
`aInftyExtrapolationConst p₀ p φ (prefixAInftyNorm w)`. -/
theorem corollary3_2_weightedPowerSum_le {p₀ p : ℝ} (hp₀ : 0 < p₀) (hp : 0 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAInfty w₀ →
      weightedPowerSum p₀ w₀ f ≤
        ENNReal.ofReal (φ (prefixAInftyNorm w₀)) * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) :
    weightedPowerSum p w f ≤
      ENNReal.ofReal (aInftyExtrapolationConst p₀ p φ (prefixAInftyNorm w)) *
        weightedPowerSum p w g := by
  let A : ℝ := prefixAInftyNorm w; have hA1 : 1 ≤ A := hw.one_le_norm
  obtain ⟨v, σ, _, hσ_pos, hσ_le1, hw_eq, hv_ap, hv_norm, hσ_log⟩ :=
    hw.exists_factorization_isPrefixAp
  let q : ℝ := aInftyFactorExponent A; have hq_gt1 : 1 < q := one_lt_aInftyFactorExponent hA1
  let K : ℝ := Real.exp ((4 * p₀ / p) * (Real.log A + 1))
  have hK1 : 1 ≤ K := Real.one_le_exp (by have := Real.log_nonneg hA1; positivity)
  let φ' : ℝ → ℝ := fun x ↦ φ (K * x)
  have hφ'_nn : ∀ x, 1 ≤ x → 0 ≤ φ' x :=
    fun x hx ↦ hφ_nn (K * x) (one_le_mul_of_one_le_of_one_le hK1 hx)
  have hφ'_mono : MonotoneOn φ' (Set.Ici 1) := fun x₁ hx₁ x₂ hx₂ hle ↦
    hφ_mono (Set.mem_Ici.mpr (one_le_mul_of_one_le_of_one_le hK1 hx₁))
      (Set.mem_Ici.mpr (one_le_mul_of_one_le_of_one_le hK1 hx₂))
      (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hK1))
  let F : ℕ+ → ℝ := fun k ↦ (σ k) ^ (1 / p) * f k
  let G : ℕ+ → ℝ := fun k ↦ (σ k) ^ (1 / p) * g k
  have hF_nn : ∀ k, 0 ≤ F k := fun k ↦ mul_nonneg (Real.rpow_nonneg (hσ_pos.nonneg k) _) (hf k)
  have hG_nn : ∀ k, 0 ≤ G k := fun k ↦ mul_nonneg (Real.rpow_nonneg (hσ_pos.nonneg k) _) (hg k)
  have hscale : ∀ (r : ℝ) (u y : ℕ+ → ℝ), (∀ k, 0 ≤ y k) →
      weightedPowerSum r u (fun k ↦ (σ k) ^ (1 / p) * y k) =
        weightedPowerSum r (fun k ↦ u k * (σ k) ^ (r / p)) y := fun r u y hy ↦
    weightedPowerSum_congr fun k ↦ by
      rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hσ_pos.nonneg k) _) (hy k)),
        abs_of_nonneg (hy k), Real.mul_rpow (Real.rpow_nonneg (hσ_pos.nonneg k) _) (hy k),
        ← Real.rpow_mul (hσ_pos.nonneg k), one_div_mul_eq_div]; ring
  have hinit_FG : ∀ u₀ : ℕ+ → ℝ, IsPrefixAInfty u₀ → weightedPowerSum p₀ u₀ F ≤
      ENNReal.ofReal (φ' (prefixAInftyNorm u₀)) * weightedPowerSum p₀ u₀ G := fun u₀ hu₀ ↦ by
    rw [hscale p₀ u₀ f hf, hscale p₀ u₀ g hg]
    obtain ⟨hw₀, hw₀_norm⟩ := hu₀.mul_rpow_of_le_one_of_avg_log_le hσ_pos hσ_le1 hσ_log
      (div_nonneg hp₀.le hp.le)
    rw [show Real.exp ((p₀ / p) * (4 * (Real.log A + 1))) = K by dsimp [K]; congr 1; ring]
      at hw₀_norm
    exact (hinit _ hw₀).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (hφ_mono (Set.mem_Ici.mpr hw₀.one_le_norm)
        (Set.mem_Ici.mpr (hw₀.one_le_norm.trans hw₀_norm)) hw₀_norm)) zero_le)
  have hextrap := corollary3_2_weightedPowerSum_le_of_isPrefixAp hp₀ hp hq_gt1 hφ'_nn hφ'_mono
    hF_nn hG_nn hinit_FG hv_ap
  have htarget : ∀ (y : ℕ+ → ℝ), (∀ k, 0 ≤ y k) →
      weightedPowerSum p v (fun k ↦ (σ k) ^ (1 / p) * y k) = weightedPowerSum p w y :=
    fun y hy ↦ (hscale p v y hy).trans (weightedPowerSum_congr fun k ↦ by
      rw [div_self hp.ne', Real.rpow_one, ← hw_eq k])
  rw [htarget f hf, htarget g hg] at hextrap
  let s : ℝ := max q (p / p₀) + 1; let r₀ : ℝ := p₀ * s / p
  have hqs : q ≤ s := (le_max_left q (p / p₀)).trans (le_add_of_nonneg_right zero_le_one)
  have hp_lt_p₀s : p < p₀ * s := by
    have := (div_lt_iff₀ hp₀).mp (lt_add_of_le_of_pos (le_max_right q (p / p₀)) one_pos); linarith
  have hconst_le : extrapolationPowerConst r₀ s φ' v ≤ aInftyExtrapolationConst p₀ p φ A := by
    rw [aInftyExtrapolationConst_def]
    exact extrapolationPowerConst_le_extrapolationPowerBound ((one_lt_div hp).mpr hp_lt_p₀s).le
      (lt_of_lt_of_le hq_gt1 hqs) hφ'_nn hφ'_mono (hv_ap.mono hqs)
      ((prefixApNorm_le_of_le hv_ap hqs).trans hv_norm)
  exact hextrap.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hconst_le) zero_le)

/-- Specialization of `corollary3_2_weightedPowerSum_le` to a constant initial bound `C ≥ 0` on
every `IsPrefixAInfty w` weight. -/
theorem corollary3_2_const_weightedPowerSum_le {p₀ p : ℝ} (hp₀ : 0 < p₀) (hp : 0 < p)
    {C : ℝ} (hC : 0 ≤ C) {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAInfty w₀ →
      weightedPowerSum p₀ w₀ f ≤ ENNReal.ofReal C * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) :
    weightedPowerSum p w f ≤
      ENNReal.ofReal (aInftyExtrapolationConst p₀ p (fun _ ↦ C) (prefixAInftyNorm w)) *
        weightedPowerSum p w g :=
  corollary3_2_weightedPowerSum_le hp₀ hp (fun _ _ ↦ hC) monotoneOn_const hf hg hinit hw

/-- Real series companion for full $\mathcal{A}_\infty$ extrapolation on `IsPrefixAInfty w` when
`MemWeightedLp p w g`. -/
theorem corollary3_2_tsum_weighted_rpow_le {p₀ p : ℝ} (hp₀ : 0 < p₀) (hp : 0 < p)
    {φ : ℝ → ℝ} (hφ_nn : ∀ x, 1 ≤ x → 0 ≤ φ x) (hφ_mono : MonotoneOn φ (Set.Ici 1))
    {f g : ℕ+ → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAInfty w₀ →
      weightedPowerSum p₀ w₀ f ≤
        ENNReal.ofReal (φ (prefixAInftyNorm w₀)) * weightedPowerSum p₀ w₀ g)
    {w : ℕ+ → ℝ} (hw : IsPrefixAInfty w) (hg_lp : MemWeightedLp p w g) :
    MemWeightedLp p w f ∧ (∑' k : ℕ+, w k * (f k) ^ p) ≤
      aInftyExtrapolationConst p₀ p φ (prefixAInftyNorm w) * ∑' k : ℕ+, w k * (g k) ^ p :=
  memWeightedLp_and_tsum_le_of_powerSum_le hp
    (aInftyExtrapolationConst_nonneg hp₀ hp hw.one_le_norm hφ_nn) hw.isPositiveWeight hf hg hg_lp
    (corollary3_2_weightedPowerSum_le hp₀ hp hφ_nn hφ_mono hf hg hinit hw)

/-! ### Section 3: Source Discrepancy Counterexamples and Non-Sublinear Operator Benchmarks -/

private theorem prefixMaximal_rpow_weightedPowerSum_le {p₀ : ℝ} (hp₀ : 1 < p₀) (u : ℕ+ → ℝ)
    {w₀ : ℕ+ → ℝ} (hw₀ : IsPrefixAp p₀ w₀) :
    weightedPowerSum p₀ w₀ (prefixMaximal u) ≤
      ENNReal.ofReal ((prefixMaximalBound p₀ (prefixApNorm p₀ w₀)) ^ p₀ * prefixApNorm p₀ w₀) *
        weightedPowerSum p₀ w₀ u := by
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hB_pos : 0 < prefixMaximalBound p₀ (prefixApNorm p₀ w₀) := prefixMaximalBound_pos hp₀ _
  have hr := ENNReal.rpow_le_rpow
    ((weightedLpENorm_prefixMaximal_le hp₀_pos hw₀.isPositiveWeight u).trans
      (mul_le_mul_of_nonneg_right (prefixMaximalOpENorm_le_prefixMaximalBound hp₀ hw₀) zero_le))
    hp₀_pos.le
  rw [weightedLpENorm_rpow_eq_weightedPowerSum hp₀_pos, ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
    ENNReal.ofReal_rpow_of_nonneg hB_pos.le hp₀_pos.le,
    weightedLpENorm_rpow_eq_weightedPowerSum hp₀_pos] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_right (Real.rpow_nonneg hB_pos.le _) hw₀.one_le_norm)) zero_le)

private theorem strictMonoOn_prefixMaximalBound_rpow_mul {p₀ : ℝ} (hp₀ : 1 < p₀) :
    StrictMonoOn (fun x : ℝ ↦ (prefixMaximalBound p₀ x) ^ p₀ * x) (Set.Ici 1) :=
  fun x₁ hx₁ x₂ hx₂ hlt ↦ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (prefixMaximalBound_pos hp₀ x₁).le
      (prefixMaximalBound_mono_right hp₀ hx₁ hx₂ hlt.le) (zero_lt_one.trans hp₀).le)
    (zero_le_one.trans hx₁)).trans_lt
      (mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos (prefixMaximalBound_pos hp₀ x₂) p₀))

/-- Endpoint counterexample at $p_0 = 2, p = 1$: with $f = \mathcal{M}\delta_1$, $g = \delta_1$,
and $w \equiv 1 \in \mathcal{A}_1$, a strictly positive strictly increasing initial bound function
$\varphi$ on $[1, \infty)$ satisfies the weighted $\ell_2(w_0)$ power-sum inequality for every
$w_0 \in \mathcal{A}_2$, yet $\sum w(k) g(k) = 1$ while $\sum w(k) f(k) = \infty$. -/
theorem counterexample_theorem3_3_endpoint_one :
    let f : ℕ+ → ℝ := prefixMaximal (kroneckerSeq 1); let g : ℕ+ → ℝ := kroneckerSeq 1
    let w : ℕ+ → ℝ := fun _ ↦ 1; let φ : ℝ → ℝ := fun x ↦ (prefixMaximalBound 2 x) ^ 2 * x
    IsPrefixAp 1 w ∧ (∀ k, 0 ≤ f k) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ x, 1 ≤ x → 0 < φ x) ∧ StrictMonoOn φ (Set.Ici 1) ∧
      (∀ w₀ : ℕ+ → ℝ, IsPrefixAp 2 w₀ → weightedPowerSum 2 w₀ f ≤
        ENNReal.ofReal (φ (prefixApNorm 2 w₀)) * weightedPowerSum 2 w₀ g) ∧
      weightedPowerSum 1 w g = 1 ∧ weightedPowerSum 1 w f = ⊤ ∧
      ∀ C : ℝ, ¬ (weightedPowerSum 1 w f ≤ ENNReal.ofReal C * weightedPowerSum 1 w g) := by
  dsimp only
  have hφ_eq : (fun x : ℝ ↦ (prefixMaximalBound 2 x) ^ 2 * x) =
      fun x : ℝ ↦ (prefixMaximalBound 2 x) ^ (2 : ℝ) * x := funext fun x ↦ by rw [Real.rpow_two]
  have hg1 : weightedPowerSum 1 (fun _ ↦ 1) (kroneckerSeq 1) = 1 := by
    rw [weightedPowerSum_kroneckerSeq one_ne_zero, ENNReal.ofReal_one]
  have hf_top := weightedPowerSum_one_prefixMaximal_kroneckerSeq_one
  refine ⟨isPrefixAp_const le_rfl one_pos, prefixMaximal_nonneg _, kroneckerSeq_nonneg 1,
    fun x hx ↦ mul_pos (pow_pos (prefixMaximalBound_pos one_lt_two x) 2)
      (lt_of_lt_of_le zero_lt_one hx), hφ_eq ▸ strictMonoOn_prefixMaximalBound_rpow_mul one_lt_two,
    fun _ hw₀ ↦ by simpa only [Real.rpow_two] using
      prefixMaximal_rpow_weightedPowerSum_le one_lt_two (kroneckerSeq 1) hw₀,
    hg1, hf_top, fun C hle ↦ ?_⟩
  rw [hf_top, hg1, mul_one] at hle; exact ENNReal.ofReal_lt_top.not_ge hle

/-- Counterexample refuting the un-exponentiated upward constant in power-sum extrapolation at
$p_0 = 2 < p = 4$ on $w \equiv 1 \in \mathcal{A}_4$. -/
theorem counterexample_theorem3_3_power_const_up :
    let w : ℕ+ → ℝ := fun _ ↦ 1; let g : ℕ+ → ℝ := kroneckerSeq 1
    let C₀ : ℝ := 2 * (2 * prefixMaximalBound (4 / 3) 1) + 1
    let f : ℕ+ → ℝ := C₀ • kroneckerSeq 1; let φ : ℝ → ℝ := fun x ↦ C₀ ^ 2 * x
    IsPrefixAp 4 w ∧ (∀ k, 0 ≤ f k) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ x, 1 ≤ x → 0 < φ x) ∧ StrictMonoOn φ (Set.Ici 1) ∧
      (∀ w₀ : ℕ+ → ℝ, IsPrefixAp 2 w₀ → weightedPowerSum 2 w₀ f ≤
        ENNReal.ofReal (φ (prefixApNorm 2 w₀)) * weightedPowerSum 2 w₀ g) ∧
      extrapolationNormConstUp 2 4 φ w * (∑' k : ℕ+, w k * (g k) ^ (4 : ℝ)) <
        ∑' k : ℕ+, w k * (f k) ^ (4 : ℝ) := by
  dsimp only
  set B : ℝ := prefixMaximalBound (4 / 3) 1; set C₀ : ℝ := 2 * (2 * B) + 1
  have hB_pos : 0 < B := prefixMaximalBound_pos (by norm_num) 1
  have hC₀_gt1 : 1 < C₀ := by dsimp [C₀]; linarith
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans hC₀_gt1
  have hg_tsum : (∑' k : ℕ+, (1 : ℝ) * (kroneckerSeq 1 k) ^ (4 : ℝ)) = 1 := by
    rw [tsum_eq_single 1]; · simp
    intro k hk; simp [kroneckerSeq_of_ne hk]
  have hf_tsum : (∑' k : ℕ+, (1 : ℝ) * ((C₀ • kroneckerSeq 1) k) ^ (4 : ℝ)) = C₀ ^ 4 := by
    rw [tsum_eq_single 1]
    · simp only [Pi.smul_apply, smul_eq_mul, kroneckerSeq_self, mul_one, one_mul]; norm_cast
    · intro k hk; simp [kroneckerSeq_of_ne hk]
  refine ⟨isPrefixAp_const (by norm_num) one_pos,
    fun k ↦ mul_nonneg hC₀_pos.le (kroneckerSeq_nonneg 1 k), kroneckerSeq_nonneg 1,
    fun x hx ↦ mul_pos (pow_pos hC₀_pos 2) (lt_of_lt_of_le zero_lt_one hx),
    fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt (pow_pos hC₀_pos 2), ?_, ?_⟩
  · intro w₀ hw₀
    rw [weightedPowerSum_smul (by norm_num), abs_of_pos hC₀_pos, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (sq_nonneg C₀) hw₀.one_le_norm)) zero_le
  · rw [hg_tsum, mul_one, hf_tsum, extrapolationNormConstUp_def]
    have hw43 : IsPrefixAp (4 / 3) (fun _ ↦ 1) := isPrefixAp_const (by norm_num) one_pos
    have hop_le : prefixMaximalOpNorm (4 / 3) (fun _ ↦ 1) ≤ B := by
      simpa only [prefixApNorm_const (by norm_num : (1 : ℝ) ≤ 4 / 3) one_pos] using
        hw43.prefixMaximalOpNorm_le (by norm_num)
    have hop1 : 1 ≤ 2 * prefixMaximalOpNorm (4 / 3) (fun _ ↦ 1) := by
      linarith [one_le_prefixMaximalOpNorm (by norm_num) hw43.isPositiveWeight
        (hw43.prefixMaximalOpENorm_lt_top (by norm_num))]
    have hrpow_arg :
        (2 * prefixMaximalOpNorm (4 / 3) (fun _ ↦ 1)) ^ (((4 : ℝ) - 2) / (4 - 1)) ≤ 2 * B :=
      (Real.rpow_le_rpow_of_exponent_le hop1 (by norm_num : ((4 : ℝ) - 2) / (4 - 1) ≤ 1)).trans
        (by rw [Real.rpow_one]; linarith)
    have h2_pow : (2 : ℝ) ^ (((4 : ℝ) - 2) / ((4 - 1) * 2)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
    rw [show (fun k : ℕ+ ↦ (1 : ℝ) ^ (1 - (4 : ℝ) / (4 - 1))) = fun _ ↦ 1 by ext; simp,
      show (4 : ℝ) / (4 - 1) = 4 / 3 by norm_num,
      prefixApNorm_const (by norm_num) one_pos, Real.one_rpow, mul_one]
    have hprod_le : (2 : ℝ) ^ (((4 : ℝ) - 2) / ((4 - 1) * 2)) *
        (C₀ ^ 2 * (2 * prefixMaximalOpNorm (4 / 3) (fun _ ↦ 1)) ^ (((4 : ℝ) - 2) / (4 - 1))) ≤
        C₀ ^ 2 * (2 * (2 * B)) :=
      (mul_le_mul h2_pow (mul_le_mul_of_nonneg_left hrpow_arg (sq_nonneg C₀))
        (mul_nonneg (sq_nonneg C₀) (Real.rpow_nonneg (by linarith) _)) two_pos.le).trans_eq
        (by ring)
    have hlt1 : C₀ ^ 2 * (2 * (2 * B)) < C₀ ^ 3 :=
      (mul_lt_mul_of_pos_left (by dsimp [C₀]; linarith : 2 * (2 * B) < C₀)
        (pow_pos hC₀_pos 2)).trans_eq (by ring)
    exact hprod_le.trans_lt (hlt1.trans
      (by simpa [pow_succ] using mul_lt_mul_of_pos_left hC₀_gt1 (pow_pos hC₀_pos 3)))

/-- Counterexample refuting the un-exponentiated downward constant in power-sum extrapolation at
$p = 2 < p_0 = 4$ on $w \equiv 1 \in \mathcal{A}_2$. -/
theorem counterexample_theorem3_3_power_const_down :
    let w : ℕ+ → ℝ := fun _ ↦ 1; let g : ℕ+ → ℝ := kroneckerSeq 1
    let c₀ : ℝ := (2 * (2 * prefixMaximalBound 2 1) ^ 2 + 1)⁻¹
    let f : ℕ+ → ℝ := c₀ • kroneckerSeq 1; let φ : ℝ → ℝ := fun x ↦ c₀ ^ 4 * x
    IsPrefixAp 2 w ∧ (∀ k, 0 ≤ f k) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ x, 1 ≤ x → 0 < φ x) ∧ StrictMonoOn φ (Set.Ici 1) ∧
      (∀ w₀ : ℕ+ → ℝ, IsPrefixAp 4 w₀ → weightedPowerSum 4 w₀ f ≤
        ENNReal.ofReal (φ (prefixApNorm 4 w₀)) * weightedPowerSum 4 w₀ g) ∧
      extrapolationNormConstDown 4 2 φ w * (∑' k : ℕ+, w k * (g k) ^ (2 : ℝ)) <
        ∑' k : ℕ+, w k * (f k) ^ (2 : ℝ) := by
  dsimp only
  set B : ℝ := prefixMaximalBound 2 1; set c₀ : ℝ := (2 * (2 * B) ^ 2 + 1)⁻¹
  have hB_pos : 0 < B := prefixMaximalBound_pos one_lt_two 1
  have hc₀_pos : 0 < c₀ := inv_pos.mpr (by positivity)
  have hc₀_lt1 : c₀ < 1 :=
    inv_lt_one_of_one_lt₀ (lt_add_of_pos_of_le (by positivity : 0 < 2 * (2 * B) ^ 2) le_rfl)
  have hw2 : IsPrefixAp 2 (fun _ ↦ 1) := isPrefixAp_const one_lt_two.le one_pos
  have hg_tsum : (∑' k : ℕ+, (1 : ℝ) * (kroneckerSeq 1 k) ^ (2 : ℝ)) = 1 := by
    rw [tsum_eq_single 1]; · simp
    intro k hk; simp [kroneckerSeq_of_ne hk]
  have hf_tsum : (∑' k : ℕ+, (1 : ℝ) * ((c₀ • kroneckerSeq 1) k) ^ (2 : ℝ)) = c₀ ^ 2 := by
    rw [tsum_eq_single 1]; · simp [kroneckerSeq_self]
    intro k hk; simp [kroneckerSeq_of_ne hk]
  refine ⟨hw2, fun k ↦ mul_nonneg hc₀_pos.le (kroneckerSeq_nonneg 1 k), kroneckerSeq_nonneg 1,
    fun x hx ↦ mul_pos (pow_pos hc₀_pos 4) (lt_of_lt_of_le zero_lt_one hx),
    fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt (pow_pos hc₀_pos 4), ?_, ?_⟩
  · intro w₀ hw₀
    rw [weightedPowerSum_smul (by norm_num)]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rw [show |c₀| ^ (4 : ℝ) = c₀ ^ 4 by rw [abs_of_pos hc₀_pos]; norm_cast]
    exact le_mul_of_one_le_right (pow_nonneg hc₀_pos.le 4) hw₀.one_le_norm
  · rw [hg_tsum, mul_one, hf_tsum, extrapolationNormConstDown_def]
    have hop_le : prefixMaximalOpNorm 2 (fun _ ↦ 1) ≤ B := by
      simpa only [prefixApNorm_const one_lt_two.le one_pos] using
        hw2.prefixMaximalOpNorm_le one_lt_two
    have h2_pow : (2 : ℝ) ^ (((4 : ℝ) - 2) / 4) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
    have harg_le :
        (2 * prefixMaximalOpNorm 2 (fun _ ↦ 1)) ^ ((4 : ℝ) - 2) * prefixApNorm 2 (fun _ ↦ 1) ≤
          (2 * B) ^ 2 := by
      rw [prefixApNorm_const one_lt_two.le one_pos, mul_one, show (4 : ℝ) - 2 = 2 by norm_num,
        Real.rpow_two]
      exact pow_le_pow_left₀ (mul_nonneg two_pos.le (prefixMaximalOpNorm_nonneg 2 _))
        (by linarith) 2
    have hprod_le : (2 : ℝ) ^ (((4 : ℝ) - 2) / 4) *
        (c₀ ^ 4 * ((2 * prefixMaximalOpNorm 2 (fun _ ↦ 1)) ^ ((4 : ℝ) - 2) *
          prefixApNorm 2 (fun _ ↦ 1))) ≤ c₀ ^ 4 * (2 * (2 * B) ^ 2) :=
      (mul_le_mul h2_pow (mul_le_mul_of_nonneg_left harg_le (pow_nonneg hc₀_pos.le 4))
        (mul_nonneg (pow_nonneg hc₀_pos.le 4) (mul_nonneg (Real.rpow_nonneg
          (mul_nonneg two_pos.le (prefixMaximalOpNorm_nonneg 2 _)) _)
          (zero_le_one.trans hw2.one_le_norm))) two_pos.le).trans_eq (by ring)
    have hlt1 : c₀ ^ 4 * (2 * (2 * B) ^ 2) < c₀ ^ 3 :=
      (mul_lt_mul_of_pos_left (by linarith : 2 * (2 * B) ^ 2 < 2 * (2 * B) ^ 2 + 1)
        (pow_pos hc₀_pos 4)).trans_eq
        (by dsimp [c₀]; rw [show c₀ ^ 4 * (2 * (2 * B) ^ 2 + 1) =
          c₀ ^ 3 * ((2 * (2 * B) ^ 2 + 1)⁻¹ * (2 * (2 * B) ^ 2 + 1)) by dsimp [c₀]; ring,
          inv_mul_cancel₀ (by positivity), mul_one])
    exact hprod_le.trans_lt (hlt1.trans
      (by simpa using (mul_lt_mul_of_pos_left hc₀_lt1 (pow_pos hc₀_pos 2)).trans_eq' (by ring)))

/-- Counterexample showing that retaining exponent $p_0$ instead of $p$ in the operator
extrapolation conclusion fails: for $T = \mathcal{M}$, $p_0 = 3/2$, $p = 2$, $w(k) = k^{1/2}
\in \mathcal{A}_2$, and $f = \delta_1$, the initial $\ell_{3/2}(w_0)$ bound holds for all
$w_0 \in \mathcal{A}_{3/2}$ and $\sum |f(k)|^{3/2} w(k) = 1$, yet
$\sum |\mathcal{M}f(k)|^{3/2} w(k) = \infty$. -/
theorem counterexample_theorem3_4_printed_exponent :
    let T : (ℕ+ → ℝ) → (ℕ+ → ℝ) := prefixMaximal; let w : ℕ+ → ℝ := powerWeight (1 / 2)
    let f : ℕ+ → ℝ := kroneckerSeq 1
    let φ : ℝ → ℝ := fun x ↦ (prefixMaximalBound (3 / 2) x) ^ (3 / 2 : ℝ) * x
    IsPrefixAp 2 w ∧ (∀ x, 1 ≤ x → 0 < φ x) ∧ StrictMonoOn φ (Set.Ici 1) ∧
      (∀ (u w₀ : ℕ+ → ℝ), IsPrefixAp (3 / 2) w₀ → weightedPowerSum (3 / 2) w₀ (T u) ≤
        ENNReal.ofReal (φ (prefixApNorm (3 / 2) w₀)) * weightedPowerSum (3 / 2) w₀ u) ∧
      weightedPowerSum (3 / 2) w f = 1 ∧ weightedPowerSum (3 / 2) w (T f) = ⊤ ∧
      ∀ C : ℝ, ¬ (weightedPowerSum (3 / 2) w (T f) ≤
        ENNReal.ofReal C * weightedPowerSum (3 / 2) w f) := by
  dsimp only
  have hw2 : IsPrefixAp 2 (powerWeight (1 / 2)) :=
    (isPrefixAp_powerWeight_iff one_lt_two (1 / 2)).mpr ⟨by norm_num, by norm_num⟩
  have hf_sum : weightedPowerSum (3 / 2) (powerWeight (1 / 2)) (kroneckerSeq 1) = 1 := by
    rw [weightedPowerSum_kroneckerSeq (by norm_num), powerWeight_apply]; norm_num
  have hTf_top :
      weightedPowerSum (3 / 2) (powerWeight (1 / 2)) (prefixMaximal (kroneckerSeq 1)) = ⊤ := by
    rw [← weightedPowerSum_one_prefixMaximal_kroneckerSeq_one]
    refine weightedPowerSum_congr fun k ↦ ?_
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr k.pos
    rw [powerWeight_apply, prefixMaximal_kroneckerSeq_one, abs_of_pos (one_div_pos.mpr hk_pos),
      one_div (k : ℝ), Real.inv_rpow hk_pos.le, ← Real.rpow_neg hk_pos.le,
      ← Real.rpow_add hk_pos, show (1 / 2 : ℝ) + -(3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, Real.rpow_one, one_mul]
  refine ⟨hw2, fun x hx ↦ mul_pos (Real.rpow_pos_of_pos (prefixMaximalBound_pos (by norm_num) x) _)
      (lt_of_lt_of_le zero_lt_one hx), strictMonoOn_prefixMaximalBound_rpow_mul (by norm_num),
    fun u _ hw₀ ↦ prefixMaximal_rpow_weightedPowerSum_le (by norm_num) u hw₀,
    hf_sum, hTf_top, fun C hle ↦ ?_⟩
  rw [hTf_top, hf_sum, mul_one] at hle; exact ENNReal.ofReal_lt_top.not_ge hle

/-- Counterexample showing that preserving the identical constant $C$ fails in rescaled
$\mathcal{A}_{p/r}$ extrapolation ($r = 1, p_0 = 2, p = 4, C = 100$). -/
theorem counterexample_corollary3_1_same_const :
    let f : ℕ+ → ℝ := (10 : ℝ) • kroneckerSeq 1; let g : ℕ+ → ℝ := kroneckerSeq 1
    let w : ℕ+ → ℝ := fun _ ↦ 1
    IsPrefixAp (4 / 1) w ∧ (∀ k, 0 ≤ f k) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ w₀ : ℕ+ → ℝ, IsPrefixAp (2 / 1) w₀ →
        weightedPowerSum 2 w₀ f ≤ ENNReal.ofReal 100 * weightedPowerSum 2 w₀ g) ∧
      ¬ (weightedPowerSum 4 w f ≤ ENNReal.ofReal 100 * weightedPowerSum 4 w g) := by
  dsimp only; refine ⟨isPrefixAp_const (by norm_num) one_pos,
    fun k ↦ mul_nonneg (by norm_num) (kroneckerSeq_nonneg 1 k), kroneckerSeq_nonneg 1,
    fun w₀ _ ↦ by rw [weightedPowerSum_smul (by norm_num)]; norm_num, ?_⟩
  rw [weightedPowerSum_smul (by norm_num), weightedPowerSum_kroneckerSeq (by norm_num)]; norm_num

/-- Counterexample showing that preserving the identical constant $C$ fails in
$\mathcal{A}_\infty$ extrapolation ($p_0 = 2, p = 4, C = 100$). -/
theorem counterexample_corollary3_2_same_const :
    let f : ℕ+ → ℝ := (10 : ℝ) • kroneckerSeq 1; let g : ℕ+ → ℝ := kroneckerSeq 1
    let w : ℕ+ → ℝ := fun _ ↦ 1
    IsPrefixAInfty w ∧ IsPrefixAp 4 w ∧ (∀ k, 0 ≤ f k) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ w₀ : ℕ+ → ℝ, IsPrefixAInfty w₀ →
        weightedPowerSum 2 w₀ f ≤ ENNReal.ofReal 100 * weightedPowerSum 2 w₀ g) ∧
      ¬ (weightedPowerSum 4 w f ≤ ENNReal.ofReal 100 * weightedPowerSum 4 w g) := by
  dsimp only; refine ⟨isPrefixAInfty_const one_pos, isPrefixAp_const (by norm_num) one_pos,
    fun k ↦ mul_nonneg (by norm_num) (kroneckerSeq_nonneg 1 k), kroneckerSeq_nonneg 1,
    fun w₀ _ ↦ by rw [weightedPowerSum_smul (by norm_num)]; norm_num, ?_⟩
  rw [weightedPowerSum_smul (by norm_num), weightedPowerSum_kroneckerSeq (by norm_num)]; norm_num

/-- Endpoint counterexample for rescaled $\mathcal{A}_{p/r}$ extrapolation at $p = r = 1$ and
$p_0 = 2$ under weight-dependent bounds. -/
theorem counterexample_corollary3_1_endpoint :
    let f : ℕ+ → ℝ := prefixMaximal (kroneckerSeq 1); let g : ℕ+ → ℝ := kroneckerSeq 1
    let w : ℕ+ → ℝ := fun _ ↦ 1; let φ : ℝ → ℝ := fun x ↦ (prefixMaximalBound 2 x) ^ 2 * x
    IsPrefixAp (1 / 1) w ∧ (∀ k, 0 ≤ f k) ∧ (∀ k, 0 ≤ g k) ∧
      (∀ x, 1 ≤ x → 0 < φ x) ∧ StrictMonoOn φ (Set.Ici 1) ∧
      (∀ w₀ : ℕ+ → ℝ, IsPrefixAp (2 / 1) w₀ → weightedPowerSum 2 w₀ f ≤
        ENNReal.ofReal (φ (prefixApNorm (2 / 1) w₀)) * weightedPowerSum 2 w₀ g) ∧
      weightedPowerSum 1 w g = 1 ∧ weightedPowerSum 1 w f = ⊤ ∧
      ∀ C : ℝ, ¬ (weightedPowerSum 1 w f ≤ ENNReal.ofReal C * weightedPowerSum 1 w g) := by
  simpa only [div_one] using counterexample_theorem3_3_endpoint_one

/-- Non-linear, non-sublinear geometric-mean maximal operator
$Tf(k) = \sqrt{|f(k)| \, \mathcal{M}f(k)}$ on `ℕ+`. -/
noncomputable def geometricMeanMaximalOp (f : ℕ+ → ℝ) (k : ℕ+) : ℝ :=
  Real.sqrt (|f k| * prefixMaximal f k)

/-- Definitional unfolding of `geometricMeanMaximalOp`. -/
theorem geometricMeanMaximalOp_def (f : ℕ+ → ℝ) (k : ℕ+) :
    geometricMeanMaximalOp f k = Real.sqrt (|f k| * prefixMaximal f k) := rfl

/-- Coordinate evaluation of `geometricMeanMaximalOp`. -/
@[simp, grind =]
theorem geometricMeanMaximalOp_apply (f : ℕ+ → ℝ) (k : ℕ+) :
    geometricMeanMaximalOp f k = Real.sqrt (|f k| * prefixMaximal f k) := rfl

private theorem prefixInterval_two_eq : prefixInterval 2 = {1, 2} := by
  rw [prefixInterval_def]; decide

/-- Strict failure of subadditivity for `geometricMeanMaximalOp` on `kroneckerSeq 1` and
`kroneckerSeq 2` at coordinate `2`, showing `geometricMeanMaximalOp` is neither linear nor
sublinear. -/
theorem not_subadditive_geometricMeanMaximalOp :
    geometricMeanMaximalOp (kroneckerSeq 1) 2 + geometricMeanMaximalOp (kroneckerSeq 2) 2 <
      geometricMeanMaximalOp (kroneckerSeq 1 + kroneckerSeq 2) 2 := by
  have h1 : geometricMeanMaximalOp (kroneckerSeq 1) 2 = 0 := by
    rw [geometricMeanMaximalOp_apply, kroneckerSeq_of_ne (by decide), abs_zero, zero_mul,
      Real.sqrt_zero]
  have hmax2_le : prefixMaximal (kroneckerSeq 2) 2 ≤ 1 / 2 := by
    have hen : prefixMaximalENorm (kroneckerSeq 2) 2 ≤ ENNReal.ofReal (1 / 2) := by
      rw [prefixMaximalENorm_def]; refine iSup₂_le fun n h2n ↦ ENNReal.ofReal_le_ofReal ?_
      have hsum : ∑ j ∈ prefixInterval n, |kroneckerSeq 2 j| = 1 := by
        rw [Finset.sum_eq_single 2]; · simp
        · intro j _ hj; simp [kroneckerSeq_of_ne hj]
        · intro h2; exact absurd (mem_prefixInterval.mpr h2n) h2
      rw [hsum]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2n)
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hen
    rwa [ENNReal.toReal_ofReal (by norm_num), ← prefixMaximal_def] at htr
  have h2_le : geometricMeanMaximalOp (kroneckerSeq 2) 2 ≤ Real.sqrt (1 / 2) := by
    rw [geometricMeanMaximalOp_apply, kroneckerSeq_self, abs_one, one_mul]
    exact Real.sqrt_le_sqrt hmax2_le
  have h12_ge : 1 ≤ geometricMeanMaximalOp (kroneckerSeq 1 + kroneckerSeq 2) 2 := by
    have hmem : MemWeightedLp 1 (fun _ ↦ 1) (kroneckerSeq 1 + kroneckerSeq 2) :=
      (memWeightedLp_kroneckerSeq one_pos _ 1).add le_rfl (isPositiveWeight_const one_pos)
        (memWeightedLp_kroneckerSeq one_pos _ 2)
    have havg := avg_le_prefixMaximal
      ((isPrefixAp_const le_rfl one_pos).prefixMaximalENorm_lt_top hmem 2) (le_refl 2)
    rw [prefixInterval_two_eq, Finset.sum_pair (by decide)] at havg
    have heval : |(kroneckerSeq 1 + kroneckerSeq 2) 1| +
        |(kroneckerSeq 1 + kroneckerSeq 2) 2| = 2 := by
      simp [kroneckerSeq_self, kroneckerSeq_of_ne (by decide : (1 : ℕ+) ≠ 2),
        kroneckerSeq_of_ne (by decide : (2 : ℕ+) ≠ 1)]; norm_num
    have h1_le_max : 1 ≤ prefixMaximal (kroneckerSeq 1 + kroneckerSeq 2) 2 := by
      rw [heval] at havg; norm_num at havg; exact havg
    rw [geometricMeanMaximalOp_apply, show |(kroneckerSeq 1 + kroneckerSeq 2) 2| = 1 by
      simp [kroneckerSeq_self, kroneckerSeq_of_ne (by decide : (2 : ℕ+) ≠ 1)],
      one_mul, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1_le_max
  linarith [show Real.sqrt (1 / 2) < 1 by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]

/-- Quantitative weighted $\ell_2(w_0)$ power-sum bound for `geometricMeanMaximalOp` over every
`IsPrefixAp 2 w₀` weight. -/
theorem geometricMeanMaximalOp_weightedPowerSum_two_le (f : ℕ+ → ℝ) {w₀ : ℕ+ → ℝ}
    (hw₀ : IsPrefixAp 2 w₀) :
    weightedPowerSum 2 w₀ (geometricMeanMaximalOp f) ≤
      ENNReal.ofReal ((1 + (prefixMaximalBound 2 (prefixApNorm 2 w₀)) ^ 2) / 2) *
        weightedPowerSum 2 w₀ f := by
  let B : ℝ := prefixMaximalBound 2 (prefixApNorm 2 w₀)
  have hB_pos : 0 < B := prefixMaximalBound_pos one_lt_two _
  have hmax_pow : weightedPowerSum 2 w₀ (prefixMaximal f) ≤
      ENNReal.ofReal (B ^ 2) * weightedPowerSum 2 w₀ f := by
    have hr := ENNReal.rpow_le_rpow
      ((weightedLpENorm_prefixMaximal_le two_pos hw₀.isPositiveWeight f).trans
        (mul_le_mul_of_nonneg_right (prefixMaximalOpENorm_le_prefixMaximalBound one_lt_two hw₀)
          zero_le)) two_pos.le
    rwa [weightedLpENorm_rpow_eq_weightedPowerSum two_pos,
      ENNReal.mul_rpow_of_nonneg _ _ two_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hB_pos.le two_pos.le, Real.rpow_two,
      weightedLpENorm_rpow_eq_weightedPowerSum two_pos] at hr
  have hpt : ∀ k : ℕ+,
      ENNReal.ofReal (w₀ k * |geometricMeanMaximalOp f k| ^ (2 : ℝ)) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (w₀ k * |f k| ^ (2 : ℝ)) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (w₀ k * |prefixMaximal f k| ^ (2 : ℝ)) :=
    fun k ↦ by
      have hprod_nn : 0 ≤ |f k| * prefixMaximal f k :=
        mul_nonneg (abs_nonneg _) (prefixMaximal_nonneg f k)
      have hw_nn : 0 ≤ w₀ k := hw₀.isPositiveWeight.nonneg k
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [geometricMeanMaximalOp_apply, Real.rpow_two, Real.rpow_two, Real.rpow_two,
        sq_abs, Real.sq_sqrt hprod_nn, abs_of_nonneg (prefixMaximal_nonneg f k)]
      exact (mul_le_mul_of_nonneg_left
        (by linarith [sq_nonneg (|f k| - prefixMaximal f k)] :
          |f k| * prefixMaximal f k ≤ (|f k| ^ 2 + (prefixMaximal f k) ^ 2) / 2)
        hw_nn).trans_eq (by ring)
  calc
    weightedPowerSum 2 w₀ (geometricMeanMaximalOp f) ≤
        ENNReal.ofReal (1 / 2) * weightedPowerSum 2 w₀ f +
          ENNReal.ofReal (1 / 2) * weightedPowerSum 2 w₀ (prefixMaximal f) := by
      rw [weightedPowerSum_def, weightedPowerSum_def, weightedPowerSum_def,
        ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
      exact CompleteLattice.summable.tsum_le_tsum hpt CompleteLattice.summable
    _ ≤ ENNReal.ofReal (1 / 2) * weightedPowerSum 2 w₀ f +
          ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (B ^ 2) * weightedPowerSum 2 w₀ f) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax_pow zero_le)
    _ = ENNReal.ofReal ((1 + B ^ 2) / 2) * weightedPowerSum 2 w₀ f := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
        ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      congr 2; ring

/-- Joint intended-domain benchmark for operator extrapolation: `geometricMeanMaximalOp` is
non-sublinear, satisfies the quantitative $\mathcal{A}_2$ power-sum estimate, and extrapolates to
the non-$\mathcal{A}_1$ weight $w(k) = k^{1/2} \in \mathcal{A}_3$ with nontrivial $\ell_3(w)$
output norm and explicit power-sum bounds for every sequence $f : \mathbb{Z}_+ \to \mathbb{R}$. -/
theorem benchmark_extrapolation_geometricMeanMaximalOp :
    let w : ℕ+ → ℝ := powerWeight (1 / 2)
    let φ₂ : ℝ → ℝ := fun x ↦ (1 + (prefixMaximalBound 2 x) ^ 2) / 2
    ¬ IsPrefixA1 w ∧ IsPrefixAp 3 w ∧
      (geometricMeanMaximalOp (kroneckerSeq 1) 2 + geometricMeanMaximalOp (kroneckerSeq 2) 2 <
        geometricMeanMaximalOp (kroneckerSeq 1 + kroneckerSeq 2) 2) ∧
      MemWeightedLp 3 w (geometricMeanMaximalOp (kroneckerSeq 1 + kroneckerSeq 2)) ∧
      0 < weightedLpNorm 3 w (geometricMeanMaximalOp (kroneckerSeq 1 + kroneckerSeq 2)) ∧
      ∀ f : ℕ+ → ℝ, weightedPowerSum 3 w (geometricMeanMaximalOp f) ≤
        ENNReal.ofReal (extrapolationPowerConst 2 3 φ₂ w) * weightedPowerSum 3 w f := by
  dsimp only; set w : ℕ+ → ℝ := powerWeight (1 / 2)
  set φ₂ : ℝ → ℝ := fun x ↦ (1 + (prefixMaximalBound 2 x) ^ 2) / 2
  have hnot_a1 : ¬ IsPrefixA1 w := by rw [isPrefixA1_powerWeight_iff]; norm_num
  have hw3 : IsPrefixAp 3 w :=
    (isPrefixAp_powerWeight_iff (by norm_num : (1 : ℝ) < 3) (1 / 2)).mpr ⟨by norm_num, by norm_num⟩
  have hφ₂_nn : ∀ x, 1 ≤ x → 0 ≤ φ₂ x := fun x _ ↦ by dsimp [φ₂]; positivity
  have hφ₂_mono : MonotoneOn φ₂ (Set.Ici 1) := fun x₁ hx₁ x₂ hx₂ hle ↦ by
    dsimp [φ₂]; linarith [pow_le_pow_left₀ (prefixMaximalBound_pos one_lt_two x₁).le
      (prefixMaximalBound_mono_right one_lt_two hx₁ hx₂ hle) 2]
  have hextrap := operator_weightedPowerSum_le_extrapolationPowerConst geometricMeanMaximalOp
    one_lt_two.le (by norm_num) hφ₂_nn hφ₂_mono
    (fun u _ hw₀ ↦ geometricMeanMaximalOp_weightedPowerSum_two_le u hw₀) hw3
  let u₀ : ℕ+ → ℝ := kroneckerSeq 1 + kroneckerSeq 2
  have hu₀_lp : MemWeightedLp 3 w u₀ :=
    (memWeightedLp_kroneckerSeq (by norm_num) w 1).add (by norm_num) hw3.isPositiveWeight
      (memWeightedLp_kroneckerSeq (by norm_num) w 2)
  have hTu₀_lp : MemWeightedLp 3 w (geometricMeanMaximalOp u₀) :=
    (operator_tsum_rpow_le_extrapolationPowerConst geometricMeanMaximalOp
      one_lt_two.le (by norm_num) hφ₂_nn hφ₂_mono
      (fun u _ hw₀ ↦ geometricMeanMaximalOp_weightedPowerSum_two_le u hw₀) hw3 hu₀_lp).1
  have hTu₀_ne : geometricMeanMaximalOp u₀ ≠ 0 := fun hzero ↦ by
    have h0 : geometricMeanMaximalOp u₀ 2 = 0 := congrFun hzero 2
    have hnn1 : 0 ≤ geometricMeanMaximalOp (kroneckerSeq 1) 2 := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ geometricMeanMaximalOp (kroneckerSeq 2) 2 := Real.sqrt_nonneg _
    linarith [not_subadditive_geometricMeanMaximalOp]
  exact ⟨hnot_a1, hw3, not_subadditive_geometricMeanMaximalOp, hTu₀_lp,
    weightedLpNorm_pos_of_ne_zero (by norm_num) hw3.isPositiveWeight hTu₀_lp hTu₀_ne, hextrap⟩

/-- Intended-domain benchmark for full $\mathcal{A}_\infty$ extrapolation on
`dyadicExpSpikeWeight`: `dyadicExpSpikeWeight` belongs to
$\mathcal{A}_\infty \setminus \bigcup_{q > 1} \mathcal{A}_q$, the disjoint-support pair
`(kroneckerSeq 2, kroneckerSeq 1)` satisfies the sub-convex $p_0 = 1/2$ weighted power-sum
inequality over all `IsPrefixAInfty` weights with strictly increasing $\varphi(x) = 4 x^2$, and
`corollary3_2_weightedPowerSum_le` extrapolates this bound to $p = 3$ on `dyadicExpSpikeWeight`
with finite positive output norm. -/
theorem benchmark_corollary3_2_dyadicExpSpikeWeight :
    let w : ℕ+ → ℝ := dyadicExpSpikeWeight
    let f : ℕ+ → ℝ := kroneckerSeq 2; let g : ℕ+ → ℝ := kroneckerSeq 1
    let φ : ℝ → ℝ := fun x ↦ 4 * x ^ 2
    IsPrefixAInfty w ∧ (∀ q : ℝ, 1 < q → ¬ IsPrefixAp q w) ∧ f 2 = 1 ∧ g 2 = 0 ∧
      (∀ x, 1 ≤ x → 0 < φ x) ∧ StrictMonoOn φ (Set.Ici 1) ∧
      (∀ w₀ : ℕ+ → ℝ, IsPrefixAInfty w₀ → weightedPowerSum (1 / 2) w₀ f ≤
        ENNReal.ofReal (φ (prefixAInftyNorm w₀)) * weightedPowerSum (1 / 2) w₀ g) ∧
      MemWeightedLp 3 w f ∧ MemWeightedLp 3 w g ∧ 0 < weightedLpNorm 3 w f ∧
      weightedPowerSum 3 w f ≤
        ENNReal.ofReal (aInftyExtrapolationConst (1 / 2) 3 φ (prefixAInftyNorm w)) *
          weightedPowerSum 3 w g := by
  dsimp only; set w : ℕ+ → ℝ := dyadicExpSpikeWeight
  set f : ℕ+ → ℝ := kroneckerSeq 2; set g : ℕ+ → ℝ := kroneckerSeq 1
  set φ : ℝ → ℝ := fun x ↦ 4 * x ^ 2
  have hw_inf : IsPrefixAInfty w := isPrefixAInfty_dyadicExpSpikeWeight
  have hφ_pos : ∀ x, 1 ≤ x → 0 < φ x := fun x hx ↦ by
    dsimp [φ]; have : 0 < x := lt_of_lt_of_le zero_lt_one hx; positivity
  have hφ_mono : StrictMonoOn φ (Set.Ici 1) := fun x₁ hx₁ x₂ _ hlt ↦ by
    dsimp [φ]; nlinarith [Set.mem_Ici.mp hx₁]
  have hinit : ∀ w₀ : ℕ+ → ℝ, IsPrefixAInfty w₀ → weightedPowerSum (1 / 2) w₀ f ≤
      ENNReal.ofReal (φ (prefixAInftyNorm w₀)) * weightedPowerSum (1 / 2) w₀ g := fun w₀ hw₀ ↦ by
    rw [weightedPowerSum_kroneckerSeq (by norm_num), weightedPowerSum_kroneckerSeq (by norm_num),
      ← ENNReal.ofReal_mul (hφ_pos _ hw₀.one_le_norm).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd := dyadicPrefixSum_succ_le hw₀ 0
    have hS0 : dyadicPrefixSum w₀ 0 = w₀ 1 := by
      dsimp [dyadicPrefixSum]
      rw [show pow2 0 = 1 from rfl, prefixInterval_one, Finset.sum_singleton]
    have hS1 : dyadicPrefixSum w₀ 1 = w₀ 1 + w₀ 2 := by
      dsimp [dyadicPrefixSum]
      rw [show pow2 1 = 2 from rfl, prefixInterval_two_eq, Finset.sum_pair (by decide)]
    rw [hS0, hS1] at hd; dsimp [φ]; linarith [hw₀.isPositiveWeight.pos 1]
  have hf_lp : MemWeightedLp 3 w f := memWeightedLp_kroneckerSeq (by norm_num) w 2
  have hg_lp : MemWeightedLp 3 w g := memWeightedLp_kroneckerSeq (by norm_num) w 1
  have hf_ne : f ≠ 0 := fun h0 ↦ by simpa [f] using congrFun h0 2
  exact ⟨hw_inf, fun _ hq ↦ not_isPrefixAp_dyadicExpSpikeWeight hq,
    kroneckerSeq_self 2, kroneckerSeq_of_ne (by decide), hφ_pos, hφ_mono, hinit,
    hf_lp, hg_lp, weightedLpNorm_pos_of_ne_zero (by norm_num) hw_inf.isPositiveWeight hf_lp hf_ne,
    corollary3_2_weightedPowerSum_le (by norm_num) (by norm_num)
      (fun x hx ↦ (hφ_pos x hx).le) hφ_mono.monotoneOn
      (kroneckerSeq_nonneg 2) (kroneckerSeq_nonneg 1) hinit hw_inf⟩

end Papers.arxiv_2304_14250
