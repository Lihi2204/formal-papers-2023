module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09804.Basic
public import Papers.arxiv_2311_09804.LinearPartCLT
public import Papers.arxiv_2311_09804.RemainderDefinitions
public import Papers.arxiv_2311_09804.RemainderVariance
public import Papers.arxiv_2311_09804.PairJaccardMoments
public import Papers.arxiv_2311_09804.PairJaccardAsymptotics
public import Papers.arxiv_2311_09804.InverseMoments

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Central Limit Theorem for the Average Jaccard Index and Non-Vacuity Witnesses

This module assembles the exact linearization decomposition of the average Jaccard index $J_n$,
establishes convergence in probability of the normalized remainder term $R_n$, proves Theorem 2
(the central limit theorem for $J_n$ under $n p_n \to \infty$ and $n^2 (1 - p_n) \to \infty$),
records concrete counterexamples for two minor discrepancies in the source text, and provides
intended-domain non-vacuity witnesses across all asymptotic regimes of Theorem 1 and Theorem 2,
formalized under standard Lean axioms.

## Main declarations

- **Exact decompositions and normalizations**: `avgJaccardIndex_sub_eq` and
  `avgJaccardIndex_normalized_sub_one_eq`.
- **Remainder negligibility and Theorem 2**: `tendsto_prob_rescaled_totalRemainder`,
  `avgJaccardIndex_sub_one_tendstoInDistribution`, and `theorem2_average_jaccard_clt`.
- **Source discrepancy counterexamples**: `erratum_twoPathCount_counterexample` and
  `erratum_lemma1_bound_counterexample`.
- **Intended-domain witnesses**: `witness_constant_half`, `witness_theorem2_sparse`,
  `witness_theorem2_dense`, `witness_theorem1_part_ii`, `witness_theorem1_part_iii`,
  `witness_theorem1_part_iv`, and `witness_theorem1_part_v`.

## Source correspondence

`main.tex`:
- Section 3, eqs. `(21)`–`(22)`:
  `avgJaccardIndex_sub_eq`, `avgJaccardIndex_normalized_sub_one_eq`.
- Section 3, remainder negligibility and Theorem 2 (`\label{theomavejac}`, lines 372–379):
  `tendsto_prob_rescaled_totalRemainder`, `avgJaccardIndex_sub_one_tendstoInDistribution`,
  `theorem2_average_jaccard_clt`.
- Sections 2 and 3 (Theorem 1 and Theorem 2 regimes): `witness_constant_half`,
  `witness_theorem2_sparse`, `witness_theorem2_dense`, `witness_theorem1_part_ii`,
  `witness_theorem1_part_iii`, `witness_theorem1_part_iv`, `witness_theorem1_part_v`.

## Formalization Notes

- `main.tex` line 480 displays $P_{2,n} = \sum_{1 \le i < j \le n} \sum_{k \neq i, j}
  I_{ij} I_{ik}$ instead of $\sum_{1 \le i < j \le n} \sum_{k \neq i, j} I_{ik} I_{jk}$;
  witnessed by `erratum_twoPathCount_counterexample`.
- `main.tex` line 409 asserts $((n + a) p / b)^2 + 1 \le 2 n^2 p^2$ in the proof of Lemma 1
  without requiring $b \ge 1 / \sqrt{2}$; witnessed for $b = 1 / 2$ by
  `erratum_lemma1_bound_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2311_09804

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology

/-! ### 1. Exact decomposition and normalizations of `avgJaccardIndex` -/

section Decompositions

/-- Exact algebraic decomposition of `avgJaccardIndex n p G - p / (2 - p)` into the scaled linear
two-path combination and the averaged linearization remainder for `3 ≤ n` and `0 < p`. -/
theorem avgJaccardIndex_sub_eq {n : ℕ} (hn : 3 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (G : SimpleGraph (Fin n)) :
    avgJaccardIndex n p G - (p : ℝ) / (2 - (p : ℝ)) =
      (4 * (p : ℝ) / (((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2)) * linearTwoPathDiff n p G +
        (2 / ((n : ℝ) * ((n : ℝ) - 1))) * totalRemainder n p G := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hterm :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), pairJaccardIndex p G i j) =
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((p : ℝ) / (2 - (p : ℝ))) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
              (p : ℝ) * (pairUnionCount G i j : ℝ)) /
              (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2)) +
          totalRemainder n p G := by
    have hsplit : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.filter (i < ·), pairJaccardIndex p G i j =
          ∑ j ∈ Finset.univ.filter (i < ·),
            (((p : ℝ) / (2 - (p : ℝ)) +
              ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
                (p : ℝ) * (pairUnionCount G i j : ℝ)) /
                (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2)) +
              pairRemainder n p G i j) := fun i ↦
      Finset.sum_congr rfl fun j _ ↦ pairJaccardIndex_eq_add_pairRemainder hn hp0 G i j
    simp_rw [hsplit, Finset.sum_add_distrib, ← totalRemainder_def]
    have hconst :
        (∑ _i : Fin n, ∑ _j ∈ Finset.univ.filter (_i < ·), (p : ℝ) / (2 - (p : ℝ))) =
          ((n : ℝ) * ((n : ℝ) - 1) / 2) * ((p : ℝ) / (2 - (p : ℝ))) := by
      rw [sum_lt_eq_sum_upperPairs (fun _ _ ↦ (p : ℝ) / (2 - (p : ℝ))), Finset.sum_const,
        Finset.card_univ, card_upperPairs, nsmul_eq_mul, choose_two_cast_eq]
    rw [hconst]
  rw [avgJaccardIndex_def, hterm, mul_add, mul_add,
    avgJaccardLinearPart_eq_linearTwoPathDiff hn p hp0 G]
  have hmean :
      (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
          (((n : ℝ) * ((n : ℝ) - 1) / 2) * ((p : ℝ) / (2 - (p : ℝ)))) =
        (p : ℝ) / (2 - (p : ℝ)) := by
    field_simp [hn_ne, hn1_ne]
  rw [hmean]
  ring

/-- Rescaled decomposition of `avgJaccardIndex n p G - p / (2 - p)` by
`(n - 1) * (2 - p) ^ 2 / √(8 * p * (1 - p))` for `3 ≤ n` and `0 < p < 1`. -/
theorem avgJaccardIndex_normalized_sub_one_eq {n : ℕ} (hn : 3 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (G : SimpleGraph (Fin n)) :
    ((n : ℝ) - 1) * (2 - (p : ℝ)) ^ 2 / Real.sqrt (8 * (p : ℝ) * (1 - (p : ℝ))) *
        (avgJaccardIndex n p G - (p : ℝ) / (2 - (p : ℝ))) =
      Real.sqrt (2 * (p : ℝ) / (1 - (p : ℝ))) * linearTwoPathDiff n p G +
        ((2 - (p : ℝ)) ^ 2 / ((n : ℝ) * Real.sqrt (2 * (p : ℝ) * (1 - (p : ℝ))))) *
          totalRemainder n p G := by
  rw [avgJaccardIndex_sub_eq hn p hp0 G, mul_add,
    avgJaccardLinearPart_rescaled_eq hn p hp0 hp1 G]
  congr 1
  rw [← mul_assoc]
  congr 1
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hsqrt_pos : 0 < Real.sqrt (2 * (p : ℝ) * (1 - (p : ℝ))) :=
    Real.sqrt_pos.mpr (by positivity)
  have h8 : Real.sqrt (8 * (p : ℝ) * (1 - (p : ℝ))) =
      2 * Real.sqrt (2 * (p : ℝ) * (1 - (p : ℝ))) := by
    rw [show 8 * (p : ℝ) * (1 - (p : ℝ)) = 2 ^ 2 * (2 * (p : ℝ) * (1 - (p : ℝ))) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [h8]
  field_simp [hn_ne, hn1_ne, hsqrt_pos.ne']

end Decompositions

/-! ### 2. Negligibility of the remainder and central limit theorem for `avgJaccardIndex` -/

section AverageJaccardCLT

private lemma one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (by norm_num)

private lemma rescaled_totalRemainder_eq (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    ((2 - (p : ℝ)) ^ 2 / ((n : ℝ) * Real.sqrt (2 * (p : ℝ) * (1 - (p : ℝ))))) *
        totalRemainder n p G =
      ((2 - (p : ℝ)) ^ 2 / Real.sqrt 2) *
        (totalRemainder n p G /
          ((n : ℝ) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))))) := by
  have hsqrt : Real.sqrt (2 * (p : ℝ) * (1 - (p : ℝ))) =
      Real.sqrt 2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ))) := by
    rw [mul_assoc 2, Real.sqrt_mul (by norm_num)]
  rw [hsqrt]
  set d : ℝ := (n : ℝ) * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  by_cases hd : d = 0
  · have hd' : (n : ℝ) * (Real.sqrt 2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))) = 0 := by
      rw [mul_left_comm]
      exact mul_eq_zero_of_right _ hd
    simp [d, hd, hd']
  · have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hd_prod : (n : ℝ) * (Real.sqrt 2 * Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))) =
        Real.sqrt 2 * d := by
      dsimp only [d]; ring
    rw [hd_prod]
    field_simp [hd, h2]

private lemma coeff_rescaled_totalRemainder_nonneg (p : unitInterval) :
    0 ≤ (2 - (p : ℝ)) ^ 2 / Real.sqrt 2 := by
  positivity

private lemma coeff_rescaled_totalRemainder_le_four (p : unitInterval) :
    (2 - (p : ℝ)) ^ 2 / Real.sqrt 2 ≤ 4 := by
  have h2p_nn : 0 ≤ 2 - (p : ℝ) := by linarith [p.2.2]
  have h2p_le : 2 - (p : ℝ) ≤ 2 := by linarith [p.2.1]
  have hsq : (2 - (p : ℝ)) ^ 2 ≤ 4 := by nlinarith
  calc (2 - (p : ℝ)) ^ 2 / Real.sqrt 2 ≤ 4 / Real.sqrt 2 :=
        div_le_div_of_nonneg_right hsq (Real.sqrt_nonneg 2)
    _ ≤ 4 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one one_le_sqrt_two
    _ = 4 := div_one 4

/-- Convergence in probability to `0` of the rescaled remainder
`((2 - p n) ^ 2 / (n * √(2 * p n * (1 - p n)))) * totalRemainder n (p n) G` as `n * p n → ∞`. -/
theorem tendsto_prob_rescaled_totalRemainder {p : ℕ → unitInterval}
    (hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          ε < |((2 - (p n : ℝ)) ^ 2 /
              ((n : ℝ) * Real.sqrt (2 * (p n : ℝ) * (1 - (p n : ℝ))))) *
            totalRemainder n (p n) G|})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun G hG ↦ ?_)
    (tendsto_prob_totalRemainder_div hp1 (by positivity : 0 < ε / 4))
  simp only [Set.mem_ofPred_eq] at hG ⊢
  rw [rescaled_totalRemainder_eq, abs_mul,
    abs_of_nonneg (coeff_rescaled_totalRemainder_nonneg (p n))] at hG
  have hle : ((2 - (p n : ℝ)) ^ 2 / Real.sqrt 2) *
      |totalRemainder n (p n) G /
        ((n : ℝ) * Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))))| ≤
      4 * |totalRemainder n (p n) G /
        ((n : ℝ) * Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))))| :=
    mul_le_mul_of_nonneg_right (coeff_rescaled_totalRemainder_le_four (p n)) (abs_nonneg _)
  linarith

/-- Central limit theorem for the `(n - 1)`-normalized average Jaccard index: if `n * p n → ∞`
and `n ^ 2 * (1 - p n) → ∞`, then
`((n - 1) * (2 - p n) ^ 2 / √(8 * p n * (1 - p n))) * (avgJaccardIndex n (p n) - p n / (2 - p n))`
converges in distribution to the standard normal law under `G(Fin n, p n)`. -/
theorem avgJaccardIndex_sub_one_tendstoInDistribution {p : ℕ → unitInterval}
    (hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (hp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((n : ℝ) - 1) * (2 - (p n : ℝ)) ^ 2 /
          Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
            (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))))
      atTop Z (fun n ↦ G(Fin n, p n)) P' := by
  have hL : TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        Real.sqrt (2 * (p n : ℝ) / (1 - (p n : ℝ))) * linearTwoPathDiff n (p n) G)
      atTop Z (fun n ↦ G(Fin n, p n)) P' :=
    linearTwoPathDiff_tendstoInDistribution hp1 hp2 hZ
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp1
  have hp_pos_ev : ∀ᶠ n in atTop, 0 < (p n : ℝ) := by
    filter_upwards [hp1.eventually_gt_atTop 0] with n hnp
    exact (mul_pos_iff_of_pos_left (by
      by_contra hle
      have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg n)
      simp [hn0] at hnp)).mp hnp
  have hp_lt_one_ev : ∀ᶠ n in atTop, (p n : ℝ) < 1 := by
    filter_upwards [hp2.eventually_gt_atTop 0] with n hnp
    have h1p : 0 < 1 - (p n : ℝ) := (mul_pos_iff_of_pos_left (by
      by_contra hle
      have hn0 : (n : ℝ) ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg (n : ℝ))
      simp [hn0] at hnp)).mp hnp
    linarith
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hL
    (fun n ↦ (measurable_const.mul
      ((measurable_avgJaccardIndex n (p n)).sub measurable_const)).aemeasurable)
    fun ε hε ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_rescaled_totalRemainder hp1 (half_pos hε))
  filter_upwards [hn_top.eventually_ge_atTop 3, hp_pos_ev, hp_lt_one_ev] with n hn3 hp0 hp1_lt
  have hn3' : 3 ≤ n := by exact_mod_cast hn3
  refine measureReal_mono fun G hG ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hG ⊢
  rw [avgJaccardIndex_normalized_sub_one_eq hn3' (p n) hp0 hp1_lt G, add_sub_cancel_left] at hG
  linarith

/-- **Main CLT for the average Jaccard index**: if `n * p n → ∞` and `n ^ 2 * (1 - p n) → ∞`,
then `(n * (2 - p n) ^ 2 / √(8 * p n * (1 - p n))) * (avgJaccardIndex n (p n) - p n / (2 - p n))`
converges in distribution to the standard normal law under `G(Fin n, p n)`. -/
theorem theorem2_average_jaccard_clt {p : ℕ → unitInterval}
    (hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    (hp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        (n : ℝ) * (2 - (p n : ℝ)) ^ 2 /
          Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
            (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))))
      atTop Z (fun n ↦ G(Fin n, p n)) P' := by
  have hsub1 := avgJaccardIndex_sub_one_tendstoInDistribution hp1 hp2 hZ
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp1
  let W : ∀ {n : ℕ}, SimpleGraph (Fin n) → ℝ := fun {n} _ ↦ (n : ℝ) / ((n : ℝ) - 1)
  have hW_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹)⁻¹) atTop (𝓝 (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀
        (by norm_num)
    rw [sub_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hn_top.eventually_ge_atTop 2] with n hn2
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hn_ne, hn1_ne]
  have hW_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ε ≤ dist (W G) 1})
        atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hW_lim.eventually (Metric.ball_mem_nhds 1 hε)] with n hn
    have hemp : {G : SimpleGraph (Fin n) | ε ≤ dist (W G) 1} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hn
    simp [hemp]
  have hprod :
      TendstoInDistribution
        (fun n (G : SimpleGraph (Fin n)) ↦
          ((n : ℝ) - 1) * (2 - (p n : ℝ)) ^ 2 /
            Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
              (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))) * W G)
        atTop (fun ω' ↦ Z ω' * 1) (fun n ↦ G(Fin n, p n)) P' :=
    hsub1.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (1 : ℝ))
      (g := fun q : ℝ × ℝ ↦ q.1 * q.2) (by fun_prop) (fun _ ↦ aemeasurable_const) hW_prob
  simp only [mul_one] at hprod
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hprod
    (fun n ↦ (measurable_const.mul
      ((measurable_avgJaccardIndex n (p n)).sub measurable_const)).aemeasurable)
    fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn_top.eventually_ge_atTop 2] with n hn2
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hemp : {G : SimpleGraph (Fin n) |
      ε ≤ dist ((n : ℝ) * (2 - (p n : ℝ)) ^ 2 /
          Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
            (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))))
        (((n : ℝ) - 1) * (2 - (p n : ℝ)) ^ 2 /
          Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
            (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))) * W G)} = ∅ := by
    ext G
    have heq :
        (n : ℝ) * (2 - (p n : ℝ)) ^ 2 / Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
            (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))) =
          ((n : ℝ) - 1) * (2 - (p n : ℝ)) ^ 2 /
            Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
              (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))) * W G := by
      dsimp only [W]
      field_simp [hn1_ne]
    simp only [Set.mem_ofPred_eq, heq, _root_.dist_self, hε.not_ge, Set.mem_empty_iff_false]
  simp [hemp]

end AverageJaccardCLT

/-! ### 3. Source discrepancy counterexamples -/

section Errata

private lemma adj_erratumGraph4_iff (u v : Fin 4) :
    (SimpleGraph.fromEdgeSet ({s((0 : Fin 4), 3), s(1, 3)} : Set (Sym2 (Fin 4)))).Adj u v ↔
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, ne_eq]
  revert u v
  decide

private lemma edgeInd_erratumGraph4 (u v : Fin 4) :
    edgeInd (SimpleGraph.fromEdgeSet ({s((0 : Fin 4), 3), s(1, 3)} : Set (Sym2 (Fin 4)))) u v =
      if (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 1
      else 0 := by
  classical
  simp only [edgeInd_def, adj_erratumGraph4_iff]

/-- Counterexample showing that the literal expression
`∑ i < j, ∑ k ≠ i, j, I_{ij} * I_{ik}` does not equal `twoPathCount` (`0 ≠ 1`) on the 4-vertex
two-path graph `{s(0, 3), s(1, 3)}`, and breaks the linear-combination identity when substituted
for `twoPathCount`. -/
theorem erratum_twoPathCount_counterexample :
    let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s((0 : Fin 4), 3), s(1, 3)}
    let literalSum : ℝ :=
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j), edgeInd G i j * edgeInd G i k
    twoPathCount G = 1 ∧ literalSum = 0 ∧ literalSum ≠ twoPathCount G ∧
      ∀ p : unitInterval, 0 < (p : ℝ) →
        ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (i < ·),
          ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
            (p : ℝ) * (pairUnionCount G i j : ℝ)) /
            (((4 : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) ≠
          -2 * edgeCount G / ((2 - (p : ℝ)) ^ 2) +
            2 * literalSum / (((4 : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) := by
  intro G literalSum
  have hP2 : twoPathCount G = 1 := by
    dsimp only [G]
    rw [twoPathCount_def]
    simp only [Finset.sum_filter, Fin.sum_univ_four, edgeInd_erratumGraph4,
      Fin.ext_iff, Fin.lt_def]
    simp
  have hlit : literalSum = 0 := by
    dsimp only [G, literalSum]
    simp only [Finset.sum_filter, Fin.sum_univ_four, edgeInd_erratumGraph4,
      Fin.ext_iff, Fin.lt_def]
    simp
  have hne : literalSum ≠ twoPathCount G := by rw [hlit, hP2]; norm_num
  refine ⟨hP2, hlit, hne, fun p hp0 hEq ↦ ?_⟩
  have htrue := sum_pairCount_linComb_div_eq (by decide : 3 ≤ 4) p hp0 G
  rw [hP2] at htrue
  rw [hlit] at hEq
  norm_num at htrue hEq
  have hdiff := htrue.symm.trans hEq
  have h2p_pos : 0 < 2 - (p : ℝ) := by linarith [p.2.2]
  have hden_pos : 0 < 2 * (p : ℝ) * (2 - (p : ℝ)) ^ 2 := by positivity
  have hzero : (2 : ℝ) / (2 * (p : ℝ) * (2 - (p : ℝ)) ^ 2) = 0 := by linarith
  exact (div_pos (by norm_num) hden_pos).ne' hzero

/-- Counterexample showing that the intermediate upper bound
`(((n + a) * p) / b) ^ 2 + 1 ≤ 2 * n ^ 2 * p ^ 2` asserted "for sufficiently large `n`" in the
source proof of Lemma 1 (`\label{leminverse1}`, line 409) fails when `0 < b < 1 / √2` (here
`p n = 1 / 2`, `a = 0`, `b = 1 / 2`, where `n * p n → ∞` yet at `X = 0`, which has positive
`Bin(n, p n)` probability, both the left-hand quantity and the upper bound strictly exceed
`2 * n ^ 2 * p ^ 2` for all `n ≥ 4`), while the lemma's conclusion holds for all `a ≥ 0` and
`b > 0`. -/
theorem erratum_lemma1_bound_counterexample :
    let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let a : ℝ := 0
    let b : ℝ := 1 / 2
    0 ≤ a ∧ 0 < b ∧ Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop ∧
      (∀ n : ℕ, 4 ≤ n →
        0 < (Bin(n, p n)).real {0} ∧
          2 * (n : ℝ) ^ 2 * (p n : ℝ) ^ 2 <
            ((((n : ℝ) + a) * (p n : ℝ)) / (b + (0 : ℕ)) - 1) ^ 2 ∧
          2 * (n : ℝ) ^ 2 * (p n : ℝ) ^ 2 <
            ((((n : ℝ) + a) * (p n : ℝ)) / b) ^ 2 + 1) ∧
      ¬ ∀ᶠ n : ℕ in atTop,
        ((((n : ℝ) + a) * (p n : ℝ)) / b) ^ 2 + 1 ≤ 2 * (n : ℝ) ^ 2 * (p n : ℝ) ^ 2 := by
  intro p a b
  have hp_tend : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop := by
    simpa [p] using tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hfor : ∀ n : ℕ, 4 ≤ n →
      0 < (Bin(n, p n)).real {0} ∧
        2 * (n : ℝ) ^ 2 * (p n : ℝ) ^ 2 <
          ((((n : ℝ) + a) * (p n : ℝ)) / (b + (0 : ℕ)) - 1) ^ 2 ∧
        2 * (n : ℝ) ^ 2 * (p n : ℝ) ^ 2 <
          ((((n : ℝ) + a) * (p n : ℝ)) / b) ^ 2 + 1 := by
    intro n hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hp_val : (p n : ℝ) = 1 / 2 := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [binomial_real_zero, hp_val]
      exact pow_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2) n
    · have h1 : (n : ℝ) ^ 2 / 2 < ((n : ℝ) - 1) ^ 2 := by nlinarith
      calc 2 * (n : ℝ) ^ 2 * (p n : ℝ) ^ 2
          = (n : ℝ) ^ 2 / 2 := by rw [hp_val]; ring
        _ < ((n : ℝ) - 1) ^ 2 := h1
        _ = ((((n : ℝ) + a) * (p n : ℝ)) / (b + (0 : ℕ)) - 1) ^ 2 := by
            rw [hp_val]; dsimp only [a, b]; push_cast; ring
    · have h2 : (n : ℝ) ^ 2 / 2 < (n : ℝ) ^ 2 + 1 := by nlinarith
      calc 2 * (n : ℝ) ^ 2 * (p n : ℝ) ^ 2
          = (n : ℝ) ^ 2 / 2 := by rw [hp_val]; ring
        _ < (n : ℝ) ^ 2 + 1 := h2
        _ = ((((n : ℝ) + a) * (p n : ℝ)) / b) ^ 2 + 1 := by
            rw [hp_val]; dsimp only [a, b]; ring
  refine ⟨by norm_num, by norm_num, hp_tend, hfor, fun hev ↦ ?_⟩
  obtain ⟨n, hle, hn4⟩ := (hev.and (eventually_ge_atTop 4)).exists
  exact (hfor n hn4).2.2.not_ge hle

end Errata

/-! ### 4. Intended-domain non-vacuity witnesses -/

section Witnesses

private lemma tendsto_natCast_div_natCast_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]
  ring

private lemma tendsto_sq_div_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / ((n : ℝ) + 1)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hden_pos : 0 < (n : ℝ) + 1 := by linarith
  rw [div_le_div_iff₀ two_pos hden_pos]
  nlinarith

private lemma tendsto_natCast_div_add_one_sq :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  calc (n : ℝ) / ((n : ℝ) + 1) ^ 2
      ≤ ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 := by gcongr; linarith
    _ = 1 / ((n : ℝ) + 1) := by field_simp [hn1.ne']

/-- Joint intended-domain witness for `p n = 1 / 2` showing that `proposition1_variance_asymptotic`,
`theorem1_part_i`, and `theorem2_average_jaccard_clt` simultaneously have satisfied hypotheses and
non-vacuous conclusions with `Z = id` on `(ℝ, gaussianReal 0 1)`. -/
theorem witness_constant_half :
    let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
    let i : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨0, by omega⟩
    let j : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨1, by omega⟩
    (∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) ∧
      ((fun n : ℕ ↦
          if hn : 2 ≤ n then
            Var[fun G : SimpleGraph (Fin n) ↦ pairJaccardIndex (p n) G (i hn) (j hn);
                G(Fin n, p n)] -
              2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)
          else 0) =O[atTop]
        (fun n : ℕ ↦
          (2 * (1 - (p n : ℝ)) / ((n : ℝ) * (2 - (p n : ℝ)) ^ 3)) /
            ((n : ℝ) * (p n : ℝ)))) ∧
      TendstoInDistribution
        (fun n (G : SimpleGraph (Fin n)) ↦
          if hn : 2 ≤ n then
            Real.sqrt ((n : ℝ) * (2 - (p n : ℝ)) ^ 3 / (2 * (1 - (p n : ℝ)))) *
              (pairJaccardIndex (p n) G (i hn) (j hn) - (p n : ℝ) / (2 - (p n : ℝ)))
          else 0)
        atTop (id : ℝ → ℝ) (fun n ↦ G(Fin n, p n)) (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n (G : SimpleGraph (Fin n)) ↦
        (n : ℝ) * (2 - (p n : ℝ)) ^ 2 / Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
          (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))))
        atTop (id : ℝ → ℝ) (fun n ↦ G(Fin n, p n)) (gaussianReal 0 1) := by
  intro p i j
  have hij : ∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn := fun hn ↦ by simp [i, j, Fin.ext_iff]
  have hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hpi : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop := by
    have h : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((1 / 2 : ℝ) ^ 2 * (1 - 1 / 2))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
    exact h.congr fun n ↦ by dsimp [p]; ring
  have hp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (by norm_num : (0 : ℝ) < 1 - 1 / 2)
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  exact ⟨hij, hp1, hpi, hp2, hZ,
    proposition1_variance_asymptotic hp1 hij,
    theorem1_part_i hpi i j hij hZ,
    theorem2_average_jaccard_clt hp1 hp2 hZ⟩

/-- Intended-domain witness for `p n = 1 / √(n + 1)`: both hypotheses `n * p n → ∞` and
`n ^ 2 * (1 - p n) → ∞` of `theorem2_average_jaccard_clt` hold and its conclusion applies, even
though `n * (p n) ^ 2 * (1 - p n) → 1` (outside the regime of `theorem1_part_i`). -/
theorem witness_theorem2_sparse :
    let p : ℕ → unitInterval := fun n ↦
      ⟨1 / Real.sqrt ((n : ℝ) + 1), by positivity,
        div_le_one_of_le₀
          (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (Real.sqrt_nonneg _)⟩
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop (𝓝 1) ∧
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n (G : SimpleGraph (Fin n)) ↦
        (n : ℝ) * (2 - (p n : ℝ)) ^ 2 / Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
          (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))))
        atTop (id : ℝ → ℝ) (fun n ↦ G(Fin n, p n)) (gaussianReal 0 1) := by
  intro p
  have hp_sq : ∀ n : ℕ, (p n : ℝ) ^ 2 = 1 / ((n : ℝ) + 1) := fun n ↦ by
    dsimp only [p]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hp_zero : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact tendsto_const_nhds.div_atTop hsqrt
  have hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop := by
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
    refine tendsto_atTop_mono' atTop ?_ hsqrt
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hsq : (Real.sqrt ((n : ℝ) / 2)) ^ 2 ≤ ((n : ℝ) * (p n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow, hp_sq n, mul_one_div]
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hden : 0 < (n : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ two_pos hden]
      nlinarith
    have hrhs_nn : 0 ≤ (n : ℝ) * (p n : ℝ) := mul_nonneg (Nat.cast_nonneg n) (p n).2.1
    nlinarith [sq_nonneg ((n : ℝ) * (p n : ℝ) - Real.sqrt ((n : ℝ) / 2)),
      Real.sqrt_nonneg ((n : ℝ) / 2)]
  have hp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 2 : ℝ)) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
        (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hpow
    filter_upwards [hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    have h1p : (1 / 2 : ℝ) ≤ 1 - (p n : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_left h1p (sq_nonneg _)
  have h1i : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop (𝓝 1) := by
    have hnp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 1) :=
      tendsto_natCast_div_natCast_add_one.congr fun n ↦ by rw [hp_sq, mul_one_div]
    have h1p : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_zero
    simpa only [mul_one] using hnp2.mul h1p
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  exact ⟨hp1, hp2, h1i, hZ, theorem2_average_jaccard_clt hp1 hp2 hZ⟩

/-- Intended-domain witness for `p n = 1 - 1 / (n + 1)`: both hypotheses `n * p n → ∞` and
`n ^ 2 * (1 - p n) → ∞` of `theorem2_average_jaccard_clt` hold and its conclusion applies,
even though `n * (1 - p n) → 1` (in the Poisson boundary of `theorem1_part_iv`). -/
theorem witness_theorem2_dense :
    let p : ℕ → unitInterval := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 1),
        sub_nonneg.mpr
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)),
        sub_le_self 1 (by positivity)⟩
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 1) ∧
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) ∧
      TendstoInDistribution (fun n (G : SimpleGraph (Fin n)) ↦
        (n : ℝ) * (2 - (p n : ℝ)) ^ 2 / Real.sqrt (8 * (p n : ℝ) * (1 - (p n : ℝ))) *
          (avgJaccardIndex n (p n) G - (p n : ℝ) / (2 - (p n : ℝ))))
        atTop (id : ℝ → ℝ) (fun n ↦ G(Fin n, p n)) (gaussianReal 0 1) := by
  intro p
  have hp_one : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hp1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const
      (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hp_one.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    exact mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)
  have hp2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop :=
    tendsto_sq_div_add_one.congr fun n ↦ by dsimp [p]; ring
  have h1iv : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 1) :=
    tendsto_natCast_div_natCast_add_one.congr fun n ↦ by dsimp [p]; ring
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
  exact ⟨hp1, hp2, h1iv, hZ, theorem2_average_jaccard_clt hp1 hp2 hZ⟩

/-- Intended-domain witness for `theorem1_part_ii` with `p n = 1 / √(n + 1)` (`λ = 1 > 0`) and
`Z = Nat.cast` on `(ℕ, poissonMeasure 1)`. -/
theorem witness_theorem1_part_ii :
    let p : ℕ → unitInterval := fun n ↦
      ⟨1 / Real.sqrt ((n : ℝ) + 1), by positivity,
        div_le_one_of_le₀
          (Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (Real.sqrt_nonneg _)⟩
    let i : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨0, by omega⟩
    let j : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨1, by omega⟩
    (∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 1) ∧
      HasLaw (Nat.cast : ℕ → ℝ) ((poissonMeasure (1 : ℝ≥0)).map Nat.cast)
        (poissonMeasure (1 : ℝ≥0)) ∧
      TendstoInDistribution
        (fun n (G : SimpleGraph (Fin n)) ↦
          if hn : 2 ≤ n then
            2 * (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn) (j hn)
          else 0)
        atTop (Nat.cast : ℕ → ℝ) (fun n ↦ G(Fin n, p n)) (poissonMeasure (1 : ℝ≥0)) := by
  intro p i j
  have hij : ∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn := fun hn ↦ by simp [i, j, Fin.ext_iff]
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 1) :=
    tendsto_natCast_div_natCast_add_one.congr fun n ↦ by
      dsimp only [p]
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity), mul_one_div]
  have hZ : HasLaw (Nat.cast : ℕ → ℝ) ((poissonMeasure (1 : ℝ≥0)).map Nat.cast)
      (poissonMeasure (1 : ℝ≥0)) := ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hZ' : HasLaw (Nat.cast : ℕ → ℝ)
      ((poissonMeasure ⟨(1 : ℝ), zero_lt_one.le⟩).map Nat.cast)
      (poissonMeasure (1 : ℝ≥0)) := hZ
  exact ⟨hij, hp, hZ, theorem1_part_ii hp zero_lt_one i j hij hZ'⟩

/-- Intended-domain witness for `theorem1_part_iii` with `p n = 1 / (n + 1)` (satisfying
`0 < p n` and `n * (p n) ^ 2 → 0`). -/
theorem witness_theorem1_part_iii :
    let p : ℕ → unitInterval := fun n ↦
      ⟨1 / ((n : ℝ) + 1), by positivity,
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
    let i : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨0, by omega⟩
    let j : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨1, by omega⟩
    (∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn) ∧
      (∀ n, 0 < (p n : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 0) ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun n : ℕ ↦
            (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
              ∃ _hn : 2 ≤ n, ε < |if hn' : 2 ≤ n then
                (n : ℝ) * (p n : ℝ) * pairJaccardIndex (p n) G (i hn') (j hn') else 0|})
          atTop (𝓝 0) := by
  intro p i j
  have hij : ∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn := fun hn ↦ by simp [i, j, Fin.ext_iff]
  have hp_pos : ∀ n, 0 < (p n : ℝ) := fun n ↦ by dsimp [p]; positivity
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_natCast_div_add_one_sq.congr fun n ↦ by dsimp [p]; field_simp
  exact ⟨hij, hp_pos, hp, fun hε ↦ theorem1_part_iii hp i j hij hε⟩

/-- Intended-domain witness for `theorem1_part_iv` with `p n = 1 - 1 / (n + 1)` (`c = 1 > 0`) and
`Z = Nat.cast` on `(ℕ, poissonMeasure 2)`. -/
theorem witness_theorem1_part_iv :
    let p : ℕ → unitInterval := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 1),
        sub_nonneg.mpr
          (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)),
        sub_le_self 1 (by positivity)⟩
    let i : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨0, by omega⟩
    let j : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨1, by omega⟩
    (∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 1) ∧
      HasLaw (Nat.cast : ℕ → ℝ) ((poissonMeasure (2 : ℝ≥0)).map Nat.cast)
        (poissonMeasure (2 : ℝ≥0)) ∧
      TendstoInDistribution
        (fun n (G : SimpleGraph (Fin n)) ↦
          if hn : 2 ≤ n then (n : ℝ) * (1 - pairJaccardIndex (p n) G (i hn) (j hn)) else 0)
        atTop (Nat.cast : ℕ → ℝ) (fun n ↦ G(Fin n, p n))
        (poissonMeasure (2 : ℝ≥0)) := by
  intro p i j
  have hij : ∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn := fun hn ↦ by simp [i, j, Fin.ext_iff]
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 1) :=
    tendsto_natCast_div_natCast_add_one.congr fun n ↦ by dsimp [p]; ring
  have hZ : HasLaw (Nat.cast : ℕ → ℝ)
      ((poissonMeasure (2 : ℝ≥0)).map Nat.cast)
      (poissonMeasure (2 : ℝ≥0)) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hZ' : HasLaw (Nat.cast : ℕ → ℝ)
      ((poissonMeasure ⟨2 * (1 : ℝ), by positivity⟩).map Nat.cast)
      (poissonMeasure (2 : ℝ≥0)) := by
    have h2 : (⟨2 * (1 : ℝ), by positivity⟩ : ℝ≥0) = (2 : ℝ≥0) := by ext; norm_num
    rwa [h2]
  exact ⟨hij, hp, hZ, theorem1_part_iv hp zero_lt_one i j hij hZ'⟩

/-- Intended-domain witness for `theorem1_part_v` with `p n = 1 - 1 / (n + 1) ^ 2` (satisfying
`p n < 1` and `n * (1 - p n) → 0`). -/
theorem witness_theorem1_part_v :
    let p : ℕ → unitInterval := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 1) ^ 2,
        sub_nonneg.mpr (div_le_one_of_le₀
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by positivity)),
        sub_le_self 1 (by positivity)⟩
    let i : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨0, by omega⟩
    let j : ∀ {n : ℕ}, 2 ≤ n → Fin n := fun hn ↦ ⟨1, by omega⟩
    (∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn) ∧
      (∀ n, (p n : ℝ) < 1) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 0) ∧
      ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun n ↦
            (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
              ∃ _hn : 2 ≤ n, ε < |if hn' : 2 ≤ n then
                (n : ℝ) * (1 - pairJaccardIndex (p n) G (i hn') (j hn')) else 0|})
          atTop (𝓝 0) := by
  intro p i j
  have hij : ∀ {n : ℕ} (hn : 2 ≤ n), i hn ≠ j hn := fun hn ↦ by simp [i, j, Fin.ext_iff]
  have hp_lt : ∀ n, (p n : ℝ) < 1 := fun n ↦ by
    dsimp [p]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    linarith
  have hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 0) :=
    tendsto_natCast_div_add_one_sq.congr fun n ↦ by dsimp [p]; field_simp; ring
  exact ⟨hij, hp_lt, hp, fun hε ↦ theorem1_part_v hp i j hij hε⟩

end Witnesses

end Papers.arxiv_2311_09804
