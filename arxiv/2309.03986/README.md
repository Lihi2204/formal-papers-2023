# Formalization of `arXiv:2309.03986v1`: Noisy Computing of the OR and MAX Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

> Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, and Lele Wang,
> *"Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions"*,
> `arXiv:2309.03986v1` (`journal_paper.tex`).

## Source & Attribution

- **Title**: *Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions*
- **Author(s)**: Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, Lele Wang
- **Copyright**: Copyright © 2023 Banghua Zhu, Ziao Wang, Nadim Ghaddar, Jiantao Jiao, Lele Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.03986 (`arXiv:2309.03986v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules build cleanly with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems and zero conjecture axioms.

The formalization covers the entire paper (`journal_paper.tex`, Sections 1.3–5 and Appendices A–B):
- Deterministic adaptive algorithms (`QueryTree`), finite-horizon randomized query policies (`RandQueryPolicy`), and general unbounded adaptive randomized sequential policies (`RandSeqPolicy` on arbitrary measurable spaces `Ω`).
- All information-theoretic building blocks (Appendix A: Le Cam's two-point lemma, Bretagnolle–Huber inequality, transcript KL decomposition, and multiplicative/additive binomial Chernoff bounds).
- Exact gambler's-ruin subroutines (`CheckBit`, `NoisyCompare`, `Tournament_OR`, `Tournament_Max`), plus the proposed `NoisyOR` and `NoisyMax` algorithms, the Remark 4.1 sequential knockout baseline, and the Section 5 varying-$p$ extensions ($p \to 1/2^-$ and $p \to 0^+$ across all three regimes).
- Unconditional non-degenerate intended-domain witness theorems verifying that hypotheses across algorithms, subroutines, lower bounds, and Section 5 regimes are jointly satisfiable.

Six minor issues encountered when translating the literal text of `arXiv:2309.03986v1` into machine-checked definitions and proofs are resolved with explicit counterexamples, sharp repairs, and downstream proofs in `## Formalization Notes` below.

## Formalization Notes

1. **Theorem 2.3 denominator ($n$ vs. $n - 1$) (`journal_paper.tex:255` vs. `journal_paper.tex:490-510`, `arXiv:2309.03986v1`)**:
   - In the Section 4.1 proof (`journal_paper.tex:503-509`), averaging over the $n - 1$ shifted alternative sequences $\mathbf{z}_1, \ldots, \mathbf{z}_{n-1}$ gives expected comparison count at most $m / (n - 1)$, proving the lower bound $\frac{1}{4}\exp(-\frac{m \cdot D_{\mathsf{KL}}(p \| 1-p)}{n - 1})$ (`journal_paper.tex:505`) and sample-complexity bound $m \ge \frac{(n - 1)\log(1/(4\delta))}{D_{\mathsf{KL}}(p \| 1-p)}$ (`journal_paper.tex:509`).
   - The summary display in Theorem 2.3 (`journal_paper.tex:255`) writes $n$ in place of $n - 1$ in the denominator inside the exponential. At $n = 2, m = 1, p = 1/16$, a single comparison achieves error $1/16 < \frac{1}{4}\exp(-\frac{1}{2} D_{\mathsf{KL}}(1/16 \| 15/16))$, formalized in `Papers.arxiv_2309_03986.thm_max_lower_unshifted_denominator_counterexample` (`QueryTree`) and `Papers.arxiv_2309_03986.thm_max_lower_unshifted_denominator_counterexample_seq` (`RandSeqPolicy`).
   - We prove the sharp Section 4.1 $(n - 1)$-denominator bounds across `QueryTree`, `RandQueryPolicy`, and `RandSeqPolicy`—including the unrestricted $\sup_{\mathbf{x} \in \mathbb{R}^n}$ minimax formulations (`noisyMax_minimax_lower_bound_tree_all`, `noisyMax_minimax_lower_bound_seq_all`, `noisyMax_minimax_lower_bound_seq_maxIndices`, `RandSeqPolicy.thm_max_lower_ennrealQueries_iSup_all`, `thm_max_lower_policy_uniform`, `thm_max_lower_policy_uniform_maxIndices`)—and show that the asymptotic ratio to $\frac{n \log(1/\delta)}{D_{\mathsf{KL}}(p \| 1-p)}$ still tends to $1$ (`thm_max_lower_asymptotic_ratio`), preserving all downstream Theorem 2.3, Theorem 2.4, and Section 5 results.

2. **Algorithm 2 (`\textsc{Tournament\_OR}`) tolerance rescaling (`journal_paper.tex:348-378`, `arXiv:2309.03986v1`)**:
   - Running Algorithm 2 literally with tolerance $\delta$ in both the elimination rounds and the final `\textsc{CheckBit}(y, δ, p)` verification (`tournamentOrSeq`) fails the Lemma 3.2 error guarantee $\le \delta$: at $n = 2, x = (1, 0), \delta = p = 1/4$, `tournamentOrSeq` has error probability $15/56 > 1/4 = \delta$ (`Papers.arxiv_2309_03986.tournamentOrSeq_literal_delta_counterexample`).
   - Calling the subroutine with $\delta / 2$ (`tournamentOrRescaledSeq`) yields total error probability $\le \delta/2 + \delta/2 = \delta$ (`tournamentOrRescaledSeq_lemma_tournament_or`) without altering the $(1 \pm o(1))$ query asymptotics.

3. **Algorithm 3 (`\textsc{NoisyOR}`) and Lemma 3.3 fixed-$\delta$ regime (`journal_paper.tex:381-450`, `arXiv:2309.03986v1`)**:
   - Line 11 of Algorithm 3 passes tolerance $\delta$ directly to `\textsc{Tournament\_OR}`; using `tournamentOrRescaledSeq` (`noisyOrRepairedSeq`) ensures error $\le 2\delta$ whenever $\mathsf{OR}(x) = 1$ (`noisyOrRepairedSeq_errorProb_true_le`).
   - Even with rescaled `\textsc{Tournament\_OR}`, the literal fixed-$\delta$ statement of Lemma 3.3 (`\delta < 1/2`) fails on the all-zero input when $\delta > 1/e$ (where $\delta \log(1/\delta) < \delta$): at $n = 1000, \delta = p = 9/20 < 1/2$, $\mathrm{Bin}(n, \delta)$ exceeds the Line 8 cutoff $\max(\log n, n \delta \log(1/\delta))$ with probability $> 0.94 > 2\delta = 9/10$ (`Papers.arxiv_2309_03986.noisyOrSeq_fixed_delta_counterexample`, `Papers.arxiv_2309_03986.noisyOrRepairedSeq_fixed_delta_counterexample`).
   - In the vanishing-$\delta$ regime ($\delta_n \to 0$) assumed in the proof of Lemma 3.3 (`journal_paper.tex:426-450`), the Stage 1 all-zero tail is eventually $\le \delta_n$ (`noisyOr_stage1_tail_eventually_le`), yielding worst-case error $\le 2\delta_n$ (`noisyOrRepairedSeq_errorProb_le_eventually`) and rescaled policy error $\le \delta_n$ (`thm_or_upper_policy_summary`, `thm_or_upper_policy_uniform`), proving Theorem 2.2 and all Section 5 `NoisyOR` extensions.

4. **Algorithm 6 (`\textsc{NoisyMax}`) empty-$\mathcal{S}$ fallback (`journal_paper.tex:594-601`, `arXiv:2309.03986v1`)**:
   - Line 5 of Algorithm 6 runs `\textsc{Tournament\_Max}` on the randomly sampled subset $\mathcal{S}$ without specifying behavior when $\mathcal{S} = \emptyset$. Returning a default index `0` on $\mathcal{S} = \emptyset$ (`noisyMaxNaiveEmptyPolicy`) yields error $> 3\delta$ at $n = 9, \delta = 1/2000, p = 1/4, x = \mathrm{maxBaseSeq}\ 9$ (`Papers.arxiv_2309_03986.noisyMaxNaiveEmptyPolicy_empty_counterexample`).
   - Falling back to `tournamentMaxSeq δ p _ id` over all $n$ elements when $\mathcal{S} = \emptyset$ (`noisyMaxGivenSample`, `noisyMaxPolicy`) guarantees worst-case error $\le 3\delta$ for all $n \ge 3$ (`noisyMaxPolicy_errorProb_le`) while adding at most the $O(n)$ bad-event contribution to expected queries (`noisyMaxPolicy_expectedTotalQueries_le`), preserving Lemma 4.3, Lemma 4.4, Theorem 2.4, and Section 5.

5. **Appendix B, Lemma 4.6 Step $(c)$ (`journal_paper.tex:809`, `arXiv:2309.03986v1`)**:
   - The multiplicative Chernoff step with $\tilde{\delta} = n^{-1/4}/\delta \le 1$ requires $\delta \ge n^{-1/4}$ (`noisyMax_eventB_binom_tail_multiplicative`); for general $\delta \in (0, 1 - n^{-1/4}]$ (needed in the $\delta \to 0$ asymptotic regime), applying the additive KL Chernoff bound with $\epsilon = n^{-1/4}$ and binary Pinsker's inequality yields $\exp(-2\sqrt{n}) \le \exp(-\sqrt{n}/3)$ unconditionally (`noisyMax_eventB_binom_tail_kl`, `noisyMax_eventB_binom_tail_sub_one_kl`).

6. **Section 5 small-$p$, $o(1)$-ratio lower-bound factor (`journal_paper.tex:699, 707, 717`, `arXiv:2309.03986v1`)**:
   - Line 707 remarks that "each of the $n$ bits must be queried at least once to achieve any error probability $\delta < 1/2$" and writes the non-asymptotic lower bound as "at least $n$ queries". Both literal non-asymptotic bounds fail without the sharp $(1 - 2\delta)$ factor: for fixed $\delta = 1/4 < 1/2$ and $p = 1/10$, the deterministic early-stopping policy `earlyStopTwoBitSeq` achieves error $\le 1/4$ while querying bit $1$ only $9/10 < 1$ times in expectation on $\mathbf{x}_0$ (`noisyOr_all_bits_queried_literal_one_counterexample`, `noisyOr_all_bits_queried_literal_one_counterexample_seq`); and even as $n_k \to \infty$, $\delta_k \to 0^+$, $p_k \to 0^+$, and $\log(1/\delta_k)/\log(1/p_k) \to 0$, skipping all queries with probability $\delta_k/2$ (`coinSkipPolicy`, `maxCoinSkipPolicy`, `maxKnockoutCoinSkipPolicy`) achieves worst-case error $\le \delta_k$ using strictly fewer than $n_k$ (and for `MAX`, fewer than $n_k - 1$) expected queries (`noisyOr_small_p_o_one_literal_n_counterexample_seq`, `noisyMax_small_p_literal_sub_counterexample_seq`, `noisyMax_small_p_o_one_literal_n_counterexample_seq`).
   - Proving the sharp non-asymptotic per-coordinate / per-item TV bounds $(1 - 2\delta_k) n_k$ for $\mathsf{OR}$ (`noisyOr_all_bits_queried_lower_bound_ennreal_seq`) and $(1 - 2\delta_k)(n_k - 1)$ for $\mathsf{MAX}$ (`RandSeqPolicy.noisyMax_small_p_ennrealExpectedTotalQueries_lower_bound`) directly yields the full $(1 - o(1)) n_k$ asymptotic converse (`noisyOr_small_p_o_one_lower_seq`, `noisyMax_varyingP_small_p_o_one_lower`) and matching $\Theta(n_k)$ bounds in the $\Theta(1)$ regime (`noisyOr_small_p_theta_one_asymptotic_seq`, `noisyMax_varyingP_theta_one_asymptotic`).

## Formalization Summary (Paper ↔ Lean Mapping)

| Paper Result | `.tex` Location | Lean Declaration(s) |
| --- | --- | --- |
| Models, $D_{\mathsf{KL}}(p \| 1-p)$, $\mathsf{OR}$, $\mathsf{MAX}$, Remark 2.1 | Sec. 1.3, 2.1–2.2 (`178–224`) | `bscKL`, `noisyOrFun`, `orQueryEnv`, `maxIndex`, `maxQueryEnv`, `maxQueryEnv_const_zero_eq_const_one`, `orQueryEnv_const_false_ne_const_true` |
| Appendix A (Le Cam, Bretagnolle–Huber, KL decomp., Chernoff) | App. A (`738–778`) | `leCam_two_point_pmf`, `QueryTree.leCam_two_point`, `bretagnolle_huber_pmf`, `bretagnolle_huber_measure`, `QueryTree.transcriptKL_eq_sum_expectedQueryCount_mul`, `RandSeqPolicy.leCam_bretagnolle_huber_errorProb`, `chernoff_binom_multiplicative`, `chernoff_binom_kl_threshold`, `chernoff_binom_additive_kl` |
| `\textsc{CheckBit}` (Alg. 1, Lemma 3.1) & `\textsc{NoisyCompare}` (Alg. 4, Lemma 4.1) | Sec. 3.2, 4.2 (`314–343`, `518–544`) | `checkBitBayes`, `checkBitSeq`, `checkBitSeq_lemma_check_bit`, `noisyCompareSeq`, `noisyCompareSeq_lemma_noisy_compare` |
| `\textsc{Tournament\_OR}` (Alg. 2, Lemma 3.2) & `\textsc{Tournament\_Max}` (Alg. 5, Lemma 4.2) | Sec. 3.2, 4.2 (`348–379`, `552–581`) | `tournamentOrSeq`, `tournamentOrRescaledSeq`, `tournamentOrRescaledSeq_lemma_tournament_or`, `tournamentOrSeq_literal_delta_counterexample`, `tournamentMaxSeq`, `tournamentMaxSeq_lemma_tournament` |
| Theorem 2.1 ($\mathsf{OR}$ lower bound) | Sec. 2.3, 3.1 (`231–242`, `274–307`) | `noisyOr_lower_bound`, `noisyOr_lower_bound_seq`, `noisyOr_minimax_lower_bound_seq`, `noisyOr_ennreal_query_complexity_lower_bound_seq`, `noisyOr_lower_bound_asymptotic_ratio`, `thm_or_lower_policy_uniform` |
| Algorithm 3, Lemma 3.3, Lemma 3.4, Theorem 2.2 ($\mathsf{OR}$ upper bound) | Sec. 2.3, 3.2 (`244–250`, `383–478`) | `noisyOrSeq`, `noisyOrRepairedSeq`, `noisyOrRescaledPolicy`, `noisyOrRepairedSeq_errorProb_le_eventually`, `noisyOrRepairedSeq_expectedTotalQueries_le`, `thm_or_upper_policy_summary`, `thm_or_upper_policy_uniform` |
| Theorem 2.3 ($\mathsf{MAX}$ lower bound) | Sec. 2.3, 4.1 (`252–258`, `486–511`) | `RandSeqPolicy.thm_max_lower_errorProb`, `RandSeqPolicy.thm_max_lower_queries`, `RandSeqPolicy.thm_max_lower_ennrealQueries_iSup`, `RandSeqPolicy.thm_max_lower_ennrealQueries_iSup_all`, `noisyMax_minimax_lower_bound_tree_all`, `noisyMax_minimax_lower_bound_seq_all`, `noisyMax_minimax_lower_bound_seq_maxIndices`, `thm_max_lower_asymptotic_ratio`, `thm_max_lower_policy_uniform`, `thm_max_lower_policy_uniform_maxIndices`, `thm_max_lower_unshifted_denominator_counterexample`, `thm_max_lower_unshifted_denominator_counterexample_seq` |
| Remark 4.1 (sequential knockout baseline & separation) | Sec. 4.2 (`546–548`) | `naiveKnockoutSeq`, `naiveKnockoutPolicy`, `naiveKnockoutSeq_errorProb_le`, `naiveKnockoutSeq_expectedTotalQueries_eq`, `naiveKnockoutPolicy_errorProb_le`, `naiveKnockoutPolicy_expectedTotalQueries_eq`, `naiveKnockout_asymptotic_queries`, `naiveKnockout_separation_from_noisyMax` |
| Lemmas 4.5 & 4.6 (Events $\mathcal{A}$, $\mathcal{B}$) | App. B (`783–822`) | `noisyMax_eventA_compl_prob_le_exp_neg_rpow`, `noisyMaxPolicy_lemma_eventA`, `noisyMax_eventB_compl_cond_prob_le`, `noisyMax_eventB_compl_cond_prob_le_two_mul_exp_neg_rpow` (`noisyMax_eventB_binom_tail_kl`) |
| Algorithm 6, Lemmas 4.3 & 4.4, Theorem 2.4 ($\mathsf{MAX}$ upper bound) | Sec. 2.3, 4.2 (`260–266`, `584–693`) | `noisyMaxPolicy`, `noisyMaxRescaledPolicy`, `noisyMaxPolicy_errorProb_le`, `noisyMaxPolicy_expectedTotalQueries_sharp_le`, `noisyMaxPolicy_expectedTotalQueries_le`, `thm_max_upper_summary`, `thm_max_upper_policy_uniform` |
| Section 5 varying-$p$ extensions for $\mathsf{OR}$ ($p \to 1/2^-$ and $p \to 0^+$) | Sec. 5 (`696–718`) | `noisyOrRescaledPolicy_near_half_upper`, `noisyOr_near_half_lower_seq`, `noisyOrRescaledPolicy_small_p_omega_upper`, `noisyOr_small_p_omega_lower_seq`, `noisyOrRescaledPolicy_small_p_o_one_upper`, `noisyOr_small_p_o_one_lower_seq`, `noisyOr_small_p_theta_one_asymptotic_seq`, `noisyOr_all_bits_queried_literal_one_counterexample_seq`, `noisyOr_small_p_o_one_literal_n_counterexample_seq` |
| Section 5 varying-$p$ extensions for $\mathsf{MAX}$ ($p \to 1/2^-$ and $p \to 0^+$) | Sec. 5 (`696–718`) | `RandSeqPolicy.noisyMax_small_p_ennrealExpectedTotalQueries_lower_bound`, `noisyMax_varyingP_half_upper`, `noisyMax_varyingP_half_lower`, `noisyMax_varyingP_small_p_omega_upper`, `noisyMax_varyingP_small_p_omega_lower`, `noisyMax_varyingP_small_p_o_one_upper`, `noisyMax_varyingP_small_p_o_one_lower`, `noisyMax_varyingP_theta_one_sandwich`, `noisyMax_varyingP_theta_one_asymptotic`, `noisyMax_small_p_literal_sub_counterexample_seq`, `noisyMax_small_p_o_one_literal_n_counterexample_seq` |

## Module Map

- `Papers/arxiv_2309_03986/Defs.lean`: BSC KL divergence, query environments, and Remark 2.1.
- `Papers/arxiv_2309_03986/Basic.lean`: `QueryTree`, Le Cam, Bretagnolle–Huber, KL chain rule, and Chernoff bounds.
- `Papers/arxiv_2309_03986/ProdBernoulli.lean`: finite product Bernoulli distributions coupled to `PMF.binomial`.
- `Papers/arxiv_2309_03986/QueryTreeBind.lean`: partial `QueryTree` bind (`bindOpt`) and query-space maps (`mapQuery`).
- `Papers/arxiv_2309_03986/RandPolicy.lean`: finite-horizon `RandQueryPolicy` and `SeqStrategy`.
- `Papers/arxiv_2309_03986/SequentialPolicy.lean`: unbounded adaptive `RandSeqPolicy` and monotone-convergence semantics.
- `Papers/arxiv_2309_03986/SeqCompose.lean`: compositional laws (`pure`, `query`, `bind`, `seqFinM`) for `SeqStrategy`.
- `Papers/arxiv_2309_03986/Subroutines.lean`: closed-form gambler's-ruin formulas and analytic tournament bounds.
- `Papers/arxiv_2309_03986/CheckBit.lean`: Bayesian random-walk strategies for `\textsc{CheckBit}` and `\textsc{NoisyCompare}`.
- `Papers/arxiv_2309_03986/TournamentSeq.lean`: `\textsc{Tournament\_Max}`, `\textsc{Tournament\_OR}`, rescaling, and Lemma 3.2 counterexample.
- `Papers/arxiv_2309_03986/NoisyORLower.lean`: Section 3.1 and Theorem 2.1 lower bounds (including `thm_or_lower_policy_uniform`).
- `Papers/arxiv_2309_03986/NoisyOR.lean`: analytic error and query complexity bounds for `\textsc{NoisyOR}`.
- `Papers/arxiv_2309_03986/NoisyORAlgo.lean`: Algorithm 3 realizations, fixed-`δ` counterexamples, and Theorem 2.2 bounds.
- `Papers/arxiv_2309_03986/NoisyORExtension.lean`: Section 5 varying-$p$ theorems for `\textsc{NoisyOR}`.
- `Papers/arxiv_2309_03986/NoisyORExtensionCounterexample.lean`: Section 5 fixed-`δ < 1/2` early-stopping and asymptotic small-$p$, $o(1)$-ratio counterexamples (`coinSkipPolicy`, `maxCoinSkipPolicy`, `maxKnockoutCoinSkipPolicy`).
- `Papers/arxiv_2309_03986/NoisyMaxLower.lean`: Section 4.1 sharp $(n - 1)$ Theorem 2.3 lower bounds (including unrestricted $\mathbb{R}^n$ minimax statements) and counterexamples.
- `Papers/arxiv_2309_03986/NoisyMaxTail.lean`: Appendix B tail bounds (Lemmas 4.5 and 4.6).
- `Papers/arxiv_2309_03986/NoisyMax.lean`: Remark 4.1 bounds, unrestricted `maxIndices` minimax and asymptotic Theorem 2.3 lower bounds (`thm_max_lower_policy_uniform`, `thm_max_lower_policy_uniform_maxIndices`), Algorithm 6 error/query analysis, and Theorem 2.4 asymptotics.
- `Papers/arxiv_2309_03986/NoisyMaxAlgo.lean`: Algorithm 6 `RandSeqPolicy` realizations, empty-$\mathcal{S}$ witness, and Theorem 2.4 policy bounds.
- `Papers/arxiv_2309_03986/NoisyMaxKnockout.lean`: Remark 4.1 sequential knockout strategy (`naiveKnockoutSeq`) and separation from `\textsc{NoisyMax}`.
- `Papers/arxiv_2309_03986/NoisyMaxSmallPLower.lean`: multi-query transcript TV bounds and tight `((n - 1) * (1 - 2 * δ))` small-$p$ `MAX` converse.
- `Papers/arxiv_2309_03986/NoisyMaxExtension.lean`: uniform Theorem 2.4 corollary, `noisyMaxPolicy` Event $\mathcal{A}$ bound, and Section 5 varying-$p$ extensions for `\textsc{NoisyMax}`.

## How to Build

```bash
lake build
```
