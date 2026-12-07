# An Algorithm to Recover Shredded Random Matrices (`arXiv:2310.16715`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `main.tex` (`arXiv:2310.16715`; published in *SIAM Journal on Discrete Mathematics*, `2024-09-18`, DOI `10.1137/23m1615784`).

1. **Theorem `\label{alg}`, Part 2 ($\mathbb{E}[P] \to 1$) and proof inequality (`main.tex`, Section 4, lines 529–530 and 596–620, specifically line 602)**
   - **Note**: Theorem `\label{alg}` asserts that for $p \ge \frac{36(1+\epsilon)\log^2(n)}{n(\log\log(n))^2}$ (under the standing assumption $p \le \frac{1}{2}$), the expected number of signature-compatible row permutations $P = x_1!\cdots x_L!$ (`stepTwoPermCount`) satisfies $\mathbb{E}[P] \to 1$ as $n \to \infty$. In the proof, line 602 upper-bounds the joint factor $\prod_{i=1}^j \mathbb{P}(n_i \text{ rows have same sub-weight vector})$ by $\mathbb{P}(T_1 = T_2)^{\sum_{i=1}^j n_i - 1}$ (in particular, $\mathbb{P}(T_1 = T_2)^{n-1}$ for $j = 1, n_1 = n$).
   - **Mathematical analysis**: Across different rows, equality of position sub-weight vectors $S_j$ exhibits positive dependence through the shared column-weight partition $\mathcal{P}$. Whenever every column of $M$ has Hamming weight strictly below $\lfloor np \rfloor$ (the lower endpoint of the inspected weight window $[\lfloor np \rfloor, \lfloor np \rfloor + \lfloor \sqrt{np} \rfloor]$), every position sub-weight vector vanishes identically and all $n!$ row permutations remain signature-compatible ($P = n!$). Because column weights are i.i.d. $\mathrm{Bin}(n, p)$ and $\mathbb{P}(\mathrm{Bin}(n, p) < \lfloor np \rfloor) \ge c_0 > 0$ uniformly for $np \ge 16$ and $p \le \frac{1}{2}$ (`binomialLowerTailConst` in [`BinomialBounds.lean`](Papers/arxiv_2310_16715/BinomialBounds.lean)), this rare event has probability at least $c_0^n$, forcing $\mathbb{E}[P] \ge c_0^n n! \to +\infty$ while $\mathbb{P}(P = 1) \to 1$.
   - **Formal counterexamples**:
     - `expected_stepTwoPermCount_ge`, `tendsto_expected_stepTwoPermCount_atTop`, and `not_tendsto_expected_stepTwoPermCount_one` in [`AlgorithmAnalysis.lean`](Papers/arxiv_2310_16715/AlgorithmAnalysis.lean) prove $\mathbb{E}[P] \ge c_0^n n! \to +\infty$ whenever $p_n \le \frac{1}{2}$ and $\frac{36(1+\epsilon)\log^2 n}{n(\log\log n)^2} \le p_n$ eventually.
     - `exists_counterexample_expected_stepTwoPermCount` in [`ThresholdWitnesses.lean`](Papers/arxiv_2310_16715/ThresholdWitnesses.lean) instantiates this divergence explicitly on the clamped threshold sequence `algPartTwoProbSeq`.
     - `eventually_prob_all_posSubWeightVec_eq_gt_pow` and `eventually_prob_all_rowSignature_eq_gt_pow` in [`ThresholdWitnesses.lean`](Papers/arxiv_2310_16715/ThresholdWitnesses.lean) directly refute line 602 at $j = 1, n_1 = n$, proving $\mathbb{P}(T_0 = T_1)^{n-1} < \mathbb{P}(\forall r_1, r_2,\, T_{r_1} = T_{r_2})$ for all sufficiently large $n$.
   - **Amended conclusion**: Theorem `\label{alg}`, Part 1 holds with convergence in probability: $\mathbb{P}(P = 1) \to 1$ and $\mathbb{P}(\text{algorithm terminates at step one}) \to 1$ from the $\frac{16(1+\epsilon)\log^2 n}{n(\log\log n)^2}$ threshold (`tendsto_prob_stepTwoPermCount_eq_one`, `tendsto_terminatesAtStepOne`).

2. **Omitted cycle-multiplicity exponent in Theorem `\label{thresh}` proof (`main.tex`, Section 5, line 656)**
   - **Note**: In the proof of Theorem `\label{thresh}`, line 656 upper-bounds
     $$\prod_{(i,j)\in S} \left(1 + \left(\frac{p}{1-p}\right)^{\mathrm{lcm}(|a_i|,|b_j|)}\right)^{\gcd(|a_i|,|b_j|)}$$
     by $\exp\!\left\{\sum_{(i,j)\in S} \left(\frac{p}{1-p}\right)^2\right\}$, omitting the outer exponent $\gcd(|a_i|, |b_j|)$ inside the sum.
   - **Formal counterexample**: `thresh_line656_exponent_counterexample` in [`PermutationOrbits.lean`](Papers/arxiv_2310_16715/PermutationOrbits.lean) evaluates the valid instance $n = 2$, $p = \frac{1}{2}$, and $\sigma = \tau = (0\,1)$ (`Equiv.swap 0 1`), where the line-655 cycle product equals $4$ while the line-656 expression evaluates to $e < 4$.
   - **Amended proof step**: The subsequent exponential bound on line 657, $\mathbb{P}(M_{\sigma,\tau} = M) \le \exp(-p(n^2 - c_1(\sigma)c_1(\tau)) + 4(n^2 - c_1(\sigma)c_1(\tau))p^2)$, holds directly for all $p \le \frac{1}{2}$ by grouping the orbits of $\sigma \times \tau$ of cardinality at least $2$ (`prob_permuteRowsCols_le_exp` in [`PermutationOrbits.lean`](Papers/arxiv_2310_16715/PermutationOrbits.lean)).

3. **Typographical inversion in the union bound of Theorem `\label{thresh}` (`main.tex`, Section 5, line 662)**
   - **Note**: Line 662 writes $\mathbb{P}(M \text{ is reconstructible}) \le \mathbb{E}[N] + \mathbb{P}\!\left(\bigcup_{(\sigma,\tau)\in S_n^2\setminus(\mathrm{Id},\mathrm{Id}),\, \sigma=\mathrm{Id}\text{ or }\tau=\mathrm{Id}} \{M_{\sigma,\tau} = M\}\right)$, whereas the context (and line 667) intends $\mathbb{P}(M \text{ is not reconstructible})$ on the left-hand side.
   - **Formal counterexample**: `eventually_thresh_line662_lhs_gt_rhs` and `exists_counterexample_thresh_line662` in [`ThresholdWitnesses.lean`](Papers/arxiv_2310_16715/ThresholdWitnesses.lean) prove along `threshProbSeq` (clamped $4\log n / n$) that the literal left-hand side $\mathbb{P}(\mathrm{IsUniquelyReconstructible}(M)) \to 1$ while the right-hand side converges to $0$, violating the displayed inequality for all sufficiently large $n$.
   - **Amended bound**: `measureReal_not_reconstructible_le_expected_add_duplicate` and `measureReal_not_reconstructible_le` in [`FirstMomentThreshold.lean`](Papers/arxiv_2310_16715/FirstMomentThreshold.lean) formalize the intended bound on $\mathbb{P}(\neg\,\mathrm{IsUniquelyReconstructible}(M))$.

4. **Exponent in Lemma `\label{duplicate}` proof at $p = \frac{1}{2}$ (`main.tex`, Section 6, line 714)**
   - **Note**: Line 714 upper-bounds $\binom{n}{2}(1-p)^{2n}\left(1 + \frac{p^2}{(1-p)^2}\right)^n$ by $\binom{n}{2} e^{-2np + 4np^2}$ and states that this bound tends to $0$ as $n \to \infty$ for $p \ge \frac{(1+\epsilon)\log n}{n}$ (within the standing regime $p \le \frac{1}{2}$). At $p = \frac{1}{2}$, $-2np + 4np^2 = 0$, so the displayed upper bound equals $\binom{n}{2}$ and diverges to $+\infty$.
   - **Formal counterexample**: `duplicate_line714_bound_at_half` and `tendsto_duplicate_line714_bound_half_atTop` in [`DuplicateRowsCols.lean`](Papers/arxiv_2310_16715/DuplicateRowsCols.lean) verify that at $p = \frac{1}{2}$ the line-714 expression equals $\binom{n}{2}$ and diverges to $+\infty$ as $n \to \infty$.
   - **Amended proof step**: Using $(p^2 + (1-p)^2)^n = (1 - 2p(1-p))^n \le e^{-2np(1-p)}$ directly (`measureReal_not_injective_rowVec_or_colVec_le_exp_sub` in [`DuplicateRowsCols.lean`](Papers/arxiv_2310_16715/DuplicateRowsCols.lean)) establishes `tendsto_measureReal_duplicate_rows_or_cols` across the entire stated range $\frac{(1+\epsilon)\log n}{n} \le p \le \frac{1}{2}$.

## Source & Attribution

- **Title**: *An Algorithm to Recover Shredded Random Matrices*
- **Author(s)**: Caelan Atamanchuk, Luc Devroye, Massimo Vicenzo
- **Copyright**: Copyright © 2024 Caelan Atamanchuk, Luc Devroye, Massimo Vicenzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.16715 (`arXiv:2310.16715v2`); DOI: https://doi.org/10.1137/23m1615784; SIAM Journal on Discrete Mathematics (published `2024-09-18`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. All declarations live inside `namespace Papers.arxiv_2310_16715` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

- **Formalized mathematical content**:
  - Deterministic shredding, reconstruction equations (`IsValidReconstruction`), unique reconstructibility (`IsUniquelyReconstructible`), Lemma `\label{definition}` / `\label{deflem}`, and multiset uniqueness for distinct-row/column matrices (Section 1).
  - The explicit two-step reconstruction algorithm (`partOneReconstruct`, `TerminatesAtStepOne`, `partTwoTriples`, `colSymmGroupEquivPi`, `partTwoReconstruct`, `reconstructAll`), step-two permutation multiplicity formula (`stepTwoPermCount`), and complete verification of both $4 \times 4$ worked examples plus the $n \ge 2$ identity-matrix sharpness witness (Section 3).
  - The i.i.d. Bernoulli matrix model `bernoulliMatrixMeasure n p`, Theorem `\label{alg}` Part 1 (high-probability uniqueness of step-two candidate permutation and step-one termination for $16(1+\epsilon)\log^2 n / (n (\log\log n)^2) \le p \le 1/2$), formal refutation of Theorem `\label{alg}` Part 2 ($\mathbb{E}[P] \to 1$), Lemma `\label{chernoff}`, and Lemma `\label{duplicate}` (Sections 4 and 6).
  - Permutation-graph orbit analysis (`permOrbit`, `orbitsFinset`), Lemma `\label{binomial}`, Lemma `\label{final}`, and the full threshold Theorem `\label{thresh}` ($\mathbb{P}(M\text{ is uniquely reconstructible}) \to 1$ for $2(1+\epsilon)\log n / n \le p \le 1/2$, glued across the intermediate first-moment regime and algorithmic step-one regime; Sections 5 and 6).
  - Concrete threshold probability sequences (`constHalfProbSeq`, `algThresholdProbSeq`, `algPartTwoProbSeq`, `threshProbSeq`) instantiating joint theorem hypotheses and formal formalization notes counterexamples (`ThresholdWitnesses.lean`).
- **Explicit scope boundaries**:
  - Following Section 1 (`main.tex` line 116), all asymptotic Bernoulli threshold theorems include the paper's standing symmetry assumption $p(n) \le 1/2$ explicitly (by $0 \leftrightarrow 1$ bit-flip symmetry around $p = 1/2$; without an upper bound below $1$, duplicate rows/columns re-emerge as $p \to 1$).
  - Informal RAM-model $O(n^2)$ and $O(n^{3/2})$ trie data-structure runtime complexity bounds (Section 3.1–3.2 prose, Subsection 3.4, and the $O(n^2)$ runtime clause of Theorem `\label{alg}`) are outside the probabilistic/combinatorial formalization; the exact step-one termination event and exact step-two candidate count $P = \prod_v (x_v)!$ are formalized instead.
  - Four source statement/proof discrepancies identified during formalization (including Theorem `\label{alg}` Part 2) are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / result | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 1 (`\label{eq:recon}`, Lemma `\label{definition}`) | [`Defs.lean`](Papers/arxiv_2310_16715/Defs.lean) | `binaryWeight`, `IsValidReconstruction`, `IsShreddingOf`, `IsUniquelyReconstructible`, `not_isUniquelyReconstructible_iff`, `isUniquelyReconstructible_iff_multiset_unique`, `not_isUniquelyReconstructible_zero` |
| Section 3 (buckets, sub-weights, signatures, $P$) | [`AlgorithmDefs.lean`](Papers/arxiv_2310_16715/AlgorithmDefs.lean) | `weightWindow`, `colWeightBucket`, `posSubWeightVec`, `rowSignature`, `signatureCompatiblePerms`, `stepTwoPermCount`, `TerminatesAtStepOne`, `isUniquelyReconstructible_of_terminatesAtStepOne` |
| Section 3.1–3.2 (explicit two-step algorithm) | [`AlgorithmReconstruction.lean`](Papers/arxiv_2310_16715/AlgorithmReconstruction.lean) | `partOneReconstruct`, `partOneReconstruct_isSome_iff`, `colSymmGroupEquivPi`, `partTwoReconstruct`, `reconstructAll`, `reconstructAll_iff_isValidReconstruction` |
| Section 3.3 & Section 1 sharpness | [`Examples.lean`](Papers/arxiv_2310_16715/Examples.lean) | `partOneReconstruct_ex1`, `reconstructAll_ex1`, `partOneReconstruct_ex2`, `partTwoReconstruct_ex2`, `not_isUniquelyReconstructible_one` |
| Section 1 & 4 (Bernoulli model & column laws) | [`RandomMatrixMeasure.lean`](Papers/arxiv_2310_16715/RandomMatrixMeasure.lean) | `bernoulliMatrixMeasure`, `iIndepFun_colVec_bernoulliMatrixMeasure`, `hasLaw_colWeight_bernoulliMatrixMeasure`, `hasLaw_card_colWeightBucket_bernoulliMatrixMeasure` |
| Lemma `\label{chernoff}` & binomial tails | [`BinomialBounds.lean`](Papers/arxiv_2310_16715/BinomialBounds.lean) | `chernoffGamma`, `binomialPMF_ge_two_mul_chernoffGamma_div_sqrt`, `bernoulliMatrixMeasure_real_card_colWeightBucket_le`, `binomialLowerTailConst`, `binomial_real_lt_floor_ge` |
| Lemma `\label{binomial}` & central binomial | [`CentralBinomCantelli.lean`](Papers/arxiv_2310_16715/CentralBinomCantelli.lean) | `centralBinom_mul_inv_pow_le`, `integral_inv_sqrt_max_one_le_of_hasLaw_binomial`, `sum_binomialPMF_div_sqrt_max_one_le` |
| Single-bucket collision bound | [`SingleBucketCollision.lean`](Papers/arxiv_2310_16715/SingleBucketCollision.lean) | `card_collOnB_div_eq_sum_binomialPMF`, `card_collOnB_div_le` |
| Equation `\label{anp}` (signature collisions) | [`SignatureCollision.lean`](Papers/arxiv_2310_16715/SignatureCollision.lean) | `bernoulliMatrixMeasure_real_posSubWeightVec_eq_le`, `bernoulliMatrixMeasure_real_not_injective_posSubWeightVec_le` |
| Permutation graph & fixed-point bounds | [`PermutationOrbits.lean`](Papers/arxiv_2310_16715/PermutationOrbits.lean) | `uniformOn_ne_one_fixedPointCount_le_two_div_factorial`, `prob_permuteRowsCols_eq_prod_orbits`, `prob_permuteRowsCols_eq_cycle_prod`, `prob_permuteRowsCols_le_exp`, `thresh_line656_exponent_counterexample` |
| Lemma `\label{duplicate}` | [`DuplicateRowsCols.lean`](Papers/arxiv_2310_16715/DuplicateRowsCols.lean) | `measureReal_rowVec_eq_rowVec`, `measureReal_not_injective_rowVec_or_colVec_le_exp_sub`, `tendsto_measureReal_duplicate_rows_or_cols`, `tendsto_duplicate_line714_bound_half_atTop` |
| Lemma `\label{final}` & intermediate threshold | [`FirstMomentThreshold.lean`](Papers/arxiv_2310_16715/FirstMomentThreshold.lean) | `nontrivialStabilizerCount`, `firstMomentPermBound`, `tendsto_firstMomentPermBound`, `tendsto_factorial_sq_mul_integral_permBound`, `tendsto_isUniquelyReconstructible_of_le_upper` |
| Theorem `\label{alg}` & Theorem `\label{thresh}` | [`AlgorithmAnalysis.lean`](Papers/arxiv_2310_16715/AlgorithmAnalysis.lean) | `tendsto_prob_stepTwoPermCount_eq_one`, `tendsto_terminatesAtStepOne`, `tendsto_expected_stepTwoPermCount_atTop`, `not_tendsto_expected_stepTwoPermCount_one`, `tendsto_isUniquelyReconstructible_two_mul` |
| Concrete witnesses & formalization notes refutations | [`ThresholdWitnesses.lean`](Papers/arxiv_2310_16715/ThresholdWitnesses.lean) | `algThresholdProbSeq`, `algPartTwoProbSeq`, `threshProbSeq`, `exists_counterexample_expected_stepTwoPermCount`, `eventually_prob_all_posSubWeightVec_eq_gt_pow`, `exists_counterexample_thresh_line662` |
