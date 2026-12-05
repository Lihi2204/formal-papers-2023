# Formalization of `arXiv:2301.05354`

Lean 4 formalization of Xinpeng Li, Yue Liu, and Jiaquan Lu, *Maximum Likelihood Estimation for Maximal Distribution under Sublinear Expectation* (`arXiv:2301.05354v1`, 2023).

All results in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the two cited external results used in the paper: Peng's weak law of large numbers (Theorem 2.10, [P19]) and Denis–Hu–Peng's monotone continuity theorem for weakly compact credal sets (Theorem 31 of [DHP11]).

## Scope and Discrepancy Summary

All compiled definitions, remarks, propositions, theorems, and corollaries of `main.tex` are formalized. One repairable discrepancy was identified and resolved:

- **Theorem 4.1 (`main.tex:479-508`)**: Without independence or a support-attainment hypothesis on the joint sample capacity $\bar{V}$, the unrestricted claim that $(\min_i x_i, \max_i x_i)$ is the minimax MLE of $\bar{V}$ is false in general. We formalize all sound steps from Theorem 4.1's proof, a genuine-carrier counterexample (`Papers.arxiv_2301_05354.theorem_4_1_disproof`) with standing-hypothesis non-vacuity (`Papers.arxiv_2301_05354.theorem_4_1_standing_hypotheses_nonvacuous`), sharp necessary-and-sufficient repairs (`Papers.arxiv_2301_05354.theorem_4_1_iff_of_realizable`, `Papers.arxiv_2301_05354.theorem_4_1_repair_of_pos`, `Papers.arxiv_2301_05354.theorem_4_1_of_eq_one`), and the downstream Section 4 rolling-window variance application and Remark 4.2. See [Formalization Notes](#formalization-notes) for full details.
- **Remark 2.11 (Eq. (8), `main.tex:272-278`)**: The $O(1/n)$ convergence rate `Papers.arxiv_2301_05354.lln_convergence_rate_of_bdd` is formalized for bounded i.i.d. sequences so that $X_1^2$ and $d_{[\underline{\mu}, \overline{\mu}]}^2$ lie inside the Lipschitz-closed observable space $\mathcal{H}$ of Definition 2.1 without extending Definition 2.5 beyond $C_{\mathrm{Lip}}$.
- **Empirical / bibliographic notes**: Prose remarks citing external strong laws (Remark 2.11), Guo–Li's non-UI counterexample and open question (Remark 2.14), and financial $G$-VaR empirical studies (`main.tex:279, 326-328, 528`) carry no additional theorem obligations beyond the formalized mathematical statements.

## Module Structure

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2301_05354/Defs.lean` | Definitions 2.1, 2.2, 2.4, 2.5, 2.9; Remark 2.7; Eqs. (2)–(4); Section 3 setup | `SublinearExpSpace`, `sublinearDist`, `IdenticallyDistributed`, `IsIndependentVec`, `isLipFun_inner_slice`, `IsIndependentSeq`, `IsIIDSeq`, `IsMaximalVec`, `IsMaximal1D`, `IsUniformlyIntegrable`, `CredalRepresented`, `sampleCapacity`, `singleCapacity`, `maximalLikelihood`, `IsMinimaxMLE` |
| `Papers/arxiv_2301_05354/LawOfLargeNumbers.lean` | Remarks 2.3, 2.6, 2.8, 2.11 (Eq. (8)); Theorem 2.10 (Eqs. (6)–(7)) | `tendsto_integral_cdfApprox_eq_cdf`, `exists_same_cdfCapacity_ne_sublinearDist`, `IsIndependentFinSeq.prod_nonneg_eq`, `exists_asymmetric_independence_and_strictly_weaker_eqid2`, `lln_convergence_rate_of_bdd`, `law_of_large_numbers` |
| `Papers/arxiv_2301_05354/ProductSpace.lean` | Canonical i.i.d. product construction (used in Proposition 2.12) | `finProdExp`, `cylinderLipSubmodule`, `prodSublinearExp`, `exists_iid_seq_of_sublinearExpSpace`, `exists_indep_copy` |
| `Papers/arxiv_2301_05354/MaximalChar.lean` | Eq. (5) (`main.tex:257`), Proposition 2.12 (Eq. (9)), Corollary 2.13 | `IsMaximal1D.apply_continuous_of_bdd`, `IsIndependentSeq.isIndependentVec_block`, `IsIIDSeq.identicallyDistributedVec_shift`, `proposition_2_12`, `proposition_2_12_explicit`, `corollary_2_13`, `corollary_2_13_explicit` |
| `Papers/arxiv_2301_05354/IndependentMLE.lean` | Theorem 3.1, Remark 3.2, [DHP11] Thm. 31, Theorem 3.3 (Eq. (11)), Theorem 3.4 (Eqs. (10), (12)–(13)), Remark 3.5 | `maximal_dirac_rep`, `isCompact_diracProbMeasure_Icc`, `dhp_theorem_31`, `sampleCapacity_eq_prod_of_indep`, `singleCapacity_eq_dirac_max`, `sampleCapacity_eq_maximalLikelihood`, `isMinimaxMLE_maximalLikelihood`, `eq_sampleMin_sampleMax_of_isMinimaxMLE`, `thmle_parametric`, `maximal_iid_sampleMax_unbiased`, `maximal_iid_sampleMin_unbiased`, `sampleMax_isLargest_unbiased`, `sampleMin_isSmallest_unbiased` |
| `Papers/arxiv_2301_05354/GeneralMLE.lean` | Theorem 4.1 (Eq. (14)) bounds, disproof, non-vacuity, sharp repairs, rolling-window variance application, Remark 4.2 | `prod_lip_le_prod_max_of_maximal`, `sampleCapacity_le_prod_singleCapacity`, `sampleCapacity_le_maximalLikelihood`, `sampleMin_sampleMax_subset_of_sampleCapacity_pos`, `theorem_4_1_disproof`, `theorem_4_1_standing_hypotheses_nonvacuous`, `theorem_4_1_repair_of_pos`, `theorem_4_1_iff_of_realizable`, `theorem_4_1_of_eq_one`, `windowSampleVar_eq_sum_sq_sub`, `windowVarEst_isUnique_minimaxMLE`, `rollingWindow_not_independent` |
| `Papers/arxiv_2301_05354.lean` | Top-level entry point | Re-exports all six modules above |

## Source & Attribution

- **Title**: *Maximum Likelihood Estimation for Maximal Distribution under Sublinear Expectation*
- **Author(s)**: Xinpeng Li, Yue Liu, Jiaquan Lu
- **Copyright**: Copyright © 2023 Xinpeng Li, Yue Liu, Jiaquan Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.05354 (`arXiv:2301.05354v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Paper: Xinpeng Li, Yue Liu, and Jiaquan Lu, *Maximum Likelihood Estimation for Maximal Distribution under Sublinear Expectation*, `arXiv:2301.05354v1` (`main.tex`).

### 1. Theorem 4.1 (`main.tex:479-508`)

#### Claimed statement

Theorem 4.1 (`main.tex:479-484`) asserts that if $\{X_i\}_{i=1}^n$ is an identically distributed sequence of random variables with $X_1 \overset{d}{=} M_{[\underline{\mu}, \overline{\mu}]}$ (dropping the independence hypothesis of Theorem 3.4), then the maximum likelihood estimator of $(\underline{\mu}, \overline{\mu})$ solving the minimax problem (Eq. (10), `main.tex:351-353`) is still
$$
\hat{\underline{\mu}} = \min\{X_1, \dots, X_n\}, \qquad \hat{\overline{\mu}} = \max\{X_1, \dots, X_n\}
$$
(Eq. (14)).

#### Discrepancy

The proof (`main.tex:485-508`) validly establishes the upper bound
$$
\bar{V}(x_1, \dots, x_n; \underline{\mu}, \overline{\mu})
:= \hat{\mathbb{E}}[I_{\{X_1 = x_1, \dots, X_n = x_n\}}]
\le \prod_{i=1}^n \hat{\mathbb{E}}[I_{\{X_i = x_i\}}]
= V(x_1, \dots, x_n; \underline{\mu}, \overline{\mu})
$$
and deduces that whenever a sample $(x_1, \dots, x_n)$ has positive joint capacity $\bar{V}(x_1, \dots, x_n; \underline{\mu}, \overline{\mu}) > 0$, one must have $V(x_1, \dots, x_n; \underline{\mu}, \overline{\mu}) = 1$, i.e. $\underline{\mu} \le \min_i x_i \le \max_i x_i \le \overline{\mu}$.

However, without an independence hypothesis or an additional assumption guaranteeing that $\bar{V}$ attains its maximum at $(\min_i x_i, \max_i x_i)$, the strict inequality $\bar{V} < V$ can hold at $(\min_i x_i, \max_i x_i)$ even when $\bar{V} = 1$ at larger parameter intervals $[\underline{\mu}, \overline{\mu}]$. In that case, $(\min_i x_i, \max_i x_i)$ fails to maximize the joint likelihood $\bar{V}$ and is therefore not a minimax MLE for $\bar{V}$.

#### Counterexample

On the Polish space $\Omega = \mathbb{R} \times \mathbb{R}$ with coordinate variables $X_1(u,v) = u$ and $X_2(u,v) = v$, define for each $\underline{\mu} \le \overline{\mu}$ the compact support
$$
S(\underline{\mu}, \overline{\mu})
:= \left\{(u, v) \in [\underline{\mu}, \overline{\mu}]^2 : |u - v| \le \frac{\overline{\mu} - \underline{\mu}}{2}\right\}
$$
and the weakly compact credal set $\mathcal{P}(\underline{\mu}, \overline{\mu}) := \{\delta_{(u,v)} : (u, v) \in S(\underline{\mu}, \overline{\mu})\}$, giving the credally represented sublinear expectation $\hat{\mathbb{E}}_{\underline{\mu}, \overline{\mu}}[f] = \sup_{(u,v) \in S(\underline{\mu}, \overline{\mu})} f(u, v)$.

- Every standing hypothesis holds: each $(\mathbb{R}^2, C_{\mathrm{Lip}}(\mathbb{R}^2), \hat{\mathbb{E}}_{\underline{\mu}, \overline{\mu}})$ is a weakly compactly credally represented sublinear expectation space, both $X_1$ and $X_2$ are continuous and identically distributed with $X_1 \overset{d}{=} X_2 \overset{d}{=} M_{[\underline{\mu}, \overline{\mu}]}$ (using the diagonal $\{(t,t) : t \in [\underline{\mu}, \overline{\mu}]\} \subseteq S(\underline{\mu}, \overline{\mu})$), and $\bar{V}(x_1, x_2; \underline{\mu}, \overline{\mu})$ is monotone with respect to interval inclusion $[\underline{\mu}_1, \overline{\mu}_1] \subseteq [\underline{\mu}_2, \overline{\mu}_2]$.
- For the sample $x = (0, 1)$, we have $(0, 1) \in S(0, 2)$ so $\bar{V}(0, 1; 0, 2) = 1 > 0$ (the sample is realized).
- Yet $(0, 1) \notin S(0, 1)$ because $|0 - 1| = 1 > (1 - 0)/2$, so $\bar{V}(0, 1; 0, 1) = 0 < 1 = \bar{V}(0, 1; 0, 2)$. Thus $(\min x_i, \max x_i) = (0, 1)$ is not a maximizer of $\bar{V}$, hence not a minimax MLE.

#### Formalized disproof, non-vacuity, and sharp repair

All declarations live in `Papers/arxiv_2301_05354/GeneralMLE.lean` and are proved under standard Lean axioms:

- **Sound steps from Theorem 4.1's proof**:
  `Papers.arxiv_2301_05354.prod_lip_le_prod_max_of_maximal`,
  `Papers.arxiv_2301_05354.sampleCapacity_le_prod_singleCapacity`,
  `Papers.arxiv_2301_05354.sampleCapacity_le_maximalLikelihood`,
  `Papers.arxiv_2301_05354.maximalLikelihood_eq_one_of_sampleCapacity_pos`, and
  `Papers.arxiv_2301_05354.sampleMin_sampleMax_subset_of_sampleCapacity_pos`.
- **Disproof of unrestricted Theorem 4.1**:
  `Papers.arxiv_2301_05354.theorem_4_1_disproof`.
- **Non-vacuity of the Section 4 standing hypotheses**:
  `Papers.arxiv_2301_05354.theorem_4_1_standing_hypotheses_nonvacuous` (exhibiting both a strictly dependent maximal model and an i.i.d. maximal model with $\underline{\mu} < \overline{\mu}$).
- **Sharp repair**:
  - `Papers.arxiv_2301_05354.theorem_4_1_iff_of_realizable`: assuming the sample $x$ is realized at some $\underline{\mu} \le \overline{\mu}$, $(\min_i x_i, \max_i x_i)$ is a minimax MLE for $\bar{V}$ if and only if $\bar{V}$ attains its supremum over $\{\underline{\mu} \le \overline{\mu}\}$ at $(\min_i x_i, \max_i x_i)$.
  - `Papers.arxiv_2301_05354.theorem_4_1_repair_of_pos`: whenever $\bar{V}$ is positive and attains its supremum at $(\min_i x_i, \max_i x_i)$, this estimator is the **unique** minimax MLE.
  - `Papers.arxiv_2301_05354.theorem_4_1_of_eq_one`: in particular, whenever $\bar{V}(x_1, \dots, x_n; \min_i x_i, \max_i x_i) = 1$, $(\min_i x_i, \max_i x_i)$ is the unique minimax MLE (which also holds unconditionally for the surrogate product likelihood $V$ by `Papers.arxiv_2301_05354.isMinimaxMLE_maximalLikelihood` and `Papers.arxiv_2301_05354.eq_sampleMin_sampleMax_of_isMinimaxMLE`).
