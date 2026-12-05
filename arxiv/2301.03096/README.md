# Concentration Bounds for Sampling Without Replacement and Hoeffding Statistics

Lean 4 formalization (under standard Lean axioms) of Bartłomiej Polaczyk, *Concentration bounds for sampling without replacement and Hoeffding statistics*, `arXiv:2301.03096v1` (<https://arxiv.org/abs/2301.03096>).

## Formalization Notes

1. **Intermediate constant in the proof of Lemma 4.2 (`sampling.tex`, line 1133)**:
   - **Location**: Proof of Lemma 4.2 (lines 1131–1133 of `sampling.tex` in `arXiv:2301.03096v1`).
   - **Note**: In Eq. (4.3), the proof writes
     $$\sum_{i,j} (\hat{r}_{i\sigma_i} + \hat{r}_{j\sigma_j})^2 \le 2n \sum_i (\hat{r}_{i\sigma_i})^2.$$
     By $(a + b)^2 \le 2(a^2 + b^2)$ and summing over both indices $i, j \in \{1, \dots, n\}$, the sharp bound is $4n \sum_i (\hat{r}_{i\sigma_i})^2$; for $n = 3$, $R = \{I_3\} \subset [0, 1]^{3 \times 3}$, and $\sigma = \mathrm{id}$, we have $S(\mathrm{id}) = 3$ and $S(\tau_{ij}) = 1$ for all $i \ne j$, so
     $$\sum_{i,j=1}^3 \bigl(S(\mathrm{id}) - S(\tau_{ij})\bigr)_+^2 = 6 \cdot 2^2 = 24 > 18 = 2 \cdot 3 \cdot S(\mathrm{id}).$$
   - **Resolution in Lean**: `Papers.arxiv_2301_03096.exists_hoeffdingSup_swap_sq_sum_gt_two_mul` records the compiling $n = 3$ counterexample on `Fin 3 → Fin 3 → ℝ`. Using the sharp $4n$ bound (`sum_posPart_sq_hoeffdingSup_le_of_mem_Icc_zero_one`), `hoeffdingSup_tilt_cumulant_le_of_mem_Icc_zero_one` establishes $(1 - 4\lambda)\log \mathbb{E}e^{\lambda S} \le \lambda \mathbb{E}S$ for $\lambda \ge 0$ and `hoeffdingSup_log_mgf_le_of_mem_Icc_zero_one` proves $\log \mathbb{E}e^{\lambda S} \le 2\lambda \mathbb{E}S$ on $[0, 1/8]$. Evaluating at $\lambda = 1/8$ in Donsker–Varadhan duality preserves the exact constants $32$ and $128$ in Proposition 4.1 (`hoeffdingSup_bernstein`) and all downstream results (`Theorem 2.2`, `Proposition 2.5`, `Theorem 3.1`, `Proposition 3.5`).

## Source & Attribution

- **Title**: *Concentration bounds for sampling without replacement and Hoeffding statistics*
- **Author(s)**: Bartłomiej Polaczyk
- **Copyright**: Copyright © 2023 Bartłomiej Polaczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.03096 (`arXiv:2301.03096v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, intermediate lemmas, propositions, theorems, remarks, and examples from `sampling.tex` (`arXiv:2301.03096v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2301_03096`:

- **Modified log-Sobolev inequality for the interchange process (`Section 1.2`)**: discrete interchange generator $L$ and symmetric Dirichlet form $\mathcal{E}(f, g)$ on $\mathfrak{S}_n = \mathrm{Perm}(\mathrm{Fin}\,n)$ under the uniform probability measure $\pi_n$, the Gao–Quastel / Bobkov–Tetali modified log-Sobolev inequality $\frac{1}{n - 1}\mathrm{Ent}_{\pi_n}(f) \le \mathcal{E}(f, \log f)$ for $n \ge 2$ (developed in `PaperLib.Probability.LogSobolev.Interchange`), and its exponential-tilt specialization for $f = e^{\lambda g}$.
- **Suprema under sampling without replacement (`Section 2`, `Appendices A–B`)**: Hoeffding's convex-increasing comparison $\mathbb{E}\phi(Z) \le \mathbb{E}\phi(Z')$ (`Lemma 2.1`, `Appendix A`), Bernstein upper-tail inequality with constants $32$ and $128$ (`Proposition 2.5`), Ledoux's exponential MGF bound for $Z'$ (`Lemma 2.4`, `Appendix B`), Bennett-type upper-tail inequality for $Z$ with constants $C_1 = 36$ and $C_2 = 46$ (`Theorem 2.2`), and Rademacher symmetrization, contraction, and variance-proxy comparison (`Remark 2.3`).
- **Single Hoeffding statistics (`Section 3`)**: Bennett–Poisson upper-tail inequality for matrices with entries in $[0, 1]$ (`Theorem 3.3`), Bernstein upper-tail inequality (`Proposition 3.5`), centered Bennett upper-tail inequality for matrices with entries in $[-1, 1]$ and zero total sum (`Theorem 3.1`), and the double-centering decomposition (`Remark 3.2`).
- **Suprema of Hoeffding statistics (`Section 4`)**: positive cumulant-generating bound (`Lemma 4.2`) and Bernstein upper-tail concentration inequality (`Proposition 4.1`) for $S = \sup_{r \in R} \sum_{k=1}^n r_{k, \sigma_k}$.
- **Herbst exponential-entropy variants (`Appendix C`)**: differential-inequality-to-Laplace-transform and tail bounds for Poisson-type (`Proposition C.1`), global Bernstein-type (`Proposition C.2`), and local Bernstein-type (`Proposition C.3`) entropy inequalities.
- **Non-symmetric separation example (`Appendix D`)**: explicit family $\mathcal{X} \subset [-1, 1]^n$ showing that the variance proxy $\Sigma^2$ can be asymptotically smaller than the Rademacher proxy $v$ when $\mathcal{X}$ is not symmetric.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| **Section 1.2** (Eq. (1.1), lines 93–145) & **Section 2** (lines 179–187) | `Papers.arxiv_2301_03096.InterchangeMLS` | `interchangeGenerator`, `interchangeDirichletForm`, `interchangeDirichletForm_eq_posPart_of_antitone`, `inv_sub_one_mul_entropy_le_interchangeDirichletForm`, `entropy_exp_le_interchange_posPart` |
| **Section 2** (Eq. (2.1), Lemma 2.1, Proposition 2.5) & **Appendix A** (Proof of Lemma 2.1) | `Papers.arxiv_2301_03096.SamplingSuprema` | `worSup`, `wrSup`, `worSupSq`, `wrSupSq`, `hoeffding_convex_increasing_worSup_le_wrSup`, `integral_worSup_le_integral_wrSup`, `integral_worSupSq_le_integral_wrSupSq`, `worSup_bernstein` |
| **Section 2** (Theorem 2.2, Lemma 2.4) & **Appendix B** (Proof of Lemma 2.4) | `Papers.arxiv_2301_03096.SamplingBennett` | `wrSup_log_mgf_le_of_mem_Icc_zero_one`, `worSup_bennett` |
| **Section 2, Remark 2.3** (lines 245–298) | `Papers.arxiv_2301_03096.RademacherComparison` | `rademacherSup`, `coordVariance`, `rademacherCube`, `integral_wrSupSq_le_variance_add_eight_rademacherSup`, `integral_rademacherSup_le_two_integral_wrSup_of_symm`, `integral_wrSupSq_le_eight_tbk_proxy_of_symm` |
| **Section 3** (Theorem 3.1, Remark 3.2, Theorem 3.3, Proposition 3.5) | `Papers.arxiv_2301_03096.SingleHoeffding` | `hoeffdingStat`, `hoeffdingStatSq`, `hoeffdingStat_bennett`, `hoeffdingStat_bennett_nonneg`, `hoeffdingStat_bernstein`, `doubleCenterMatrix`, `hoeffdingStat_centered_bennett`, `hoeffdingStat_centered_bennett_of_mem_Icc_zero_one` |
| **Section 4** (Proposition 4.1, Lemma 4.2) | `Papers.arxiv_2301_03096.SupremumHoeffding` | `hoeffdingSup`, `hoeffdingSupSq`, `hoeffdingSup_tilt_cumulant_le_of_mem_Icc_zero_one`, `hoeffdingSup_log_mgf_le_of_mem_Icc_zero_one`, `hoeffdingSup_bernstein`, `exists_hoeffdingSup_swap_sq_sum_gt_two_mul` |
| **Appendix C** (Propositions C.1, C.2, C.3) | `Papers.arxiv_2301_03096.Herbst` | `herbst_poisson_cgf_le_of_entropy`, `herbst_poisson_tail_gt_of_entropy`, `herbst_bernstein_laplace_of_entropy`, `herbst_bernstein_pos_and_tail_of_entropy`, `herbst_bernstein2_of_entropy`, `exists_herbst_bernstein_witness` |
| **Appendix D** (lines 1822–2009) & **Remark 3.2** (lines 745–798) | `Papers.arxiv_2301_03096.NonSymmetricExample` | `nonSymmExampleSet`, `worSup_nonSymmExampleSet`, `worSupSq_nonSymmExampleSet`, `wrSup_nonSymmExampleSet_of_distinct_le`, `wrSupSq_nonSymmExampleSet_le`, `wrDistinctCount_tail_le_exp`, `integral_wrSup_sub_integral_worSup_nonSymmExampleSet_ge`, `worSup_nonSymmExampleSet_bennett`, `witnessMat4`, `remark32CounterexampleMat` |
| Umbrella module | `Papers.arxiv_2301_03096` (`Papers/arxiv_2301_03096.lean`) | Re-exports all eight formalization modules |
