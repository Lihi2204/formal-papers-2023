# On Cayley Algorithm for Double Partition (`arXiv:2310.00538`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Boris Y. Rubinstein, *On Cayley algorithm for double partition* (`arXiv:2310.00538`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Extraneous Inner Summation in Shifted Target Vector Formulas (Appendix A)

- **Source location**: `main.tex` (`arXiv:2310.00538`), Appendix A, equations  (line 1919),  (line 1930),  (line 1940), and  (line 1974).
- **Note**: In each of these four equations, the right-hand side defining an individual binary-indexed shifted target vector $\mathbf{s}^{m-1}_{ij}(t)$ or $\mathbf{s}^{m+1-r}_{\mathbf{i}(r)}(t)$ prints an outer summation over all binary indices $\sum_{i,j=0}^1$ or $\sum_{\mathbf{i}(r)=\mathbf{0}}^{\mathbf{1}}$ inside the shift term—for instance,
  $$\mathbf{s}^{m-1}_{ij}(t) = \mathbf{s}^{m-1}(t) - \beta_1 \sum_{i,j=0}^1 \bigl(i\,\mathbf{c}^{m-1}_m + j\,\mathbf{c}^{m-1}_{m-1}\bigr).$$
  As confirmed by the explicit four-case list immediately preceding  (lines 1904–1910, where $\mathbf{s}^{m-1}_{00} = \mathbf{s}^{m-1}$ and $\mathbf{s}^{m-1}_{11} = \mathbf{s}^{m-1} - \beta_1(\mathbf{c}^{m-1}_m + \mathbf{c}^{m-1}_{m-1})$) and the eight worked vectors in Appendix B (lines 2103–2115), the summation over $\mathbf{i}(r)$ belongs only to the outer partition sum, not to the individual shifted target vector $\mathbf{s}^{m+1-r}_{\mathbf{i}(r)}(t)$.
- **Counterexample & Repaired Formalization**:
  - `Papers.arxiv_2310_00538.errata_qCayley08_counterexample` (`Papers/arxiv_2310_00538/WorkedExample.lean`) demonstrates on the paper's worked generator matrix `exampleZeroColMatrix` that including the outer binary sum inside the shift at $j_x = 0, j_y = 0, t = 0$ produces $(-48, -48)^T$ instead of $\mathbf{s}^2_{000}(0) = (0, 0)^T$.
  - `Papers.arxiv_2310_00538.binaryShiftVec`, `Papers.arxiv_2310_00538.binaryShiftTarget`, `Papers.arxiv_2310_00538.expansionCoeff_eq_alternating_doublePartition` (`Papers/arxiv_2310_00538/CoefficientsGen.lean`), and `Papers.arxiv_2310_00538.binaryShiftTarget_exampleZeroColMatrix_all` (`Papers/arxiv_2310_00538/WorkedExample.lean`) formalize the intended unsummed individual target vectors and prove the resulting alternating double-partition expansion.

## Source & Attribution

- **Title**: *On Cayley algorithm for double partition*
- **Author(s)**: Boris Y. Rubinstein
- **Copyright**: Copyright © 2023 Boris Y. Rubinstein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.00538 (`arXiv:2310.00538v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, generating-series identities, partial-fraction decompositions, column-reduction theorems, zero-column and collinear-column specializations, higher-dimensional expansion-coefficient reductions, and worked examples from the compiled manuscript (`main.tex`, `arXiv:2310.00538`):

1. **Scalar, signed scalar, vector, and double partition functions** (`Defs.lean`, `GeneratingSeries.lean`):
   - Scalar restricted partition function $W(s, \mathbf{d})$ (`scalarPartition`) on `Nat.linearDenumerant` and its reflection extension $W(s, \mathbf{d}) = (-1)^K W(s + \sum_{d_i < 0} d_i, |\mathbf{d}|)$ (`signedScalarPartition`, `signedScalarPartition_reflection`) for nonzero integer generators.
   - Vector and double partition functions $W(\mathbf{s}, \mathbf{D})$ (`vectorPartition`, `doublePartition`) counting nonnegative integer solutions to $\mathbf{D}\mathbf{x} = \mathbf{s}$, together with coefficient extraction from formal generating series in `LaurentSeries ℤ` (`coeff_signedScalarGF`, `coeff_scalarGF`) and `PowerSeries (LaurentSeries ℤ)` (`coeff_doublePartitionGF`).
2. **General and compact Cayley double partition reductions** (`PartialFraction.lean`, `CayleyReduction.lean`):
   - Polynomial partial fraction decomposition over `LaurentSeries ℤ` (`cayley_partial_fraction`, `doublePartitionGF_eq_sum_cayleyTermPS`) without coprimality or positivity restrictions on first-row entries $b_i$.
   - **General Double Partition Reduction Theorem** (`doublePartition_eq_sum_generalTerm`): $W(\mathbf{s}, \mathbf{D}) = \sum_{i=1}^m \bar{W}^2_i(\mathbf{s})$ for any $2 \times m$ matrix with pairwise noncollinear columns and $\beta_i > 0$.
   - **Compact Cayley Reduction Theorem** (`generalTerm_eq_cayleyTerm_of_coprime`, `doublePartition_eq_sum_cayleyTerm`): collapse of $\bar{W}^2_i(\mathbf{s})$ to the single classical Cayley term $W^2_i(\mathbf{s}) = W(r\beta_i - b_i\rho, \mathbf{d}_i)$ when $\gcd(b_i, \beta_i) = 1$ and $\beta_i < \rho + 2$, as well as mixed reductions (`doublePartition_eq_mixed_sum`) and row-exchange duality $W(\mathbf{s}, \mathbf{D}) = \sum_{i=1}^m W(-L_i, -\mathbf{d}_i)$ (`doublePartition_eq_sum_cayleyTerm_swap`).
3. **Collinear columns and zero columns** (`ZeroColumns.lean`, `CayleyReduction.lean`):
   - Convolution reduction for $n$ collinear columns $\mathbf{c}_i = u_i \mathbf{c}$ (`doublePartition_collinear_conv`, `doublePartition_collinear_conv_min`) and specialization to multiple columns with $b_i = 0, \beta_i > 0$ (`doublePartition_mult_zero_cols`).
   - Elimination of columns with $b_i > 0, \beta_i = 0$ (`cayleyTerm_of_beta_zero_eq_reflection`, `cayleyTerm_eq_zero_of_beta_zero`, `doublePartition_drop_beta_zero_col`), collapse for $b_i = 0, \beta_i = 1$ (`generalTerm_of_b_zero_beta_one`), divisibility-filtered superposition for $b_i = 0, \beta_i > 1$ (`generalTerm_of_b_zero`, `generalTerm_of_b_zero_filter_dvd`), and the difference formula $\bar{W}^2_{i_0}(\mathbf{s}) = \sum_{j \ne i_0} [W(-L_j, -\mathbf{d}_j) - W(L_j, \mathbf{d}_j)]$ (`generalTerm_eq_sum_diff_of_b_zero`).
4. **Expansion coefficients and worked example** (`CoefficientsGen.lean`, `WorkedExample.lean`):
   - Slack-variable lifting of $a_{i, j_x, j_y}$ to an $(m+1) \times 2(m-1)$ vector partition (`expansionCoeff_eq_sum_vectorPartition`) and iterative elimination of the $m - 1$ slack rows into an alternating sum of $2^{m-1}$ double partitions (`vectorPartition_partialElim_step`, `vectorPartition_partialElim_eq_sum`, `expansionCoeff_eq_alternating_doublePartition`).
   - Full verification of the $2 \times 4$ zero-column example (`doublePartition_exampleZeroColMatrix`), its $4 \times 16$ table of expansion coefficients (`expansionCoeff_exampleZeroColMatrix_table`), and all $8$ binary-shifted target vectors (`binaryShiftTarget_exampleZeroColMatrix_all`).

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (–) | `Papers/arxiv_2310_00538/Defs.lean`, `GeneratingSeries.lean` | `scalarPartition`, `signedScalarPartition`, `signedScalarPartition_reflection`, `vectorPartition`, `doublePartition`, `coeff_signedScalarGF`, `coeff_doublePartitionGF` |
| Section 2 (–) | `Papers/arxiv_2310_00538/Defs.lean`, `CayleyReduction.lean` | `cayleyTarget`, `cayleyGenVec`, `cayleyTerm`, `IsCayleyApplicable`, `generalTerm_eq_cayleyTerm_of_coprime`, `doublePartition_eq_sum_cayleyTerm`, `doublePartition_eq_sum_cayleyTerm_swap` |
| Section 3.1–3.4 (–) | `Papers/arxiv_2310_00538/PartialFraction.lean`, `CayleyReduction.lean` | `expansionCoeff`, `generalTerm`, `cayley_partial_fraction`, `doublePartitionGF_eq_sum_cayleyTermPS`, `doublePartition_eq_sum_generalTerm`, `doublePartition_eq_mixed_sum` |
| Section 3.5 | `Papers/arxiv_2310_00538/ZeroColumns.lean` | `tailColMatrix`, `doublePartition_collinear_conv`, `doublePartition_collinear_conv_min` |
| Section 4 (–) | `Papers/arxiv_2310_00538/ZeroColumns.lean`, `CayleyReduction.lean` | `cayleyTerm_eq_zero_of_beta_zero`, `doublePartition_drop_beta_zero_col`, `generalTerm_of_b_zero_beta_one`, `generalTerm_of_b_zero`, `generalTerm_of_b_zero_filter_dvd`, `doublePartition_mult_zero_cols`, `generalTerm_eq_sum_diff_of_b_zero` |
| Appendix A | `Papers/arxiv_2310_00538/CoefficientsGen.lean` | `expansionCoeff_eq_sum_boxSols`, `liftedCoeffMatrix`, `expansionCoeff_eq_sum_vectorPartition`, `vectorPartition_partialElim_step`, `vectorPartition_partialElim_eq_sum`, `expansionCoeff_eq_alternating_doublePartition` |
| Appendix B | `Papers/arxiv_2310_00538/WorkedExample.lean` | `exampleZeroColMatrix`, `doublePartition_exampleZeroColMatrix`, `expansionCoeff_exampleZeroColMatrix_table`, `binaryShiftTarget_exampleZeroColMatrix_all`, `errata_qCayley08_counterexample` |
