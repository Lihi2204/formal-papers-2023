# One-Bit Quadratic Compressed Sensing (`arXiv:2303.09594v1`)

Lean 4 formalization of Arian Eamaz, Farhang Yeganegi, Deanna Needell, and Mojtaba Soltanalian,
*One-Bit Quadratic Compressed Sensing: From Sample Abundance to Linear Feasibility*
(`ISIT2023_version.tex`, `arXiv:2303.09594v1`).

## Source & Attribution

- **Title**: *One-Bit Quadratic Compressed Sensing: From Sample Abundance to Linear Feasibility*
- **Author(s)**: Arian Eamaz, Farhang Yeganegi, Deanna Needell, Mojtaba Soltanalian
- **Copyright**: Copyright © 2023 Arian Eamaz, Farhang Yeganegi, Deanna Needell, Mojtaba Soltanalian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.09594 (`arXiv:2303.09594v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, and theorems in `Papers.arxiv_2303_09594` are proved with zero
  `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using
  canonical shared types and theorems from `Mathlib`, `TauCeti`, and `PaperLib` (`Matrix.vecRow`,
  `Matrix.posPartVec`, `Real.sign`, `TauCeti.Probability.stdGaussianMatrix`,
  `Analysis.stdGaussianPiMeasure`, `Matrix.pinv`, `Matrix.weightedMinNormSol`,
  `Matrix.minSingularValue`, `LinearProgramming.hoffmanConstant`, `GameTheory.hilbertProjection`,
  `MeasureTheory.IsBandLimited.eq_tsum_shannon`).
- Four mathematical discrepancies in Section IV of `arXiv:2303.09594v1` (eq. (17),
  eqs. (26)–(28), eq. (30), and eqs. (34)–(35)) have
  explicit verified counterexamples and sharp repaired theorems in
  `Papers.arxiv_2303_09594.Errata` and `Papers.arxiv_2303_09594.Convergence`; see
  [Formalization Notes](#formalization-notes) for full details and minor typographical index notes
  (eq. (10), eq. (18), eq. (23), eq. (26)).
- Section V (`Numerical Results`: Monte Carlo experiments in Figures 1–3 and Table I) and Section VI
  (`Conclusion`) are empirical/prose sections carrying no further theorem obligations beyond the
  NMSE definition (eq. (36)) and principal-eigenvector recovery identity formalized in
  `Convergence.lean`.

## Module Overview

All project declarations reside in `namespace Papers.arxiv_2303_09594` and are re-exported by
`Papers/arxiv_2303_09594.lean`:

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| `QCSModel.lean` | Sections II & III (eqs. (1)–(4), (5), (6)–(13)) | `trace_mul_eq_dotProduct_vecRow`, `outerSelf`, `qcs_lifting_identity`, `l0Norm`, `outerSelf_row_sparsity`, `rowL21Norm_outerSelf`, `qcsRankOneFeasibleSet`, `qcsSdpFeasibleSet`, `whittaker_shannon_sampling`, `oneBitFeasible_iff_diag_mulVec`, `stackedSignDiag`, `sensingMatrix`, `oneBitQcsMatrix`, `oneBitQcsPolyhedron`, `mem_oneBitQcsPolyhedron_iff`, `convex_oneBitQcsPolyhedron`, `mem_oneBitQcsPolyhedron_of_quantized`, `oneBitQcsPolyhedron_anti_experiments` |
| `BlockSKM.lean` | Sections IV-A & IV-B (eqs. (14)–(16), (18), Steps 1–6) | `mulVec_le_iff_posPartVec_eq_zero`, `le_mulVec_iff_posPartVec_neg_eq_zero`, `skmMixedBeta`, `skmSingleStep`, `skmSingleStep_one_eq_kaczmarzStep`, `dotProduct_skmSingleStep_sub_self_le`, `motzkinMaxResidual`, `stackedBlocks`, `blockFrobSq`, `blockSelectProb`, `sum_blockSelectProb_eq_one`, `sortedRowPerm`, `selectTopRows`, `rightPinv`, `isUnit_mul_transpose_of_row_injective`, `not_isUnit_mul_transpose_of_lt`, `rightPinv_eq_pinv_of_vecMul_injective`, `rightPinv_mulVec_eq_weightedMinNormSol`, `blockSkmSubStep`, `blockSkmSubStep_one_eq_blockKaczmarzStep`, `blockSkmSubStep_feasible_of_violated`, `blockSkmSubStep_sub_self_dotProduct_eq` |
| `GaussianMaximum.lean` | Section IV-C Gaussian bounds (eqs. (22), (26)–(32)) | `integrable_entry_stdGaussianMatrix`, `integral_entry_stdGaussianMatrix`, `integral_entry_sq_stdGaussianMatrix`, `integral_entry_mul_entry_stdGaussianMatrix`, `integral_sketched_fixed_row_norm_sq`, `integral_sketched_random_row_norm_sq_le`, `measure_sketched_col_dot_eq_zero`, `tail_sup'_stdGaussianMatrix_row`, `exists_const_le_integral_sup_stdGaussianVec`, `exists_const_le_integral_sketched_linfty`, `exists_const_le_integral_sketched_abs_linfty` |
| `Convergence.lean` | Sections IV-B, IV-C & V (eqs. (18), (19)–(35), (36)) | `oneBitQcsBlock`, `oneBitQcsMatrix_eq_stacked`, `oneBitQcs_neg_polyhedron_iff`, `nmseMatrix`, `nmseVector`, `eigenvec_outerSelf`, `coordSketchMatrix_transpose_mul`, `gaussianSketchMatrix_transpose_mul`, `detMotzkinIndex`, `measurable_detMotzkinIndex`, `sketchProjectStep_sub_self_le`, `distSetSq`, `integral_distSetSq_le`, `sketchedMotzkinStep`, `sketchedMotzkinStep_sub_self_dotProduct_eq_of_eq`, `sketchedMotzkinStep_sub_self_dotProduct_le`, `integral_div_ge_sq_integral_div_integral`, `st100_linfty_eq`, `minSingularValue_sq_mul_dotProduct_le`, `gaussianContractionFactor`, `gaussianContractionFactor_nonneg`, `gaussianContractionFactor_lt_one`, `gaussianSketchStep_expected_contraction`, `gaussianSketchIterates`, `gaussianSketchIterates_contraction` |
| `Errata.lean` | Section IV discrepancies & repairs | `rkStep`, `frobRowProb`, `rk_equality_expected_contraction`, `rk_equality_iterates_contraction`, `skm_inequality_hoffman_contraction`, `rk_inequality_hoffman_iterates_contraction`, `counterexample_eq150_skm_inequality`, `counterexample_st12_motzkin_row_norm_sq`, `negA_linfty_reversal`, `counterexample_negA_linfty_reversal`, `counterexample_st16_st17_negative_factor` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2303_09594
lake exe axioms --module Papers.arxiv_2303_09594
```

## Formalization Notes

This section records mathematical discrepancies between the compiled source preprint
`ISIT2023_version.tex` (`arXiv:2303.09594v1`, Arian Eamaz, Farhang
Yeganegi, Deanna Needell, and Mojtaba Soltanalian, *One-Bit Quadratic Compressed Sensing: From
Sample Abundance to Linear Feasibility*) and the formalization in `Papers.arxiv_2303_09594`,
together with explicit counterexamples and repaired statements proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. SKM Contraction Bound for General Linear Inequalities (Eq. (17))

- **Source location**: Section IV-A, eq. (17) (`ISIT2023_version.tex:279–283`, `arXiv:2303.09594v1`).
- **Source statement**: For a linear feasibility system $\mathbf{B}\mathbf{x} \preceq \mathbf{b}$
  with scaled condition number $\kappa(\mathbf{B}) = \|\mathbf{B}\|_{\mathrm{F}} \|\mathbf{B}^\dagger\|_2$
  and optimal solution $\mathbf{x}_\star$, the paper states
  $$\mathbb{E}\left\{\|\mathbf{x}_i - \mathbf{x}_\star\|_2^2\right\} \le \left(1 - \frac{2\lambda_i - \lambda_i^2}{\kappa^2(\mathbf{B})}\right)^i \|\mathbf{x}_0 - \mathbf{x}_\star\|_2^2.$$
- **Discrepancy**: Substituting the Moore–Penrose pseudoinverse norm $\|\mathbf{B}^\dagger\|_2$ in
  place of a Hoffman error-bound constant does not hold for general linear inequality systems
  $\mathbf{B}\mathbf{x} \le \mathbf{b}$, even when $\mathbf{B}$ has full column rank, $\lambda = 1$,
  and $\mathbf{x}_\star$ is the exact Euclidean projection of $\mathbf{x}_0$ onto the feasible
  polyhedron.
- **Lean counterexample**: `Papers.arxiv_2303_09594.counterexample_eq150_skm_inequality`
  (`Papers/arxiv_2303_09594/Errata.lean`) constructs the $4 \times 2$ full-column-rank matrix
  $$\mathbf{B} = \begin{bmatrix} 1 & 0 \\ -1 & 1/10 \\ -1 & 0 \\ 0 & 1 \end{bmatrix}, \qquad
  \mathbf{b} = \begin{bmatrix} 0 \\ 0 \\ 0 \\ 1 \end{bmatrix}, \qquad
  \mathbf{x}_0 = \begin{bmatrix} 0 \\ 1 \end{bmatrix}, \qquad
  \mathbf{x}_\star = \begin{bmatrix} 0 \\ 0 \end{bmatrix},$$
  proving $\mathbf{x}_\star$ is the Euclidean projection of $\mathbf{x}_0$ onto
  $\{\mathbf{z} \mid \mathbf{B}\mathbf{z} \le \mathbf{b}\}$, $\|\mathbf{B}\|_{\mathrm{F}}^2 = 401/100$,
  $0 < \|\mathbf{B}^\dagger\|_2 \le 1$, and $(1 - 1/\kappa(\mathbf{B})^2)\|\mathbf{x}_0 - \mathbf{x}_\star\|_2^2 \le 301/401$,
  whereas every single-row SKM step (for any sampled subset and Motzkin choice $j^\star$) yields
  squared error at least $100/101 > 301/401$.
- **Repairs formalized**:
  1. For consistent linear **equality** systems $\mathbf{B}\mathbf{x}_\star = \mathbf{b}$ with
     full column rank and $0 \le \lambda \le 2$, the exact $\|\mathbf{B}^\dagger\|_2$ rate holds:
     `Papers.arxiv_2303_09594.rk_equality_expected_contraction` and
     `Papers.arxiv_2303_09594.rk_equality_iterates_contraction`.
  2. For general consistent linear **inequality** systems $\mathbf{B}\mathbf{x} \le \mathbf{b}$
     ($\mathbf{B} \neq 0$), replacing $\|\mathbf{B}^\dagger\|_2$ with the Hoffman constant yields
     the valid contraction bound:
     `Papers.arxiv_2303_09594.skm_inequality_hoffman_contraction` and
     `Papers.arxiv_2303_09594.rk_inequality_hoffman_iterates_contraction`.

---

### 2. Expected Squared Norm of the Motzkin-Selected Sketched Row (Eqs. (26)–(28))

- **Source location**: Section IV-C, eqs. (26)–(28) (`ISIT2023_version.tex:366–386`, `arXiv:2303.09594v1`).
- **Source statement**: Treating the Motzkin-selected row index $j^\star_i = j^\star(\mathbf{G})$
  as fixed inside the expectation over the $k' \times k'$ standard Gaussian matrix $\mathbf{G}$,
  eqs. (26)–(28) assert
  $$\mathbb{E}_{\mathbf{S}}\left\{\|(\mathbf{S}^\top\mathbf{B})_{j^\star_i}\|_2^2\right\}
  = \|\hat{\mathbf{B}}\|_{\mathrm{F}}^2.$$
- **Discrepancy**: Because $j^\star_i$ depends on $\mathbf{G}$, the row entries
  $(\mathbf{G}^\top\hat{\mathbf{B}})_{j^\star(\mathbf{G})}$ are correlated with the selection
  rule and $\mathbb{E}_{\mathbf{G}}[\|(\mathbf{G}^\top\hat{\mathbf{B}})_{j^\star(\mathbf{G})}\|_2^2]$
  strictly exceeds $\|\hat{\mathbf{B}}\|_{\mathrm{F}}^2$ in general (growing with $\log k'$).
- **Lean counterexample**: `Papers.arxiv_2303_09594.counterexample_st12_motzkin_row_norm_sq`
  (`Papers/arxiv_2303_09594/Errata.lean`) proves for $k' = 150$, $n = 1$,
  $\hat{\mathbf{B}} = \mathbf{e}_0$ ($\|\hat{\mathbf{B}}\|_{\mathrm{F}}^2 = 1$), and
  $\mathbf{x} = [1]$ that
  $$\mathbb{E}_{\mathbf{G}}\left[\|(\mathbf{G}^\top\hat{\mathbf{B}})_{j^\star(\mathbf{G})}\|_2^2\right] \ge \frac{8}{3} > 1 = \|\hat{\mathbf{B}}\|_{\mathrm{F}}^2$$
  both for the canonical selector `detMotzkinIndex` and for every measurable Motzkin selector.
- **Repair formalized**:
  - For any fixed deterministic row $j$, the expectation equals $\|\hat{\mathbf{B}}\|_{\mathrm{F}}^2$
    (`Papers.arxiv_2303_09594.integral_sketched_fixed_row_norm_sq`).
  - For any measurable data-dependent row index $j^\star(\mathbf{G})$, the sharp upper bound
    $\mathbb{E}_{\mathbf{G}}[\|(\mathbf{G}^\top\hat{\mathbf{B}})_{j^\star(\mathbf{G})}\|_2^2] \le k' \|\hat{\mathbf{B}}\|_{\mathrm{F}}^2$
    holds (`Papers.arxiv_2303_09594.integral_sketched_random_row_norm_sq_le`), which introduces a
    factor of $1/k'$ into the denominator of the repaired contraction rate.

---

### 3. Direction of the Sketched $\ell_\infty$ Residual Inequality (Eq. (30))

- **Source location**: Section IV-C, eq. (30) (`ISIT2023_version.tex:394–398`, `arXiv:2303.09594v1`).
- **Source statement**: From $\mathbf{S}^\top\mathbf{B}\mathbf{x}_\star \preceq \mathbf{S}^\top\mathbf{b}$
  and $\mathbf{S}^\top\mathbf{B}\mathbf{x}_i \succeq \mathbf{S}^\top\mathbf{b}$, the paper infers
  $$\|\mathbf{S}^\top\mathbf{B}\mathbf{x}_i - \mathbf{S}^\top\mathbf{b}\|_\infty \ge \|\mathbf{S}^\top\mathbf{B}\mathbf{x}_i - \mathbf{S}^\top\mathbf{B}\mathbf{x}_\star\|_\infty.$$
- **Discrepancy**: Componentwise, $\mathbf{S}^\top\mathbf{B}\mathbf{x}_\star \le \mathbf{S}^\top\mathbf{b} \le \mathbf{S}^\top\mathbf{B}\mathbf{x}_i$
  gives $0 \le (\mathbf{S}^\top\mathbf{B}\mathbf{x}_i - \mathbf{S}^\top\mathbf{b})_t \le (\mathbf{S}^\top\mathbf{B}\mathbf{x}_i - \mathbf{S}^\top\mathbf{B}\mathbf{x}_\star)_t$,
  so the $\ell_\infty$ inequality holds in the **reverse** direction.
- **Lean proof and counterexample**:
  - `Papers.arxiv_2303_09594.negA_linfty_reversal` proves that
    $\|\mathbf{S}^\top\mathbf{B}\mathbf{x}_i - \mathbf{S}^\top\mathbf{b}\|_\infty \le \|\mathbf{S}^\top\mathbf{B}(\mathbf{x}_i - \mathbf{x}_\star)\|_\infty$
    always follows from the stated hypotheses.
  - `Papers.arxiv_2303_09594.counterexample_negA_linfty_reversal` gives a strict $2 \times 2$
    example ($\mathbf{S} = \mathbf{B} = \mathbf{I}_2$, $\mathbf{b} = [1, 1]^\top$,
    $\mathbf{x} = [2, 2]^\top$, $\mathbf{x}_\star = [0, 0]^\top$) where the LHS equals $1$ and the
    RHS equals $2$.
- **Repair formalized**: In `Papers.arxiv_2303_09594.gaussianSketchStep_expected_contraction`
  (`Papers/arxiv_2303_09594/Convergence.lean`), rather than passing through the reversed inequality
  eq. (30), the proof compares the Motzkin positive residual directly with
  $\max_t ((\mathbf{G}^\top\hat{\mathbf{B}})(\mathbf{x}_i - \mathbf{x}_\star))_t$ under the
  active block equality $\hat{\mathbf{B}}\mathbf{x}_\star = \hat{\mathbf{b}}$.

---

### 4. Contraction Factor Normalization and Positivity (Eqs. (34)–(35))

- **Source location**: Section IV-C, eqs. (34)–(35) (`ISIT2023_version.tex:422–434`, `arXiv:2303.09594v1`).
- **Source statement**: Without carrying $1/k'$ from Item 2 or squaring/normalizing $c > 0$,
  eqs. (34)–(35) write the per-step contraction factor as
  $$1 - \frac{c\,\sigma_{\min}^2(\hat{\mathbf{B}})\log k'}{\|\hat{\mathbf{B}}\|_{\mathrm{F}}^2}$$
  (and write $\mathbf{x}_{i+1}$ on the left-hand side of eq. (35)).
- **Discrepancy**: For any fixed positive constant $c > 0$, choosing a sufficiently large block size
  $k' \ge \lceil e^{2/c}\rceil + 2$ with a single nonzero unit row gives
  $\sigma_{\min}(\hat{\mathbf{B}}) = \|\hat{\mathbf{B}}\|_{\mathrm{F}} = 1$, making
  $1 - c\,\sigma_{\min}^2(\hat{\mathbf{B}})\log k' / \|\hat{\mathbf{B}}\|_{\mathrm{F}}^2 \le -1 < 0$.
  For odd $K$ (including $K = 1$), raising this negative factor to the $K$-th power makes the RHS
  strictly negative whenever $\mathbf{x}_0 \neq \mathbf{x}_\star$, contradicting
  $\mathbb{E}[\|\mathbf{x}_K - \mathbf{x}_\star\|_2^2] \ge 0$.
- **Lean counterexample**: `Papers.arxiv_2303_09594.counterexample_st16_st17_negative_factor`
  (`Papers/arxiv_2303_09594/Errata.lean`).
- **Repair formalized**: Defining `gaussianContractionFactor Bhat lam c` with factor
  $$\rho = 1 - \frac{\lambda(2 - \lambda)c^2\,\sigma_{\min}^2(\hat{\mathbf{B}})\log k'}{k'\,\|\hat{\mathbf{B}}\|_{\mathrm{F}}^2}$$
  for $c \in (0, 1]$ and $0 \le \lambda \le 2$ guarantees $0 \le \rho \le 1$
  (`gaussianContractionFactor_nonneg`, `gaussianContractionFactor_le_one`) and establishes the
  repaired single-step and $K$-step geometric contraction theorems
  `Papers.arxiv_2303_09594.gaussianSketchStep_expected_contraction` and
  `Papers.arxiv_2303_09594.gaussianSketchIterates_contraction`.

---

### 5. Minor Typographical Notes

- **Section III eq. (10) & Section IV-B eq. (18)**
  (`ISIT2023_version.tex:217, 296`): The trailing block entry is
  printed as $\mathbf{\Omega}^{(m)}$, whereas the number of experiments is $m_1$ ($\ell \in \{1, \dots, m_1\}$,
  dimension $m_1 m \times m$). The formalization uses `Fin m₁` (`stackedSignDiag`,
  `oneBitQcsStackedBlocks`).
- **Section IV-B Step 4** (`ISIT2023_version.tex:307`): States
  $k' < n$ to ensure invertibility of $\mathbf{B}_j'\mathbf{B}_j'^{\top}$ and contrasts with
  $k' > n$; the formalization records both row-injective invertibility
  (`isUnit_mul_transpose_of_row_injective`, valid for all $k' \le n$ with linearly independent rows)
  and rank-deficiency singularity for $n < k'$ (`not_isUnit_mul_transpose_of_lt`).
- **Section IV-C eq. (23) & eq. (26)**
  (`ISIT2023_version.tex:350, 369`): eq. (23) writes
  $\|(\mathbf{S}^\top\mathbf{B})_i\|_2^2$ in the denominator (corrected to $j^\star_i$ in
  eq. (24) at line 357); eq. (26) prints $\sum_{k=1}^n$ instead of summing over
  $i_2 \in \{1,\dots,n\}$ as in eq. (27).
