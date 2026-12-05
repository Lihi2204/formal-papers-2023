# Relationships between the Phase Retrieval Problem and Permutation Invariant Embeddings

Lean 4 formalization of `arXiv:2306.13111v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Relationships between the Phase Retrieval Problem and Permutation Invariant Embeddings*
- **Author(s)**: Radu Balan, Efstratios Tsoukanis
- **Copyright**: Copyright © 2023 Radu Balan, Efstratios Tsoukanis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13111 (`arXiv:2306.13111v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes every compiled definition, theorem, corollary, and remark of
`arXiv:2306.13111v1` (`main.tex`) on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers inside `namespace Papers.«arxiv-2306.13111»`:

- **Quotient metric spaces, isomorphisms, and encoders (`Defs.lean`)**:
  - Group isomorphisms $O(1) \cong \{\pm 1\} \cong S_2 \cong \mathrm{permMatrixSubgroup}(2)$
    (`orthogonalOneEquivUnitary`, `unitaryRealEquivPermTwo`, `orthogonalOneEquivPermTwo`,
    `orthogonalOneEquivPermMatrixTwo`).
  - Phase-retrieval orbit quotient $\widehat{\mathbb{R}^d} = \mathbb{R}^d / O(1)$
    (`PhaseQuotient d`) with orbital metric $\mathbf{d}_{\mathrm{PR}}([x], [y]) = \min(\|x - y\|,
    \|x + y\|)$ via `MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit`
    (`PaperLib.Topology.OrbitSpaceCompact.OrbitalMetric`), homeomorphism to the topological
    orbit quotient (`phaseQuotientHomeomorph`), and equivalence to
    `InnerProductSpace.phaseSetoid` (`phaseQuotientEquivPhaseSetoid`).
  - Permutation-orbit quotient $\widehat{\mathbb{R}^{n \times d}} = \mathbb{R}^{n \times d} /
    S_n$ (`PermQuotient n d`) under the Frobenius norm with orbital metric
    $\mathbf{d}([X], [Y]) = \inf_{P \in S_n} \|X - P Y\|_F$, two-row closed form
    `dist_permQuotientMk_two`, homeomorphism `permQuotientHomeomorph`, and `IsBiLipschitzMap` via
    `BiLipschitzWith` (`PaperLib.Topology.MetricSpace.BiLipschitz`).
  - Analysis operator `analysisOp` ($T_A$, linked to `TauCeti.analysisMap`), phaseless encoder
    `alphaRaw` / `alphaMap` ($\alpha_A$, linked to `InnerProductSpace.modulusQuotientMap`),
    `IsSpanningFrame` (linked to `FiniteFrame.IsFrame`), `IsPhaseRetrievableFrame` (via
    `InnerProductSpace.DoesSignRetrieval`), `HasComplementProperty`, and the
    Balan–Casazza–Edidin equivalence `isPhaseRetrievableFrame_iff_hasComplementProperty`.
  - Decreasing column-sorting operator `colSortDesc` ($\downarrow$), sorting encoder
    `betaRaw` / `betaMap` ($\beta_A$), and `IsUniversalKey`.
- **Two-row coupling and lattice identities (`TwoRowCoupling.lean`)**:
  - Two-row matrix constructor `twoRowMatrix` and row extraction `rowVec`, $(\mathbb{R}, +, \min,
    \max)$ lattice identities, $2 \times 2$ Hadamard matrices `hadamardDiffSumMatrix` and
    `hadamardReconMatrix`, Equation (5) (`betaRaw_twoRowMatrix_eq`), and the Frobenius norm
    decoupling identity `frobenius_norm_sq_betaRaw_sub_twoRowMatrix`.
- **Phase-retrieval / universal-key equivalence and spark threshold (`EquivalenceAndSpark.lean`)**:
  - Theorem 3 and Remark 4: unconditional equivalence
    `isPhaseRetrievableFrame_iff_isUniversalKey_two` and
    `injective_alphaMap_iff_injective_betaMap_two`.
  - Corollary 5: measurement lower bound $D \ge 2d - 1$ (`two_mul_le_add_one_of_isUniversalKey_two`,
    `two_mul_sub_one_le_of_isUniversalKey_two`, `two_mul_sub_one_int_le_of_isUniversalKey_two`).
  - Corollary 6: full-spark characterization at $D = 2d - 1$
    (`isUniversalKey_two_iff_isFullSparkFrame`, `isUniversalKey_two_iff_inGeneralLinearPosition`,
    `isUniversalKey_two_iff_isFullSpark`, in both `ℕ` and `ℤ` forms), plus non-degenerate
    full-spark witnesses `stdFullSparkFrame2x3` ($2 \times 3$) and `stdFullSparkFrame1x1`
    ($1 \times 1$).
  - Remark 7: embedding dimension $m = 2(2d - 1) = 4d - 2 = 2 \dim(\mathbb{R}^{2 \times d}) - 2$
    (`finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two`).
- **Explicit orbit inversion and reduced-dimension encoding (`Inversion.lean`)**:
  - Phase left inverses (`IsPhaseLeftInverse`) and linear analysis left inverses
    (`IsAnalysisLeftInverse`), canonical dual frame synthesis `canonicalDualAnalysisLeftInverse`
    (`FiniteFrame.canonicalDual`), and unconditional identity with the Moore–Penrose pseudoinverse
    `canonicalDualAnalysisLeftInverse_eq_moorePenrose`.
  - Counterexample to the literal printed Equation (6) (`paperLiteralBetaInv`) and repaired exact
    $S_2$-orbit inverse `betaLeftInv` (`permQuotientMk_betaLeftInv_betaRaw`,
    `permQuotientMk_betaLeftInv_betaMap`); see `## Formalization Notes` below.
  - Remark 9 (Equations (7)–(8)): reduced-dimension encoder $\tilde{\beta}_A : \mathbb{R}^{2 \times d} \to
    \mathbb{R}^{d + D}$ (`tildeBetaRaw`, `tildeBetaMap`) with exact orbit inverse
    `tildeBetaLeftInv`, injectivity equivalences, and minimal dimension $m = 3d - 1$.
- **Optimal bi-Lipschitz constants and extremal singular vectors (`LipschitzBounds.lean`,
  `OptimalityWitnesses.lean`)**:
  - Equation (9) and Theorem 10: for $1 \le d$, $\alpha_A$ and $\beta_A$
    share the optimal lower and upper Lipschitz constants
    $$A_0 = \min_{I \subseteq [D]} \sqrt{\sigma_d^2(A[I]) + \sigma_d^2(A[I^c])}, \qquad
      B_0 = \sigma_1(A),$$
    where $\sigma_1(A)^2$ is the exact infimum of upper frame bounds
    (`sInf_upperFrameBound_eq_topSingularValue_sq`), $(A_0^2, B_0^2)$ are valid frame bounds
    (`hasBounds_optimalLowerConst_sq_topSingularValue_sq`), $0 < A_0 \le B_0$ under phase
    retrievability (`isBiLipschitzMap_alphaMap_and_betaMap_of_isUniversalKey`), together with
    `DoesStablePhaseRetrievalOn`, sharp iff optimality characterizations, attainment by normalized
    left singular vector pairs (`forall_optimal_singular_vectors_achieving_lipschitz_bounds`,
    `exists_optimal_singular_vectors_achieving_lipschitz_bounds`), and concrete instantiation on
    `stdFullSparkFrame2x3`.

## Section-to-Module Mapping

| Source item (`main.tex`) | Lean module | Main declarations |
| :--- | :--- | :--- |
| §1 Equations (1)–(4), Definitions 1–2, Remark 4 | `Papers/arxiv-2306.13111/Defs.lean` | `PhaseQuotient`, `PermQuotient`, `orthogonalOneEquivPermTwo`, `analysisOp`, `alphaMap`, `IsPhaseRetrievableFrame`, `isPhaseRetrievableFrame_iff_hasComplementProperty`, `betaMap`, `IsUniversalKey` |
| §2 Proof of Theorem 3 (lines 214–257), Remark 8 Equation (5) (lines 356–380) | `Papers/arxiv-2306.13111/TwoRowCoupling.lean` | `twoRowMatrix`, `rowVec`, `hadamardDiffSumMatrix`, `hadamardReconMatrix`, `betaRaw_twoRowMatrix_eq`, `frobenius_norm_sq_betaRaw_sub_twoRowMatrix` |
| §2 Theorem 3, Remark 4, Corollaries 5–6, Remark 7 | `Papers/arxiv-2306.13111/EquivalenceAndSpark.lean` | `isPhaseRetrievableFrame_iff_isUniversalKey_two`, `two_mul_sub_one_int_le_of_isUniversalKey_two`, `IsFullSparkFrame`, `isUniversalKey_two_iff_isFullSparkFrame`, `finrank_codomain_betaRaw_eq_two_mul_finrank_sub_two`, `stdFullSparkFrame2x3`, `stdFullSparkFrame1x1` |
| §2 Remark 8 Equations (5)–(6), Remark 9 Equations (7)–(8) | `Papers/arxiv-2306.13111/Inversion.lean` | `canonicalDualAnalysisLeftInverse`, `canonicalDualAnalysisLeftInverse_eq_moorePenrose`, `paperLiteralBetaInv`, `exists_counterexample_paperLiteralBetaInv`, `betaLeftInv`, `permQuotientMk_betaLeftInv_betaRaw`, `tildeBetaMap`, `tildeBetaLeftInv`, `permQuotientMk_tildeBetaLeftInv_tildeBetaRaw`, `finrank_codomain_tildeBetaRaw_eq_three_mul_sub_one` |
| §2 Theorem 10, Equation (9) (bounds & frame-bound correspondence) | `Papers/arxiv-2306.13111/LipschitzBounds.lean` | `colSubmatrix`, `topSingularValue`, `dthSingularValue`, `sInf_upperFrameBound_eq_topSingularValue_sq`, `hasBounds_optimalLowerConst_sq_topSingularValue_sq`, `optimalLowerConst`, `optimalUpperConst`, `isBiLipschitzMap_alphaMap_and_betaMap_of_isUniversalKey`, `doesStablePhaseRetrievalOn_of_isPhaseRetrievableFrame` |
| §2 Theorem 10 (extremal attainment & optimality) | `Papers/arxiv-2306.13111/OptimalityWitnesses.lean` | `IsOptimalPartition`, `IsUnitLeftSingularVector`, `forall_norm_alphaMap_sub_le_iff`, `forall_norm_betaMap_two_sub_le_iff`, `forall_le_norm_alphaMap_sub_iff`, `forall_le_norm_betaMap_two_sub_iff`, `exists_optimal_singular_vectors_achieving_lipschitz_bounds`, `isBiLipschitzMap_stdFullSparkFrame2x3` |
| Umbrella re-export | `Papers/arxiv-2306.13111.lean` | Exports all modules under `Papers.«arxiv-2306.13111»` |

## Formalization Notes

1. **Section 2, Remark 8, Equation (6) (`main.tex`, lines 385–394, `arXiv:2306.13111v1`)**:
   - **Printed formula**: Let $\omega_A : \mathbb{R}^D \to \mathbb{R}^d$ be an orbit left inverse of
     $\alpha_A$ ($\omega_A(\alpha_A(x)) \sim x$ in $\mathbb{R}^d / O(1)$) and let
     $T_A^\dagger : \mathbb{R}^D \to \mathbb{R}^d$ be a linear left inverse of $T_A$
     ($T_A^\dagger T_A = I_d$). For $Y = \begin{bmatrix} y_1^T \\ y_2^T \end{bmatrix}$, Equation (6)
     displays
     $$\beta_A^{-1}(Y) = \frac{1}{2} \begin{bmatrix} (T_A^\dagger(y_2) + \omega_A(y_1))^T \\ (T_A^\dagger(y_2) - \omega_A(y_1))^T \end{bmatrix}.$$
   - **Mathematical note**: By Equation (5) immediately preceding (`main.tex`, lines 358–380),
     $Y = \beta_A\left(\begin{bmatrix} x_1^T \\ x_2^T \end{bmatrix}\right)$ satisfies
     $$y_1 = \frac{1}{2}\big(\alpha_A(x_1 - x_2) + T_A(x_1 + x_2)\big), \qquad
       y_2 = \frac{1}{2}\big(-\alpha_A(x_1 - x_2) + T_A(x_1 + x_2)\big),$$
     so $\alpha_A(x_1 - x_2) = y_1 - y_2$ and $T_A(x_1 + x_2) = y_1 + y_2$ rather than $y_1$ and
     $y_2$. Evaluating $T_A^\dagger$ at $y_2$ and $\omega_A$ at $y_1$ omits the Hadamard combination
     $\begin{bmatrix} 1 & -1 \\ 1 & 1 \end{bmatrix} Y$.
   - **Formalized counterexample**: In `Papers/arxiv-2306.13111/Inversion.lean`,
     `stdFullSparkFrame2x3` is the $2 \times 3$ full-spark phase-retrievable frame
     $A = \begin{bmatrix} 1 & 0 & 1 \\ 0 & 1 & 1 \end{bmatrix}$ in $\mathbb{R}^2$ ($d = 2$,
     $D = 3 = 2d - 1$), satisfying `IsFullSparkFrame`, `IsPhaseRetrievableFrame`, and
     `IsUniversalKey 2`. For $X = \begin{bmatrix} e_0^T \\ e_0^T \end{bmatrix}$ with
     $e_0 = (1, 0)^T$, both rows of $Y = \beta_A(X)$ equal $(1, 0, 1)^T = T_A(e_0) = \alpha_A(e_0)$,
     so for **every** orbit left inverse $\omega$ of $\alpha_A$ and **every** linear left inverse
     $L$ of $T_A$, `paperLiteralBetaInv ω L (betaRaw stdFullSparkFrame2x3 X)` equals either
     $\begin{bmatrix} e_0^T \\ 0 \end{bmatrix}$ or $\begin{bmatrix} 0 \\ e_0^T \end{bmatrix}$,
     neither of which lies in the singleton $S_2$-orbit $\{X\}$
     (`permQuotientMk_paperLiteralBetaInv_stdFullSparkFrame2x3_ne`,
     `exists_counterexample_paperLiteralBetaInv`).
   - **Repaired statement**: Replacing $(y_2, y_1)$ by $(y_1 + y_2, y_1 - y_2)$,
     $$\beta_A^{-1}(Y) = \frac{1}{2} \begin{bmatrix} (T_A^\dagger(y_1 + y_2) + \omega_A(y_1 - y_2))^T \\ (T_A^\dagger(y_1 + y_2) - \omega_A(y_1 - y_2))^T \end{bmatrix},$$
     recovers the exact $S_2$-orbit $[X]$ for every $X \in \mathbb{R}^{2 \times d}$
     (`betaLeftInv`, `permQuotientMk_betaLeftInv_betaRaw`, `permQuotientMk_betaLeftInv_betaMap`).

2. **Ambient dimension non-degeneracy ($1 \le d$) in Theorem 10 (`main.tex`, lines 423–450)**:
   - Theorem 10 and the upper frame bound equivalence `sum_inner_frameCol_sq_le_iff_topSingularValue_sq_le`
     require $1 \le d$, since $\mathbb{R}^0$ has no unit singular vectors (`‖u‖ = 1` is uninhabited)
     and satisfies $A_0 = B_0 = 0$ (and for $d = 0$, every $B \in \mathbb{R}$ vacuously bounds
     $0 \le B \cdot 0^2$). For nonnegative $B$, the frame-bound characterization holds for all $d$
     (`sum_inner_frameCol_sq_le_iff_topSingularValue_sq_le_of_nonneg`).
