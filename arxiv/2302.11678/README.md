# A Note on Real Similarity to a Diagonal Dominant Matrix (`arXiv:2302.11678v1`)

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, theorems,
corollaries, remarks, and proofs of:

- **Authors**: Zhiyong Sun, Brian D. O. Anderson, Wei Chen
- **Title**: *A note on real similarity to a diagonal dominant matrix*
- **Preprint**: `arXiv:2302.11678v1` (https://arxiv.org/abs/2302.11678)

All declarations in `Papers/arxiv_2302_11678/` are formalized in `namespace Papers.arxiv_2302_11678`
on canonical shared `Mathlib`, `TauCeti`, and `PaperLib` matrix and spectral carriers and are
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every sound
definition, lemma, proposition, theorem, corollary, and remark in the compiled source is proved;
the unrestricted fourth bullet of Theorem 2 (`Hurwitz.tex:330`) does not hold for $n \ge 3$ and is
formally disproved by a $3 \times 3$ Hurwitz counterexample alongside a proof of the sharp $2 \times
2$ impossibility result (see `## Refuted Key Results` and `## Formalization Notes`).

## Refuted Key Results

- **Theorem 2, Fourth Bullet (`Hurwitz.tex:330, 355-359`,
  `arXiv:2302.11678v1`)**: The compiled statement claims that for every non-singular real matrix
  $A \in \mathbb{R}^{n \times n}$ not covered by Bullets 1–3 (in particular, whenever $A$ has a
  complex eigenvalue pair $\alpha \pm \beta i$ with $|\alpha| < |\beta|$), $A$ is not real similar
  to any diagonally dominant real matrix. While this impossibility holds for $n = 2$
  (`Papers.arxiv_2302_11678.thm_general_impossible_fin_two`), it is disproved for general $n$ by
  `Papers.arxiv_2302_11678.disproof_thm_general_bullet4` via the $3 \times 3$ Hurwitz
  counterexample `Papers.arxiv_2302_11678.counterexample_thm_general_bullet4_fin_three` (see
  `## Formalization Notes`).
  - Downstream results not formalized (depend on refuted Theorem 2, Fourth Bullet): None (Theorems
    3–4 and Lemmas 5–6 are independent and formalized in full).

## Module Map

- `Papers/arxiv_2302_11678/Defs.lean` (`Papers.arxiv_2302_11678.Defs`):
  - **Section 1 (`Hurwitz.tex:132-157`)**: Canonical matrix classes (`Matrix.IsHurwitzStable`,
    `Matrix.IsRowDiagDominant`, `Matrix.IsStrictlyRowDiagDominant`, `Matrix.IsColDiagDominant`,
    `Matrix.IsStrictlyColDiagDominant`, `Matrix.IsZMatrix`, `Matrix.IsMetzler`,
    `Matrix.IsNonsingularMMatrix`, `Matrix.IsSingularMMatrix`, `Matrix.comparisonMatrix`,
    `Matrix.IsHMatrix`) together with the paper's combined row-or-column diagonal dominance
    predicates `IsDiagDominant` and `IsStrictlyDiagDominant`.
  - **Section 2 (`Hurwitz.tex:159-170`)**: Real and complex similarity predicates
    (`isSimilar_iff_exists_isUnit_mul_inv`, `IsRealSimilarToRowDiagDominant`,
    `IsRealSimilarToStrictlyRowDiagDominant`, `IsRealSimilarToColDiagDominant`,
    `IsRealSimilarToStrictlyColDiagDominant`, `IsRealSimilarToDiagDominant`,
    `IsRealSimilarToStrictlyDiagDominant`, `IsComplexSimilar`,
    `IsComplexSimilarToStrictlyRowDiagDominant`, `IsComplexSimilarToStrictlyColDiagDominant`,
    `IsComplexSimilarToStrictlyDiagDominant`).
  - **Section 4 (`Hurwitz.tex:310-318`)**: Diagonal dominance and Gershgorin circle properties of
    the $2 \times 2$ real modal block `Matrix.realModalBlock α β`
    (`isRowDiagDominant_realModalBlock_iff`, `isStrictlyRowDiagDominant_realModalBlock_iff`,
    `zero_notMem_gershgorinDisc_of_isStrictlyRowDiagDominant`, `gershgorinDisc_realModalBlock`,
    `smallest_real_centered_circle_containing_conjugate_pair`).
- `Papers/arxiv_2302_11678/TwoByTwo.lean` (`Papers.arxiv_2302_11678.TwoByTwo`):
  - **Section 3.1 (`Hurwitz.tex:174-201`)**: Real upper-triangularization and diagonal scaling of
    $2 \times 2$ real matrices with real eigenvalues (`upperTriangularTwo`,
    `exists_isSimilar_upperTriangularTwo_of_charpoly_eq`,
    `diagonal_mul_upperTriangularTwo_mul_diagonal_inv`, **Lemma 1** `lemma_lreal_eigenvalue`, and
    the unnumbered nonzero-real-eigenvalues corollary
    `real_similar_strictlyDiagDominant_of_real_nonzero_eigenvalues_fin_two`).
  - **Section 3.2 (`Hurwitz.tex:203-309`)**: Real similarity characterization and trichotomy for
    $2 \times 2$ real matrices with complex conjugate eigenvalues $\alpha \pm \beta i$
    (`modalSimilarMatrix`, **Lemma 2** `lemma_real_2by2_complex` and
    `lemma_real_2by2_complex_entries`, **Lemma 3** `not_isDiagDominant_modalSimilarMatrix` and
    `lemma_impossible`, **Theorem 1** `thm_2by2` and `thm_2by2_hurwitz`, the unnumbered corollary
    `real_similar_strictlyDiagDominant_of_complex_eigenvalues_abs_gt_fin_two`, **Lemma 4**
    `complexModalTransform_conj_realModalBlock` and `lemma_complex_similar`, and **Remark 1**
    `isSimilar_transpose_fin_two` and `remark_one_row_iff_col_fin_two`).
- `Papers/arxiv_2302_11678/GeneralMatrix.lean` (`Papers.arxiv_2302_11678.GeneralMatrix`):
  - **Section 5 (`Hurwitz.tex:322-375`)**: Diagonal scaling of invertible upper-triangular matrices
    (`exists_isSimilar_strictlyDiagDominant_of_isUpperTriangular`), **Theorem 4**
    (`thm_nonsingular_complex_similar_strictlyDiagDominant`), **Theorem 3**
    (`thm_hurwitz_complex_similar_strictlyDiagDominant`), **Theorem 2 Bullet 1**
    (`thm_general_real_eigenvalues`), **Theorem 2 Bullet 2** (`thm_general_complex_strict`),
    **Theorem 2 Bullet 3** (`thm_general_complex_nonstrict`), and **Theorem 2 Bullet 4** (the sharp
    $2 \times 2$ impossibility theorem `thm_general_impossible_fin_two`, the $3 \times 3$ Hurwitz
    counterexample `counterexampleMatrixThree` / `counterexample_thm_general_bullet4_fin_three`, and
    the universal disproof `disproof_thm_general_bullet4`; see `## Formalization Notes`).
- `Papers/arxiv_2302_11678/SpecialCases.lean` (`Papers.arxiv_2302_11678.SpecialCases`):
  - **Section 1 & Section 6 (`Hurwitz.tex:145, 376-393`)**: Spectral characterization of
    nonsingular M-matrices (`isNonsingularMMatrix_iff_isZMatrix_and_neg_isHurwitzStable`,
    `isNonsingularMMatrix_neg_iff_isMetzler_and_isHurwitzStable`), **Lemma 5** for Hurwitz Metzler
    matrices (`diag_neg_of_isHurwitzStable_of_isMetzler`, `lemma_special_case_metzler`), Rouché
    homotopy for strictly diagonally dominant Hurwitz matrices
    (`diag_neg_of_isHurwitzStable_of_isStrictlyRowDiagDominant`), **Lemma 6** for Hurwitz
    H-matrices (`diag_neg_of_isHurwitzStable_of_isHMatrix`, `lemma_special_case_hMatrix`), and
    concrete $2 \times 2$ witnesses (`hurwitzMetzlerWitness_spec`,
    `hurwitzHMatrixNotMetzlerWitness_spec`).

## Formalization Notes

1. **Theorem 2, Fourth Bullet (`Hurwitz.tex:330, 355-359`, `arXiv:2302.11678v1`)**:
   - **Compiled statement**: For a real square non-singular matrix $A \in \mathbb{R}^{n \times n}$,
     after stating sufficient conditions for real similarity to a strictly or non-strictly
     diagonally dominant real matrix in the first three bullets (all eigenvalues real; all complex
     eigenvalues $\lambda_i = \alpha_i \pm \beta_i j$ satisfying $|\alpha_i| > |\beta_i|$; or all
     complex eigenvalues satisfying $|\alpha_i| \ge |\beta_i|$ with geometric multiplicity equal to
     algebraic multiplicity whenever $|\alpha_i| = |\beta_i|$), the fourth bullet states:
     *"For all other cases not covered by the above conditions, there does not exist a real
     non-singular matrix $P$ such that $A$ is real similar to a diagonal dominant real matrix."*
     In the proof (`Hurwitz.tex:358-359`), the authors argue that when $A$ has a complex eigenvalue
     pair with $|\alpha_i| < |\beta_i|$, the associated $2 \times 2$ real Jordan block $J_i$ cannot
     be made real similar to a diagonally dominant $2 \times 2$ matrix by Theorem 1, and conclude
     that $A$ itself cannot be real similar to a diagonally dominant $n \times n$ real matrix.
   - **Analysis for $n = 2$ vs. $n \ge 3$**: For $n = 2$ (where $A$ has a single $2 \times 2$ real
     modal block $J_1$), the impossibility claim holds as stated (`thm_general_impossible_fin_two`
     in `Papers/arxiv-2302.11678/GeneralMatrix.lean`, as well as `lemma_impossible` and `thm_2by2`
     in `Papers/arxiv-2302.11678/TwoByTwo.lean`). For $n \ge 3$, however, a general similarity
     transformation $P J P^{-1}$ on $J = \mathrm{blk\text{-}diag}(J_1, \dots, J_k)$ need not be
     block-diagonal: coupling a $2 \times 2$ complex modal block with $|\alpha_i| < |\beta_i|$ to a
     $1 \times 1$ block associated with a real eigenvalue of larger magnitude can produce a strictly
     row- and column-diagonally dominant matrix.
   - **Formalized $3 \times 3$ counterexample and $2 \times 2$ theorem**:
     `Papers.arxiv_2302_11678.counterexampleMatrixThree` and
     `Papers.arxiv_2302_11678.counterexample_thm_general_bullet4_fin_three` in
     `Papers/arxiv_2302_11678/GeneralMatrix.lean` verify that the $3 \times 3$ real matrix
     $$A_{\mathrm{ce}} = \begin{bmatrix} -5 & 4 & 0 \\ 0 & -5 & 4 \\ -4 & 0 & -5 \end{bmatrix}$$
     has $\det(A_{\mathrm{ce}}) = -189 \neq 0$ (`IsUnit counterexampleMatrixThree`), characteristic
     polynomial $(X + 9)((X + 3)^2 + 12)$, is Hurwitz stable
     (`counterexampleMatrixThree.IsHurwitzStable`), and has the complex eigenvalue
     $z_0 = -3 + 2\sqrt{3}\,i$ satisfying $|z_0.\mathrm{re}| = 3 < 2\sqrt{3} = |z_0.\mathrm{im}|$,
     yet is already strictly row-diagonal dominant and strictly column-diagonal dominant (and
     therefore real similar via $P = I_3$ to a strictly diagonally dominant real matrix). The
     direct negation of the unrestricted universal claim is formalized as
     `Papers.arxiv_2302_11678.disproof_thm_general_bullet4`, and the sharp $2 \times 2$
     impossibility theorem is formalized as
     `Papers.arxiv_2302_11678.thm_general_impossible_fin_two`.

## Source & Attribution

- **Title**: *A note on real similarity to a diagonal dominant matrix*
- **Author(s)**: Zhiyong Sun, Brian D. O. Anderson, Wei Chen
- **Copyright**: Copyright © 2023 Zhiyong Sun, Brian D. O. Anderson, Wei Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.11678 (`arXiv:2302.11678v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
