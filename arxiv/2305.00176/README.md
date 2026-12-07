# Canonical Forms for a Class of Pairs of Commuting Nilpotent Matrices under Simultaneous Similarity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiuzhao Hua, *Canonical forms for a class of pairs of commuting nilpotent
matrices under simultaneous similarity* (`arXiv:2305.00176v1`).

## Formalization Notes

The notes below record three minor statement/display clarifications encountered while formalizing
Jiuzhao Hua, *Canonical forms for a class of pairs of commuting nilpotent matrices under
simultaneous similarity* (`arXiv:2305.00176v1`, `main.tex`).

### 1. Implicit `n ≥ 1` hypothesis in Lemma 2.1

- **Source location**: `main.tex:201-217` (Lemma 2.1) and `main.tex:260-263` (Lemma 2.2).
- **Note**: Section 1 (`main.tex:36`) allows $n$ to be a non-negative integer, and Section 3
  (`main.tex:309`, `main.tex:403`) explicitly assumes positive integers $m$ and $n$ with $m > n$.
  However, Lemma 2.1 states only $s = m - n$ with $s \ge 1$ without explicitly assuming $n \ge 1$.
  When $n = 0$ and $m = 1$, $A = J_1 \oplus J_0$ is a $1 \times 1$ matrix and $(A, 0)$ is an
  indecomposable commuting nilpotent pair (no decomposition into two positive-size blocks exists),
  yet the conclusion $1 \le r \le n$ of Lemma 2.1 is unsatisfiable because $1 \le r \le 0$ is
  empty.
- **Formalization & verification**:
  - Boundary counterexample at $(m, n) = (1, 0)$:
    `Papers.arxiv_2305_00176.indecomposable_twoJordanBlock_one_zero` in
    `Papers/arxiv_2305_00176/Appendix.lean`.
  - Amended statement of Lemma 2.1 including `hn : 0 < n` (`n ≥ 1`):
    `Papers.arxiv_2305_00176.exists_canonicalRank_witness_of_isIndecomposablePair` in
    `Papers/arxiv_2305_00176/CanonicalRank.lean`.
  - For Lemma 2.2 (`main.tex:260-263`), since `canonicalRank` defaults to `0` when $n = 0$,
    `Papers.arxiv_2305_00176.canonicalRank_conj_eq` holds unconditionally for all $n < m$ without
    requiring $0 < n$.

### 2. Leading-entry scaling in the proofs of Lemma 2.2 and Theorem 3.1

- **Source location**: `main.tex:302` (proof of Lemma 2.2) and `main.tex:385` (proof of Theorem 3.1).
- **Note**: For $X \in \mathrm{Stab}(J_m \oplus J_n)$ with upper-left diagonal entry
  $x_0 \ne 0$ and lower-right diagonal entry $w_0 \ne 0$, both proofs write the transformed leading
  entries of $X^{-1} B X$ as $(b'_{n-r}, c'_{n-r}) = (b_{n-r} w_0, c_{n-r} w_0^{-1})$, omitting
  the $x_0^{-1}$ and $x_0$ factors from the upper-left block (the displayed formula holds only when
  $x_0 = 1$).
- **Formalization & verification**:
  - Counterexample to the literal displayed formula when $x_0 \ne 1$:
    `Papers.arxiv_2305_00176.leading_coeffs_literal_counterexample` in
    `Papers/arxiv_2305_00176/Appendix.lean`.
  - The exact transformation law
    $$(b'_{n-r}, c'_{n-r}) = (b_{n-r} w_0 x_0^{-1},\; c_{n-r} x_0 w_0^{-1})$$
    is proved in `Papers.arxiv_2305_00176.stabilizerSubgroup_conj_leading_coeffs`
    (`Papers/arxiv_2305_00176/CanonicalRank.lean`). Since $x_0 \ne 0$ and $w_0 \ne 0$ over a
    field, the non-vanishing conclusion $(b'_{n-r}, c'_{n-r}) \ne (0, 0)$ and invariance of
    canonical rank (`Papers.arxiv_2305_00176.canonicalRank_conj_eq`) hold unchanged.

### 3. Lower-left block alignment of Case II's reducing matrix `X` in Theorem 3.2

- **Source location**: `main.tex:431-442` (specifically `main.tex:439`, Theorem 3.2 Case II).
- **Note**: In Case II ($c_{n-r} = 0$ and $b_{n-r} \ne 0$), the lower-left $n \times m$ block of
  the reducing matrix $X$ is displayed as $0, 0, \dots, 0, a_{m-r}, \dots, a_{m-1}$ without
  explicit trailing zeros after $a_{m-1}$. In short-form coordinates (`main.tex:187-196`),
  $a_{m-r}, \dots, a_{m-1}$ must occupy the leading positions $z_0, \dots, z_{r-1}$ followed by
  $n - r$ trailing zeros $z_r = \dots = z_{n-1} = 0$ (matching Case I's upper-right block at
  `main.tex:425`, the adjacent lower-right block $b_{n-r}, \dots, b_{n-1}, 0, \dots, 0$ at
  `main.tex:439`, and all Appendix Case II reductions at `main.tex:510-749`). Placing
  $a_{m-r}, \dots, a_{m-1}$ at the right-aligned positions $z_{n-r}, \dots, z_{n-1}$ fails to
  annihilate $a_{m-r}$ under $X B X^{-1}$ whenever $r < n$ and $a_{m-r} \ne 0$.
- **Formalization & verification**:
  - Counterexample to right-aligned placement when $r < n$:
    `Papers.arxiv_2305_00176.transformMatrixCaseII_rightAligned_counterexample` in
    `Papers/arxiv_2305_00176/Appendix.lean`.
  - Corrected reducing matrix with left-aligned $z_i = a_{m-r+i}$ ($0 \le i < r$) and trailing
    zeros ($r \le i < n$): `Papers.arxiv_2305_00176.transformMatrixCaseII` and
    `Papers.arxiv_2305_00176.conj_transformUnitCaseII_eq_canonicalFormB'` in
    `Papers/arxiv_2305_00176/CanonicalForm.lean`.

## Source & Attribution

- **Title**: *Canonical forms for a class of pairs of commuting nilpotent matrices under simultaneous similarity*
- **Author(s)**: Jiuzhao Hua
- **Copyright**: Copyright © 2023 Jiuzhao Hua (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.00176 (`arXiv:2305.00176v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, and explicit `(m, n) = (6, 4)` Appendix reduction in
`arXiv:2305.00176v1` is formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Arm length, Turnbull–Aitken (TA) matrices, and centralizers of nilpotent Jordan normal forms**
  (Section 2, Definitions 2.1–2.2 and Theorem 2.1 / Turnbull–Aitken 1948):
  formalized in full generality over arbitrary semirings and partitions in
  `PaperLib.LinearAlgebra.JordanNormalForm.Centralizer`.
- **Canonical rank and stabilizer invariance** (Section 2, Lemma 2.1 and Lemma 2.2):
  formalized in `Papers.arxiv_2305_00176.CanonicalRank`.
- **Explicit reducing transformations and canonical forms `B_{m,n,r}`, `B'_{m,n,r}`**
  (Section 3, Theorem 3.2 and Theorem 3.1):
  formalized in `Papers.arxiv_2305_00176.CanonicalForm` and
  `Papers.arxiv_2305_00176.Uniqueness`.
- **Explicit Appendix evaluations for `(m, n) = (6, 4)`** (`r = 1, 2, 3, 4`):
  formalized in `Papers.arxiv_2305_00176.Appendix`.

Three minor hypothesis and display clarifications in Sections 2 and 3 are documented in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_2305_00176/Basic.lean`: direct sums, simultaneous similarity, commuting nilpotent
  pairs, indecomposability, stabilizer subgroups `Stab(J_m ⊕ J_n)`, nilpotent commutators
  `NilC(J_m ⊕ J_n)`, and short-form TA block algebra.
- `Papers/arxiv_2305_00176/CanonicalRank.lean`: elementary shear transformations, Lemma 2.1
  (`exists_canonicalRank_witness_of_isIndecomposablePair`), `canonicalRank`, and Lemma 2.2
  (`canonicalRank_conj_eq`).
- `Papers/arxiv_2305_00176/CanonicalForm.lean`: canonical forms `canonicalFormB` and
  `canonicalFormB'`, indecomposability of canonical forms, Theorem 3.2
  (`conj_transformUnitCaseI_eq_canonicalFormB`, `conj_transformUnitCaseII_eq_canonicalFormB'`,
  `exists_stabilizer_conj_canonicalForm`), and existence in Theorem 3.1
  (`exists_similar_canonicalFormPair`).
- `Papers/arxiv_2305_00176/Uniqueness.lean`: uniqueness of canonical forms
  (`unique_of_areSimilarPairs_canonicalFormPair`) and full existence-and-uniqueness Theorem 3.1
  (`existsUnique_similar_canonicalFormPair`).
- `Papers/arxiv_2305_00176/Appendix.lean`: all eight explicit canonical-form reductions for
  `(m, n) = (6, 4)` (`appendix_rank1_caseI` through `appendix_rank4_caseII`), boundary
  verification at `(m, n) = (1, 0)`, and discrepancy counterexamples for Section 2–3.
- `PaperLib/LinearAlgebra/JordanNormalForm/Centralizer.lean`: reusable library module for arm
  length, TA-matrices, rectangular Jordan intertwining, and centralizers of nilpotent Jordan
  normal forms.
