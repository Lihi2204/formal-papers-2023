# Canonical Forms for a Class of Pairs of Commuting Nilpotent Matrices under Simultaneous Similarity

Lean 4 formalization of Jiuzhao Hua, *Canonical forms for a class of pairs of commuting nilpotent
matrices under simultaneous similarity* (`arXiv:2305.00176v1`).

## Formalization Notes

The notes below record two minor statement/proof discrepancies encountered while formalizing Jiuzhao
Hua, *Canonical forms for a class of pairs of commuting nilpotent matrices under simultaneous
similarity* (`arXiv:2305.00176v1`, `main.tex`).

### 1. Implicit `n ≥ 1` hypothesis in Lemma 2.1 and Lemma 2.2

- **Source location**: `main.tex:201-217` (Lemma 2.1) and `main.tex:260-263` (Lemma 2.2).
- **Note**: Section 1 (`main.tex:36`) allows $n$ to be a non-negative integer, and Section 3
  (`main.tex:309`, `main.tex:403`) explicitly assumes positive integers $m$ and $n$ with $m > n$.
  However, Lemma 2.1 and Lemma 2.2 state only $s = m - n$ with $s \ge 1$ without explicitly
  assuming $n \ge 1$. When $n = 0$ and $m = 1$, $A = J_1 \oplus J_0$ is a $1 \times 1$ matrix and
  $(A, 0)$ is an indecomposable commuting nilpotent pair (no decomposition into two positive-size
  blocks exists), yet the conclusion $1 \le r \le n$ of Lemma 2.1 is unsatisfiable because
  $1 \le r \le 0$ is empty.
- **Formalization & verification**:
  - Boundary verification at $(m, n) = (1, 0)$:
    `Papers.arxiv_2305_00176.indecomposable_twoJordanBlock_one_zero` in
    `Papers/arxiv_2305_00176/Appendix.lean`.
  - Amended statements including `hn : 0 < n` (`n ≥ 1`):
    `Papers.arxiv_2305_00176.exists_canonicalRank_witness_of_isIndecomposablePair` and
    `Papers.arxiv_2305_00176.canonicalRank_conj_eq` in
    `Papers/arxiv_2305_00176/CanonicalRank.lean`.

### 2. Leading-entry scaling in the proof of Lemma 2.2

- **Source location**: `main.tex:302` (proof of Lemma 2.2).
- **Note**: For $X \in \mathrm{Stab}(J_m \oplus J_n)$ with upper-left diagonal entry
  $x_0 \ne 0$ and lower-right diagonal entry $w_0 \ne 0$, the proof writes the transformed leading
  entries of $X^{-1} B X$ as $(b'_{n-r}, c'_{n-r}) = (b_{n-r} w_0, c_{n-r} w_0^{-1})$, omitting
  the $x_0^{-1}$ and $x_0$ factors from the upper-left block (the displayed formula holds only when
  $x_0 = 1$).
- **Formalization**: The exact transformation law
  $$(b'_{n-r}, c'_{n-r}) = (b_{n-r} w_0 x_0^{-1},\; c_{n-r} x_0 w_0^{-1})$$
  is proved in `Papers.arxiv_2305_00176.stabilizerSubgroup_conj_leading_coeffs`
  (`Papers/arxiv_2305_00176/CanonicalRank.lean`). Since $x_0 \ne 0$ and $w_0 \ne 0$ over a field,
  the non-vanishing conclusion $(b'_{n-r}, c'_{n-r}) \ne (0, 0)$ and invariance of canonical rank
  (`Papers.arxiv_2305_00176.canonicalRank_conj_eq`) hold unchanged.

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

Two minor hypothesis/intermediate-step clarifications in Section 2 are documented in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_2305_00176.lean`: top-level module importing all formalization components.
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
  `(m, n) = (6, 4)` (`appendix_rank1_caseI` through `appendix_rank4_caseII`) and boundary
  verification at `(m, n) = (1, 0)`.
- `PaperLib/LinearAlgebra/JordanNormalForm/Centralizer.lean`: reusable library module for arm
  length, TA-matrices, rectangular Jordan intertwining, and centralizers of nilpotent Jordan
  normal forms.
