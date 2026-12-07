# Real Matrices Whose Columns Have Equal Modulus Coordinates (`arXiv:2303.12713v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sara Botelho-Andrade, Peter G. Casazza, Desai Cheng, Tin Tran, and Janet
Tremain, *Real matrices whose columns have equal modulus coordinates* (`arXiv:2303.12713v1`).

## Formalization Notes

The following minor statement discrepancies in `main.tex`
(`arXiv:2303.12713v1`) were identified during formalization, verified with compiling
counterexamples on canonical `Matrix` carriers under the paper's standing assumptions, and
accompanied by repaired equivalences in `Papers/arxiv_2303_12713/Classification.lean`.

### 1. First-Row Sign Normalization in the Square Hadamard Classification (Theorem 2.19, `main.tex`, L537–L547)

- **Compiled statement (`main.tex`, Theorem 2.19 at L537–L547)**: For an $m \times m$
  matrix $M$, item `(1)` ("$M$ is a Hadamard matrix of order $m$") is stated to be equivalent to
  item `(2)` ("$M$ is a (square) $m$-Hadamardesque matrix with entries $\pm 1$ and the Column
  Representation Vector $v$ is in the span of $RC_m$") and item `(3)` ("$M$ is a (square)
  $m$-Hadamardesque matrix with the Column Representation Vector $v$ having $m$ ones and
  $2^{m-1} - m$ zeros, and $v$ is in the span of $RC_m$").
- **Note**: Under Definition 1.1 (`main.tex`, L93–L96; cf. L100–L101 noting
  invariance under multiplying any row or column by $-1$), a Hadamard matrix may have $-1$ entries
  in its first row, whereas Definition 2.14 (`main.tex`, L466–L469) defines an $m$-Hadamardesque
  matrix so that every column equals $p c'$ for a column $c'$ of $T_m$ and $p > 0$, which forces
  every first-row entry to equal $p > 0$ (consistent with the sign convention noted in Remark 2.3
  at L239–L242). For $m = 2$, $-H_2 = \begin{bmatrix} -1 & -1 \\ -1 & 1 \end{bmatrix}$ is a
  Hadamard matrix of order $2$ that is not $2$-Hadamardesque.
- **Counterexample & formalization (`Classification.lean`)**:
  - Counterexample: `Papers.arxiv_2303_12713.negSylvesterTwo_isHadamard_and_not_isHadamardesque`
    proves `(-Matrix.sylvesterMatrix 1).IsHadamard ∧ ¬ IsHadamardesque (-Matrix.sylvesterMatrix 1)`,
    and `Papers.arxiv_2303_12713.not_isHadamard_iff_isHadamardesque_unnormalized` refutes the
    unnormalized `(1) ↔ (2)` and `(1) ↔ (3)` equivalences at order $2$.
  - Repaired equivalence: `Papers.arxiv_2303_12713.isHadamard_row_zero_tfae_of_two_le` (and
    `isHadamard_row_zero_tfae`) proves the full equivalence `(1) ↔ (2) ↔ (3)` with first-row
    normalization `∀ j, M ⟨0, hm⟩ j = 1` in `(1)`. Up to multiplying columns by signs
    $s_j \in \{1, -1\}$, `isHadamard_iff_exists_colSigns_hasZeroOneCount_mem_span` characterizes
    arbitrary unnormalized Hadamard matrices, while
    `existsHadamard_iff_exists_zeroOne_mem_span_ctComplementRows_of_two_le` and
    `hadamardConjecture_iff_forall_exists_zeroOne_mem_span_ctComplementRows` recover the
    unconditional order-$m$ existence equivalence and Hadamard Conjecture reformulation without
    any sign hypothesis.

### 2. Dimensions, First-Row Normalization, and Repeated Columns in the Partial Hadamard Corollary (Corollary 2.21, `main.tex`, L572–L575)

- **Compiled statement (`main.tex`, Corollary 2.21 at L572–L575)**: "Let $M$ be a
  $m \times m$ matrix with entries of the form $\pm 1$. Then $M$ is a partial Hadamard matrix if
  and only if $M$ is an $m$-Hadamardesque matrix with Column Representation Vector $v$ having $n$
  ones and $2^{m-1} - n$ zeros, and $v$ is in the span of $RC_m$."
- **Note**: Beyond the typographical `$m \times m$` for `$m \times n$` on L572 and the first-row
  sign normalization $M_{1, j} = 1$ from Item 1, a rectangular $m \times n$ partial Hadamard
  matrix ($m \ge 2$) with entries $\pm 1$ and first row all $+1$'s need not have pairwise distinct
  columns when $n > m$. Whenever a column of $T_m$ appears with multiplicity $k \ge 2$ in $M$, the
  corresponding coordinate of the Column Representation Vector equals $k \ge 2$, so $v$ does not
  consist of $n$ ones and $2^{m-1} - n$ zeros even when $n \le 2^{m-1}$ (or $n < 2^{m-1}$).
- **Counterexamples & formalization (`Classification.lean`)**:
  - Counterexamples:
    1. `Papers.arxiv_2303_12713.negTruthTableThree_isPartialHadamard_and_not_isHadamardesque`
       ($3 \times 4$, distinct columns, $-T_3$) satisfies `IsPartialHadamard` with $\pm 1$ entries
       and injective columns, yet fails `IsHadamardesque` without first-row $+1$ normalization.
    2. `Papers.arxiv_2303_12713.doubledSylvesterFour_counterexample` ($m = 4, n = 8 = 2^{4-1}$,
       horizontally concatenating two copies of $H_4$) satisfies `IsPartialHadamard`, first row all
       $+1$'s, `IsHadamardesque`, and `colRepVec ∈ Submodule.span ℝ (ctComplementRows 4)`, while
       `¬ HasZeroOneCount 8 (colRepVec doubledSylvesterFour)` (`colRepVec` has entry $2$ at $0$).
    3. `Papers.arxiv_2303_12713.doubledPartialSixSixteen_counterexample`
       ($m = 6, n = 16 < 2^{6-1} = 32$, taking the first $6$ rows of $[H_8 \mid H_8]$) satisfies
       the same standing conditions with strict inequality $n < 2^{m-1}$, while
       `¬ HasZeroOneCount 16 (colRepVec doubledPartialSixSixteen)`.
  - Repaired characterizations:
    1. `Papers.arxiv_2303_12713.isPartialHadamard_row_zero_iff_of_two_le` characterizes all
       first-row-normalized $m \times n$ partial Hadamard matrices by `IsHadamardesque M ∧
       colRepVec M ∈ Submodule.span ℝ (ctComplementRows m)` (allowing arbitrary integer column
       multiplicities).
    2. `Papers.arxiv_2303_12713.isPartialHadamard_row_zero_injective_cols_iff_of_two_le`
       characterizes those with pairwise distinct columns (`Function.Injective fun j i ↦ M i j`)
       by `IsHadamardesque M ∧ HasZeroOneCount n (colRepVec M) ∧ colRepVec M ∈ Submodule.span ℝ
       (ctComplementRows m)`.

## Source & Attribution

- **Title**: *Real matrices whose columns have equal modulus coordinates*
- **Author(s)**: Sara Botelho-Andrade, Peter G. Casazza, Desai Cheng, Tin Tran, Janet Tremain
- **Copyright**: Copyright © 2023 Sara Botelho-Andrade, Peter G. Casazza, Desai Cheng, Tin Tran, Janet Tremain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.12713 (`arXiv:2303.12713v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every compiled definition, lemma, proposition, theorem, corollary, worked example, and mathematical
remark of `arXiv:2303.12713v1` is formalized inside `namespace Papers.arxiv_2303_12713` and
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorems.

- Hadamard matrices, Kronecker products, Sylvester matrices $H_{2^k}$, order-$m$ existence, and the
  open Hadamard Conjecture are stated on the shared canonical declarations `Matrix.IsHadamard`,
  `Matrix.kronecker`, `Matrix.sylvesterMatrix`, `PaperLib.Matrix.ExistsHadamard`, and
  `PaperLib.Matrix.HadamardConjecture` (`Prop` predicate; its equivalence with the paper's zero-one
  lattice-point condition in $\mathrm{span}(RC_{4n})$ is proved under standard Lean axioms).
- Two minor statement discrepancies in Subsection 2.2 (first-row sign normalization in the square
  Hadamard equivalence and repeated-column multiplicities in the rectangular partial Hadamard
  corollary) are documented with compiling counterexamples and sharp repaired characterizations in
  `## Formalization Notes` and `Classification.lean`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2303_12713/Defs.lean` | Co-lexicographic strict-pair bijection (`pairIdx`, `upperTriangularEquiv`), `colPairwiseProduct`, `colPairwiseMatrix`, `rowPairwiseDotProduct`, `truthTable` ($T_m$), `colPairwiseTruthTable` ($CT_m$), `sylvesterRows`, `ctRows` ($R_m$), `ctComplementRows` ($RC_m$), `IsPartialHadamard`, `IsHadamardesque`, and `colRepVec`. |
| `Papers/arxiv_2303_12713/TruthTable.lean` | Section 1 Hadamard, Kronecker, and Sylvester matrix identities (`isHadamard_iff_entries_and_pairwise_row_ortho`, `sylvesterMatrix_succ_eq_fromBlocks`, `sylvesterMatrix_succ_eq_left_kronecker`, `isHadamard_sylvesterMatrix_pos`) and Subsection 2.1 results: Proposition 2.2, Remark 2.3, Lemma 2.4, Examples 2.5–2.6, Proposition 2.7, Proposition 2.8, Lemma 2.9, Proposition 2.10, Remark 2.11, Definition 2.12, and Remark 2.13 (`mem_span_ctComplementRows_iff`). |
| `Papers/arxiv_2303_12713/ColumnRepresentation.lean` | Equal-modulus column characterization (`isHadamardesque_iff_equal_modulus`), unique column-index decomposition (`hadamardesqueColIdx`), `HasZeroOneCount` multiplicity theory, Example 2.16 (`exampleMatrix4x6`), Proposition 2.17 (`dotProduct_row_eq_dotProduct_colRepVec`), nonnegative/rational/irrational constant-modulus realization engines, and the $\pm r$ row dot-product integrality lemma. |
| `Papers/arxiv_2303_12713/Classification.lean` | Subsection 2.2 classifications: Theorem 2.18 (`pairwise_orthogonal_rows_iff_mem_span_ctComplementRows`), Theorem 2.19 (`isHadamard_row_zero_tfae_of_two_le`, `isHadamard_iff_exists_colSigns_hasZeroOneCount_mem_span`), Hadamard existence and `PaperLib.Matrix.HadamardConjecture` lattice-point reformulations, Remark 2.20 (`remarkMatrix4x5`), Corollary 2.21 (`isPartialHadamard_row_zero_iff_of_two_le`, `isPartialHadamard_row_zero_injective_cols_iff_of_two_le`), compiling discrepancy counterexamples, and Corollary 2.22 (`rowPairwiseDotProduct_eq_iff_sub_mem_span_ctComplementRows`). |
| `Papers/arxiv_2303_12713/Realization.lean` | Prescribed row dot-product realization over $\mathbb{R}$ (Theorem 2.23, `exists_isHadamardesque_rowPairwiseDotProduct`), Remark 2.24 non-uniqueness theorems, rational constant-modulus $\pm r$ realization (Theorem 2.25, `exists_rat_const_modulus_isHadamardesque`), irrational constant-modulus $\pm r$ realization (Corollary 2.26, `exists_irrational_const_modulus_isHadamardesque`), and Remark 2.27 mixed rational/irrational obstruction (`not_exists_const_modulus_of_rat_and_irrational`, `exists_unrealizable_const_modulus_target`). |
