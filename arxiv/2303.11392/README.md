# Characterizing Rothe Diagrams

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ben Gillen and Jonathan Michala, *Characterizing Rothe Diagrams* (`arXiv:2303.11392`, submitted March 20, 2023).

## Source & Attribution

- **Title**: *Characterizing Rothe Diagrams*
- **Author(s)**: Ben Gillen, Jonathan Michala
- **Copyright**: Copyright © 2023 Ben Gillen, Jonathan Michala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.11392 (`arXiv:2303.11392v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, corollaries, and theorems in Sections 1–4 of the paper (`main.tex`, up to `\end{document}`) are formalized with zero `sorry`s under standard Lean axioms. Non-empty column hypotheses in the free-column placement characterization of Section 4 (`existsUnique_rotheDiagram_placement_iff`, mirroring the Abstract and Section 1/Section 4 standing convention) are stated explicitly, and an illustrative empty-column example (`freeColsWithEmptyExample`) is included alongside the Section 4 examples.

## Section-to-Module Mapping

| Paper Section / Result | Source Reference | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| §1 Finitary permutations, Rothe diagrams, Lehmer bijection, toy diagrams | `main.tex` §1, `fig:rothe`, `fig:non_rothe_examples` | [`Basic.lean`](Papers/arxiv_2303_11392/Basic.lean): `FinitaryPosPerm`, `rotheDiagram`, `IsRotheDiagram`, `rowCountFinsupp`, `existsUnique_rotheDiagram_of_rowCount`, `exRothe152869347`, `exRothe231`, `exD1`, `exD2` |
| §2 Death rays & §2.1 Southwest rule | `main.tex` §2 (`lem:sw_dot`), §2.1 | [`Basic.lean`](Papers/arxiv_2303_11392/Basic.lean): `IsDeathRayOrigin`, `mem_rotheDiagram_iff_deathRayOrigin`, `mem_rotheDiagram_iff_not_hit_by_deathRay`, `IsSouthwest`, `isSouthwest_rotheDiagram` |
| §2.2 Dot and popping rules | `main.tex` §2.2 (`pd=>dot`, `fig:main_dot`, `fig:main_va`) | [`DotAndPopping.lean`](Papers/arxiv_2303_11392/DotAndPopping.lean): `rowDotCol`, `colDotRow`, `rowDots`, `colDots`, `IsDotted`, `isDotted_rotheDiagram`, `rowDots_eq_colDots_rotheDiagram`, `IsVerticalPopping`, `IsHorizontalPopping`, `isDotted_iff_isVerticalPopping_and_isHorizontalPopping` |
| §2.3 Numbering condition | `main.tex` §2.3 (`ex:num`, `number_prop`, `fig:main_number`) | [`NumberingAndStepOut.lean`](Papers/arxiv_2303_11392/NumberingAndStepOut.lean): `hLabel`, `vLabel`, `IsEnumerated`, `isEnumerated_rotheDiagram`, `isEnumerated_exRothe152869347`, `isEnumerated_exD1`, `not_isEnumerated_exD2` |
| §2.4 Step-out avoidance | `main.tex` §2.4 (`prop:stepout`) | [`NumberingAndStepOut.lean`](Papers/arxiv_2303_11392/NumberingAndStepOut.lean): `IsStepOut`, `IsStepOutAvoiding`, `add_two_le_hLabel_rotheDiagram`, `isStepOutAvoiding_rotheDiagram`, `not_isStepOutAvoiding_exD1` |
| §2.5 Empty cell gap rule | `main.tex` §2.5 (`fig:basement`, `fig:finals`, `fig:ecg_main`) | [`DotAndPopping.lean`](Papers/arxiv_2303_11392/DotAndPopping.lean): `hasBubbleWithBasement`, `finalCol`, `IsFinalBubble`, `gapBoxFinalBubbles`, `IsEmptyCellGap`, `isEmptyCellGap_rotheDiagram`, `exRothe152869347_gapBox_d`, `exRothe152869347_gapBoxes` |
| §3 Characterizations: `(i) ↔ (ii)`, `(i) ↔ (iii)`, `(i) ↔ (iv)`, `(i) ↔ (v)`, Theorem `thm:main` | `main.tex` §1 (`thm:main`), §3 (`thm:DC+NC`, `thm:enum_step_out`) | [`DotAndPopping.lean`](Papers/arxiv_2303_11392/DotAndPopping.lean): `isRotheDiagram_iff_verticalPopping_and_emptyCellGap`, `isRotheDiagram_iff_dotted_and_southwest`; [`NumberingAndStepOut.lean`](Papers/arxiv_2303_11392/NumberingAndStepOut.lean): `isRotheDiagram_iff_enumerated_and_stepOutAvoiding`; [`MainTheorem.lean`](Papers/arxiv_2303_11392/MainTheorem.lean): `isRotheDiagram_iff_dotted_and_enumerated`, `rotheDiagram_tfae`, `rules_nonvacuity_and_independence` |
| §4 Free columns & placement characterization | `main.tex` §1 (`cor:free_columns`), §4 (`fig:free_cols`) | [`FreeColumns.lean`](Papers/arxiv_2303_11392/FreeColumns.lean): `IsPlacement`, `placedDiagram`, `freeColHLabel`, `IsEnumeratedFreeCols`, `IsFreeColsStepOutAvoiding`, `existsUnique_rotheDiagram_placement_iff`, `freeColsExample`, `placedDiagram_freeColsExample`, `placedDiagram_freeColsExample_ne_perm251463`, `freeColsBadExample` |

## Companion Notes

- [Formalization Notes](#formalization-notes) records the Section 4 `fig:free_cols` permutation-label discrepancy
  ($\mathbb{D}(2514736)$ vs. $\mathbb{D}(251463)$, with counterexample) and the Section 2.5
  gap-box subscript typo ($\mathcal{B}_{(6, 7)}$ vs. $\mathcal{B}_{(7, 7)}$), verified against
  the compiled source.

## Formalization Notes

### Statement Discrepancies

### 1. Section 4 permutation label for the free-column placement example (`fig:free_cols`)

- **Source location**: `main.tex` (`arXiv:2303.11392`, submitted March 20, 2023), Section 4 example (lines 1238–1244), `fig:free_cols` caption (line 1284), and the placement summary (line 1302).
- **Discrepancy**: The text and caption state that placing the ordered free columns
  $C = [\{1, 2\}, \{2, 4, 5\}, \{2\}, \{5\}]$ in columns $1, 3, 4, 6$ produces the Rothe diagram
  $\mathbb{D}(251463)$, whereas the TikZ diagram in `fig:free_cols` (lines 1281–1282) depicts
  the 7 bubbles $\{(1, 1), (2, 1), (2, 3), (2, 4), (4, 3), (5, 3), (5, 6)\}$. Placing $C$ at
  $(1, 3, 4, 6)$ produces $\mathbb{D}(2514736)$ rather than $\mathbb{D}(251463)$: in
  $w = 251463$, $w_5 = 6$, so $(5, 6)$ is a death-ray origin rather than an inversion cell and
  is absent from $\mathbb{D}(251463)$ (which has 6 bubbles, not 7).
- **Formalization & Counterexample**: In [`FreeColumns.lean`](Papers/arxiv_2303_11392/FreeColumns.lean),
  `placedDiagram_freeColsExample` proves that placing `freeColsExample` at `![1, 3, 4, 6]` equals
  `rotheDiagram perm2514736` ($w = 2514736$), `unique_rotheDiagram_placement_freeColsExample`
  proves uniqueness of this placement, and `placedDiagram_freeColsExample_ne_perm251463` proves
  that `(5, 6) ∈ placedDiagram freeColsExample ![1, 3, 4, 6]` while `(5, 6) ∉ rotheDiagram
  perm251463`, establishing `placedDiagram freeColsExample ![1, 3, 4, 6] ≠ rotheDiagram perm251463`.

### 2. Section 2.5 gap-box subscript in the $\mathbb{D}(152869347)$ example (`fig:ecg_main`)

- **Source location**: `main.tex` (`arXiv:2303.11392`, submitted March 20, 2023), Section 2.5 example (line 982) and `fig:ecg_main` (lines 1009–1010).
- **Discrepancy**: The example text refers to box $d$ as $\mathcal{B}_{(7, 7)}$, whereas row $7$ of
  $\mathbb{D}(152869347)$ is empty (`(7, 7) ∉ exRothe152869347`) and `fig:ecg_main` draws the
  box $\mathcal{B}_{(6, 7)}$ below row $6$ spanning columns $4$ to $6$ (corresponding to the gap
  between bubbles $(6, 4)$ and $(6, 7)$ of $\mathbb{D}(152869347)$).
- **Formalization & Counterexample**: In [`DotAndPopping.lean`](Papers/arxiv_2303_11392/DotAndPopping.lean),
  `exRothe152869347` matches `rotheDiagram perm152869347` (`rotheDiagram_perm152869347`),
  `exRothe152869347_gapBox_d` proves `(6, 7) ∈ exRothe152869347`,
  `(7, 7) ∉ exRothe152869347`, and `(gapBoxFinalBubbles exRothe152869347 6 4 2).card = 2`,
  `exRothe152869347_gapBoxes` verifies all six gap-box counts in the Section 2.5 example, and
  `isEmptyCellGap_exRothe152869347` verifies the empty cell gap rule across all gaps of
  $\mathbb{D}(152869347)$.

### Routine Formalization Hypotheses

- **Gap-box coordinate order in Section 2.5**: In Section 2.5 (`main.tex`, line 975), the displayed
  set-builder expression for $\mathcal{B}_{(i_0, w_0 + n + 1)}$ prints
  $\mathbb{Z}^{\ge 0} \times \mathbb{Z}^+$ with the two factors swapped relative to the text
  ("below the $i_0$th row and bounded inclusively by the $w_0$th and $(w_0 + n)$th columns", line
  973) and `fig:ecg_main`. In [`DotAndPopping.lean`](Papers/arxiv_2303_11392/DotAndPopping.lean), `gapBoxFinalBubbles`
  uses `Finset (ℕ+ × ℕ)` in `(row, col)` order matching the rest of the paper.
- **Nonempty free columns in `cor:free_columns`**: Corollary `cor:free_columns` in Section 1 (line 506) and Section 4 (line 1322) omits repeating "non-empty" in the displayed corollary statement, while the Abstract (line 356) and Section 1 overview (line 512) explicitly specify sets of nonempty columns. In [`FreeColumns.lean`](Papers/arxiv_2303_11392/FreeColumns.lean), `existsUnique_rotheDiagram_placement_iff` takes the explicit standing hypothesis `∀ α ∈ C, α.Nonempty`, and `existsUnique_rotheDiagram_placement_freeColsWithEmptyExample` illustrates why `IsEnumeratedFreeCols` requires nonempty columns (`C = [{1, 2}, ∅, {2}]` still admits a unique Rothe-diagram placement `![1, 2, 3]`, producing $\mathbb{D}(2413)$).
