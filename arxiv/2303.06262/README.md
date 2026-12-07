# Chromatic Numbers of Cayley Graphs of Abelian Groups: A Matrix Method

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan Cervantes and Mike Krebs, *Chromatic numbers of Cayley graphs of abelian groups: A matrix method* (`arXiv:2303.06262`, compiled source `main.tex`, `arXiv:2303.06262v2`). All definitions, constructions, lemmas, theorems, examples, and proofs are formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Chromatic numbers of Cayley graphs of abelian groups: A matrix method*
- **Author(s)**: Jonathan Cervantes, Mike Krebs
- **Copyright**: Copyright © 2023 Jonathan Cervantes, Mike Krebs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.06262 (`arXiv:2303.06262`); DOI: https://doi.org/10.1016/j.laa.2023.07.016; Linear Algebra and its Applications, Volume 676, 1 November 2023, Pages 277-295
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers Sections 1–3 of `main.tex` under standard Lean axioms, modeling abelian Cayley graphs (`Digraph.addCayley`), standardized abelian Cayley graphs (SACGs), and proper chromatic numbers (`Digraph.properChromaticNumber : ℕ∞`) on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Standardization & reductions (Section 1, Section 2.1)**: connected-component and de Bruijn–Erdős finite-subset reductions for abelian Cayley graphs, presentation of connected finite-degree abelian Cayley graphs as `M^SACG` for integer Heuberger matrices `M`, and the one-dimensional rank-one cycle classification (Example 2.1: `n = 0`, `|n| = 1`, `|n| = 2`, `|n| ≥ 3`).
- **Matrix operations & examples (Section 2.1)**: all six elementary column and row isomorphism operations (Lemma 2.6), characterizations by right multiplication in `GL (Fin r) ℤ` and left multiplication by signed permutation matrices, Heuberger matrices for `Cay(ℤ₃₅, {±6, ±10})` (Example 2.2), `Cay(ℤ, {±6, ±10, ±25})` (Example 2.3), arbitrary integer distance graphs (Example 2.4: forward and Smith-normal-form converse), and arbitrary circulant graphs (Example 2.5: forward, finite/infinite converses, and coprime minor-gcd characterizations).
- **Structural operations & homomorphisms (Sections 2.2–2.3)**: block-diagonal box products and Sabidussi's formula (Lemma 2.7), deletion of an all-zero row (Lemma 2.8), homomorphism pullbacks (Lemma 2.9), exact `ColumnCondition`/`GeneratorCondition` criteria for SACG homomorphisms, all six standard homomorphism operations (Lemma 2.10), and generalized signed row-collapsing homomorphisms.
- **Chromatic bounds & minimal polynomials (Section 2.4)**: bipartiteness via even column sums (Lemma 2.11), 3-colorability for non-coprime column sums (Lemma 2.12), the unit-distance root-39 graph (Example 2.13), the general minimal-polynomial 3-colorability criterion (Example 2.14), the Tomato Cage Theorem for rank-`1` matrices (Theorem 2.15), and the Eggleton–Erdős–Skilton two-distance graph (Example 2.16).
- **Payan's theorem (Section 3)**: the cube-with-diagonals graphs `Q_n^d`, Sokolová's theorem (Theorem 3.2: `χ(Q_n^d) = 4` for positive even `n`), and Payan's theorem (Theorem 3.1: `χ(X) ≠ 3` for every cube-like graph on `ℤ₂^n` and symmetrically on `Finset A`).

Two minor statement discrepancies in the compiled source—one sign mismatch in Example 2.3 and an unguarded "(not necessarily proper)" 3-coloring remark (Remark 3.3, following Theorem 3.2)—are disproved with explicit counterexamples and proved in sharply repaired forms; see [Formalization Notes](#formalization-notes).

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2303_06262`:

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2303_06262`](Papers/arxiv_2303_06262/) | Umbrella export | Re-exports all seven modules |
| [`Defs.lean`](Papers/arxiv_2303_06262/Defs.lean) | Sec. 1, Sec. 2.1 (Example 2.1) | `heubergerSubgroup`, `sacg`, `heubergerGraph`, `heubergerIsoAddCayley`, `addCayley_properChromaticNumber_eq_component`, `exists_heubergerGraph_properChromaticNumber_eq`, `example_cycle_*` |
| [`Isomorphisms.lean`](Papers/arxiv_2303_06262/Isomorphisms.lean) | Sec. 2.1 (Lemma 2.6) | `heubergerGraph_iso_{permuteCols,negCol,addCol,deleteCol,permuteRows,scaleRow_neg_one}`, `colElemReach_iff_exists_mul_GL`, `rowElemReach_iff_exists_signedPerm_mul` |
| [`DistanceCirculantExamples.lean`](Papers/arxiv_2303_06262/DistanceCirculantExamples.lean) | Sec. 2.1 (Examples 2.2–2.5) | `example_circulant`, `example_MX_erratum_ker_ne`, `example_MX_repaired_{hom,matrix}`, `example_arbitrary_distance_graph_{forward,converse}`, `example_arbitrary_circulant_graph_{forward,converse,converse_finite}`, `exists_GL_deleteLastCol_minorGcd_eq_one_iff_snf` |
| [`Operations.lean`](Papers/arxiv_2303_06262/Operations.lean) | Sec. 2.2–2.3 (Lemmas 2.7–2.10) | `lemma_block_structure`, `lemma_delete_row_all_zeroes`, `lemma_pullback`, `exists_sacg_addMonoidHom_and_digraphHom_iff`, `lemma_homomorphisms_{reduce_factor,add_rows,append_columns,append_zero_row,composition}`, `heubergerGraph_hom_signedRowMap`, `heubergerGraph_hom_rowSum` |
| [`ChromaticBounds.lean`](Papers/arxiv_2303_06262/ChromaticBounds.lean) | Sec. 2.4 (Lemmas 2.11–2.12, Theorem 2.15, Example 2.16) | `lemma_bipartite`, `lemma_column_sums_not_coprime`, `theorem_tree_guard`, `example_ees` |
| [`MinimalPolyExamples.lean`](Papers/arxiv_2303_06262/MinimalPolyExamples.lean) | Sec. 2.4 (Examples 2.13–2.14) | `example_chi_of_plane_root_39`, `finitePowerCayleyGraph_iso_minpolyShiftMatrix`, `example_minimal_polynomial`, `example_minimal_polynomial_directed` |
| [`Payan.lean`](Papers/arxiv_2303_06262/Payan.lean) | Sec. 3 (Theorems 3.1–3.2, Remark 3.3) | `cubeLikeGraph`, `cubeWithDiagonals`, `theorem_Sokolova`, `remark_Sokolova_nonproper_counterexample`, `remark_Sokolova_repaired_proper`, `theorem_Payan`, `theorem_Payan_finset` |

General paper-independent digraph infrastructure used here resides in `PaperLib.Combinatorics.Digraph.ProperColoring` and `PaperLib.Combinatorics.Digraph.AddCayley`.

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2303_06262
```

## Formalization Notes

This section records two minor statement discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2303.06262v2`) during formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with their formalized counterexamples and sharp repairs.

---

### 1. Kernel sign mismatch in Example 2.3 (`main.tex:374–381`)

- **Compiled claim (`main.tex:374–381`)**: For $W = \mathrm{Cay}(\mathbb{Z}, \{\pm 6, \pm 10, \pm 25\})$, taking $\varphi : \mathbb{Z}^3 \to \mathbb{Z}$ given by $e_1 \mapsto 6, e_2 \mapsto 10, e_3 \mapsto 25$, Example 2.3 states that $H = \ker(\varphi)$ is generated by $(5, -12, 6)^t$ and $(0, 5, -2)^t$, yielding the Heuberger matrix
  $$M = \begin{pmatrix} 5 & 0 \\ -12 & 5 \\ 6 & -2 \end{pmatrix}.$$
- **Discrepancy**: Under $\varphi(e_1) = 6$, $\varphi(e_2) = 10$, $\varphi(e_3) = 25$, the first column satisfies
  $$\varphi(5, -12, 6) = 5 \cdot 6 - 12 \cdot 10 + 6 \cdot 25 = 30 - 120 + 150 = 60 \neq 0,$$
  so $(5, -12, 6)^t \notin \ker(\varphi)$ and the column-generated subgroup does not equal $\ker(\varphi)$. (By contrast, replacing $e_1 \mapsto 6$ by $e_1 \mapsto -6$ preserves $\{\pm 6, \pm 10, \pm 25\}$ while making $\varphi'(-, -)$ vanish on $(5, -12, 6)^t$, so $M^{\mathrm{SACG}}$ itself remains isomorphic to $W$.)
- **Formalized disproof (`Papers/arxiv_2303_06262/DistanceCirculantExamples.lean`)**:
  - `Papers.arxiv_2303_06262.example_MX_erratum_col_not_mem_ker`: proves `![5, -12, 6] ∈ heubergerSubgroup zhu61025ClaimedMatrix` and `![5, -12, 6] ∉ (stdBasisToGroup ![6, 10, 25]).ker`.
  - `Papers.arxiv_2303_06262.example_MX_erratum_ker_ne`: proves `heubergerSubgroup zhu61025ClaimedMatrix ≠ (stdBasisToGroup ![6, 10, 25]).ker`.
- **Sharp repairs (`Papers/arxiv_2303_06262/DistanceCirculantExamples.lean`)**:
  - `Papers.arxiv_2303_06262.example_MX_repaired_hom`: negating the first generator image to $\varphi' : e_1 \mapsto -6, e_2 \mapsto 10, e_3 \mapsto 25$ yields `heubergerSubgroup zhu61025ClaimedMatrix = (stdBasisToGroup ![-6, 10, 25]).ker` and `Cay(ℤ, {±6, ±10, ±25}) ≅ zhu61025ClaimedMatrix^SACG`.
  - `Papers.arxiv_2303_06262.example_MX_repaired_matrix`: keeping the original homomorphism $\varphi : e_1 \mapsto 6, e_2 \mapsto 10, e_3 \mapsto 25$ and negating row `0` to `zhu61025RepairedMatrix = !![-5, 0; -12, 5; 6, -2]` gives `heubergerSubgroup zhu61025RepairedMatrix = (stdBasisToGroup ![6, 10, 25]).ker` and `Cay(ℤ, {±6, ±10, ±25}) ≅ zhu61025RepairedMatrix^SACG`.

---

### 2. Non-proper 3-colorings in Remark 3.3 (following Theorem 3.2, `main.tex:683–684`)

- **Compiled claim (`main.tex:683–684`)**: Remark 3.3 following Theorem 3.2 asserts that Sokolová's theorem ($\chi(Q_n^d) = 4$ for positive even $n$) can be restated as: *"In any (not necessarily proper) $3$-coloring of the vertices of an even-dimensional hypercube, there must exist two antipodal vertices, both of which are assigned the same color."*
- **Discrepancy**: Dropping properness renders the statement false for every dimension $n > 0$ (including every positive even $n$). Any map $c : \mathbb{Z}_2^n \to \mathbb{Z}_3$ determined by the first coordinate alone, such as $c(x) = 0$ when $x_1 = 0$ and $c(x) = 1$ when $x_1 = 1$, assigns distinct colors to every antipodal pair $x$ and $x + (1, \dots, 1)$. (Separately, the definition of $Q_n^d$ at `main.tex:675` assumes $n$ is a positive integer; in dimension $n = 0$, $w_0 = 0$, so $Q_0^d$ has a self-loop and is uncolorable, recorded explicitly in `Papers.arxiv_2303_06262.theorem_Sokolova_zero_dim`.)
- **Formalized disproof (`Papers/arxiv_2303_06262/Payan.lean`)**:
  - `Papers.arxiv_2303_06262.remark_Sokolova_nonproper_counterexample`: for every `n > 0`, constructs `c : (Fin n → ZMod 2) → Fin 3` such that `∀ x, c x ≠ c (x + fun _ ↦ 1)`.
- **Sharp repair (`Papers/arxiv_2303_06262/Payan.lean`)**:
  - `Papers.arxiv_2303_06262.remark_Sokolova_repaired_proper`: restricting `c` to be a *proper* `3`-coloring of the positive even-dimensional hypercube `Q_n` guarantees `∃ x, c x = c (x + fun _ ↦ 1)`.
