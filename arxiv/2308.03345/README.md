# Formalization of `arXiv:2308.03345`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the shape of correlation matrices for unitaries*
- **Author(s)**: Michiya Mori
- **Copyright**: Copyright © 2024 Michiya Mori (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.03345 (`arXiv:2308.03345v2`); DOI: https://doi.org/10.7146/math.scand.a-142800; *Mathematica Scandinavica*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions ($\mathcal{D}(n)$, $\mathcal{D}_{\mathrm{fin}}(n)$, $\mathcal{G}(n)$, $\mathcal{F}_{\mathrm{fin}}(n)$) and compiled formal statements and proofs in Sections 1–2 of `main.tex` (`arXiv:2308.03345`), including the non-compactness corollary $n_3 \le 8$ answering Problem 1.3 (Problems 1.1–1.4 themselves are open research questions). Every theorem—including the Bhat–Nayak–Shankar four-symmetry factorization in Type $\mathrm{II}_1$ von Neumann algebras and the AFD Type $\mathrm{II}_1$ factor construction via $L(S_\infty)$—is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Summary of Main Results

| Source Location | Lean Declaration | Mathematical Content |
| :--- | :--- | :--- |
| Abstract & Sec. 1 ($\mathcal{F}_{\mathrm{fin}}(n)$) | [`Papers.arxiv_2308_03345.unitaryCorrelationMatricesFin`](Papers/arxiv_2308_03345/Defs.lean) | $n \times n$ unitary correlation matrices $(\tau(U_j^* U_i))$ in finite-dimensional concrete von Neumann algebras |
| Sec. 1 ($\mathcal{G}(n), \mathcal{D}_{\mathrm{fin}}(n), \mathcal{D}(n)$ & Problems 1.1–1.4) | [`Papers.arxiv_2308_03345.unitaryCorrelationMatrices`](Papers/arxiv_2308_03345/Defs.lean), [`Papers.arxiv_2308_03345.projCorrelationMatricesFin`](Papers/arxiv_2308_03345/Defs.lean), [`Papers.arxiv_2308_03345.projCorrelationMatrices`](Papers/arxiv_2308_03345/Defs.lean), [`Papers.arxiv_2308_03345.minNonCompactProjDim`](Papers/arxiv_2308_03345/Defs.lean), [`Papers.arxiv_2308_03345.minNonDenseProjDim`](Papers/arxiv_2308_03345/Defs.lean), [`Papers.arxiv_2308_03345.minNonCompactUnitaryDim`](Papers/arxiv_2308_03345/Defs.lean), [`Papers.arxiv_2308_03345.minNonDenseUnitaryDim`](Papers/arxiv_2308_03345/Defs.lean) | Unitary and projection correlation matrix sets over finite and finite-dimensional concrete von Neumann algebras, compactness/closedness equivalence, and the threshold dimensions $n_1, n_2, n_3, n_4 \in \mathbb{N}_\infty$ |
| Sec. 2 (faithful reduction) | [`Papers.arxiv_2308_03345.mem_unitaryCorrelationMatricesFin_iff_faithful`](Papers/arxiv_2308_03345/Defs.lean) | Reduction of general tracial states in $\mathcal{F}_{\mathrm{fin}}(n)$ to faithful tracial states on nontrivial finite-dimensional algebras |
| Sec. 2, Lemma | [`Papers.arxiv_2308_03345.unitary_isSelfAdjoint_tfae`](Papers/arxiv_2308_03345/Main.lean) | Equivalence of $U = U^*$, unitarity of $(U + i I)/\sqrt{2}$, and $\exists V \in \mathcal{U}(M),\ \sqrt{2}\mathrm{Re}\,\tau(U^* V) - \mathrm{Im}\,\tau(U - \sqrt{2} V) = 2$ |
| Sec. 2, Lemma (BNS Prop. 3.12) | [`VonNeumannAlgebra.exists_four_symmetries_prod_eq_exp_of_isTypeII1`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/VonNeumannAlgebra/SymmetryProduct.lean) | Factorization $S_1 S_2 S_3 S_4 = e^{2\pi i \kappa} I$ into four self-adjoint unitaries in any Type $\mathrm{II}_1$ von Neumann algebra |
| Sec. 2, determinant remark | [`Matrix.det_prod_selfAdjoint_unitary_eq_one_or_neg_one`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/VonNeumannAlgebra/SymmetryProduct.lean), [`VonNeumannAlgebra.not_prod_selfAdjoint_unitaries_eq_exp_of_finiteDimensional`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/VonNeumannAlgebra/SymmetryProduct.lean) | Determinant $\pm 1$ obstruction in $M_n(\mathbb{C})$ and impossibility of $S_1 \cdots S_m = e^{2\pi i \kappa} I$ for irrational $\kappa$ in finite-dimensional von Neumann algebras |
| Sec. 2, Theorem & Sec. 1 ($n_3 \le 8$) | [`Papers.arxiv_2308_03345.not_isClosed_unitaryCorrelationMatricesFin`](Papers/arxiv_2308_03345/Main.lean), [`Papers.arxiv_2308_03345.not_isCompact_unitaryCorrelationMatricesFin`](Papers/arxiv_2308_03345/Main.lean), [`Papers.arxiv_2308_03345.minNonCompactUnitaryDim_le_eight`](Papers/arxiv_2308_03345/Main.lean) | Non-closure and non-compactness of $\mathcal{F}_{\mathrm{fin}}(n)$ in $M_n(\mathbb{C})$ for every $n \ge 8$, yielding $n_3 \le 8$ |
| Witness & boundary checks | [`Papers.arxiv_2308_03345.exists_mem_unitaryCorrelationMatrices_not_mem_fin`](Papers/arxiv_2308_03345/Main.lean), [`Papers.arxiv_2308_03345.isClosed_unitaryCorrelationMatricesFin_zero`](Papers/arxiv_2308_03345/Main.lean), [`Papers.arxiv_2308_03345.isCompact_unitaryCorrelationMatricesFin_one`](Papers/arxiv_2308_03345/Main.lean), [`Papers.arxiv_2308_03345.two_le_minNonCompactUnitaryDim`](Papers/arxiv_2308_03345/Main.lean) | Strict inclusion $\mathcal{F}_{\mathrm{fin}}(n) \subsetneq \mathcal{G}(n)$ for $n \ge 8$, closure/compactness at $n = 0, 1$, and $2 \le n_3$ |

## Module Overview

- [`Papers.arxiv_2308_03345`](Papers/arxiv_2308_03345/): Umbrella module re-exporting all formalization definitions and results.
- [`Papers.arxiv_2308_03345.Defs`](Papers/arxiv_2308_03345/Defs.lean): Correlation matrices, the sets $\mathcal{F}_{\mathrm{fin}}(n)$, $\mathcal{G}(n)$, $\mathcal{D}_{\mathrm{fin}}(n)$, and $\mathcal{D}(n)$, entrywise norm bounds, projection finiteness of finite-dimensional von Neumann algebras, and the faithful-support tracial reduction.
- [`Papers.arxiv_2308_03345.Main`](Papers/arxiv_2308_03345/Main.lean): Three-way symmetry characterization, AFD approximation of correlation matrices from $L(S_\infty)$, non-closure of $\mathcal{F}_{\mathrm{fin}}(n)$ for $n \ge 8$, and strict separation from $\mathcal{G}(n)$.
