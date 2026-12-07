# On the range of fractal interpolation functions (`arXiv:2311.09515v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bogdan Anghelina, Radu Miculescu, and María Antonia Navascués, *On the range of fractal interpolation functions* (`arXiv:2311.09515v1`), including the underlying metric-space Hutchinson–Barnsley attractor localization module in `PaperLib`.

## Source & Attribution

- **Title**: *On the range of fractal interpolation functions*
- **Author(s)**: Bogdan Anghelina, Radu Miculescu, María Antonia Navascués
- **Copyright**: Copyright © 2023 Bogdan Anghelina, Radu Miculescu, María Antonia Navascués (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09515 (`arXiv:2311.09515v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalized from the compiled LaTeX source `On_the_range_of_fractal_interpolation_functions.tex` (`arXiv:2311.09515v1`, 2023-11-15) for $n = m + 2 \ge 2$ subintervals ($m + 3$ interpolation nodes $(x_0, y_0), \dots, (x_{m+2}, y_{m+2})$).

## Module Map

| Module | Scope |
| --- | --- |
| `PaperLib.Dynamics.IteratedFunctionSystem.AttractorLocalization` | General closed-ball localization coverings $\bigcup_{i} B[\gamma_i, r_i]$ for finite hyperbolic IFSs on complete metric spaces, uniform-radius bounds, and Hausdorff convergence as branch contraction factors tend to $0$. |
| `Papers.arxiv_2311_09515.Preliminaries` | Minimal Lipschitz constants `lipConst`, finite-union suprema (Lemma 2.1), fractal/Hutchinson operators and Picard convergence (Definition 2.1, Proposition 2.1), and closed-ball attractor localization (Theorem 2.1). |
| `Papers.arxiv_2311_09515.Framework` | Affine fractal interpolation IFSs on `Dynamics.WeightedSkewProd ℝ ℝ θ`, unique continuous affine FIFs, exact fixed points $\gamma_k$, exact Lipschitz constants $\mathrm{Lip}(f_k) = \max\{d_k, a_k + \theta |c_k|\} < 1$ (Proposition 3.1, Remark 3.1), and closed rhombi $R[(x, y), r]$ with vertical span $y \pm r/\theta$ (Remark 3.2). |
| `Papers.arxiv_2311_09515.RangeInclusion` | Rhombus coverings $\mathcal{C}_\mathcal{S}$ of $G_f$ (Theorem 3.1), range enclosures $\mathrm{Im}(f) \subseteq [A, B]$ (Theorem 3.2), and product rectangle enclosures $G_f \subseteq [a, b] \times [A, B]$ (Corollary 3.1). |
| `Papers.arxiv_2311_09515.IteratedCoverings` | Recursive composition formulas for $f_{k_1} \circ \dots \circ f_{k_p}$ (Remark 3.4), iterated rhombus coverings $\mathcal{C}_{p+1}$ with $\lim_{p\to\infty} h(\mathcal{C}_{p+1}, G_f) = 0$ (Remark 3.3), and iterated range enclosures $\mathrm{Im}(f) \subseteq [A_{p+1}, B_{p+1}]$. |
| `Papers.arxiv_2311_09515.Examples` | Concrete instantiations of Theorem 3.2 (both for $\mathcal{S}_1$ and for arbitrary iterated systems $\mathcal{S}_{p+1}$, in particular $p + 1 \in \{1, \dots, 5\}$) on Frameworks 1, 2, and 3 of Section 4. |

## Paper-to-Lean Correspondence

| Paper Result (`arXiv:2311.09515v1`) | Lean Declaration(s) |
| --- | --- |
| Lemma 2.1 | `Papers.arxiv_2311_09515.sSup_iUnion_eq_sup'` |
| Definition 2.1 | `Papers.arxiv_2311_09515.fractalOperator` |
| Proposition 2.1 | `Papers.arxiv_2311_09515.contractingWith_fractalOperator`, `existsUnique_attractor`, `tendsto_iterate_fractalOperator` |
| Theorem 2.1 | `Papers.arxiv_2311_09515.attractor_subset_localization` |
| Section 3 affine FIF & fixed points $\gamma_k$ | `Papers.arxiv_2311_09515.affineFIF`, `continuous_affineFIF`, `affineFIF_node`, `toProd_image_attractor_eq_graphAffineFIF`, `fixedPoint`, `affineMap_fixedPoint`, `eq_fixedPoint_of_isFixedPt` |
| Proposition 3.1 & Remark 3.1 | `Papers.arxiv_2311_09515.lipConst_weightedGeneralAffineMap`, `lipConst_weightedAffineMap`, `lipConst_weightedAffineMap_lt_one` |
| Remark 3.2 | `Papers.arxiv_2311_09515.rhombus`, `rhombusVertices`, `sSup_snd_rhombus`, `sInf_snd_rhombus` |
| Theorem 3.1 | `Papers.arxiv_2311_09515.graphCovering`, `graphAffineFIF_subset_graphCovering` |
| Remark 3.3 | `Papers.arxiv_2311_09515.iteratedGraphCovering`, `graphAffineFIF_subset_iteratedGraphCovering`, `tendsto_hausdorffDist_iteratedGraphCovering` |
| Remark 3.4 | `Papers.arxiv_2311_09515.compCoeff_cons`, `compCoeff_singleton`, `listFoldr_affineMap_eq_generalAffineMap` |
| Theorem 3.2 | `Papers.arxiv_2311_09515.rangeLowerBound`, `rangeUpperBound`, `image_affineFIF_subset_Icc`, `image_affineFIF_subset_iterated_Icc` |
| Corollary 3.1 | `Papers.arxiv_2311_09515.graphAffineFIF_subset_Icc_prod` |
| Section 4 (Frameworks 1, 2, 3) | `Papers.arxiv_2311_09515.image_framework1FIF_subset_Icc`, `image_framework1FIF_subset_iterated_Icc`, `image_framework2FIF_subset_Icc`, `image_framework2FIF_subset_iterated_Icc`, `image_framework3FIF_subset_Icc`, `image_framework3FIF_subset_iterated_Icc` |
