# Laplace Method for Calculate the Determinant of Cubic-Matrix of Order 2 and Order 3

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of:

> **Orgest Zaka and Armend Salihu**, *Laplace Method for calculate the Determinant of cubic-matrix
> of order 2 and order 3*, `arXiv:2307.00775v1` (`math.GM`), July 2023; published in *The Eurasia
> Proceedings of Science, Technology, Engineering & Mathematics* (2024).  
> Source: `https://arxiv.org/abs/2307.00775` (`ZakaSalihu-Paper2-03Jul2023.tex`)  
> DOI: `https://doi.org/10.55549/epstem.1566170`

## Formalization Notes

### 1. Cofactor Sign Factor in Laplace Expansions (Definition 5, Section 4, Theorems 1–3, and Algorithm P 1)

- **Source location (`arXiv:2307.00775v1`)**:
  - Section 3.2, Definition 5 (`ZakaSalihu-Paper2-03Jul2023.tex`, lines 463–469).
  - Section 4, boxed Laplace Expansion display (lines 565–581).
  - Section 4.1, Theorem 1 and proof (lines 585–748).
  - Section 4.2, Theorem 2, proof, Example 6, and Theorem 3 (lines 927–3314).
  - Section 4.3, Algorithm P 1, Step 7 (lines 3388–3404).
- **Statement in source**:
  For an $n \times n \times n$ cubic matrix $A = (a_{ijk})_{1 \le i,j,k \le n}$ with determinant
  $$\det(A) = \sum_{\sigma, \tau \in S_n} \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau) \prod_{r=1}^n a_{r, \sigma(r), \tau(r)},$$
  Definition 5 defines the cofactor of $A_{ijk}$ as
  $$C_{ijk} = (-1)^{i + j + k} M_{ijk},$$
  where $M_{ijk}$ is the determinant of the $(n-1) \times (n-1) \times (n-1)$ sub-cubic-matrix obtained by deleting the $i$-th horizontal layer, $j$-th vertical page, and $k$-th vertical layer. Section 4 (the boxed Laplace Expansion display, Theorem 1, Theorem 2, and Theorem 3) then states that for orders $n = 2$ and $n = 3$,
  $$\det(A) = \sum_{j,k} A_{ijk} C_{ijk} \quad (L_1), \qquad \det(A) = \sum_{i,k} A_{ijk} C_{ijk} \quad (L_2), \qquad \det(A) = \sum_{i,j} A_{ijk} C_{ijk} \quad (L_3).$$
  Similarly, Step 7 of Algorithm P 1 uses the sign factor $(-1)^{1 + x_1 + i + j}$ (for horizontal layer $x_1$), $(-1)^{1 + i + x_2 + j}$ (for vertical page $x_2$), and $(-1)^{1 + i + j + x_3}$ (for vertical layer $x_3$).
- **Explanation of discrepancy**:
  In the cubic permutation expansion $\det(A) = \sum_{\sigma,\tau \in S_n} \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau) \prod_{r=1}^n a_{r,\sigma(r),\tau(r)}$, fixing $r = i$ with $\sigma(i) = j$ and $\tau(i) = k$ decomposes $\sigma$ and $\tau$ into bijections $\sigma'$ and $\tau'$ on the remaining $n - 1$ indices with signs
  $$\operatorname{sgn}(\sigma) = (-1)^{(i - 1) + (j - 1)} \operatorname{sgn}(\sigma'), \qquad \operatorname{sgn}(\tau) = (-1)^{(i - 1) + (k - 1)} \operatorname{sgn}(\tau').$$
  Because there are two permutations, the two row-index sign factors $(-1)^{i - 1}$ cancel:
  $$\operatorname{sgn}(\sigma)\operatorname{sgn}(\tau) = (-1)^{2i - 2 + j + k} \operatorname{sgn}(\sigma')\operatorname{sgn}(\tau') = (-1)^{j + k} \operatorname{sgn}(\sigma')\operatorname{sgn}(\tau').$$
  Consequently, across all three slice families ($L_1$, $L_2$, and $L_3$), every minor $M_{ijk}$ enters $\det(A)$ with the unified sign $(-1)^{j + k}$ rather than $(-1)^{i + j + k}$:
  $$\det(A) = \sum_{j,k} (-1)^{j + k} A_{ijk} M_{ijk} = \sum_{i,k} (-1)^{j + k} A_{ijk} M_{ijk} = \sum_{i,j} (-1)^{j + k} A_{ijk} M_{ijk}.$$
  Since $C_{ijk} = (-1)^i (-1)^{j + k} M_{ijk}$, expanding along horizontal layer $i$ with the unadjusted cofactors $C_{ijk}$ yields
  $$\sum_{j,k} A_{ijk} C_{ijk} = (-1)^i \det(A),$$
  which agrees with $\det(A)$ when $i$ is even ($i = 2$) and negates $\det(A)$ when $i$ is odd ($i = 1$ or $i = 3$). Along vertical page $j$ ($L_2$) and vertical layer $k$ ($L_3$), each $(i, \cdot)$ summand in $\sum A_{ijk} C_{ijk}$ differs from the true summand $(-1)^{j + k} A_{ijk} M_{ijk}$ by $(-1)^i$. In Algorithm P 1, the sign factor $(-1)^{1 + x_1 + i + j}$ equals $(-1)^{i + j}$ for odd slice indices $x_1 \in \{1, 3\}$ and $-(-1)^{i + j}$ for $x_1 = 2$, negating $\det(A)$ at $x_1 = 2$. (In addition, the displayed intermediate formulas in the proofs of Theorem 1 and Theorem 2—as well as in Example 6—contain minor typographical sign/index slips in individual terms, such as $+a_{212}a_{121}$ in Eq. (5) at line 671 and $a_{122}a_{221}$ in Eq. (8) at line 742 of the proof of Theorem 1, while the stated final values $-3$ in Example 5 and $326$ in Example 6 are exact.)
- **Lean counterexamples**:
  In `Papers/arxiv_2307_00775/ExamplesAndCounterexamples.lean`, using the paper's own real-valued cubic matrices over $\mathbb{R}$:
  1. `Papers.arxiv_2307_00775.example1_unadjusted_cofactor_ne`: for the $2 \times 2 \times 2$ real cubic matrix $A$ of Example 1, $\det(A) = -3$, whereas $\sum_{j,k} A_{1jk} C_{1jk} = 3 \neq -3$.
  2. `Papers.arxiv_2307_00775.example2_unadjusted_cofactor_ne`: for the $3 \times 3 \times 3$ real cubic matrix $A$ of Example 2, $\det(A) = 326$, whereas $\sum_{j,k} A_{1jk} C_{1jk} = -326 \neq 326$.
  3. `Papers.arxiv_2307_00775.example1_algorithmP1_slice1_ne` and `Papers.arxiv_2307_00775.example2_algorithmP1_slice1_ne`: evaluating the literal Algorithm P 1 horizontal recurrence at slice index $x_1 = 2$ (0-based `s = 1`) yields $3 \neq -3$ on Example 1 and $-326 \neq 326$ on Example 2.
- **Amended statements**:
  Defining the unified Laplace cofactor $\widetilde{C}_{ijk} = (-1)^{j + k} M_{ijk}$ (`Papers.arxiv_2307_00775.laplaceCofactor`), we prove the repaired Laplace expansions for arbitrary positive order $n + 1$ over any commutative ring (`Papers.arxiv_2307_00775.cubicDet_eq_sum_horizontalLayer`, `cubicDet_eq_sum_verticalPage`, `cubicDet_eq_sum_verticalLayer`), for orders $2$ and $3$ (`Papers.arxiv_2307_00775.laplaceOrder2`, `laplaceOrder3`, `laplaceExpansionThm_order2_and_order3`), and for the recursive algorithm (`Papers.arxiv_2307_00775.det3DLaplace_eq_cubicDet`).

## Source & Attribution

- **Title**: *Laplace Method for calculate the Determinant of cubic-matrix of order 2 and order 3*
- **Author(s)**: Orgest Zaka, Armend Salihu
- **Copyright**: Copyright © 2023 Orgest Zaka, Armend Salihu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00775 (`arXiv:2307.00775v1`); DOI: https://doi.org/10.55549/epstem.1566170; The Eurasia Proceedings of Science, Technology, Engineering & Mathematics 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Boundary Disclosures

Every formalizable definition, theorem, worked example (`Examples 1–6`), and recursive algorithm
(`Algorithm P 1`) in the compiled source `ZakaSalihu-Paper2-03Jul2023.tex`
(Sections 2–4) is formalized in `Papers.arxiv_2307_00775` atop `Mathlib` under standard Lean
axioms. Two scope and formalization notes apply:

1. **General commutative-ring and arbitrary-order generality**: While the source paper focuses on
   orders $2$ and $3$ over $\mathbb{R}$ or a field $F$, the core carrier `CubicMatrix n R`, the
   permutation-expansion determinant `cubicDet`, minors `minor`, cofactors `cofactor` and
   `laplaceCofactor`, the three Laplace expansion theorems (`cubicDet_eq_sum_horizontalLayer`,
   `cubicDet_eq_sum_verticalPage`, `cubicDet_eq_sum_verticalLayer`), and the recursive algorithm
   `det3DLaplace` are formalized for arbitrary positive orders $n + 1$ over any commutative ring
   `R`, with specializations to $n = 2, 3$ and $R = \mathbb{R}$ matching the source statements and
   examples.
2. **Cofactor sign discrepancy (`## Formalization Notes`)**: Definition 5 defines
   $C_{ijk} = (-1)^{i + j + k} M_{ijk}$ (in 1-based indexing), whereas in the cubic permutation
   expansion $\sum_{\sigma,\tau \in S_n} \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau)\prod_r A_{r,\sigma(r),\tau(r)}$
   the two row-index signs $(-1)^{i - 1}$ cancel, so every minor $M_{ijk}$ carries the sign
   $(-1)^{j + k}$ across all three slice expansions ($L_1$, $L_2$, and $L_3$). Both the exact
   signed identities for Definition 5's `cofactor` and the repaired Laplace expansions using
   `laplaceCofactor A i j k = (-1)^{j + k} M_{ijk}` are proved, together with compiling
   counterexamples on the paper's `Example 1` and `Example 2` matrices over $\mathbb{R}$.

## Module Overview & Source Correspondence

| Source section & label | Module (`Papers/arxiv_2307_00775/...`) | Main declarations |
|:--- |:--- |:--- |
| Sections 2.1–2.3 (Definitions 1–3), Sections 3.1–3.2 (Definitions 4–5) | `Defs.lean` | `Matrix3D`, `CubicMatrix`, `horizontalLayer`, `verticalPage`, `verticalLayer`, `orderOneEquiv`, `transposePageLayer`, `cubicDet`, `cubicDet2`, `cubicDet3`, `cubicDet_two_eq`, `cubicDet_three_eq`, `submatrix3D`, `minor`, `cofactor`, `laplaceCofactor`, `cofactor_eq_laplaceCofactor` |
| Section 4 (boxed Laplace Expansion display, general order) | `LaplaceGeneral.lean` | `cubicDet_eq_sum_horizontalMinor`, `cubicDet_eq_sum_horizontalLayer`, `cubicDet_eq_sum_verticalPageMinor`, `cubicDet_eq_sum_verticalPage`, `cubicDet_eq_sum_verticalLayerMinor`, `cubicDet_eq_sum_verticalLayer`, `sum_horizontalLayer_mul_cofactor`, `sum_verticalPage_mul_cofactor`, `sum_verticalLayer_mul_cofactor` |
| Section 4.1 (Theorem 1), Section 4.2 (Theorems 2 and 3), Section 4.3 (`Algorithm P 1`) | `LaplaceOrder2And3.lean` | `laplaceOrder2`, `laplaceOrder2_L1_0`, `laplaceOrder2_L1_1`, `laplaceOrder2_L2_0`, `laplaceOrder2_L2_1`, `laplaceOrder2_L3_0`, `laplaceOrder2_L3_1`, `laplaceOrder3`, `laplaceOrder3_L1_explicit`, `laplaceOrder3_L2_explicit`, `laplaceOrder3_L3_explicit`, `laplaceExpansionThm_order2_and_order3`, `ExpansionAxis`, `det3DLaplace`, `det3DLaplaceBounded`, `det3DLaplace_eq_cubicDet`, `det3DLaplaceLiteralP1Horizontal` |
| Examples 1–6 & counterexamples | `ExamplesAndCounterexamples.lean` | `example1Matrix`, `cubicDet_example1Matrix`, `example2Matrix`, `cubicDet_example2Matrix`, `minor_example2Matrix_0_0_0`, `minor_example2Matrix_0_1_2`, `cofactor_example2Matrix_0_0_0`, `cofactor_example2Matrix_0_1_2`, `example5_all_expansions`, `example6_all_expansions`, `example1_unadjusted_cofactor_ne`, `example2_unadjusted_cofactor_ne`, `example1_algorithmP1_slice1_ne`, `example2_algorithmP1_slice1_ne` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2307_00775`
- `lake exe axioms --module Papers.arxiv_2307_00775`
