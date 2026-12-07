# Products of Multidimensional Matrices, Stochastic Matrices, and Permanents

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. A. Taranenko's preprint *Products of multidimensional matrices, stochastic matrices, and permanents* (`arXiv:2303.17278v1`, March 30, 2023).

## Formalization Notes

### Statement Notes and Sharp Repairs for `arXiv:2303.17278v1`

All references below are to the compiled LaTeX source (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex`) of A. A. Taranenko, *Products of multidimensional matrices, stochastic matrices, and permanents*, `arXiv:2303.17278v1` (dated March 30, 2023).

### 1. Section 1 (line 65): Degree of stochasticity in the orthogonal-array correspondence when $k \neq 2t$

- **Source location**: Section 1 (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex:65`, `arXiv:2303.17278v1`): "There is also a correspondence between a $t-(n,k,\lambda)$ orthogonal array $R$ and a $k$-dimensional $t$-stochastic matrix $\frac{1}{\lambda} M$ of order $n$: an entry $m_{\alpha_1, \ldots, \alpha_k}$ of the matrix $M$ is equal to the number of appearances of the row $(\alpha_1, \ldots, \alpha_k)$ in the array $R$."
- **Discrepancy**: By the definition of a plane in Section 1 (line 50), fixing $t$ coordinates of a $k$-dimensional multi-index and letting the remaining $k - t$ coordinates vary defines a $(k - t)$-dimensional plane rather than a $t$-dimensional plane. Thus the condition that every $t$-tuple in every $t$-column subset of $R$ appears $\lambda$ times is equivalent to $\frac{1}{\lambda} M$ being $(k - t)$-stochastic rather than $t$-stochastic whenever $k \neq 2t$ (for example, the $2-(2, 3, 1)$ orthogonal array obtained from addition in $\mathbb{Z}_2$ has a $(3 - 2) = 1$-stochastic row-count matrix whose $2$-plane sums equal $2$ rather than $1$).
- **Lean counterexample and repairs** (`Papers/arxiv_2303_17278/Designs.lean`):
  - Counterexample (`t = 2, n = 2, k = 3, λ = 1` from `LatinSquare.add (Fin 2)`): `Papers.arxiv_2303_17278.oa_t_stochastic_counterexample`.
  - Repaired two-way `(k - t)`-stochastic correspondence and converse realization: `Papers.arxiv_2303_17278.IsOrthogonalArray.isKStochastic`, `Papers.arxiv_2303_17278.isOrthogonalArray_of_isKStochastic`, `Papers.arxiv_2303_17278.isOrthogonalArray_iff_isKStochastic`, and `Papers.arxiv_2303_17278.IsKStochastic.exists_orthogonalArray` (together with `Papers.arxiv_2303_17278.IsOrthogonalArray.isKStochastic_self` when $k = 2t$).

### 2. Proposition 6(1) (Section 2): Associativity of the dot product when $d_2 = 1$

- **Source location**: Section 2, Proposition 6(1) (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex:202`, `arXiv:2303.17278v1`): "$(A B) C = A (B C)$."
- **Discrepancy**: When the middle matrix $B$ has dimension $d_2 = 1$ (e.g. $d_1 = 2$, $d_2 = 1$, $d_3 = 2$), the $(d_1, 1)$-dot product $A B$ contracts the unique mode of $B$ with the last mode of $A$, leaving the first mode of $A$ to contract with the first mode of $C$ in $(A B) C$; conversely, $B C$ contracts $B$ with the first mode of $C$, leaving the second mode of $C$ to contract with the second mode of $A$ in $A (B C)$. Thus $((A B) C)_j = \sum_{i, k} A_{i, k} B_k C_{i, j}$ whereas $(A (B C))_i = \sum_{k, j} A_{i, k} B_j C_{j, k}$, which need not agree. Moreover, if $d_1 = 1$ and $d_2 = 1$, $A B$ is $0$-dimensional so $(A B) C$ is undefined.
- **Lean counterexample and repair** (`Papers/arxiv_2303_17278/Operations.lean`):
  - Counterexample (`d₁ = 2, d₂ = 1, d₃ = 2, n = 2` over `ℝ`): `Papers.arxiv_2303_17278.dotProd_assoc_counterexample`.
  - Repaired associativity under `1 ≤ d₁`, `2 ≤ d₂`, `1 ≤ d₃`: `Papers.arxiv_2303_17278.dotProd_assoc`.

### 3. Proposition 6(2) (Section 2): Typographical formula in right distributivity

- **Source location**: Section 2, Proposition 6(2) (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex:203`, `arXiv:2303.17278v1`): "$(A + B) C = A C + B C$ and $A (B + C) = AB + BC$."
- **Discrepancy**: The right-hand side of the second identity has a typographical slip $AB + BC$ in place of $AB + AC$.
- **Lean counterexample and repair** (`Papers/arxiv_2303_17278/Operations.lean`):
  - Counterexample to $A (B + C) = AB + BC$: `Papers.arxiv_2303_17278.dotProd_right_add_paper_typo_counterexample`.
  - Repaired right distributivity $A (B + C) = AB + AC$: `Papers.arxiv_2303_17278.dotProd_add`.

### 4. Proposition 8(4) (Section 2): Outer product on the right of an $(i, j)$-dot product

- **Source location**: Section 2, Proposition 8(4) (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex:245`, `arXiv:2303.17278v1`): "$(A \cdot_{i,j} B) \times C = (A \times C) \cdot_{i,j} (B \times C)$."
- **Discrepancy**: If $A, B, C$ have dimensions $d_1, d_2, d_3$, then $(A \cdot_{i,j} B) \times C$ has dimension $d_1 + d_2 + d_3 - 2$ and is linear in $C$, whereas $(A \times C) \cdot_{i,j} (B \times C)$ has dimension $d_1 + d_2 + 2 d_3 - 2$ and is quadratic in $C$ (so the two sides have unequal dimensions whenever $d_3 \ge 1$, and disagree even when $d_3 = 0$ where both sides have dimension $d_1 + d_2 - 2$). The identity holds when $C$ appears once on the right factor: $(A \cdot_{i,j} B) \times C = A \cdot_{i,j} (B \times C)$.
- **Lean counterexamples and repair** (`Papers/arxiv_2303_17278/Operations.lean`):
  - Dimension mismatch for `1 ≤ d₃`: `Papers.arxiv_2303_17278.prop8_item4_dim_mismatch`.
  - Equal-dimension counterexample (`d₁ = d₂ = 2, d₃ = 0, n = 2` over `ℝ`): `Papers.arxiv_2303_17278.prop8_item4_counterexample`.
  - Repaired identity $(A \cdot_{i,j} B) \times C = A \cdot_{i,j} (B \times C)$: `Papers.arxiv_2303_17278.dotProdAt_outerProd_right`.

### 5. Proposition 10 (Section 2.1): Prefactors for coverings by Kronecker products

- **Source location**: Section 2.1, Proposition 10 (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex:293-297`, `arXiv:2303.17278v1`): "Let $A$ be a $d$-dimensional matrix of order $n_1$. Then for every $n_2 \in \mathbb{N}$ matrices $\frac{1}{n_2^{d-1}}(A \otimes J_{n_2}^d)$ and $\frac{1}{n_2}(A \otimes \mathbb{I})$ cover the matrix $A$." (The proof on line 297 also writes $(n_1 n_2) \times n_2$ instead of $(n_1 n_2) \times n_1$ for the size of $P$.)
- **Discrepancy**: In the preprint's notation (line 60), every entry of $J_{n_2}^d$ is already $1 / n_2$ rather than $1$. Contracting $(A \otimes J_{n_2}^d)$ along $d - 1$ modes against $P$ sums $n_2^{d-1}$ entries equal to $1 / n_2$, producing $n_2^{d-2} (P \circ A)$, so the normalizing factor for $d \ge 1$ is $n_2^{2 - d}$ (i.e., $n_2^{-(d-2)}$ for $d \ge 2$) rather than $n_2^{-(d-1)}$. Similarly, contracting $(A \otimes \mathbb{I})$ along $d - 1$ modes against $P$ selects the unique diagonal index in the second factor, yielding $P \circ A$ directly without dividing by $n_2$ (and $n_2 \ge 1$ is required so that $n_1 \le n_1 n_2$ when $n_1 \ge 1$).
- **Lean counterexamples and repairs** (`Papers/arxiv_2303_17278/Applications.lean`):
  - Non-degenerate counterexamples at $d = 2, n_1 = 2, n_2 = 2, A = \mathrm{allOnesTensor}$: `Papers.arxiv_2303_17278.prop10_uniform_paper_prefactor_counterexample` and `Papers.arxiv_2303_17278.prop10_unit_paper_prefactor_counterexample`.
  - Repaired coverings: `Papers.arxiv_2303_17278.isCovering_uniformMatrix_kroneckerProd` (`1 ≤ d`, with `isCovering_uniformMatrix_kroneckerProd_nat` for `2 ≤ d`) and `Papers.arxiv_2303_17278.isCovering_unitTensor_kroneckerProd` (`1 ≤ d`).

### 6. Theorem 2 (Section 3): Scaling factor when $n_1 \neq n_2$

- **Source location**: Section 3, Theorem 2 (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex:370`, `arXiv:2303.17278v1`): "Let $A$ be a $d$-dimensional $k_1$-stochastic matrix of order $n_1$ and $B$ be a $d$-dimensional $k_2$-stochastic matrix of order $n_2$. Then $n^{k_1 + k_2 - 2r} (A \otimes B)$ is a $d$-dimensional $r$-stochastic matrix, where $r = \max \{ k_1, k_2\}$."
- **Discrepancy**: The symbol $n$ in $n^{k_1 + k_2 - 2r}$ is undefined when $n_1 \neq n_2$, and no single scalar base $c \in \mathbb{R}$ independent of $(k_1, k_2)$ makes $c^{k_1 + k_2 - 2r} (A \otimes B)$ an $r$-stochastic matrix for all $(k_1, k_2)$. Line 377 of the proof similarly drops the subscripts, writing $n^{r - k_1} n^{r - k_2}$; restoring the distinct orders $n_1$ and $n_2$ gives an $r$-plane sum of $n_1^{r - k_1} n_2^{r - k_2}$ for $A \otimes B$, so the general normalizing factor is $n_1^{k_1 - r} n_2^{k_2 - r}$ (which specializes to $n^{k_1 + k_2 - 2r}$ when $n_1 = n_2 = n$).
- **Lean counterexample and repairs** (`Papers/arxiv_2303_17278/StochasticProducts.lean`):
  - Non-degenerate counterexample at $d = 2, n_1 = 2, n_2 = 3$ ruling out every scalar base $c \in \mathbb{R}$: `Papers.arxiv_2303_17278.kroneckerProd_stochastic_distinct_order_counterexample`.
  - Repaired general distinct-order theorem (`n₁ ^ (k₁ - r) * n₂ ^ (k₂ - r)`): `Papers.arxiv_2303_17278.IsKStochastic.kroneckerProd`.
  - Equal-order theorem (`n₁ = n₂ = n`): `Papers.arxiv_2303_17278.IsKStochastic.kroneckerProd_same_order`.

### 7. Proposition 15 (Section 3): Right uniform factor in the circle product when $d = 1$

- **Source location**: Section 3, Proposition 15 (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex:475-478`, `arXiv:2303.17278v1`): "If $A$ is a $d$-dimensional polystochastic matrix of order $n$, then $A \circ J^t_n = J^{(d-1)(t-1)+1}_n$ and $J^t_n \circ A = J^{(d-1)(t-1)+1}_n$."
- **Discrepancy**: While the second identity $J_n^t \circ A = J_n^{(t-1)(d-1)+1}$ holds for all $d \ge 1$ and $t \ge 1$, the first identity $A \circ J_n^t = J_n^{(d-1)(t-1)+1}$ requires $d \ge 2$. When $d = 1$, the circle product $A \circ J_n^t$ contracts $d - 1 = 0$ modes with $J_n^t$ and therefore equals $A$ rather than $J_n^1$, so $A \circ J_n^t \neq J_n^{(1-1)(t-1)+1}$ whenever $n \ge 2$ and $A$ is a non-uniform $1$-dimensional polystochastic vector (such as $A = (1, 0)$ for $n = 2$).
- **Lean counterexample and repairs** (`Papers/arxiv_2303_17278/StochasticProducts.lean`):
  - Counterexample at $d = 1, n = 2$ for every $t \ge 1$: `Papers.arxiv_2303_17278.prop15_right_dim_one_counterexample`.
  - Exact $d = 1$ identity $A \circ J_n^t = A$: `Papers.arxiv_2303_17278.circleProd_uniformMatrix_dim_one`.
  - Repaired $d \ge 2$ right-uniform identity and $d \ge 1$ left-uniform identity: `Papers.arxiv_2303_17278.IsPolystochastic.circleProd_uniformMatrix` and `Papers.arxiv_2303_17278.IsPolystochastic.uniformMatrix_circleProd`.

### 8. Theorem 9 (Section 4): Kronecker permanent lower bound for non-$(0, 1)$ matrices

- **Source location**: Section 4, Theorem 9 (`Taranenko._Products,_stochastic_matrices,_and_permanents.tex:583-586`, `arXiv:2303.17278v1`): "Let $A$ and $B$ be nonnegative $d$-dimensional matrices of orders $n_1$ and $n_2$, respectively. Then $\operatorname{per} (A \otimes B) \geq \operatorname{per} A (\operatorname{per} B)^{n_1} + (\operatorname{per} A)^{n_2} \operatorname{per} B - \operatorname{per} A \operatorname{per} B$."
- **Discrepancy**: In the proof (lines 591–596), pairing a diagonal $D_A$ of $A$ with an $n_1$-tuple of diagonals $(D_B^1, \dots, D_B^{n_1})$ of $B$ produces a diagonal of $A \otimes B$ whose entry product is $\bigl(\prod_{\alpha \in D_A} a_\alpha\bigr)^{n_2} \prod_{t=1}^{n_1} \prod_{\beta \in D_B^t} b_\beta$. For $(0, 1)$-matrices, $\bigl(\prod_{\alpha \in D_A} a_\alpha\bigr)^{n_2} = \prod_{\alpha \in D_A} a_\alpha$, yielding $\operatorname{per} A (\operatorname{per} B)^{n_1} + (\operatorname{per} A)^{n_2} \operatorname{per} B - \operatorname{per} A \operatorname{per} B$. For general nonnegative matrices with entries not in $\{0, 1\}$, the $n_2$-th and $n_1$-th powers of the diagonal products do not collapse, and the stated inequality can fail (for example, $d = 2$, $n_1 = n_2 = 2$, $A = \frac{1}{2} I_2$, $B = 2 I_2$ gives $\operatorname{per}(A \otimes B) = 1 < \frac{13}{4}$).
- **Lean counterexample and repairs** (`Papers/arxiv_2303_17278/PermanentProducts.lean`):
  - Counterexample for general nonnegative matrices: `Papers.arxiv_2303_17278.theorem9_nonneg_counterexample`.
  - General nonnegative lower bound with $n_2$-th and $n_1$-th diagonal-product powers: `Papers.arxiv_2303_17278.permanent_kroneckerProd_ge_general`.
  - $(0, 1)$-matrix theorem matching the preprint's formula: `Papers.arxiv_2303_17278.permanent_kroneckerProd_ge`.

## Source & Attribution

- **Title**: *Products of multidimensional matrices, stochastic matrices, and permanents*
- **Author(s)**: Anna A. Taranenko
- **Copyright**: Copyright © 2023 Anna A. Taranenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17278 (`arXiv:2303.17278v1`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, theorem, corollary, conjecture, and remark in `arXiv:2303.17278v1` (Sections 1–4) is formalized in `Papers/arxiv_2303_17278/`:

- **Open conjecture (Conjecture 1)**: The Polystochastic Permanent Conjecture (`PolystochasticConjecture`, aliasing `Hypermatrix.PolystochasticPermanentConjecture`) is defined as an explicit `Prop` predicate alongside its unconditionally proved base cases (`d = 2` via Hall's marriage theorem and `n = 1`) and the parity sharpness witness at `d = 3, n = 2`.
- **Statement clarifications and repairs**: Eight minor statement discrepancies in the preprint (detailed in `## Formalization Notes` above) are accompanied by compiling counterexamples to the unamended statements and proofs of the sharp corrected theorems.

## Module Overview

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`OperationsAux.lean`](Papers/arxiv_2303_17278/OperationsAux.lean), [`OperationsProdAux.lean`](Papers/arxiv_2303_17278/OperationsProdAux.lean) | Sections 1–2 | Index concatenation, transposes, hypermatrix equivalence, outer product (`outerProd`), Kronecker product (`kroneckerProd`), `S`-contraction (`contract`), `S`-projection (`project`), uniform matrix (`uniformMatrix`), `circleAssocEquiv_eq_finCongr`, and Propositions 1–5. |
| [`Operations.lean`](Papers/arxiv_2303_17278/Operations.lean) | Section 2 | `(i, j)`-dot product (`dotProdAt`), standard dot product (`dotProd`), multi-matrix `S`-dot product (`multiDotProd`, `multiDotProd_two_eq_dotProd`), circle product (`circleProd`, strict `finCongr` associativity `circleProd_assoc`), non-commutativity up to equivalence (`dotProd_not_comm_equiv`), and Propositions 6–8 (including `prop8_item4_dim_mismatch`). |
| [`Designs.lean`](Papers/arxiv_2303_17278/Designs.lean) | Sections 1 & 2.1 | `(0, 1)`-hypermatrices (`IsZeroOne`), multidimensional permutations (`IsMultidimPerm`), Latin hypercubes (`IsLatinHypercube`, two-way correspondence `isLatinHypercube_iff_isMultidimPerm` and `existsUnique_latinHypercube_of_isMultidimPerm`) and transversals (`IsTransversal`, `exists_isTransversal_three`), `t-(n, k, λ)` orthogonal arrays (`IsOrthogonalArray`, two-way `(k - t)`-stochastic correspondence `isOrthogonalArray_iff_isKStochastic`, converse realization `IsKStochastic.exists_orthogonalArray`, and `k ≠ 2t` counterexample), `d`-ary quasigroups (`IsMultiQuasigroup`, `exists_isMultiQuasigroup_two`), composition (`quasigroupComp`), and direct product (`quasigroupDirectProd`). |
| [`StochasticProducts.lean`](Papers/arxiv_2303_17278/StochasticProducts.lean) | Section 3 | Degrees of stochasticity for outer products (Theorem 1), Kronecker products (Theorem 2, with non-degenerate distinct-order counterexample), contractions (Theorem 3), projections (Theorem 4), dot products (Theorem 5 & Child–Wanless counterexample), circle products across all dimensions (Theorem 6 & non-polystochastic counterexample `circleProd_kStochastic_not_kStochastic_counterexample`), and uniform-matrix identities and `d = 1` counterexample (Propositions 14–15). |
| [`Applications.lean`](Papers/arxiv_2303_17278/Applications.lean) | Section 2.1 | Eigenvalues and nonzero eigenvectors (`IsTensorEigenpair`, `IsTensorEigenvalue`, unconditional equivalence with `Hypermatrix.IsEigenvector` / `Hypermatrix.IsEigenvalue`, non-triviality witnesses, Proposition 9), matrix coverings (`IsCovering`, Proposition 10 across `1 ≤ d` with non-degenerate counterexamples), and multiary quasigroup permutation correspondences (Propositions 11 and 13). |
| [`PermanentProductsAux1.lean`](Papers/arxiv_2303_17278/PermanentProductsAux1.lean), [`PermanentProductsAux2.lean`](Papers/arxiv_2303_17278/PermanentProductsAux2.lean), [`PermanentProducts.lean`](Papers/arxiv_2303_17278/PermanentProducts.lean) | Section 1 & Section 4 | Conjecture 1 and base cases, permanent of outer products (Theorem 7 & Proposition 16), Brualdi's 2D Kronecker bounds with uniform `K` depending only on `(n₁, n₂)` (Theorem 8) and 3D counterexamples (Remarks 1–2), Kronecker lower bound (Theorem 9), projection and contraction permanent bounds and counterexamples across all `2 ≤ d` and arbitrary `S` (Theorem 10 & Remarks 3–4), and dot/circle product permanent lower bounds across all `d₁, d₂ ≥ 1` (Theorem 11, Proposition 12, Corollary 1, Remark 5). |

## Shared Mathematical Foundations

This formalization builds directly on the shared multidimensional hypermatrix, permanent, and combinatorial-design definitions in `PaperLib`:
- `Hypermatrix`, `Hypermatrix.IsNonneg`, `Hypermatrix.unitTensor`, `Hypermatrix.allOnesTensor`, `Hypermatrix.generalMulTensor`, `Hypermatrix.IsEigenvector`, and `Hypermatrix.IsEigenvalue` (`PaperLib.LinearAlgebra.NonnegativeTensor.Basic`).
- `Hypermatrix.IsDiagonal`, `Hypermatrix.diagonals`, `Hypermatrix.permanent`, `Hypermatrix.planeFinset`, `Hypermatrix.IsKStochastic`, `Hypermatrix.IsPolystochastic`, and `Hypermatrix.PolystochasticPermanentConjecture` (`PaperLib.LinearAlgebra.Permanent.Polystochastic`).
- `Matrix.pow_permanent_mul_pow_permanent_le_permanent_kronecker` and `Matrix.permanent_kronecker_le_factorial_mul` (`PaperLib.LinearAlgebra.Permanent.KroneckerBounds`).
- `LatinSquare.IsLatinHypercube` and `LatinSquare.isLatinHypercube_finTwo_iff` (`PaperLib.Combinatorics.LatinSquare.Hypercube.Basic`), `OrthogonalArray.IsOrthogonalArray` (`PaperLib.Combinatorics.OrthogonalArray.Basic`), and `MultiaryOp.IsQuasigroup` (`PaperLib.Algebra.MultiaryQuasigroup.Basic`).
