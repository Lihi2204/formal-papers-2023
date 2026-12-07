# Backpropagation through Back Substitution with a Backslash

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the linear-algebraic, graph-theoretic, and operator-theoretic formulation of
backpropagation and the adjoint method in `arXiv:2303.15449v2`, proved under standard Lean axioms.

## Formalization Notes

This section records statement discrepancies and convention notes identified during formalization of
the compiled LaTeX source (`backprop_simax_print.tex`, `arXiv:2303.15449v2`) of Alan Edelman, Ekin
Akyürek, and Yuyang Wang, *Backpropagation through Back Substitution with a Backslash*.

### 1. Omitted transpose on $(I - L)^{-1}$ in Table 5.1 symbolic gradient line

- **Source location**: `arXiv:2303.15449v2`, `backprop_simax_print.tex`, line 662 (Table 5.1,
  symbolic "Gradient w.r.t. parameters $p$" header row; numbered Table 2 in `v1`).
- **Note**: Line 662 prints $\nabla_p \mathcal{L} = M^T \times (I - L)^{-1} \times g$
  (without the transpose on $(I - L)^{-1}$), whereas the explicit block display immediately below it
  on line 676, as well as the Preface (`backprop_simax_print.tex:83-85`, Eq. (1.1)) and
  Sections 5.1–5.3 and 6.1, correctly write $(I - L)^{-T}$ (or $(I - \tilde{L})^{-T}$,
  equivalently $(I - \tilde{L})^T \backslash g$). Because $L$ is strictly lower triangular,
  $(I - L)^{-1}$ is unit lower triangular, so $(I - L)^{-1} g = g$ whenever $g$ is supported only in
  the final layer; multiplying by diagonal $M^T$ then annihilates all earlier-layer gradient
  components.
- **Lean counterexample**: `Papers.arxiv_2303_15449.erratum_missing_transpose_table2_counterexample`
  (and general structural lemma `Papers.arxiv_2303_15449.lowerTriangular_inv_mulVec_single_last`)
  in `Papers/arxiv_2303_15449/ScalarMLP.lean`. On the genuine 4-layer scalar neural network with
  $x_0 = 1$, $w = (1, 2, 3, 5)$, $h_i(t) = t$, and $\mathcal{L}(x) = x$, the true partial derivative
  $\partial \mathcal{L} / \partial w_1$ is $30$, whereas $M^T (I - L)^{-1} g$ yields $0 \neq 30$.
- **Formalized statement**: `Papers.arxiv_2303_15449.hasGradientAt_scalarMlpLoss`,
  `Papers.arxiv_2303_15449.hasGradientAt_scalarBiasMlpLoss`, and
  `Papers.arxiv_2303_15449.hasGradientAt_matrixMlpLoss_backslash`, using $(I - L)^{-T}$
  (operator adjoint $(I - L)^\dagger$ in the matrix setting).

### 2. Shifted weight indices on the subdiagonal of $\tilde{L}$ in Sections 5.1 and 5.2

- **Source location**: `arXiv:2303.15449v2`, `backprop_simax_print.tex`, lines 729–734 ($\tilde{L}^T$
  in Section 5.1), lines 756–761 ($\nabla_w \mathcal{L}$ in Section 5.1), and lines 780–785
  ($\nabla_{[w,b]} \mathcal{L}$ in Section 5.2).
- **Note**: In Algorithm 5.1 (lines 701–712), layer $i$ computes
  $x_i = h_i(w_i x_{i-1})$ with $\delta_i = h_i'(w_i x_{i-1})$ (and $x_i = h_i(w_i x_{i-1} + b_i)$
  with bias in Section 5.2), so the one-step state derivative is
  $\partial x_i / \partial x_{i-1} = \delta_i w_i$, matching Table 5.1 line 680 ($l_i = \delta_i w_i$)
  and the Matrix Neural Network display in Section 5.3 (lines 811–816,
  $-(\Delta_i)_H \circ (W_i)_L$). While `v2` updated the spine edge labels in
  `figures/mlp2_new.pdf` to $\delta_2 w_2, \delta_3 w_3, \delta_4 w_4$ (with minor diagram label
  typos $\delta_4 w_w$ on the final superimposed spine edge and $\delta_1 w_0, \delta_2 w_1, \delta_3 w_2, \delta_4 w_2$ on feed edges),
  the explicit $4 \times 4$ matrix displays in Sections 5.1 and 5.2 still write subdiagonal entries
  $-\delta_2 w_1, -\delta_3 w_2, -\delta_4 w_3$ (using $w_{i-1}$ instead of $w_i$).
- **Lean counterexample**: `Papers.arxiv_2303_15449.erratum_shifted_index_scalarMlp_counterexample`
  and `Papers.arxiv_2303_15449.erratum_shifted_index_scalarBiasMlp_counterexample` in
  `Papers/arxiv_2303_15449/ScalarMLP.lean`. On the genuine 4-layer scalar neural network with
  $x_0 = 1$, $w = (1, 2, 3, 5)$, $b = (0, 0, 0, 0)$, $h_i(t) = t$, and $\mathcal{L}(x) = x$, the true
  partial derivative $\partial \mathcal{L} / \partial w_1$ is $30$, whereas the shifted-index matrix
  formula yields $6 \neq 30$.
- **Formalized statement**: `Papers.arxiv_2303_15449.hasDerivAt_scalarMlpLoss_coord`,
  `Papers.arxiv_2303_15449.hasGradientAt_scalarMlpLoss`,
  `Papers.arxiv_2303_15449.scalarMlp4_gradient_eq`, and
  `Papers.arxiv_2303_15449.hasGradientAt_scalarBiasMlpLoss` in
  `Papers/arxiv_2303_15449/ScalarMLP.lean`, using subdiagonal entries $\delta_i w_i$.

### 3. Un-transposed $\tilde{L}$ matrix in the Section 3.3.1 worked example

- **Source location**: `arXiv:2303.15449v2`, `backprop_simax_print.tex`, lines 485–496
  (Section 3.3.1, explicit matrix display for $r = e^{-(xy)^2}$ following Eq. (3.8)).
- **Note**: Lines 482–496 state $\text{gradient} = \text{the last column of } M^T(I - \tilde{L}^T)^{-1}$
  with $M^T = \begin{pmatrix} y & 0 & 0 \\ x & 0 & 0 \end{pmatrix}$ and
  $\tilde{L} = \begin{pmatrix} 0 & 2p & 0 \\ 0 & 0 & -e^{-q} \\ 0 & 0 & 0 \end{pmatrix}$.
  The printed strictly upper-triangular matrix is actually $\tilde{L}^T$ rather than $\tilde{L}$
  (as in Section 5.5, $\tilde{L}_{ij} = \partial \Phi_i / \partial x_j$ is strictly lower
  triangular). Substituting the printed upper-triangular matrix literally for $\tilde{L}$ into
  $M^T (I - \tilde{L}^T)^{-1}$ makes $\tilde{L}^T$ strictly lower triangular, so the last column of
  $(I - \tilde{L}^T)^{-1}$ is $[0, 0, 1]^T$ and the formula returns $[0, 0]^T$ for every $(x, y)$,
  instead of the true gradient $[-2 x y^2 e^{-(xy)^2}, -2 x^2 y e^{-(xy)^2}]^T$.
- **Lean counterexample**: `Papers.arxiv_2303_15449.erratum_figcomp_tildeL_transpose_counterexample`
  in `Papers/arxiv_2303_15449/AdjointMethod.lean`. At $(x, y) = (1, 1)$, the true partial derivative
  $\partial r / \partial x$ and the repaired formula with `figcompLtilde` strictly lower triangular
  both equal $-2e^{-1} \neq 0$, whereas using the printed upper-triangular matrix as $\tilde{L}$
  yields $0 \neq -2e^{-1}$.
- **Formalized statement**: `Papers.arxiv_2303_15449.figcomp_grad_eq_lastCol`,
  `Papers.arxiv_2303_15449.figcomp_adjoint_eq_hw_pathWeights`, and
  `Papers.arxiv_2303_15449.hasFDerivAt_figcomp_output` in
  `Papers/arxiv_2303_15449/AdjointMethod.lean`, using strictly lower-triangular `figcompLtilde`.

### 4. Positive network depth ($N \ge 1$) in MLP gradient theorems

- **Source location**: `arXiv:2303.15449v2`, `backprop_simax_print.tex`, Algorithm 5.1 (lines
  701–712) and Algorithm 5.2 (lines 833–844).
- **Note**: The forward-pass algorithms iterate over layers $i = 1, \dots, N$ and evaluate the loss
  at the terminal layer $x_N$ (or $X_N$) with $N \ge 1$. While forward-pass definitions in
  `Papers/arxiv_2303_15449/ScalarMLP.lean` and `Papers/arxiv_2303_15449/MatrixMLP.lean` accept
  arbitrary `N : ℕ`, the back-substitution and gradient theorems explicitly require positive depth
  (`N = n + 1` in `ScalarMLP.lean` and `[NeZero N]` in `MatrixMLP.lean` and
  `MatrixMLPBackprop.lean`) so that the final layer index (`Fin.last n` / `lastLayer N`) and
  terminal gradient vector `g` are well-defined.

### 5. Consistent `MT` vs. $M^T$ Jacobian orientation between Section 3.3.1 and Section 5.5

- **Source location**: `arXiv:2303.15449v2`, `backprop_simax_print.tex`, Eq. (3.5) (line 372),
  Eq. (3.8) (line 483), and Section 5.5 (lines 967–984).
- **Note**: Section 3.2.2 (Eq. (3.5)) and Section 3.3.1 (Eq. (3.8)) denote by $M^T$ the
  $k \times N$ matrix whose rows correspond to the $k$ sources/parameters and whose columns
  correspond to the $N$ internal nodes (giving gradient $M^T (I - \tilde{L}^T)^{-1} e_N$). By
  contrast, Section 5.5 (lines 968, 983) writes $M^T = [\partial \Phi_i / \partial p_j]_{i,j}$
  for the transposed $N \times k$ parameter Jacobian, with $f_p = -M^T$ and
  $x_p = (I - \tilde{L})^{-1} M^T$. In `Papers/arxiv_2303_15449/AdjointMethod.lean`, `MT` has the
  $N \times k$ shape $\partial \Phi_i / \partial p_j$ of Section 5.5, so its transpose `MTᵀ`
  matches the $k \times N$ matrix $M^T$ of Section 3.3.1 (`MTᵀ *ᵥ ((1 - Ltildeᵀ)⁻¹ *ᵥ e_N)`),
  reconciling both sections consistently.

## Source & Attribution

- **Title**: *Backpropagation through Back Substitution with a Backslash*
- **Author(s)**: Alan Edelman, Ekin Akyurek, Yuyang Wang
- **Copyright**: Copyright © 2023 Alan Edelman, Ekin Akyurek, Yuyang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.15449 (`arXiv:2303.15449v2`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, lemmas, equations, examples, and
  derivations in the Preface (Section 1) and Sections 3, 4, and 5 of `arXiv:2303.15449v2` are
  formalized in full generality (arbitrary finite vertex sets, arbitrary matrix dimensions, and
  arbitrary network depth `N`, alongside the paper's concrete `N = 4` and small-graph examples).
- **Non-mathematical software section**: Section 6 (*Julia, the power of language*) illustrates how
  Julia's multiple dispatch executes the operator-matrix formula `∇J = Mᵀ ((I - L)ᵀ \ g)` formalized
  in `MatrixOperators.lean`, `MatrixMLP.lean`, and `MatrixMLPBackprop.lean`; it contains no
  additional mathematical theorems.
- **Statement discrepancies and conventions**: Three displayed-formula discrepancies in `arXiv:2303.15449v2`
  (with compiling Lean counterexamples and amended theorems) and two convention clarifications
  (positive MLP depth `N ≥ 1` and `MT` vs. `Mᵀ` Jacobian orientation) are documented in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2303.15449v2`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sec. 3.1.1–3.1.4 (Weighted DAGs, forward/back substitution, row factorization, Catalan parenthesizations, edge elimination, sink edge addition) | `Papers/arxiv_2303_15449/WeightedDAG.lean` | `one_sub_inv_apply_eq_sum_walkWeight`, `forwardSubst_eq_inv_mulVec`, `backSubst_eq_inv_mulVec`, `forward_eq_backward_pathWeights`, `one_sub_inv_eq_list_prod_rowFactor`, `evalTreeProd_eq_list_prod`, `card_parenthesizations_eq_catalan`, `one_sub_eliminateNode_inv_eq_submatrix`, `appendSinkEdge_pathWeights_eq`, `hw_pathWeights_eq` |
| Sec. 3.2.1–3.2.2 (Complete 4-node DAG, bipartite source-internal block inverse with `Mᵀ`, `n`-layer MLP spine, multiplication counts) | `Papers/arxiv_2303_15449/DAGExamples.lean` | `one_sub_completeDag4EdgeMatrix_inv`, `completeDag4_forward_eq_backward`, `one_sub_bipartiteDagMatrix_inv`, `one_sub_bipartiteDagMatrix_transpose_inv`, `bipartiteDag_transpose_pathWeights_eq`, `one_sub_mlpSpineMatrix_inv`, `mlpSpine4_transpose_pathWeights_eq`, `mlpForwardMultCount_eq`, `mlpReverseMultCount_eq` |
| Sec. 4 (Matrix linear operators, dense `vec`/Kronecker representations, transpose-dot `G^{T_•}`, operator adjoints, Lemma 4.1) | `Papers/arxiv_2303_15449/MatrixOperators.lean` | `kroneckerOp`, `leftMulOp`, `rightMulOp`, `hadamardOp`, `transposeDotOp`, `vec_kroneckerOp`, `vec_leftMulOp`, `vec_rightMulOp`, `vec_hadamardOp`, `adjoint_leftMulOp`, `adjoint_rightMulOp`, `adjoint_hadamardOp`, `adjoint_kroneckerOp`, `transposeDotOp_adjoint_eq_comp` |
| Sec. 3.3 & Sec. 5.5 (Computational graphs, explicit computation as `f(x, p) = x - Φ(x, p) = 0`, adjoint method, worked example `r = exp(-(xy)²)`) | `Papers/arxiv_2303_15449/AdjointMethod.lean` | `ComputationalGraph`, `ComputationalGraph.eval`, `transpose_isStrictlyUpperTriangular_of_isCausal`, `hasFDerivAt_implicitResidual`, `hasFDerivAt_evalExplicit`, `hasFDerivAt_comp_evalExplicit_adjoint`, `hasGradientAt_comp_evalExplicit_adjoint`, `hasFDerivAt_evalExplicit_last_eq_lastCol`, `figcomp_grad_eq_lastCol`, `hasFDerivAt_figcomp_output`, `erratum_figcomp_tildeL_transpose_counterexample` |
| Table 5.1 rows (i)–(ii), Sec. 5.1–5.2 (Scalar MLP without and with bias, plus source-discrepancy counterexamples) | `Papers/arxiv_2303_15449/ScalarMLP.lean` | `hasDerivAt_scalarMlpLoss_coord`, `hasGradientAt_scalarMlpLoss`, `scalarMlp4_gradient_eq`, `hasDerivAt_scalarBiasMlpLoss_weight`, `hasDerivAt_scalarBiasMlpLoss_bias`, `hasGradientAt_scalarBiasMlpLoss`, `erratum_shifted_index_scalarMlp_counterexample`, `erratum_missing_transpose_table2_counterexample` |
| Table 5.1 row (iii), Sec. 5.3–5.4 (Matrix MLP forward pass, one-step Fréchet differential, spine operators, forward/reverse operator equivalence) | `Papers/arxiv_2303_15449/MatrixMLP.lean` | `matrixMlpAct`, `hasFDerivAt_matrixLayer`, `matrixMlpSpineOp`, `matrixMlpBackSubst`, `adjoint_matrixMlpSpineOp_apply`, `forward_eq_reverse_weight_op`, `forward_eq_reverse_bias_op` |
| Preface, Sec. 5.4 (Operator-matrix backslash `∇J = Mᵀ ((I - L)ᵀ \ g)`, per-layer gradients, non-degenerate witness) | `Papers/arxiv_2303_15449/MatrixMLPBackprop.lean` | `matrixMlpLOp`, `matrixMlpMOp`, `stateAdjoint`, `paramStateAdjoint`, `one_sub_adjoint_matrixMlpLOp_backSubst`, `hasFDerivAt_matrixMlpActAll`, `hasGradientAt_matrixMlpLoss_backslash`, `hasGradientAt_matrixMlpLoss_weight`, `hasGradientAt_matrixMlpLoss_bias`, `exists_nondegenerate_matrixMlp_backslash_gradient` |

## Building

```bash
lake build
```
