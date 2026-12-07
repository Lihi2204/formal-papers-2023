# Largest and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hongying Lin, Lu Zheng, and Bo Zhou**, *Largest and Least H-Eigenvalues
of Symmetric Tensors and Hypergraphs*, `arXiv:2306.14244v1` (2023-06-25).

All definitions, propositions, lemmas, theorems, corollaries, examples, and counterexamples in
`Papers/arxiv-2306.14244/` are verified with zero `sorry`s under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero
unproved conjectures assumed.

## Formalization Notes

The notes below record minor statement discrepancies and typographical slips identified while
formalizing Hongying Lin, Lu Zheng, and Bo Zhou, *Largest and Least H-Eigenvalues of Symmetric
Tensors and Hypergraphs* (`arXiv:2306.14244v1`, submitted 2023-06-25,
`main.tex`) in Lean 4 under standard Lean axioms. Each item cites
the exact compiled source location, describes the mathematical adjustment made in
`Papers/arxiv-2306.14244/`, and points to the corresponding machine-checked counterexample in
`Papers/arxiv-2306.14244/Counterexamples.lean`.

### 1. Proposition 1.1 (`main.tex` lines 130–135): Nonnegative vs. Positive Perron Eigenvectors

- **Source statement (`arXiv:2306.14244v1`, lines 130–135)**:
  > *"Let $\mathcal{T}$ be a nonnegative tensor of order $k$ and dimension $n$, where $k \geq 2$.
  > Then $\rho(\mathcal{T})$ is an H-eigenvalue of $\mathcal{T}$ with a positive H-eigenvector
  > (known as the Perron vector). Furthermore, if $\mathcal{T}$ is weakly irreducible, then the
  > unit positive H-eigenvector is unique ... and if $\lambda$ is an H-eigenvalue with a positive
  > H-eigenvector, then $\lambda = \rho(G)$."*
- **Observation**: By the Chang–Pearson–Zhang / Friedland–Gaubert–Han Perron–Frobenius theorem,
  a general nonnegative tensor without weak irreducibility is guaranteed a
  nonzero *nonnegative* H-eigenvector associated with $\rho(\mathcal{T})$, whereas strict positivity
  requires weak irreducibility (for instance, when a vertex is isolated, the corresponding entry of
  $\mathcal{T}\mathbf{x}^{k-1}$ vanishes while $\rho(\mathcal{T}) > 0$). In addition, $\rho(G)$ on
  line 134 is a typographical slip for $\rho(\mathcal{T})$.
- **Formalization**: `Preliminaries.perron_frobenius_nonneg_tensor` establishes existence of a unit
  nonnegative H-eigenvector (`Hypermatrix.unitSphereNonneg k V`) for every nonnegative tensor of
  order $k \ge 2$, and `Preliminaries.perron_frobenius_weakly_irreducible` establishes existence and
  uniqueness of the unit positive H-eigenvector (`Hypermatrix.posOrthant V`) and eigenvalue
  characterization $\lambda = \rho(\mathcal{T})$ under weak irreducibility.
- **Counterexample (`Counterexamples.lean`)**:
  `counterexample_perron_frobenius_without_weak_irreducibility` shows that the $3$-uniform
  single-edge hypergraph `singleEdgeThreeFin4` on `Fin 4` (`E = {{0, 1, 2}}`) has a nonnegative
  adjacency tensor with strictly positive spectral radius, yet admits no positive H-eigenvector
  associated with its spectral radius.

### 2. Lemma 2.3 (`main.tex` lines 279–294): Least H-Eigenvalues of Odd-Order Zero-Diagonal Tensors

- **Source statement (`arXiv:2306.14244v1`, lines 279–281)**:
  > *"Let $\mathcal{T}$ be a zero diagonal symmetric tensor of order $k$ and dimension $n$, where
  > $k \geq 2$. Suppose that $k$ is even or $\mathcal{T}$ is nonnegative. Then
  > $\lambda_{\max}(\mathcal{T}) \geq 0$ and $\lambda_{\min}(\mathcal{T}) \leq 0$."*
- **Observation**: In the proof for odd $k \ge 3$ and nonnegative $\mathcal{T}$ (lines 291–293),
  evaluating $\mathcal{T}\mathbf{y}^{k-1}$ at the first coordinate vector
  $\mathbf{y} = (1, 0, \dots, 0)^\top$ gives $(\mathcal{T}\mathbf{y}^{k-1})_1 = t_{1\dots 1} = 0$,
  but for $i \ne 1$ one has $(\mathcal{T}\mathbf{y}^{k-1})_i = t_{i 1 \dots 1}$, which need not
  vanish for a general zero-diagonal symmetric tensor when $k \ge 3$ (unlike the adjacency tensor
  of a uniform hypergraph, where repeated indices always have entry $0$). Consequently, an
  odd-order zero-diagonal symmetric nonnegative tensor can have strictly positive least real
  H-eigenvalue $\lambda_{\min}(\mathcal{T}) > 0$.
- **Formalization**: `Preliminaries.maxHEigenvalue_nonneg_and_minHEigenvalue_nonpos_of_even` proves
  $\lambda_{\max}(\mathcal{T}) \ge 0$ and $\lambda_{\min}(\mathcal{T}) \le 0$ for even $k \ge 2$;
  `Preliminaries.maxHEigenvalue_nonneg_of_isNonneg` proves $\lambda_{\max}(\mathcal{T}) \ge 0$ for
  all nonnegative $\mathcal{T}$ ($k \ge 2$); and `Preliminaries.hypergraphMinHEigenvalue_nonpos`
  proves $\lambda(G) \le 0$ for all $k$-uniform hypergraphs ($k \ge 2$, both even and odd). Notice
  that Section 5 restricts to even $k$ throughout (`main.tex` line 1206), so no downstream theorem
  depends on $\lambda_{\min}(\mathcal{T}) \le 0$ for odd-order non-hypergraph tensors.
- **Counterexample (`Counterexamples.lean`)**: `oddOrderPosMinTensor : Hypermatrix 3 (Fin 3) ℝ`
  (equal to $1$ on tuples with $|\{i_1, i_2, i_3\}| = 2$ and $0$ otherwise) is symmetric,
  nonnegative, and zero-diagonal with nonempty real H-spectrum, yet
  `two_le_minHEigenvalue_oddOrderPosMinTensor` and
  `counterexample_odd_order_zero_diagonal_minHEigenvalue_pos` prove
  $\lambda_{\min}(\mathcal{T}) \ge 2 > 0$.

### 3. Theorem 4.1 (`main.tex` lines 494–501) and Theorem 4.7 (`main.tex` lines 1141–1148): Nonnegativity of Odd-Order Unit Eigenvectors

- **Source statements (`arXiv:2306.14244v1`, lines 494–501 and 1141–1148)**:
  Theorem 4.1 assumes that $k$ is even or $\mathcal{T}$ is nonnegative and takes $\mathbf{x}$ to be
  a unit eigenvector ($\|\mathbf{x}\|_k = 1$) corresponding to $\lambda_{\max}(\mathcal{T})$;
  Theorem 4.7 takes $\mathbf{x}$ and $\mathbf{y}$ to be unit eigenvectors corresponding to $\rho(G)$
  and $\rho(G - E)$.
- **Observation**: When $k$ is odd, if $\mathbf{u} \in \mathbb{R}_+^n$ is a unit nonnegative
  H-eigenvector for $\lambda = \rho(\mathcal{T})$, its negation $\mathbf{x} = -\mathbf{u}$ also
  satisfies $\|\mathbf{x}\|_k = 1$ and $\mathcal{T}\mathbf{x}^{k-1} = \lambda \mathbf{x}^{k-1}$
  (because $k - 1$ is even), yet $\mathcal{T}\mathbf{x}^k = -\lambda$ and
  $\sum_{i=1}^n x_i^k = -1 \ne 1$. The proofs of Theorem 4.1 (line 562, invoking Lemma 2.2 on the
  nonnegative unit sphere) and Theorem 4.7 (lines 1155 and 1166, writing
  $\rho(G) = \mathcal{A}(G)\mathbf{x}^k$) implicitly take unit *nonnegative* Perron eigenvectors
  when $k$ is odd (as stated explicitly in Theorems 4.2, 4.3, and 4.4).
- **Formalization**: `LargestTensor.maxHEigenvalue_principalSubtensor_bounds` states Theorem 4.1
  for `(Even k ∧ x ∈ lpNormSphere k V) ∨ (A.IsNonneg ∧ x ∈ Hypermatrix.unitSphereNonneg k V)` (with
  dedicated specializations `maxHEigenvalue_principalSubtensor_bounds_of_even` and
  `maxHEigenvalue_principalSubtensor_bounds_of_isNonneg`), and
  `LargestHypergraph.hypergraphSpectralRadius_deleteEdges_bounds` states Theorem 4.7 for
  `x, y ∈ Hypermatrix.unitSphereNonneg k V`.
- **Counterexamples (`Counterexamples.lean`)**:
  `counterexample_odd_order_subtensor_interlacing_signed_eigenvector` and
  `counterexample_odd_order_deleteEdges_signed_eigenvector` show that on the $3$-uniform complete
  hypergraph $K_3^{(3)}$ (`TauCeti.UniformHypergraph.complete 3 (Fin 3)`), the signed unit
  H-eigenvector $\mathbf{x} = -\mathbf{u}$ for $\rho(K_3^{(3)}) = 1$ yields lower-bound value $2$
  for both $\lambda_{\max}(\mathcal{A}(K_3^{(3)})[\{0, 1\}]) = 0$ and
  $\rho(K_3^{(3)} - E) = 0$.

### 4. Theorem 4.3 (`main.tex` line 745) and Example 4.5 (`main.tex` line 788): Factoring of $\rho(G)$ in the Numerator

- **Source statements (`arXiv:2306.14244v1`, lines 745 and 788)**:
  Line 745 writes
  $$\rho(G)\frac{\left(1 - k\sum_{i \in I} x_i^k\right) + k\sum_{j=2}^k \sum_{e : |e \cap I| = j} (j - 1)\mathbf{x}^e}{1 - \sum_{i \in I} x_i^k} \le \rho(G - I),$$
  and Example 4.5 (line 788) writes the specialized regular-hypergraph bound with $\rho(G)$
  factored out of the entire numerator.
- **Observation**: Comparing with the unnormalized first part of Theorem 4.3 (line 741) and
  Theorem 4.2 (line 635), $\rho(G)$ multiplies only the term
  $1 - k\sum_{i \in I} x_i^k$, whereas the hyperedge-intersection correction
  $k\sum_{j=2}^k \sum_{|e \cap I| = j} (j - 1)\mathbf{x}^e$ is not multiplied by $\rho(G)$. For a
  regular $k$-uniform hypergraph with $\mathbf{x} = n^{-1/k}\mathbf{1}$, one has
  $\mathbf{x}^e = 1/n$, so multiplying numerator and denominator by $n$ gives
  $$\frac{\rho(G)(n - k|I|) + k\sum_{j=2}^k \sum_{e : |e \cap I| = j} (j - 1)}{n - |I|} \le \rho(G - I).$$
- **Formalization**: Formalized with the unfactored numerators in
  `LargestHypergraph.hypergraphSpectralRadius_deleteVertices_div_bounds` and the regular-hypergraph
  bound of Example 4.5.
- **Counterexamples (`Counterexamples.lean`)**:
  `counterexample_deleteVertices_spectralRadius_unfactored` and
  `counterexample_regular_deleteVertices_unfactored` evaluate both expressions on the connected
  $3$-regular graph $K_4$ (`TauCeti.UniformHypergraph.complete 2 (Fin 4)`) with $I = \{0, 1\}$,
  where $\rho(K_4) = 3$, $\rho(K_4 - I) = \rho(K_2) = 1$, the amended bound equals $1 \le 1$, and
  the factored formula evaluates to $3 > 1$.

### 5. Corollary 5.1 (`main.tex` line 1313) and Example 5.2 (`main.tex` line 1334): Complement Sum in the Denominator

- **Source statement (`arXiv:2306.14244v1`, lines 1311–1314)**:
  > *"Moreover, if $\sum_{i \in I} x_i^k \ne 0$, then
  > $\lambda(G - I) \le \frac{\lambda(G)(1 - k\sum_{i \in I} x_i^k) + k\sum_{j=2}^k \sum_{e : |e \cap I| = j}(j - 1)\mathbf{x}^e}{\sum_{i \in I} x_i^k}$."*
- **Observation**: Since $G - I$ is the subhypergraph induced on the *complement* vertex set
  $[n] \setminus I$, applying the second part of Theorem 5.1 (line 1220) to
  $\mathcal{T} = \mathcal{A}(G)$ on $[n] \setminus I$ divides by the norm power on the retained
  vertices, namely
  $$\sum_{i \in [n] \setminus I} x_i^k = 1 - \sum_{i \in I} x_i^k$$
  under $\sum_{i \in I} x_i^k \ne 1$ (matching the denominator in Theorem 4.3 line 745).
- **Formalization**: `LeastInterlacing.hypergraphMinHEigenvalue_deleteVertices_le_div` uses the
  denominator $1 - \sum_{i \in I} x_i^k$ under $\sum_{i \in I} x_i^k \ne 1$.
- **Counterexample (`Counterexamples.lean`)**:
  `counterexample_deleteVertices_minHEigenvalue_denominator` shows that on $K_3$
  (`TauCeti.UniformHypergraph.complete 2 (Fin 3)`) with least eigenvector
  $\mathbf{x} = (1/\sqrt{6}, 1/\sqrt{6}, -2/\sqrt{6})^\top$ for $\lambda(K_3) = -1$ and
  $I = \{0\}$, one has $\lambda(K_3 - I) = \lambda(K_2) = -1$, whereas dividing by
  $x_0^2 = 1/6$ gives $-4 < -1$ (while dividing by $1 - x_0^2 = 5/6$ gives $-4/5 \ge -1$).

### 6. Theorem 5.3 (`main.tex` lines 1402–1410) and Theorem 5.4 (`main.tex` line 1453): Isolated-Vertex Equality Case and Notation

- **Source statements (`arXiv:2306.14244v1`, lines 1402–1410 and 1449–1454)**:
  Theorem 5.3 states that for a linear even-order $k$-uniform hypergraph $G$ with at least one edge,
  least eigenvector $\mathbf{x}$, and $i \in V(G)$,
  $$x_i^k \le \frac{d_i}{d_i + (k - 1)\lambda(G)^{\frac{k}{k - 1}}}$$
  with equality if and only if for $j \in V(G) \setminus \{i\}$,
  $x_j^k = \frac{\lambda(G)^{\frac{k}{k-1}} x_i^k}{d_i^2}$ when $j \sim i$ and $x_j = 0$ otherwise,
  and all incident monomials $\mathbf{x}^{e \setminus \{i\}}$ ($e \in E_i(G)$) have the same sign.
  Theorem 5.4 (line 1453) writes *"and $x_i = 0$ otherwise"*.
- **Observation**:
  1. When $i$ is an isolated vertex ($d_i = 0$), the eigenequation $\lambda(G) x_i^{k-1} = 0$ with
     $\lambda(G) \le -1$ forces $x_i = 0$, so both sides of `(5.1)` vanish (`0 = 0`) even though
     $\mathbf{x}$ is nonzero on the remaining vertices $j \not\sim i$ (and $d_i^2 = 0$ appears in
     the denominator of the equality condition). Thus the inequality `(5.1)` holds for all
     $i \in V(G)$, while the `iff` equality characterization requires $d_i \ge 1$.
  2. Since $k$ is even and $|E(G)| \ge 1$, one has $\lambda(G) \le -1 < 0$ and $k - 1$ is odd, so
     $\lambda(G)^{\frac{k}{k - 1}}$ denotes the real odd-root power
     $(\sqrt[k - 1]{\lambda(G)})^k = |\lambda(G)|^{\frac{k}{k - 1}} > 0$ (as confirmed on line 1465,
     where $(-1)^{\frac{k}{k - 1}} = 1$).
  3. In Theorem 5.4 line 1453 (and line 1467), *"and $x_i = 0$ otherwise"* is a typographical slip
     for *"and $x_j = 0$ otherwise"*.
- **Formalization**: `LeastLinear.leastEigenvector_coord_pow_le_of_isLinear` proves `(5.1)` for
  all $i \in V(G)$ using `|hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1))`;
  `LeastLinear.leastEigenvector_coord_pow_eq_iff_of_isLinear` proves the bidirectional equality
  characterization under `1 ≤ G.degree i`; and
  `LeastLinear.maxLeastEigenvectorCoord_eq_iff_of_isLinear` uses `x j = 0` for `¬ Adj j i`.
- **Counterexample (`Counterexamples.lean`)**:
  `counterexample_linear_coord_equality_isolated_vertex` exhibits the linear $2$-uniform hypergraph
  `TauCeti.UniformHypergraph.singleEdgeFin3` (`E = {{0, 1}}` on `Fin 3`, isolated vertex `i = 2`
  with $d_2 = 0$) and least eigenvector $\mathbf{x} = (1/\sqrt{2}, -1/\sqrt{2}, 0)^\top$, for which
  equality `0 = 0` holds in `(5.1)` at $i = 2$ while $0 \not\sim 2$ and $x_0 = 1/\sqrt{2} \ne 0$.

## Source & Attribution

- **Title**: *Largest and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs*
- **Author(s)**: Hongying Lin, Lu Zheng, Bo Zhou
- **Copyright**: Copyright © 2023 Hongying Lin, Lu Zheng, Bo Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.14244 (`arXiv:2306.14244v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope and Canonical Carriers

Every declaration lives inside `namespace Papers.arxiv_2306_14244` and is stated directly on
shared canonical mathematical carriers:

- **Order-$k$ real tensors**: `Hypermatrix k V ℝ`, reusing `Hypermatrix.IsSymmetric`,
  `Hypermatrix.IsNonneg`, `Hypermatrix.IsWeaklyIrreducible`, `Hypermatrix.spectralRadius`,
  `Hypermatrix.IsEigenvector`, `Hypermatrix.IsHEigenvalue`, `Hypermatrix.hEigenvalueSet`,
  `Hypermatrix.minHEigenvalue`, `Hypermatrix.unitSphereNonneg`, `Hypermatrix.lpUnitSphere`, and
  `Hypermatrix.uniformVec`.
- **Finite $k$-uniform hypergraphs**: `TauCeti.UniformHypergraph k V`, bridged to `Hypergraph V`
  for Cooper–Dutle adjacency tensors (`Hypergraph.adjTensor`), connectivity
  (`Hypergraph.IsConnected`), and regularity (`Hypergraph.IsRegular`, `Hypergraph.IsRegularOfDegree`),
  and reusing `TauCeti.UniformHypergraph.degree`, `minDegree`, `maxDegree`, `IsLinear`,
  `primalGraph`, and `fanoLinearHypergraph`.
- **Steiner systems $S(t, k, n)$**: `Finset.IsTDesign t n k 1 G.edges`.

Six minor statement discrepancies and typographical slips in `arXiv:2306.14244v1` (such as
nonnegative vs. strictly positive Perron vectors without weak irreducibility, odd-order unit
eigenvector sign conventions, and two algebraically mis-factored or complement-swapped fractions)
are documented in `## Formalization Notes` alongside machine-checked counterexamples in
[`Counterexamples.lean`](Papers/arxiv_2306_14244/Counterexamples.lean). For numerical MATLAB illustrations (Examples
4.1–4.3, 5.1–5.3), the formalization defines each exact rational tensor or $4$-uniform hypergraph
and proves the exact symbolic remainder simplifications and instantiated eigenvalue bounds.

## Module and Result Correspondence (`arXiv:2306.14244v1`)

| Source item (`main.tex`) | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 1–2 definitions (lines 74–275, 693, 1077, 1205, 1447, 1471) | `Defs.lean` | `lpNormSphere`, `IsZeroDiagonal`, `maxHEigenvalue`, `principalSubtensor`, `zeroOutside`, `rowSum`, `interlacingRemainder`, `adjTensor`, `hypergraphSpectralRadius`, `hypergraphMinHEigenvalue`, `deleteVertices`, `deleteVertex`, `deleteEdges`, `deleteEdge`, `IsSteinerSystem`, `maxVertexDeletedSpectralRadius`, `IsLeastTensorEigenvector`, `IsLeastEigenvector`, `maxLeastEigenvectorCoord`, `IsOddBipartite` |
| Proposition 1.1 (lines 130–135) | `Preliminaries.lean` | `perron_frobenius_nonneg_tensor`, `perron_frobenius_weakly_irreducible`, `maxHEigenvalue_eq_spectralRadius_of_isNonneg`, `minHEigenvalue_le_maxHEigenvalue_le_spectralRadius` |
| Lemmas 2.1–2.2 (lines 219–259) | `Preliminaries.lean` | `isLeast_eval_lpNormSphere`, `isGreatest_eval_lpNormSphere`, `exists_max_isEigenvector`, `isGreatest_eval_unitSphereNonneg_maxHEigenvalue`, `isEigenvector_maxHEigenvalue_of_eval_eq`, `hypergraphMinHEigenvalue_le_eval_le_spectralRadius_of_even` |
| Lemmas 2.3–2.6 (lines 279–389) | `Preliminaries.lean` | `maxHEigenvalue_nonneg_and_minHEigenvalue_nonpos_of_even`, `maxHEigenvalue_nonneg_of_isNonneg`, `hypergraphMinHEigenvalue_nonpos`, `maxHEigenvalue_principalSubtensor_eq_zeroOutside`, `minHEigenvalue_principalSubtensor_eq_zeroOutside`, `sum_Icc_choose` |
| Lemma 3.1 (lines 401–487) & Eqs. `(4.1)`, `(4.4)` | `InclusionExclusion.lean` | `mixedSliceSum_eq_alternating_sliceSum`, `eval_sub_zeroOutside_eq`, `eval_zeroOutside_eq_of_isEigenvector`, `neg_interlacingRemainder_adjTensor`, `exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord` |
| Theorem 4.1 (lines 494–501) & Examples 4.1–4.2 | `LargestTensor.lean` | `maxHEigenvalue_principalSubtensor_bounds`, `maxHEigenvalue_principalSubtensor_bounds_of_even`, `maxHEigenvalue_principalSubtensor_bounds_of_isNonneg`, `example41Tensor`, `interlacingRemainder_example41Tensor`, `example42Tensor`, `interlacingRemainder_example42Tensor` |
| Theorem 4.2 (lines 630–638) & Example 4.3 | `LargestTensor.lean` | `spectralRadius_principalSubtensor_bounds`, `example43Tensor`, `interlacingRemainder_example43Tensor` |
| Corollary 4.1 (lines 682–690) & Example 4.4 (Eq. `(4.2)`) | `LargestTensor.lean` | `spectralRadius_principalSubtensor_lt_of_isWeaklyIrreducible`, `spectralRadius_principalSubtensor_bounds_of_rowSum_eq`, `example44Tensor`, `spectralRadius_principalSubtensor_example44Tensor`, `rowSum_lowerBound_example44Tensor` |
| Theorem 4.3 (lines 736–747) & Example 4.5 | `LargestHypergraph.lean` | `hypergraphSpectralRadius_deleteVertices_bounds`, `hypergraphSpectralRadius_deleteVertices_div_bounds`, `sum_pow_lt_one_of_isConnected`, `hypergraphSpectralRadius_deleteVertices_ge_of_isRegular` |
| Corollary 4.2 (Eq. `(4.5)`, lines 793–804) | `LargestHypergraph.lean` | `sum_pow_le_inv_add_of_isConnected`, `eigenvector_coord_le_rpow_inv` |
| Theorem 4.4 (Eq. `(4.6)`, lines 823–837) | `LargestHypergraph.lean` | `hypergraphSpectralRadius_deleteVertex_bounds`, `hypergraphSpectralRadius_deleteVertex_div_le`, `hypergraphSpectralRadius_deleteVertex_eq_div_iff` |
| Theorem 4.5 (lines 989–1058) & `[LKY, Thm. 3.1]` | `LinearSteiner.lean` | `linear_eigenvector_coord_le`, `linear_eigenvector_coord_eq_imp`, `hypergraphSpectralRadius_deleteVertex_ge_sub_rpow`, `hypergraphSpectralRadius_deleteVertex_eq_sub_rpow_iff` |
| Theorem 4.6 (Steiner characterization, lines 1075–1135) & Fano witness | `LinearSteiner.lean` | `IsSteinerSystem.degree_mul_pred_eq`, `IsSteinerSystem.card_edges_mul_eq`, `maxVertexDeletedSpectralRadius_bounds`, `maxVertexDeletedSpectralRadius_eq_sub_rpow_iff`, `maxVertexDeletedSpectralRadius_eq_sub_one_iff`, `isSteinerSystem_fanoLinearHypergraph` |
| Theorem 4.7 (lines 1141–1148) & Examples 4.6–4.7 ($C_{2n}^3, P_{2n-1}^3$) | `LargestHypergraph.lean` | `hypergraphSpectralRadius_deleteEdges_bounds`, `hypergraphSpectralRadius_deleteEdge_ge_of_isRegular`, `looseCycle3`, `loosePath3`, `hypergraphSpectralRadius_looseCycle3`, `hypergraphSpectralRadius_loosePath3`, `tendsto_loosePath3_spectralRadius_div_lower_bound` |
| Theorem 5.1 (lines 1210–1222) & Example 5.1 | `LeastInterlacing.lean` | `minHEigenvalue_principalSubtensor_bounds`, `minHEigenvalue_principalSubtensor_le_div`, `example51Tensor`, `example51_bounds` |
| Corollary 5.1 (lines 1302–1315) & Example 5.2 | `LeastInterlacing.lean` | `hypergraphMinHEigenvalue_deleteVertices_bounds`, `hypergraphMinHEigenvalue_deleteVertices_le_div`, `hypergraphMinHEigenvalue_eq_neg_one_of_card_edges_eq_one`, `example52Hypergraph`, `hypergraphMinHEigenvalue_deleteVertices_example52` |
| Theorem 5.2 (lines 1340–1347) & Example 5.3 | `LeastInterlacing.lean` | `hypergraphMinHEigenvalue_deleteEdges_bounds`, `example53Hypergraph`, `example53_bounds` |
| Theorems 5.3–5.4 (lines 1402–1469) | `LeastLinear.lean` | `leastEigenvector_coord_pow_le_of_isLinear`, `leastEigenvector_coord_pow_eq_iff_of_isLinear`, `maxLeastEigenvectorCoord_le_of_isLinear`, `maxLeastEigenvectorCoord_eq_iff_of_isLinear` |
| Theorem 5.5 (lines 1481–1517) & `k = 4` witness | `LeastEigenvalues.lean` | `hypergraphMinHEigenvalue_eq_neg_spectralRadius_of_isOddBipartite`, `maxLeastEigenvectorCoord_ge_of_isOddBipartite`, `maxLeastEigenvectorCoord_eq_iff_isRegular_of_isOddBipartite`, `singleEdgeFin4_witnesses` |
| Discrepancy counterexamples (Items 1–6) | `Counterexamples.lean` | `counterexample_perron_frobenius_without_weak_irreducibility`, `counterexample_odd_order_zero_diagonal_minHEigenvalue_pos`, `counterexample_odd_order_subtensor_interlacing_signed_eigenvector`, `counterexample_deleteVertices_spectralRadius_unfactored`, `counterexample_deleteVertices_minHEigenvalue_denominator`, `counterexample_linear_coord_equality_isolated_vertex` |
