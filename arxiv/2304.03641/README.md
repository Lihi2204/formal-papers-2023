# Formalization of `arXiv:2304.03641` (OBCD on the Stiefel Manifold)

Lean 4 formalization of Ganzhao Yuan, *"A Block Coordinate Descent Method for Nonsmooth Composite
Optimization under Orthogonality Constraints"* (`arXiv:2304.03641v4`, 2026-05-15).

## Source & Attribution

- **Title**: *A Block Coordinate Descent Method for Nonsmooth Composite Optimization under Orthogonality Constraints*
- **Author(s)**: Ganzhao Yuan
- **Copyright**: Copyright © 2026 Ganzhao Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.03641 (`arXiv:2304.03641`, publication date 2026-05-14); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Overview

All sound active definitions, assumptions, lemmas, propositions, theorems, and corollaries in
the compiled English LaTeX source (`iclr2026_conference.tex`,
`arXiv:2304.03641v4`, compiled up to `\end{document}` at line 4724) are formalized in Lean 4
inside `namespace Papers.arxiv_2304_03641` and proved strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external
megatheorems. (Commented-out draft blocks and uncompiled orphan `.tex` files, as well as empirical
benchmark plots and tables, are excluded.)

## Refuted Key Results

- **Theorem 3.8(a) (`theorem:relation`, `iclr2026_conference.tex:733`, Appendix `2797–2806`, `arXiv:2304.03641v4`)**:
  Asserts $\{\text{critical points}\} \supseteq \{\mathrm{BS}_2\text{-points}\}$. In Appendix
  `iclr2026_conference.tex:2791–2795`, the necessary condition
  `∀ B, 0 = U_Bᵀ (G_B Xᵀ - X G_Bᵀ) U_B` (`IsBlockNecessaryPoint`) allows $G_{\mathcal{B}} \in \partial F(X)$ to vary with
  the working set $\mathcal{B}$, whereas applying `eq:zero:W` requires a single block-independent
  $G \in \partial F(X)$ when $2 \le k < n$. This inclusion is refuted under strict Assumption
  ($\mathbb{A}$sm-ii) $\ell_1$ penalty by
  `Papers.arxiv_2304_03641.counterexample_theorem_relation_c_l1_spca`
  ([StationarityRelations.lean](Papers/arxiv_2304_03641/StationarityRelations.lean)), on $\mathrm{St}(3, 2)$ with $k = 2$.
  Repaired equivalence holds for coupled-subgradient stationarity `IsCoupledABSkPoint`, for full
  block $k = n$, when $\partial F(X)$ is a subsingleton, or when $h = 0$.

- **Lemma 4.4(a) (`lemma:conv:rate:ratio:2`, `iclr2026_conference.tex:866`, Appendix `3399, 3410`, `arXiv:2304.03641v4`)**:
  States $\mathbb{E}_{\xi^{t+1}}[\mathrm{dist}^2(0, \partial_{\mathcal{M}}\mathcal{K}(I_k; X^{t+1}, \mathcal{B}^{t+1}))] \le \phi \cdot \mathbb{E}_{\xi^t}[\|\bar{V}^t - I_k\|_F^2]$, indexing the
  subproblem by the fresh working set $\mathcal{B}^{t+1}$, whereas the proof substitutes the KKT
  equation on the active working set $\mathcal{B}^t$ that generated $X^{t+1}$ from $X^t$. The
  fresh-working-set squared expectation bound is refuted on $\mathrm{St}(3, 1)$ with $k = 2$, $f = 0$, and $\ell_1$
  penalty by `Papers.arxiv_2304_03641.counterexample_lemma_4_4_fresh_block`
  ([Convergence.lean](Papers/arxiv_2304_03641/Convergence.lean)). The repaired deterministic active-block bounds on
  $\mathcal{B}^t$ are proved in `norm_blockRiemSubdiffAtOne_le_phiConst` and
  `infDist_zero_blockRiemSubdiffAtOne_le_phiConst`.

- **Theorem 4.6 (`theorem:global:conv:subg`, `iclr2026_conference.tex:881–888`, Appendix `3633–3652`, `arXiv:2304.03641v4`)**:
  For general partial blocks $2 \le k < n$, the Appendix proof chains the invalid fresh-block swap
  of Lemma 4.4(a) (`iclr2026_conference.tex:3641–3642`). On $\mathrm{St}(3, 1)$ with $k = 2$,
  $f = 0$, and $\ell_1$ penalty,
  `Papers.arxiv_2304_03641.counterexample_theorem_global_conv_subg`
  ([KLFiniteLength.lean](Papers/arxiv_2304_03641/KLFiniteLength.lean)) refutes the claimed $\epsilon$-criticality
  iteration bound for $2 \le k < n$.
  Downstream results not formalized (depend on refuted `theorem:global:conv:subg` for
  $2 \le k < n$): Riemannian subgradient $\mathcal{O}(\epsilon^{-1})$ complexity bound in the
  partial-block regime $2 \le k < n$. The repaired full-block ($k = n \ge 2$) Riemannian
  subgradient iteration-complexity theorem is formalized in
  `obcdExact_fullBlock_riemSubdiff_iteration_bound`
  ([SubgradComplexity.lean](Papers/arxiv_2304_03641/SubgradComplexity.lean)).

- **Theorem 4.10 (`theorem:conv:KL`, `iclr2026_conference.tex:947–960`, Appendix `3669–3748`, `arXiv:2304.03641v4`)**:
  For general partial blocks $2 \le k < n$, the subgradient-to-step bridge invoked in Appendix
  `iclr2026_conference.tex:3669–3748` is refuted both pointwise on inactive blocks and in uniform
  block expectation on $\mathrm{St}(3, 1)$ at $k = 2$ by
  `Papers.arxiv_2304_03641.counterexample_kl_subg_bridge`
  ([KLFiniteLength.lean](Papers/arxiv_2304_03641/KLFiniteLength.lean)).
  Downstream results not formalized (depend on refuted `theorem:conv:KL` for
  $2 \le k < n$): finite-length summability and Kurdyka–Łojasiewicz convergence rates (Theorem
  4.11, `theorem:conv:KL:KL`, `iclr2026_conference.tex:964–980`) in the partial-block
  regime $2 \le k < n$. The repaired full-block ($k = n \ge 2$) finite-length and KL
  convergence-rate theorems are formalized in [FullBlockKL.lean](Papers/arxiv_2304_03641/FullBlockKL.lean),
  [KLRates.lean](Papers/arxiv_2304_03641/KLRates.lean), and [FullBlockWitness.lean](Papers/arxiv_2304_03641/FullBlockWitness.lean).

## Canonical Shared Foundations

The formalization builds directly on canonical shared matrix and variational analysis definitions
from `Mathlib`, `TauCeti`, and `PaperLib`:

- Stiefel manifold `Matrix.stiefelMatrixSet`, Frobenius inner product space, metric projection,
  and Householder/Givens/thin-SVD machinery:
  `PaperLib.Analysis.Matrix.MetricProjection`,
  `PaperLib.Analysis.Matrix.SingularSubspacePerturbation`,
  `PaperLib.Analysis.Matrix.StiefelTangent`,
  `PaperLib.Analysis.Matrix.StiefelCanonicalGrad`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.Householder`.
- Extended-real Fréchet and limiting subdifferentials, normal cones, Kurdyka–Łojasiewicz
  exponents, and semialgebraic calculus:
  `PaperLib.Optimization.VariationalAnalysis.{NormalCone, NormalConeCalculus, HorizonClarke, LojasiewiczExponent, SemialgebraicKL, Coderivative}`.

## Module Map

- [Papers/arxiv-2304.03641.lean](Papers/arxiv_2304_03641/): root export module importing all 16
  component modules.
- [BlockUpdate.lean](Papers/arxiv_2304_03641/BlockUpdate.lean): working-set row indicator `blockIndMat`, constraint-preserving
  row-block update `blockUpdate`, vectorization `Matrix.vec`/`vecMat`, weighted norm
  `weightedNormSq`, reduced Hessian `reducedHessian`, exact subproblem reductions, and Lemmas
  2.1–2.4 and Appendix `lemma:2by2:reduction:2` / `lemma:I:matrix`.
- [OrthogonalBasis.lean](Papers/arxiv_2304_03641/OrthogonalBasis.lean): Givens rotations `givensRot` and Jacobi reflections
  `jacobiRefl` (Lemma 2.5), Remark 2.6(ii) reflection necessity (`A` and `B`), $C_n^2$-factor
  basis representation of $\mathrm{O}(n)$ and $\mathrm{St}(n, r)$ (Theorem 3.1), arbitrary-$k$
  extension (Corollary 3.2), and $2 \times 2$ Cayley-transform invariance (Lemma A.3).
- [PrincipalBlocks.lean](Papers/arxiv_2304_03641/PrincipalBlocks.lean): $k$-element working sets `allKBlocks`, principal
  submatrix vanishing (`eq:WWW`), combinatorial squared Frobenius identity (`lemma:WWW`), Stiefel
  tangent projection uniqueness (`lemma:absil`), and matrix semialgebraic KL property (`prop:KL`).
- [SubproblemOneD.lean](Papers/arxiv_2304_03641/SubproblemOneD.lean): $2 \times 2$ trigonometric minimization (Lemma A.8
  and Lemma B.1 including sharpness witness for the vertical $\cos \theta = 0$ candidates
  `(0, ±1)`), `EReal` unit-circle reductions (`oneDimCircleERealObj`), and smooth derivatives.
- [CompositeModel.lean](Papers/arxiv_2304_03641/CompositeModel.lean): row-separable penalties (`rowSepPenalty`,
  `l0RowPenalty`, `l1RowPenalty`, `nonnegRowIndicator`), `SmoothBlockMajorization` (Assumption
  ($\mathbb{A}$sm-i)), quadratic trace majorization, and exact Stiefel Fréchet and limiting normal
  cones.
- [VariationalCalculus.lean](Papers/arxiv_2304_03641/VariationalCalculus.lean): row-wise Fréchet/limiting subdifferential
  calculus, smooth-plus-nonsmooth sum rules, subdifferential regularity for $\ell_0$, $\ell_1$,
  and $\mathcal{I}_{\ge 0}$, Riemannian subdifferential `riemSubdiff`, and Stiefel critical point
  characterizations (Definition 3.4, `lemma:c:and:local:point`).
- [Optimality.lean](Papers/arxiv_2304_03641/Optimality.lean): extended-real exact subproblem objective `obcdExactERealObj`,
  stationarity conditions (`IsBSkPoint`, `IsBlockNecessaryPoint`, `IsCoupledABSkPoint`), Theorem
  3.8(b) (`isBSkPoint_of_isMinOn_compositeObj` and its joint non-vacuity witness
  `nonvacuity_isBSkPoint_of_isMinOn_compositeObj`), Theorem 3.8(c) monotonicity
  $\mathrm{BS}_{k+1} \subseteq \mathrm{BS}_k$ (`isBSkPoint_of_succ`), and Theorem 3.8(d) reverse
  inclusion counterexamples (`counterexample_theorem_relation_d_*`).
- [StationarityRelations.lean](Papers/arxiv_2304_03641/StationarityRelations.lean): repaired Theorem 3.8(a) linking
  $\mathrm{BS}_k$, block-necessary stationarity (`eq:necessary`), coupled stationarity, and
  Stiefel critical points (`k = n`, singleton $\partial F$, $h = 0$, and rational $\ell_1$-SPCA
  counterexample `counterexample_theorem_relation_c_l1_spca`).
- [BreakpointMethod.lean](Papers/arxiv_2304_03641/BreakpointMethod.lean): matrix-to-1D reductions (`obcdQuadObj` and
  `obcdQuadERealObj` on Givens rotations and Jacobi reflections), 8-candidate global
  $\mathrm{St}(2, 2)$ optimality, and Breakpoint Searching Method (`BSM`) candidate sets for
  $\ell_0$, $\ell_1$, and $\mathcal{I}_{\ge 0}$ (Appendix `app:sect:bps`), plus the zero-slope
  $\ell_1$ counterexample.
- [Convergence.lean](Papers/arxiv_2304_03641/Convergence.lean): $\epsilon$-$\mathrm{BS}_k$ gap (Definition 4.1),
  sufficient decrease and $\mathcal{O}(\epsilon^{-1})$ expected complexity bounds (Theorem 4.2,
  with non-vacuity witness `nonvacuity_obcdExact_expected_iteration_bound`), and active-block
  Riemannian subgradient bound (Lemma 4.4(a)) with squared fresh-block counterexample
  (`counterexample_lemma_4_4_fresh_block`).
- [KLConvergence.lean](Papers/arxiv_2304_03641/KLConvergence.lean): $L^2$ RMS and sharp $L^1$ working-set bounds
  (Lemma 4.4(b)), subdifferential distance bound (Lemma A.7), sharpness witness for $L^1$ mean,
  and capped-$\ell_1$ Asm-ii counterexample to Lemma A.7 without regularity.
- [KLFiniteLength.lean](Papers/arxiv_2304_03641/KLFiniteLength.lean): rational $\ell_1$-SPCA $\mathrm{St}(3, 1)$
  counterexamples `counterexample_theorem_global_conv_subg` (Theorem 4.6, $2 \le k < n$) and
  `counterexample_kl_subg_bridge` (Theorem 4.10, $k < n$), and generalized locally Lipschitz
  subproblem KKT conditions.
- [FullBlockKL.lean](Papers/arxiv_2304_03641/FullBlockKL.lean): repaired Theorem 4.10 finite-length convergence, iterate
  summability, Cauchy convergence, and criticality for full-block `OBCD-Exact` ($k = n \ge 2$).
- [KLRates.lean](Papers/arxiv_2304_03641/KLRates.lean): Theorem 4.11 (`theorem:conv:KL:KL`) finite-step ($\sigma = 0$),
  linear ($\sigma \in (0, 1/2]$), and sublinear ($\sigma \in (1/2, 1)$) KL convergence rates for
  full-block `OBCD-Exact` ($k = n \ge 2$).
- [FullBlockWitness.lean](Papers/arxiv_2304_03641/FullBlockWitness.lean): concrete $\mathrm{St}(2, 1)$ non-vacuity witness
  instantiating full-block finite-length convergence and KL convergence rates.
- [SubgradComplexity.lean](Papers/arxiv_2304_03641/SubgradComplexity.lean): repaired full-block ($k = n \ge 2$) Riemannian
  subgradient iteration complexity (`obcdExact_fullBlock_riemSubdiff_iteration_bound`) and
  concrete $\mathrm{St}(2, 1)$ non-vacuity witness.

## Formalization Notes

This section records statement discrepancies, scope qualifications, and formalization clarifications
identified relative to `iclr2026_conference.tex`
(`arXiv:2304.03641v4`). Every claim below is backed by an explicit compiling theorem or
counterexample in `Papers.arxiv_2304_03641`, proved strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Theorem 3.8 (`theorem:relation`, `iclr2026_conference.tex:712–755, 2764–2832`)

- **Part (a) (`L733, 2791–2806`): Block-Independent Subgradient Coupling**:
  Theorem 3.8(a) asserts $\{\text{critical points}\} \supseteq \{\mathrm{BS}_2\text{-points}\}$.
  In Appendix `iclr2026_conference.tex:2791–2795`, the necessary condition `(eq:necessary)` only
  guarantees `∀ B, 0 = U_Bᵀ (G_B Xᵀ - X G_Bᵀ) U_B` (`IsBlockNecessaryPoint`) for a
  working-set-dependent subgradient $G_{\mathcal{B}} \in \partial F(X)$, whereas applying
  `eq:WWW` (`L2797`) requires a single fixed $G \in \partial F(X)$ independent of $\mathcal{B}$
  when $2 \le k < n$.
  - **Counterexample (`Papers.arxiv_2304_03641.counterexample_theorem_relation_c_l1_spca`)**:
    On $\mathrm{St}(3, 2)$ with $k = 2$, $f(Y) = \frac{1}{2}\mathrm{tr}(Y^\top C Y)$, and
    strict Assumption ($\mathbb{A}$sm-ii) $\ell_1$ penalty $h'(z) = \|z\|_1$,
    $X = \begin{bsmallmatrix} 1 & 0 \\ 0 & 3/5 \\ 0 & 4/5 \end{bsmallmatrix} \in \mathrm{St}(3, 2)$
    is an exact `IsBSkPoint 2` and `IsBlockNecessaryPoint 2` yet fails `IsCoupledABSkPoint` and
    `IsCriticalPoint`. (At $k = 1$, even $h = 0$ fails criticality, witnessed by
    `counterexample_theorem_relation_c_k_eq_one`.)
  - **Repaired statements**: Equivalence holds for coupled-subgradient stationarity
    (`isCoupledABSkPoint_iff_isCriticalPoint`), for $k = n$
    (`isBlockNecessaryPoint_self_iff_isCriticalPoint`), when $\partial F(X)$ is a subsingleton
    (`isCriticalPoint_of_isBlockNecessaryPoint_of_subsingleton`), or when $h = 0$
    (`isBlockNecessaryPoint_zero_iff_isCriticalPoint`).
- **Parts (b)–(d) (`L735–739, 2810–2832`)**:
  Part (b) (`{BS_k-points} ⊇ {global optimal points}`) is proved for $X \in \mathrm{dom}\,h$ in
  `isBSkPoint_of_isMinOn_compositeObj`; Part (c) (`{BS_k} ⊇ {BS_{k+1}}`) is proved in
  `isBSkPoint_of_succ` (assuming $h' \ne \bot$, $h(X) \ne \top$, and compatible weights); Part (d)
  (failure of all three reverse inclusions) is proved in
  `counterexample_theorem_relation_d_crit_not_bs2`,
  `counterexample_theorem_relation_d_bsk_not_globalMin`, and
  `counterexample_theorem_relation_d_bs2_not_bs3`.

---

### 2. Remark 2.6(ii) (`rek:one:dim`, `iclr2026_conference.tex:580–583, 2296–2305`)

- Active Remark 2.6(ii) exhibits $\mathbf{A} = \begin{bsmallmatrix} 1 & 0 \\ -1 & -1 \end{bsmallmatrix}$
  and $\mathbf{B} = \begin{bsmallmatrix} 1 & 0 \\ 1 & 2 \end{bsmallmatrix}$ to illustrate the
  need for reflections $\mathbf{V}^{\mathrm{ref}}_\theta$. In `OrthogonalBasis.lean`,
  `exists_jacobiRefl_min_rem26MatA` proves that on $\mathbf{A}$ the global minimum $5 - 2\sqrt{5} < 3$
  is strictly attained by a Jacobi reflection and cannot be reached by rotations or Cayley steps,
  whereas on $\mathbf{B}$ (`twelve_le_rem26ObjB_of_mem_stiefelMatrixSet`,
  `sixteen_le_rem26ObjB_jacobiRefl`), the global minimum $12$ is attained at the rotation
  $\mathbf{I}_2$.
- **Theorem 3.1 / Corollary 3.2 (`L608–629`)**: Basis representation requires $n \ge 2$
  (`exists_pairBlockProd_eq_of_mem_stiefelMatrixSet`), and extends to all $2 \le k \le n$ in
  `exists_kBlockProd_eq_of_mem_stiefelMatrixSet` and `exists_foldr_blockUpdate_eq_of_mem_stiefelMatrixSet`.
- **Lemma A.3 (`lemma:C:transform`, `L1551–1619`)**: Line `1555` prints $\mathbf{I}_k$
  for $\mathbf{I}_2$; formalized for $2 \times 2$ skew-symmetric $A$ in
  `cayleyTransform_fin_two_mem_stiefelMatrixSet` and `det_cayleyTransform_fin_two`.

---

### 3. Theorem 4.2(b), Lemma 4.4(a), and Theorem 4.6 (`iclr2026_conference.tex:824–888`)

- **Theorem 4.2(b) (`L829, 835`)**: Active v4 uses the tight threshold $T \ge \tilde{c}/\epsilon$
  without $C_n^k$; `obcdExact_expected_iteration_bound` ([Convergence.lean](Papers/arxiv_2304_03641/Convergence.lean))
  formalizes this exact bound.
- **Lemma 4.4(a) (`lemma:conv:rate:ratio:2`, `L866, 3399, 3410`)**: The fresh-working-set
  squared expectation bound is refuted on $\mathrm{St}(3, 1)$ ($k = 2$, $f = 0$, $\ell_1$ penalty) by
  `counterexample_lemma_4_4_fresh_block`; the repaired active-block bound on $\mathcal{B}^t$ is
  proved in `norm_blockRiemSubdiffAtOne_le_phiConst`.
- **Theorem 4.6 (`theorem:global:conv:subg`, `L881–888, 3633–3652`)**: Because its proof
  invokes the invalid fresh-block swap of Lemma 4.4(a), Theorem 4.6 fails for $2 \le k < n$,
  refuted by `counterexample_theorem_global_conv_subg` ([KLFiniteLength.lean](Papers/arxiv_2304_03641/KLFiniteLength.lean)),
  and is proved for full-block $k = n \ge 2$ in `obcdExact_fullBlock_riemSubdiff_iteration_bound`.

---

### 4. Lemma 4.4(b), Lemma A.7, and Theorems 4.10–4.11 (`iclr2026_conference.tex:869, 947–980, 1683`)

- **Lemma 4.4(b) (`lemma:conv:rate:ratio:2`, `L869, 1621, 3479`)**: Active v4 already states
  the squared $L^2$ expectation $\mathbb{E}[\mathrm{dist}^2]$ bound; `infDist_zero_riemSubdiff_le_rms_block`
  formalizes the RMS form, `infDist_zero_riemSubdiff_le_block_full` proves the sharp $L^1$ bound
  with factor $\gamma \sqrt{C_n^k}$, and `counterexample_lemma_skew_property_l1_mean` provides a
  sharpness witness showing why the $L^1$ mean cannot hold with factor $\gamma$ alone.
- **Lemma A.7 (`lemma:subg:bound`, `L1683–1709`)**: Requires $X \in \mathrm{St}(n, r)$,
  $\partial h(X) \neq \emptyset$, and subdifferential regularity of $h$ (`infDist_zero_limitingSubdiff_stiefelCompositeObj_le`).
  Without regularity, even under strict Assumption ($\mathbb{A}$sm-ii) coordinate-wise
  separability (`L268`) with the paper's capped-$\ell_1$ penalty
  $h(X) = \sum_{i,j} \min(|X_{ij}|, 1/\sqrt{2})$ on $\mathrm{St}(2, 1)$ at
  $X = [1/\sqrt{2}, 1/\sqrt{2}]^\top$ and $f = 0$, we have
  $\mathrm{dist}(0, \partial_{\mathcal{M}} F(X)) = 0 < 1/\sqrt{2} \le \mathrm{dist}(0, \partial F^\circ(X))$,
  proved in `counterexample_lemma_subg_bound_nonregular` ([KLConvergence.lean](Papers/arxiv_2304_03641/KLConvergence.lean)).
- **Theorems 4.10 & 4.11 (`L947–980, 3669–3748`)**: The partial-block $2 \le k < n$ bridge is
  refuted by `counterexample_kl_subg_bridge` ([KLFiniteLength.lean](Papers/arxiv_2304_03641/KLFiniteLength.lean)); the
  full-block ($k = n \ge 2$) finite-length property (`L947`, correcting the running index typo
  $X^{t+1} - X^t$ to $X^{i+1} - X^i$) and KL convergence rates (`Theorem 4.11`, `L964–980`) are
  proved in [FullBlockKL.lean](Papers/arxiv_2304_03641/FullBlockKL.lean), [KLRates.lean](Papers/arxiv_2304_03641/KLRates.lean), and
  [FullBlockWitness.lean](Papers/arxiv_2304_03641/FullBlockWitness.lean).

---

### 5. Lemma B.1 and Section `app:sect:bps` (`iclr2026_conference.tex:2061–2179`)

- **Lemma B.1 (`lemma:one:dim:tan`, `L2061–2132`)**: Active v4 already includes both tangent
  branches $[c_1, s_1], [c_2, s_2]$ and both vertical candidates $[0, 1], [0, -1]$;
  `isMinOn_oneDimCircleObj_of_tan_and_vertical` formalizes Lemma B.1 and
  `counterexample_lemma_one_dim_tan_cos_zero` ([SubproblemOneD.lean](Papers/arxiv_2304_03641/SubproblemOneD.lean))
  provides a sharpness witness showing why $[0, \pm 1]$ are strictly necessary.
- **Section `app:sect:bps` (`L2134–2179`, [BreakpointMethod.lean](Papers/arxiv_2304_03641/BreakpointMethod.lean))**:
  (1) Dropping $y_i = 0$ terms at `L2136` is valid for $\ell_0$ (`l0TanObj_eq_add_filter`) but
  invalid for $\ell_1$ (`counterexample_l1_drop_zero_slope`; instead $y_i = 0$ folds into the
  cosine coefficient in `l1TanObj_eq_fold_zero_slope`) and detects infeasibility for
  $\mathcal{I}_{\ge 0}$ when $x_i < 0$ (`nonnegFeasibleSet_eq_empty_of_zero_slope_neg`);
  (2) `L2153, 2169` write $\bar{t} = x_i / y_i$ without the minus sign (`L2178` uses $-x_i / y_i$);
  `breakpoint_linear_eq_zero_iff` proves $x + ty = 0 \iff t = -(x/y)$;
  (3) `mem_l1CandidateFinset_of_isLocalMin` uses the exact quartic non-degeneracy hypothesis on
  $t_0$'s sign interval.
