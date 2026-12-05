# Accelerating Distributed Nash Equilibrium Seeking (`arXiv:2310.15384v1`)

Lean 4 formalization of Tatiana Tatarenko and Angelia Nedić, *"Accelerating Distributed Nash Equilibrium Seeking"*, `arXiv:2310.15384v1` (2023), grounded in `root.tex`.

## Verification Scope

- **Complete unconditional formalization**: Every definition, assumption, intermediate lemma, proposition, theorem, and corollary in the compiled LaTeX source (`root.tex`) is formalized with zero `sorry`s and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Namespace isolation**: All declarations live inside `namespace Papers.«arxiv-2310.15384»` and are exported via `Papers/arxiv-2310.15384.lean`.
- **Canonical carriers**: Game-theoretic objects, variational inequalities, Euclidean/Hilbert projections, Frobenius norms/inner products, stochastic matrices, and graph connectivity are stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`GameTheory.IsCostNashEquilibriumOn`, `GameTheory.costPseudoGradient`, `GameTheory.IsVariationalInequalitySol`, `GameTheory.hilbertProjection`, `GameTheory.IsStarStronglyMonotoneAt`, `Matrix.frobeniusInnerProductSpace`, `Matrix.rowStochastic`, `Matrix.colStochastic`, `SimpleGraph.Connected`).

## Module Structure & Paper Correspondence

| Source (`root.tex`, `arXiv:2310.15384v1`) | Lean Module | Key Declarations (`Papers.«arxiv-2310.15384».*`) |
|:--- |:--- |:--- |
| Section II, Def. 1, Def. 2, Eq. (1) | `ConvexGame.lean` | `partialDerivJ`, `pseudoGradient`, `isCostNashEquilibriumOn_iff_isVariationalInequalitySol`, `isCostNashEquilibriumOn_iff_forall_inner_nonneg` |
| Assumptions 1–3 | `ConvexGame.lean` | `IsConvexGame`, `IsRestrictedStronglyMonotoneGame`, `eq_of_isCostNashEquilibriumOn`, `existsUnique_isCostNashEquilibriumOn`, `IsCoordLipschitzGame`, `IsGlobalCoordLipschitzGame`, `pseudoGradLipConst` |
| Assumption 4, Eq. (2), Eq. (5) | `MixingMatrix.lean` | `commGraph`, `IsConnectedMixingMatrix`, `mixingContraction`, `mixingContraction_lt_one`, `consensusMatrix`, `disagreementMatrix`, `norm_sub_replicateRowMatrix_sq`, `norm_mul_disagreementMatrix_sq_le` |
| Lemma 2 | `MixingMatrix.lean` | `matrixProjection`, `three_point_hilbertProjection_le`, `three_point_matrixProjection_le` |
| Section III-A, Eq. (3), Lemma 1 | `Algorithm.lean` | `augActionSet`, `fullActionSet`, `augPseudoGrad`, `inner_augPseudoGrad_eqStar_nonneg`, `mul_norm_sub_sq_le_inner_augPseudoGrad`, `lipschitzOnWith_augPseudoGrad`, `lipschitzWith_augPseudoGrad_of_isGlobal` |
| Algorithm 1, Eq. (4) | `Algorithm.lean` | `admCompactStep`, `admSeq`, `admHatSeq`, `admLocalStep`, `admLocalSeq`, `admLocalSeq_eq_admSeq` |
| Proposition 1, Eqs. (6)–(15) | `ThreePointPotential.lean` | `potentialA1`, `potentialA2`, `potentialB1`, `potentialB2`, `three_point_potential_bound`, `three_point_potential_bound_of_isGlobal` |
| Theorem 1, Eq. (16), Corollary 1 | `Convergence.lean` | `admStepBound1`..`admStepBound4`, `admRateEps`, `admEta`, `adm_geometric_convergence`, `adm_convergence_le_stepBound3`, `adm_geometric_convergence_of_isGlobal`, `adm_explicit_rate_corollary`, `adm_skewQuadraticCost_lazyTwoMatrix_witness` |

## Formalization Notes

All line numbers below refer to `root.tex` (`arXiv:2310.15384v1`).

### 1. Positive Self-Loop Weights Required for Strict Contraction $\sigma < 1$ (Assumption 4, Eq. (2), lines 309–314 & 320–325)

- **Source statement**: Assumption 4 (lines 309–314) assumes that the mixing matrix $W = [w_{ij}]$ is doubly stochastic, symmetric, and compatible with a connected undirected graph $G = ([n], \mathcal{A})$ (i.e., $w_{ij} > 0$ whenever $\{i, j\} \in \mathcal{A}$), without requiring positive diagonal weights $w_{ii} > 0$ or non-bipartiteness. Eq. (2) (lines 320–325) then states $\sigma = \|W - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\|_2 < 1$.
- **Note**: For a connected bipartite graph with zero self-loops, a symmetric doubly stochastic matrix can have eigenvalue $-1$, yielding $\sigma = 1$ and preventing consensus contraction (for $n = 1$, the zero-sum subspace is $\{0\}$ so $\sigma = 0$).
- **Formal counterexample**: `Papers.«arxiv-2310.15384».bipartiteSwapMatrix` defines the $2 \times 2$ swap matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on the connected complete graph $K_2$; `isConnectedMixingMatrix_bipartiteSwapMatrix` verifies Assumption 4, while `mixingContraction_bipartiteSwapMatrix_eq_one` proves $\sigma = 1$.
- **Resolution**: Adding the standard lazy/self-loop condition `∀ i, 0 < W i i` (as in the consensus literature cited at lines 318 and 321) yields `mixingContraction_lt_one` ($\sigma < 1$), matching the classical Perron–Frobenius spectral gap condition.

### 2. Step-Size Symbol Typo in Lemma 2 (lines 424–433)

- **Source statement**: Lemma 2 (lines 424–433) defines $y_{t+1} := \mathcal{P}_Y[y_t - \alpha g_t]$ for a closed convex set $Y \subseteq \mathbb{R}^{n\times n}$, $\alpha > 0$, and $g_t \in \mathbb{R}^{n\times n}$, and writes
  $$\gamma\langle g_t, y_{t+1} - y\rangle + \frac{1}{2}\|y_t - y_{t+1}\|^2 \le \frac{1}{2}\|y - y_t\|^2 - \frac{1}{2}\|y - y_{t+1}\|^2 \quad \text{for all } y \in Y,$$
  using $\gamma$ in place of the step size $\alpha$ (matching its immediate application with $\alpha$ at line 453; $\gamma = L/\mu$ later denotes the condition number in Corollary 1, line 707).
- **Resolution**: Formalized in `Papers.«arxiv-2310.15384».three_point_matrixProjection_le` with the step size $\alpha$ consistently throughout (and for arbitrary `α : ℝ`).

### 3. Off-Diagonal Action-Set Invariance for Lemma 1 in Proposition 1 (Assumption 3, Lemma 1, and Eqs. (9) & (12), lines 295–307, 335–356, 411–415, 486–524 & 559–592)

- **Source statement**: Assumption 3 (lines 295–307) assumes coordinatewise Lipschitz continuity of $\nabla_i J_i(x_i, x_{-i})$ in $x_i \in \Omega_i$ for every fixed $x_{-i} \in \mathbb{R}^{n-1}$ and in $x_{-i} \in \mathbb{R}^{n-1}$ for every fixed $x_i \in \Omega_i$. Section III-A defines $\Omega_a = \{\mathbf{x} \in \mathbb{R}^{n \times n} : x_{ii} \in \Omega_i\ \forall i\}$ (lines 335–356, leaving off-diagonal entries $x_{ij} \in \mathbb{R}$ unconstrained for $j \ne i$), so Lemma 1 (lines 411–415) holds directly on $\Omega_a$ (`lipschitzOnWith_augPseudoGrad`). However, Proposition 1 applies Lemma 1 in Eq. (9) (lines 486–524) and Eq. (12) (lines 559–592) to $\hat{\mathbf{x}}^t = W\mathbf{x}^t$ and $\mathbf{x}_\parallel^{t+1} = \frac{1}{n}\mathbf{1}\mathbf{1}^\top \mathbf{x}^{t+1}$.
- **Note**: While Algorithm 1 projects each diagonal coordinate $x_{ii}^{t+1}$ onto $\Omega_i$ (`admSeq_mem_augActionSet`), the entries of $\hat{\mathbf{x}}^t$ and $\mathbf{x}_\parallel^{t+1}$ are convex combinations of the columns of $\mathbf{x}^t$ and $\mathbf{x}^{t+1}$. Thus, starting from an arbitrary $\mathbf{x}^0 \in \Omega_a$ does not guarantee that $\hat{\mathbf{x}}^t$ or $\mathbf{x}_\parallel^{t+1}$ stay in $\Omega_a$. They are guaranteed to stay in $\Omega_a$ when all entries of column $j$ belong to $\Omega_j$ at initialization, i.e., $X_0 \in \mathrm{fullActionSet}\ \Omega = \{X : \forall i,j,\, X_{ij} \in \Omega_j\}$ (which is forward-invariant under Algorithm 1, mixing, and consensus averaging by `admSeq_mem_fullActionSet`, `admHatSeq_mem_fullActionSet`, and `consensusMatrix_admSeq_mem_fullActionSet`), or alternatively if coordinatewise Lipschitz continuity holds globally on $\mathbb{R}^n$ (`IsGlobalCoordLipschitzGame`, giving global Lipschitz continuity `lipschitzWith_augPseudoGrad_of_isGlobal`).
- **Resolution**: Both regimes are formalized: `three_point_potential_bound` and `adm_geometric_convergence` on `fullActionSet Ω` under local `IsCoordLipschitzGame`, and `three_point_potential_bound_of_isGlobal` and `adm_geometric_convergence_of_isGlobal` on arbitrary `X0 : Matrix (Fin n) (Fin n) ℝ` under `IsGlobalCoordLipschitzGame`.

### 4. Step-Size Boundary $\alpha = g_3$ for $\epsilon(\alpha) > 0$ (Theorem 1, Eq. (16), lines 628–641 & 673) and Appendix Sign Typo (lines 739–740)

- **Source statement**: Theorem 1 (Eq. (16), lines 628–641) states that if $\alpha \le \min\{g_1, g_2, g_3, g_4\}$ and $\lambda = 1/(1 + \epsilon(\alpha))$, then $\epsilon(\alpha) > 0$, while the proof on line 673 checks $\alpha < \min\{g_2, g_3\}$ so that $\eta < \frac{\mu\alpha}{n(1+\|W-I\|^2)}$ (Eq. (18), line 669) and $c = a_1/b_1 > 1$.
- **Boundary analysis**: For $n \ge 1$, $\mu > 0$, $L \ge 0$, and $\sigma \in [0, 1)$, one always has $g_1 < g_3$, so $\alpha \le \min\{g_1, g_2, g_3, g_4\}$ already forces $\alpha \le g_1 < g_3$ and hence $\epsilon(\alpha) > 0$. Separately, at the isolated boundary $\alpha = g_3$ (when $\mu \le L$), the quadratic relation $\eta(1-\eta) = L^2\alpha^2$ has exact root $\eta = \frac{\mu\alpha}{n(1+\|W-I\|^2)}$, which makes $a_1 = b_1$ and $\epsilon(g_3) = 0$; this is proved in `Papers.«arxiv-2310.15384».admRateEps_eq_zero_of_eq_stepBound3`.
- **Resolution**: `adm_geometric_convergence` takes $\alpha < g_3$ alongside $\alpha \le \min\{g_1, g_2, g_4\}$ to obtain strict positivity $\epsilon(\alpha) > 0$, while `adm_convergence_le_stepBound3` states the non-strict bound $\epsilon(\alpha) \ge 0$ under $\alpha \le g_3$. Additionally, in the Appendix proof of $a_1/b_1 \le a_2/b_2$ (lines 739–740), the intermediate display prints $(1 - \frac{2nL}{\mu})^2$ instead of $(1 + \frac{2nL}{\mu})^2$ before returning to $(1 + \frac{2nL}{\mu})^2$ on line 744; `potential_ratio_le` proves $a_1/b_1 \le a_2/b_2$ cleanly using $(1 + \frac{2nL}{\mu})^2$.

## Source & Attribution

- **Title**: Accelerating Distributed Nash Equilibrium Seeking
- **Authors**: Tatiana Tatarenko, Angelia Nedić (listed as Angelia Nedich in arXiv metadata)
- **arXiv ID & Version**: `arXiv:2310.15384v1` (2023-10-23)
- **arXiv URL**: https://arxiv.org/abs/2310.15384
- **Original Copyright**: Copyright (c) 2023 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code at https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
- **Adaptation Notice**: This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:2310.15384v1` into Lean 4. No endorsement by the original authors is implied.
