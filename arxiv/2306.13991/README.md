# Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss (`arXiv:2306.13991v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `L01KSVM_IEEE.tex` (`arXiv:2306.13991v1`, Rongrong Lin, Yingjia Yao, and Yulan Liu, *Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss*).

### 1. Section 2, Theorem 2.2: distinct sample points (`Function.Injective x`)

- **Source location**: `L01KSVM_IEEE.tex`, lines 733–762 (definition of strictly positive definite kernel, Theorem 2.2, and proof).
- **Note**: Theorem 2.2 states that when $K$ is a strictly positive definite kernel on $\mathbb{R}^d$ and $b \in [-M, M]$ with $0 < M < \infty$, the global solution set of Eq. (2.3) is nonempty and compact. The paper's definition of strict positive definiteness (lines 734–735) omits distinctness of the evaluation points $\boldsymbol{z}_1, \dots, \boldsymbol{z}_n$, and the proof (line 758) invokes $\lambda_{\min}(\boldsymbol{K}) > 0$ for the sample Gram matrix $\boldsymbol{K} = [K(\boldsymbol{x}_i, \boldsymbol{x}_j)]_{i,j=1}^m$. When two sample points coincide ($\boldsymbol{x}_i = \boldsymbol{x}_j$ for $i \neq j$), $\boldsymbol{K}$ is singular even for a strictly positive definite kernel such as the Gaussian kernel, and the solution set can contain an affine line $\{(\boldsymbol{c}_0 + t(\boldsymbol{e}_i - \boldsymbol{e}_j), b_0) : t \in \mathbb{R}\}$ and fail to be compact.
- **Lean counterexample**: `Papers.arxiv_2306_13991.not_isCompact_l0KsvmMatrixObj_of_not_injective` in `Papers/arxiv_2306_13991/Representer.lean` uses the strictly positive definite Gaussian kernel `RKHS.expSqDistKernel 1` on `EuclideanSpace ℝ (Fin 1)` with repeated sample points `x = fun _ ↦ 0` (`Fin 2`), `y = ![1, -1]`, $C = 1$, $M = 1$, proving that the global solution set on $\mathbb{R}^2 \times [-1, 1]$ is nonempty yet unbounded and hence not compact.
- **Formalized statement**: `Papers.arxiv_2306_13991.exists_isMinOn_and_isCompact_l0KsvmMatrixObj` in `Papers/arxiv_2306_13991/Representer.lean` states the distinct-sample-points hypothesis `Function.Injective x` explicitly.

### 2. Section 3.1, Eq. (3.1) and Lemma 3.5(ii): $C^1$ regularity of $g$

- **Source location**: `L01KSVM_IEEE.tex`, lines 896–923 (Eq. (3.1), Lemma 3.5, Eq. (3.2)) and Appendix A, lines 1704–1715.
- **Note**: In Eq. (3.1) and Lemma 3.5, the inner map $g : \mathbb{R}^l \to \mathbb{R}^m$ is assumed only to be differentiable. In Lemma 3.5(ii), when $g_{\overline{I}}(\boldsymbol{z}) - \mathbb{R}_-^{|\overline{I}|}$ is metrically subregular at $\overline{\boldsymbol{z}}$ for $0$, the paper concludes
  \[
    \widehat{\partial}\varphi(\overline{\boldsymbol{z}})
    = \partial\varphi(\overline{\boldsymbol{z}})
    = \nabla g_{\overline{I}}(\overline{\boldsymbol{z}})\,\mathcal{N}_{\mathbb{R}_-^{|\overline{I}|}}(g_{\overline{I}}(\overline{\boldsymbol{z}}))
  \]
  and cites Rockafellar–Wets Theorem 6.14 in Appendix A for the inclusion $\widehat{\mathcal{N}}_{\Theta_{\overline{I}}}(\overline{\boldsymbol{z}}) \supseteq \nabla g_{\overline{I}}(\overline{\boldsymbol{z}})\,\mathcal{N}_{\mathbb{R}_-^{|\overline{I}|}}(g_{\overline{I}}(\overline{\boldsymbol{z}}))$ as well as Ioffe's chain rule for the reverse inclusion. Both inclusions require continuous differentiability ($C^1$) of $g$ at $\overline{\boldsymbol{z}}$: when $g$ is everywhere Fréchet differentiable on $\mathbb{R}^1$ with $g(0) = 0$ and $Dg(0) = 0$ (so $g$ is not $C^1$ at $0$), the non-positive preimage $\{z \mid g(z) \le 0\}$ can still satisfy metric subregularity at $0$ while accumulating boundary points whose limiting normals are nonzero, making $\partial\varphi(0) \neq \{0\} = \nabla g_{\overline{I}}(0)\,\mathcal{N}_{\mathbb{R}_-^{|\overline{I}|}}(g_{\overline{I}}(0))$.
- **Lean counterexample**: `Papers.arxiv_2306_13991.not_subdiff_l01CompositeObj_eq_of_not_contDiffAt` in `Papers/arxiv_2306_13991/Subdifferential.lean` (backed by `VariationalAnalysis.not_innerLimitingNormalCone_preimage_subset_of_not_contDiffAt` in `PaperLib/Optimization/VariationalAnalysis/SubregularityCalculus.lean`), constructed on `EuclideanSpace ℝ (Fin 1)` via $g(z) = z^2 \sin(1/z)$ for $z \neq 0$ and $g(0) = 0$, which satisfies `Differentiable ℝ g` and metric subregularity at $0$ with constant $\kappa = \pi$, yet violates the adjoint normal-cone identity at $0$.
- **Formalized statement**: `Papers.arxiv_2306_13991.subdiff_l01CompositeObj_eq_of_isMetricallySubregularAt` in `Papers/arxiv_2306_13991/Subdifferential.lean`, proved under the natural continuous-differentiability hypothesis `ContDiffAt ℝ 1 g zBar`. All downstream applications in Section 3.1 (Theorems 3.7 and 3.8) apply this lemma to affine mappings $g$, which are $C^\infty$ and metrically subregular by Hoffman's bound (`isMetricallySubregularAt_restrictNonposMap_affine`).

### 3. Section 4.3, Theorem 4.2: tie-boundary behavior at $\gamma = 1/\sigma$ and consecutive-iterate subsequential alignment

- **Source location**: `L01KSVM_IEEE.tex`, lines 1327–1400 (Theorem 4.2 and proof lines 1347–1396).
- **Note**: Theorem 4.2 states that any limit point $(\boldsymbol{c}^*, b^*, \boldsymbol{u}^*, \boldsymbol{\lambda}^*)$ of the ADMM sequence generated by Algorithm 4.1 is a proximal stationary point with exact step size $\gamma = 1/\sigma$. Two issues arise in the proof and statement:
  1. Definition 3.11 introduces the set-valued $L_{0/1}$ proximal operator in Eq. (3.4), and the subsequent single-valued modification in Eq. (3.5) breaks ties at $\eta_i = \sqrt{2\gamma C}$ to $0$, whereas in Algorithm 4.1 (Eq. (4.8)) the active set $\Gamma_k = \{i \mid \eta^k_i \in (0, \sqrt{2C/\sigma}]\}$ has complement $\overline{\Gamma}_k$ on which $u^{k+1}_i = \eta^k_i$. If along a convergent trajectory a coordinate $i \notin \Gamma$ approaches the threshold $\sqrt{2C/\sigma}$ from above ($\eta^k_i > \sqrt{2C/\sigma}$ with $\eta^k_i \to \sqrt{2C/\sigma}$), then $\lambda^k_i = 0$ and $u^*_i = \eta^*_i = \sqrt{2C/\sigma} > 0$, so at $\gamma = 1/\sigma$ the tie-broken operator Eq. (3.5) evaluates at $\eta^*_i = \sqrt{2C/\sigma}$ to $0 \neq u^*_i$.
  2. For subsequential convergence along a subsequence $J = \{\varphi(j)\}$, the proof (lines 1347–1396) takes limits of both the $k$-indexed and $(k+1)$-indexed variables to the same limit point $(\boldsymbol{c}^*, b^*, \boldsymbol{u}^*, \boldsymbol{\lambda}^*)$, implicitly assuming that consecutive iterates along the subsequence converge to the same point ($s_{\varphi(j)+1} \to s^*$ alongside $s_{\varphi(j)} \to s^*$). On a periodic ADMM 2-cycle, a subsequence $s_{\varphi(j)}$ can converge to an infeasible non-KKT limit point while $s_{\varphi(j)+1}$ converges to the opposite phase of the cycle.
- **Lean counterexamples**:
  1. `Papers.arxiv_2306_13991.exists_admm_trajectory_limit_boundary_tie` in `Papers/arxiv_2306_13991/ADMMConvergence.lean` constructs a trajectory on `EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)` with strictly positive definite kernel matrix $K = I_3$ (`K.PosDef`), binary labels $\boldsymbol{y} = (1, 1, -1)^\top$, $C = 1/2$, $\sigma = 1$, $\iota = 1$, and
     \[
       \boldsymbol{c}^k = (-2 \cdot 2^{-k},\, -2 \cdot 2^{-k},\, 10 \cdot 2^{-k})^\top, \quad
       b^k = -2 \cdot 2^{-k}, \quad
       \boldsymbol{u}^k = (1 + 8 \cdot 2^{-k},\, 1 + 8 \cdot 2^{-k},\, 1 + 16 \cdot 2^{-k})^\top, \quad
       \boldsymbol{\lambda}^k = \boldsymbol{0},
     \]
     which satisfies both `IsAdmmTrajectory` and `IsAdmmTrajectoryEq` for all $k \in \mathbb{N}$ and converges to $s^* = (\boldsymbol{0}, 0, (1, 1, 1)^\top, \boldsymbol{0})$, where $u^*_i = 1 = \sqrt{2C/\sigma}$ and `¬ IsProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ)`.
  2. `Papers.arxiv_2306_13991.exists_admm_subseq_limit_not_kkt` in `Papers/arxiv_2306_13991/ADMMConvergence.lean` constructs an alternating 2-cycle trajectory on `Fin 2` with $K = I_2$ (`K.PosDef`), $\boldsymbol{y} = (1, -1)^\top$, $C = 2$, $\sigma = 1$, $\iota = 4$, and alternating states $s_0 = ((5/4, -5/4)^\top, 0, \boldsymbol{0}, (-1/2, -1/2)^\top)$ and $s_1 = ((3/4, -3/4)^\top, 0, \boldsymbol{0}, (-3/2, -3/2)^\top)$ satisfying both `IsAdmmTrajectory` and `IsAdmmTrajectoryEq`, where the subsequence $\varphi(j) = 2j$ converges to $s_0$ yet `s₀` fails `L0KsvmSplitFeasible`, `IsKKTPoint`, `IsProximalStationaryPoint`, and `IsSetProximalStationaryPointWith` for every $\gamma$.
- **Amended statements**: `Papers.arxiv_2306_13991.tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectory` (together with `tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectoryEq`, `tendsto_isProximalStationaryPoint_of_isAdmmTrajectory`, and `tendsto_isProximalStationaryPoint_of_isAdmmTrajectoryEq`) in `Papers/arxiv_2306_13991/ADMMConvergence.lean`, proving that under consecutive-iterate convergence $s_{\varphi(j)} \to s^*$ and $s_{\varphi(j)+1} \to s^*$ (automatically satisfied when the full sequence converges), every limit point satisfies:
  1. set-valued proximal stationarity (`IsSetProximalStationaryPointWith` using Eq. (3.4)) at exact step size $\gamma = 1/\sigma$,
  2. KKT stationarity (`IsKKTPointWith`),
  3. single-valued proximal stationarity (`IsProximalStationaryPoint`, realized for every $0 < \gamma < 1/\sigma$ when a boundary tie occurs),
  4. local optimality (`IsLocalMinOn`) for the split problem Eq. (2.4), and
  5. single-valued `IsProximalStationaryPointWith` at $\gamma = 1/\sigma$ itself whenever no coordinate hits the tie threshold ($\forall i,\, u^*_i \neq \sqrt{2C/\sigma}$).

### 4. Section 3.2, Theorem 3.13: step-size choice in the converse proof

- **Source location**: `L01KSVM_IEEE.tex`, lines 1053–1104 (Theorem 3.13).
- **Note**: Theorem 3.13 establishes the equivalence between proximal stationary points (Definition 3.12, which quantifies existentially over $\gamma > 0$) and KKT points (Definition 3.10). In the forward direction (lines 1059–1069), Rockafellar–Wets Theorem 10.1 is invoked as a one-way implication from proximal optimality to the subdifferential inclusion $\boldsymbol{0} \in C\partial \|\boldsymbol{u}^*_+\|_0 + \boldsymbol{\lambda}^*$. In the converse direction (lines 1073–1104), when $I = \{i \mid u^*_i > 0\}$ is nonempty, the paper sets $\gamma = \min_{i \in I} (u^*_i)^2 / (2C)$ (or the minimum with $2C / \max_{i \in \overline{I}_0} (\lambda^*_i)^2$), which hits the tie boundary $\eta_i = \sqrt{2\gamma C}$ of the single-valued operator in Eq. (3.5) (where tie-breaking sends $\sqrt{2\gamma C}$ to $0 \neq u^*_i$). In `Papers/arxiv_2306_13991/Optimality.lean`, the converse proof avoids this tie boundary by taking $(u^*_i)^2 / (4C)$ instead, and proves the existential equivalences (`isProximalStationaryPoint_iff_isKKTPoint`, `exists_isProximalStationaryPointWith_iff_isKKTPointWith`) alongside the exact fixed-$\gamma$ characterization (`isSetProximalStationaryPointWith_iff_isKKTPointWith`, `not_forall_gamma_isSetProximalStationaryPointWith_iff_isKKTPointWith`).

### 5. Section 4.2, Eq. (4.12) and Algorithm 4.1: multiplier index in $b^{k+1}$

- **Source location**: `L01KSVM_IEEE.tex`, lines 1231 and 1280–1315 (Eq. (4.7c), Eq. (4.12), Eq. (4.13), and Algorithm 4.1).
- **Note**: In Eq. (4.7c), $b^{k+1}$ minimizes $L_\sigma(\boldsymbol{c}^{k+1}, b, \boldsymbol{u}^{k+1}; \boldsymbol{\lambda}^k)$, which uses $\boldsymbol{\lambda}^k$, whereas in Eq. (4.12) (invoked in Step 4 of Algorithm 4.1 before $\boldsymbol{\lambda}^{k+1}$ is updated in Step 5 via Eq. (4.13)), the residual $\boldsymbol{r}^k$ is written with $\boldsymbol{\lambda}^{k+1}$ instead of $\boldsymbol{\lambda}^k$. In `Papers/arxiv_2306_13991/ADMM.lean`, both the algorithmic update using $\boldsymbol{\lambda}^k$ (`IsAdmmTrajectory`, `admmStep`) and the literal equation Eq. (4.12) using $\boldsymbol{\lambda}^{k+1}$ (`IsAdmmTrajectoryEq`) are formalized, and both are proved to yield the exact same convergence theorems (`tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectory` and `tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectoryEq`).

## Source & Attribution

- **Title**: *Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss*
- **Author(s)**: Rongrong Lin, Yingjia Yao, Yulan Liu
- **Copyright**: Copyright © 2023 Rongrong Lin, Yingjia Yao, Yulan Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13991 (`arXiv:2306.13991v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, remarks, and algorithm updates in Sections 1–4 and Appendices A–B of `arXiv:2306.13991v1` (`L01KSVM_IEEE.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Empirical experiments excluded**: Section 5 (`Numerical Experiments`, Figures 1–2 and Tables I–III) reports experimental classification accuracy and support-vector counts on synthetic and benchmark datasets and is outside the mathematical formalization scope.
- **Statement refinements & counterexamples**: Three statements in `arXiv:2306.13991v1` require sharpened hypotheses to hold in full generality:
  1. **Theorem 2.2**: requires distinct sample points (`Function.Injective x`) so the kernel Gram matrix is positive definite and the solution set is bounded and compact (`not_isCompact_l0KsvmMatrixObj_of_not_injective`).
  2. **Lemma 3.5(ii)**: requires continuous differentiability (`ContDiffAt ℝ 1 g zBar`) rather than bare Fréchet differentiability (`not_subdiff_l01CompositeObj_eq_of_not_contDiffAt`).
  3. **Theorem 4.2**: at an inactive boundary tie $u^*_i = \sqrt{2C/\sigma}$, the tie-broken proximal operator Eq. (3.5) at $\gamma = 1/\sigma$ evaluates to $0 \neq u^*_i$ (`exists_admm_trajectory_limit_boundary_tie`), and subsequential convergence requires consecutive-iterate alignment $s_{\varphi(j)+1} \to s^*$ (`exists_admm_subseq_limit_not_kkt`), while every aligned ADMM limit point unconditionally satisfies set-valued proximal stationarity Eq. (3.4) at $\gamma = 1/\sigma$, KKT stationarity, `IsProximalStationaryPoint` (for $\gamma < 1/\sigma$), and local optimality (`tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectory`).
  See `## Formalization Notes` for full details, Lean counterexamples, and amended statements.

## Module & Section Correspondence

| Paper Section / Labels | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Variational calculus prerequisites | `PaperLib/Optimization/VariationalAnalysis/SubregularityCalculus.lean` | `VariationalAnalysis.innerNormalCone_preimage_eq_of_convex_isMetricallySubregularAt`, `VariationalAnalysis.isMetricallySubregularAt_affine_sub_nonposOrthant` |
| Section 1 (Eq. (1.3)) & Section 2 (Theorem 2.1, Theorem 2.2, Eqs. (2.1)–(2.4)) | `Papers/arxiv_2306_13991/Representer.lean` | `l01HingeLoss`, `vecL01HingeLoss`, `kernelMatrix`, `featureGramMatrix`, `l0KsvmRisk`, `l0KsvmMatrixObj`, `L0KsvmSplitFeasible`, `l0KsvmSplitObj`, `representer_theorem_l0Ksvm`, `isMin_l0KsvmRisk_iff_isMin_l0KsvmMatrixObj`, `isMin_l0KsvmMatrixObj_iff_isMinOn_l0KsvmSplitObj`, `isLocalMin_l0KsvmMatrixObj_iff_isLocalMinOn_l0KsvmSplitObj`, `exists_isMinOn_and_isCompact_l0KsvmMatrixObj`, `not_isCompact_l0KsvmMatrixObj_of_not_injective` |
| Section 3.1 & Appendix A (Eq. (3.1), Lemma 3.5, Remark 3.6, Theorems 3.7–3.8) | `Papers/arxiv_2306_13991/Subdifferential.lean` | `l01CompositeObj`, `subdiff_l01CompositeObj_eq_of_isMetricallySubregularAt`, `isMetricallySubregularAt_restrictNonposMap_affine`, `mem_innerLimitingSubdiff_vecL01HingeLoss_iff`, `mem_innerLimitingSubdiff_l01HingeLoss_iff`, `mem_innerLimitingSubdiff_smul_ksvmCompositeHingeObj_iff`, `not_subdiff_l01CompositeObj_eq_of_not_contDiffAt` |
| Section 3.2 & Appendix B (Definitions 3.10–3.12, Eqs. (3.4)–(3.5), Theorems 3.13–3.14) | `Papers/arxiv_2306_13991/Optimality.lean` | `IsKKTPointWith`, `IsKKTPoint`, `l01ProxSet`, `l01Prox`, `IsProximalStationaryPointWith`, `IsProximalStationaryPoint`, `IsSetProximalStationaryPointWith`, `isSetProximalStationaryPointWith_iff_isKKTPointWith`, `isProximalStationaryPoint_iff_isKKTPoint`, `isProximalStationaryPoint_iff_isLocalMinOn`, `not_forall_gamma_isSetProximalStationaryPointWith_iff_isKKTPointWith` |
| Section 4.1 (Eqs. (4.1)–(4.4), Remark 4.1) | `Papers/arxiv_2306_13991/SupportVectors.lean` | `supportVectorSet`, `isSupportVector`, `eq_zero_of_mem_supportVectorSet`, `lam_eq_zero_of_notMem_supportVectorSet`, `lam_mem_Ico_of_mem_supportVectorSet`, `supportVectorSet_eq_filter_lam`, `wStar_eq_sum_supportVectors`, `wStar_eq_sum_supportVectors_of_isStrictlyPosDef`, `canonicalHyperplane_of_mem_supportVectorSet`, `canonicalHyperplane_feature_of_mem_supportVectorSet` |
| Section 4.2 (Eqs. (4.5)–(4.13), Algorithm 4.1) | `Papers/arxiv_2306_13991/ADMM.lean` | `augmentedLagrangian`, `augmentedLagrangian_eq_sq`, `admmUpdateU_isMinOn`, `isAdmmCEq_isMinOn`, `admmUpdateC`, `admmUpdateB_isMinOn`, `admmUpdateLam`, `IsAdmmTrajectory`, `IsAdmmTrajectoryEq`, `admmStep`, `ksvmDecisionFun_eq_sum_supportVectors` |
| Section 4.3 (Theorem 4.2) | `Papers/arxiv_2306_13991/ADMMConvergence.lean` | `tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectory`, `tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectoryEq`, `tendsto_isProximalStationaryPoint_of_isAdmmTrajectory`, `tendsto_isProximalStationaryPoint_of_isAdmmTrajectoryEq`, `exists_admm_subseq_limit_not_kkt`, `exists_admm_trajectory_limit_boundary_tie` |
