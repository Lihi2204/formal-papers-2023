# Acceleration and Restart for the Randomized Bregman-Kaczmarz Method

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Lionel Tondji, Ion Necoara, Dirk A. Lorenz
- **Publication**: *Linear Algebra and its Applications* (2024), DOI [`10.1016/j.laa.2024.07.009`](https://doi.org/10.1016/j.laa.2024.07.009)
- **arXiv source**: [`arXiv:2310.17338`](https://arxiv.org/abs/2310.17338), compiled from `arbk_new.tex` (lines 1–1103 up to `\end{document}`) paired with `NOTICE`.

## Formalization Notes

The notes below record mathematical statement and formula discrepancies observed while formalizing Tondji, Necoara, and Lorenz, *Acceleration and restart for the randomized Bregman-Kaczmarz method* (`arXiv:2310.17338`, *Linear Algebra and its Applications*, 2024, DOI `10.1016/j.laa.2024.07.009`), compiled strictly from `arbk_new.tex` (lines 1–1103 before `\end{document}`). All theorem, lemma, remark, example, equation, and line citations below follow the compiled `svjour3` numbering of that source.

Every entry below violates its literal statement under the paper's own standing assumptions (`A x = b` consistent, every row nonzero, `1`-strongly convex `f`), is shown not to hold as stated via counterexample on a concrete consistent linear system in [`ErrataCounterexamples.lean`](Papers/arxiv_2310_17338/ErrataCounterexamples.lean) or [`RestartErrata.lean`](Papers/arxiv_2310_17338/RestartErrata.lean), and is amended in the corresponding convergence or algorithm theorems.

---

### 1. Block BK linear rate uses average $\bar L^{1-\alpha}$ instead of maximum $L_{\max}^{1-\alpha}$

- **Source location**: Section 4.2, Theorem 4.4 (Eqs. (4.10) and (4.11), `arbk_new.tex` lines 701–737), Remark 4 (line 750), and Remark 5(1) (line 896).
- **Note**: Under block-sampling probabilities $p_i = L_i^\alpha / \sum_{j=1}^M L_j^\alpha$ ($\alpha \in [0, 1]$), Theorem 4.4 states the contraction factor $1 - (2 M \gamma(\hat x) \bar L_\alpha \bar L^{1-\alpha})^{-1}$ with $\bar L = \frac{1}{M}\sum_{j=1}^M L_j$. On line 737 of the proof, the bound writes $\bar L \ge L_i$ for all $i \in [M]$, whereas the arithmetic mean $\bar L$ does not upper-bound individual block Lipschitz constants $L_i$ when blocks have unequal norms. Consequently, the step inequality $\sum_i L_i^{\alpha - 1} \|\nabla_{(i)}\Psi(y^k)\|_2^2 \ge \bar L^{\alpha - 1} \|\nabla\Psi(y^k)\|_2^2$ fails for $\alpha \in [0, 1)$. (At $\alpha = 1$, $L_{\max}^{1-\alpha} = \bar L^{1-\alpha} = 1$, so the $\alpha = 1$, $M = m$ case discussed in Remark 4 remains valid.)
- **Lean counterexample**: [`Papers.arxiv_2310_17338.not_th_linear_convergence_bk_avg_lip`](Papers/arxiv_2310_17338/ErrataCounterexamples.lean) constructs a consistent $6 \times 2$ linear system with all rows nonzero, $M = 5$ surjective blocks ($L = (1, 1, 1, 1, 100)$, $\bar L = 104/5 < L_{\max} = 100$), $\alpha = 0$ (uniform sampling), $f(x) = \frac{1}{2}\|x\|_2^2$, and $y^0 = 0$. All hypotheses of Theorem 4.4 hold, Eq. (4.8) evaluates to $\gamma(\hat x) = 1$ (and the sharpest error-bound constant is $\gamma = 1/2$), yet after one step of `BK` both $\mathbb{E}[D_f^{d^1}(x^1, \hat x)] = 49801/100000$ and $\mathbb{E}[\|x^1 - \hat x\|_2^2] = 2 \cdot 49801/100000$ strictly exceed the printed bounds for both $\gamma = 1/2$ and $\gamma = 1$.
- **Amended formalization**: Replacing $\bar L^{1-\alpha}$ by $L_{\max}^{1-\alpha}$ (`Optimization.maxBlockLip L ^ (1 - α)` where $L_{\max} = \max_{i \in [M]} L_i$) restores the contraction bound, proved in `Papers.arxiv_2310_17338.bk_linear_convergence` (with the $\alpha = 1$, $M = m$ Frobenius specialization in `Papers.arxiv_2310_17338.bk_linear_convergence_lip_singleton`).

---

### 2. Restarted-ARBK PL constant inversion ($\gamma$ vs. $\mu = (2\gamma)^{-1}$) and placement of $e$ in $K^*$

- **Source location**: Section 4.3, Lemma 4 (Eqs. (4.13) and (4.14), `arbk_new.tex` lines 783–820), Corollary 1 (lines 822–833), Eq. (4.16) (line 842), and Theorem 4.5 / Remark 5(2)–(3) (lines 847–905).
- **Note**: Two algebraic discrepancies appear in the conditional and fixed-period restart estimates:
  1. From Theorem 4.3 (Eq. (4.9)), $\Psi(y) - \hat\Psi \le \gamma(\hat x)\|\nabla\Psi(y)\|_2^2$, which matches Eq. (2.9) with PL modulus $\mu = (2\gamma(\hat x))^{-1}$ (not $\gamma(\hat x)$). By Eq. (2.10) and Karimi–Nutini–Schmidt (`(PL) ⇒ (QG)`), this yields quadratic growth $\Psi(y) - \hat\Psi \ge \frac{\mu}{2}\operatorname{dist}(y, \mathcal{Y}^*)^2 = \frac{1}{4\gamma(\hat x)}\operatorname{dist}(y, \mathcal{Y}^*)^2$, rather than $\frac{\gamma(\hat x)}{2}\operatorname{dist}(y, \mathcal{Y}^*)^2$ as written in Eq. (4.15) (line 808). Dividing the $\frac{1}{2} L_{\max}$ distance-squared term by $\frac{1}{4\gamma(\hat x)}$ produces $2\gamma(\hat x) L_{\max}/\theta_0^2$ in Eq. (4.13) (not $L_{\max}/(\gamma(\hat x)\theta_0^2)$) and $\sqrt{(2\gamma(\hat x)L_{\max} + 1)/\zeta}$ in Eq. (4.14) (not $\sqrt{(L_{\max}+\gamma(\hat x))/(\zeta\gamma(\hat x))}$).
  2. When specializing to $\zeta = e^{-2}$, $\zeta^{-1/2} = e$ multiplies the square root inside the parentheses—giving $K^* = \lceil 2M(e\sqrt{2\gamma(\hat x)L_{\max} + 1} - 1) + 1\rceil$—whereas Eq. (4.16) factors $e$ outside $\sqrt{\cdot} - 1$ as $2eM(\sqrt{\cdot} - 1) + 1$, which is strictly smaller since $e > 1$.
- **Lean counterexample**: [`Papers.arxiv_2310_17338.not_lm_cond_restart_literal`](Papers/arxiv_2310_17338/RestartErrata.lean) constructs the consistent $2 \times 2$ system $A = \bigl(\begin{smallmatrix}1 & 0 \\ 1 & 1/10\end{smallmatrix}\bigr)$, $b = (0, 1/10)^\top$, $M = 2$, $L_{\max} = 101/100$, $f(x) = \frac{1}{2}\|x\|_2^2$, $y^0 = 0$, and verifies globally that $\gamma = 201/2$ satisfies both the dual PL inequality (`1 / (2 γ)`) and the primal-dual error bound. On this system:
  - at $k = 1$, $\mathbb{E}[D_f^{\tilde d}(\tilde x, \hat x)] = 201/404$, strictly exceeding the literal bound in Eq. (4.13);
  - at $\zeta = 9/10$, $k = 2$ satisfies the literal step-count inequality Eq. (4.14), yet $\mathbb{E}[D_f^{\tilde d}(\tilde x, \hat x)] \ge 5000/10201 > \frac{9}{10} \cdot \frac{1}{2}$;
  - at $\zeta = e^{-2}$, the printed period $K^*_{\text{lit}} = 2$ fails after one epoch ($\mathbb{E}[D_f^{\tilde d}(\tilde x, \hat x)] \ge 5000/10201 > e^{-2} \cdot \frac{1}{2}$); and
  - placing $e$ outside $\sqrt{\cdot} - 1$ strictly underestimates $2M(e\sqrt{2\gamma L_{\max}+1}-1)+1$.
- **Amended formalization**: `Papers.arxiv_2310_17338.arbk_cond_restart_contraction`, `Papers.arxiv_2310_17338.rarbk_fixed_linear_convergence`, and `Papers.arxiv_2310_17338.rarbk_fixed_exp_two`.

---

### 3. Doubling-schedule Restarted-ARBK omits $i \le p$ and misindexes epochs

- **Source location**: Section 4.3, Theorem 4.5 (`arbk_new.tex` lines 851–890).
- **Note**: The doubling-schedule proof counts the number of epochs among $0 \le l \le 2^p - 1$ with length $K_l \ge 2^i K_0 \ge K^*$ as $c_i(p) = 1 + \sum_{k=i}^{p-1} 2^{p-1-k} = 2^{p-i}$, where $i = \lceil \max(0, \log_2(K^*/K_0)) \rceil$. That summation and identity require $i \le p$ (equivalently $2^p K_0 \ge K^*$): when $i > p$, every epoch $0 \le r < 2^p$ has length strictly below $2^i K_0$, so Lemma 4 need not apply to any epoch and $c_i(p)$ can vanish rather than equal $2^{p-i}$. In addition, the theorem statement describes the iterate "after $p$ epochs" and indexes $\tilde x^k$ by total inner steps $k = \sum_{j=0}^{2^p-1} K_j = (p+2)2^{p-1}K_0$, whereas Algorithm 3 performs $2^p$ outer restart epochs yielding iterate $\tilde x^{2^p}$.
- **Lean counterexample**: [`Papers.arxiv_2310_17338.not_th_linear_convergence_restart_without_i_le_p`](Papers/arxiv_2310_17338/RestartErrata.lean) uses the same consistent $2 \times 2$ system with $K_0 = 1$, $p = 0$, and $K \equiv 1$ ($k = 1$). All stated doubling-schedule hypotheses hold for $p = 0$, yet $\mathbb{E}[D_f^{\tilde d^1}(\tilde x^1, \hat x)] = 201/404$ strictly exceeds $\exp(-4/((p+2)2^i K_0))^k D_f^{d^0}(x^0, \hat x)$ for both the repaired index $i = 8$ and the literal source index $i = 1$.
- **Amended formalization**: `Papers.arxiv_2310_17338.rarbk_doubling_linear_convergence` and `Papers.arxiv_2310_17338.rarbk_doubling_linear_convergence_of_regularity` explicitly assume `i ≤ p` and bound the $2^p$-epoch iterate `rarbkPrimalX ... (2 ^ p)`.

---

### 4. Primal-only `ARBK` step applies $\mathbf{U}_i$ instead of $\mathbf{A}_{(i)}^\top = \mathbf{A}^\top \mathbf{U}_i$

- **Source location**: Section 3, Remark 2 (`arbk_new.tex` lines 547–558, specifically line 553).
- **Note**: In transferring the `ARBK` update $z^{k+1} = z^k - \frac{1}{M\theta_k \|\mathbf{A}_{(i)}\|_2^2} \mathbf{U}_i (\mathbf{A}_{(i)}\nabla f^*(c^k) - b_{(i)})$ from $\mathbb{R}^m$ to $\mathbb{R}^n$ via $t^k = \mathbf{A}^\top z^k$ and $d^k = \mathbf{A}^\top y^k$, line 553 prints $\mathbf{U}_i \in \mathbb{R}^{m \times m_i}$ rather than $\mathbf{A}_{(i)}^\top = \mathbf{A}^\top \mathbf{U}_i \in \mathbb{R}^{n \times m_i}$ in the update for $t^{k+1}$. Whenever $m \ne n$ the printed product is not dimensionally well-typed, and even when $m = n$ it produces trajectories differing from $\mathbf{A}^\top z^k$ and $\mathbf{A}^\top y^k$ unless $\mathbf{A} = \mathbf{I}_m$.
- **Lean counterexample**: [`Papers.arxiv_2310_17338.not_arbk_primal_only_paper_U`](Papers/arxiv_2310_17338/ErrataCounterexamples.lean) exhibits $A = 2I_2$, $b = (2, 0)^\top$, $M = 2$, and $f(x) = \frac{1}{2}\|x\|_2^2$ starting at $0$, where the literal $\mathbf{U}_i$ update yields $d^1 \ne A^\top y^1$ and $t^1 \ne A^\top z^1$ after a single iteration.
- **Amended formalization**: `Papers.arxiv_2310_17338.arbkPrimalOnlyStep` and `Papers.arxiv_2310_17338.arbkPrimalOnlyIter` use `(blockMatrixCLM A blockOf i).adjoint` ($A_{(i)}^\top = A^\top U_i$), and `Papers.arxiv_2310_17338.arbkPrimalOnly_eq_dual` proves $d^k = A^\top y^k$ and $t^k = A^\top z^k$ for all $k \in \mathbb{N}$.

---

### 5. Sign flip in Section 3 duality-gap prose

- **Source location**: Section 3 prose (`arbk_new.tex` lines 428–431) vs. Eq. (3.1) (line 420).
- **Note**: Equation (3.1) defines the dual minimization objective $\Psi(y) := f^*(\mathbf{A}^\top y) - b^\top y$ with $\hat\Psi = \min_{y} \Psi(y) = -\hat f$. Three paragraphs later, line 428 writes $\Psi(y) = -f^*(\mathbf{A}^\top y) + b^\top y$ and $\Psi(\hat y) - \Phi(\hat x) = 0$ on line 430, reversing the sign of $\Psi$ (which would yield a concave objective that is unbounded below rather than a convex minimization dual).
- **Lean counterexample**: [`Papers.arxiv_2310_17338.not_dualObj_neg_sign_prose`](Papers/arxiv_2310_17338/ErrataCounterexamples.lean) shows on $A = I_2$, $b = (1, 0)^\top$, $f(x) = \frac{1}{2}\|x\|_2^2$ that $\Psi_{\text{neg}}(y) = -f^*(A^\top y) + b^\top y$ is neither bounded below nor convex on $\mathbb{R}^2$, whereas `Papers.arxiv_2310_17338.dualObj A b f` (following Eq. (3.1)) is globally convex and attains its minimum $-1/2$ at $y = b$.
- **Amended formalization**: All dual results in `DualFormulation.lean` and downstream modules use `Papers.arxiv_2310_17338.dualObj` matching Eq. (3.1), with zero duality gap expressed as `f x̂ + δ_{b}(A x̂) + Ψ(ŷ) = 0` in `Papers.arxiv_2310_17338.primalDual_dualityGap_zero`.

## Source & Attribution

- **Title**: *Acceleration and restart for the randomized Bregman-Kaczmarz method*
- **Author(s)**: Lionel Tondji, Ion Necoara, Dirk A. Lorenz
- **Copyright**: Copyright © 2023 Lionel Tondji, Ion Necoara, Dirk A. Lorenz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.17338 (`arXiv:2310.17338v2`); DOI: https://doi.org/10.1016/j.laa.2024.07.009; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized scope**: This formalization covers the mathematical theory in **Sections 2–4** of `arbk_new.tex` (compiled lines 225–907), including Bregman geometry, subdifferential regularity conditions, Polyak–Łojasiewicz (PL) and quadratic growth equivalence, primal–dual strong duality, the Block Bregman–Kaczmarz (`BK`), Accelerated Randomized Bregman–Kaczmarz (`ARBK`), primal-only `ARBK`, and Restarted `ARBK` (`RARBK`) algorithms, sublinear $O(1/k)$ and $O(1/k^2)$ convergence guarantees, explicit polyhedral Hoffman-bound error bounds for sparse $\ell_1 + \frac{1}{2}\|\cdot\|_2^2$ regularization, repaired linear convergence theorems for `BK` and `RARBK`, and compiling Lean counterexamples refuting five literal statement discrepancies in the source (detailed in `## Formalization Notes`).
- **Explicitly outside formal scope**:
  - **Section 5 (Experiments, lines 908–1090)** and **Section 6 (Conclusion, lines 1091–1094)**: empirical Python benchmarks on random Gaussian systems and scikit-image computerized tomography phantoms, together with qualitative conclusions.
  - **Remark 5 (lines 892–906)**: informal big-$\mathcal{O}$ asymptotic iteration-complexity estimates derived from Theorems 4.4 and 4.5 (note that these informal complexity formulas inherit the constant discrepancies documented in `## Formalization Notes`).
  - **Section 1 group-sparsity remark (line 197)**: the multi-block group-sparsity objective $f(x) = \lambda \sum_{j=1}^M \|x_{(j)}\|_2 + \frac{1}{2}\|x\|_2^2$ is noted informally as motivation; the supporting library provides the weighted group $\ell_{2,1}$ regularizer `Optimization.weightedGroupL21` on `PiLp 2`, while the paper formalization proves calmness and linear subdifferential growth (`Papers.arxiv_2310_17338.isSubdiffCalmAt_normL2BregmanObj`, `Papers.arxiv_2310_17338.hasLinearSubdiffGrowth_normL2BregmanObj`) for the single-group objective `Papers.arxiv_2310_17338.normL2BregmanObj` of Example 2(b) and develops the full sparse $\ell_1 + \frac{1}{2}\|\cdot\|_2^2$ error bound via `Papers.arxiv_2310_17338.sparseBregmanObj`.
  - **Cross-reference notation note (Example 3(1), line 392)**: Example 3(1) refers to Eq. (4.8) for the PL constant $\mu$; Eq. (4.8) computes the error-bound factor $\gamma(\hat x)$, so the PL modulus in the sense of Eq. (2.9) is $\mu = (2\gamma(\hat x))^{-1}$ (formalized in `Papers.arxiv_2310_17338.sparseDual_pl_and_not_strongConvex`).

## Section-to-Module Mapping

| Source section (`arbk_new.tex`) | Lean module | Key declarations (`Papers.arxiv_2310_17338.*`) |
|:--- |:--- |:--- |
| **Section 2 (first half)** (lines 225–285): soft shrinkage (Eq. (2.1)), Bregman distance (Definition 1), Example 1 (Eq. (2.4)), Eqs. (2.2) and (2.5) | [`BregmanRegularity.lean`](Papers/arxiv_2310_17338/BregmanRegularity.lean) | `softThreshold_eq_max_abs_sub_mul_sign`, `subgradBregmanDiv_eq_fenchelConjugate`, `strongConvexOn_subgradBregmanDiv_ge`, `strongConvexOn_fenchelConjugate_spec`, `sparseBregmanObj`, `fenchelConjugate_sparseBregmanObj`, `gradient_fenchelConjugate_sparseBregmanObj`, `subgradBregmanDiv_sparseBregmanObj` |
| **Section 2 (second half)** (lines 286–395): calmness (Definition 2), linear regularity (Definition 3), linear growth (Definition 4), PL/QG (Definition 5, Eqs. (2.9)–(2.10)), Example 3(2) | [`RegularityConditions.lean`](Papers/arxiv_2310_17338/RegularityConditions.lean) | `IsSubdiffCalmAt`, `IsLinearlyRegular`, `HasLinearSubdiffGrowth`, `IsPolyakLojasiewiczOn`, `IsQuadGrowthOn`, `IsPolyakLojasiewiczOn.to_isQuadGrowthOn`, `exists_isPolyakLojasiewiczOn_iff_exists_isQuadGrowthOn`, `isSubdiffCalmAt_sparseBregmanObj`, `hasLinearSubdiffGrowth_sparseBregmanObj`, `isLinearlyRegular_subdiff_sparseBregmanObj_range_adjoint`, `normL2BregmanObj`, `IsInvex`, `isInvex_plNonconvexWitness`, `not_strongConvexOn_sparseDual` |
| **Section 3** (lines 410–558): primal/dual problems (Eq. (3.1)), strong duality, Lemma 1, `BK` (Algorithm 1), `ARBK` (Algorithm 2), Remarks 1–2 | [`DualFormulation.lean`](Papers/arxiv_2310_17338/DualFormulation.lean) | `matrixCLM`, `blockMatrixCLM`, `blockLip`, `sum_blockLip_id_eq_frobenius_norm_sq`, `IsPrimalOpt`, `primalSol`, `dualObj`, `dualOptVal`, `dualOptSet`, `dualGrad`, `hasGradientAt_dualObj`, `hasLipschitzGrad_dualObj_one`, `hasBlockLipschitzGrad_dualObj_one`, `exists_dualOpt_and_primalDual_eq`, `primalDual_dualityGap_zero`, `subgradBregmanDiv_eq_dualObj_sub`, `bkDualIter`, `bkPrimalD`, `bkPrimalX`, `bkPrimal_eq_dual`, `arbkDualY`, `arbkDualZ`, `arbkDualV`, `arbkPrimal_eq_dual`, `arbk_const_theta_eq_bk`, `arbkPrimalOnlyIter`, `arbkPrimalOnly_eq_dual` |
| **Section 4 & 4.1** (lines 560–658): Lemma 2, Lemma 3, $R_\alpha(y^0)$ (Eq. (4.3)), Theorems 4.1 & 4.2, Remark 3 | [`SublinearRates.lean`](Papers/arxiv_2310_17338/SublinearRates.lean) | `tsengTheta_properties`, `arbk_lyapunov_recurrence`, `weightedDualNorm`, `dualLevelSetRadius`, `exists_eq_dualLevelSetRadius`, `bk_sublinear_convergence`, `bk_sublinear_convergence_uniform`, `bk_sublinear_convergence_lip`, `arbk_sublinear_convergence` |
| **Section 4.2 (error bounds)** (lines 659–698) & Example 3(1) (line 392): Example 4 (Eq. (4.8)), Theorem 4.3 (Eq. (4.9)) | [`ErrorBounds.lean`](Papers/arxiv_2310_17338/ErrorBounds.lean) | `dual_error_bound_of_regularity`, `absMinNz`, `posSingValMin`, `tildeSigmaMin`, `tildeSigmaMin_mul_norm_le`, `sparse_bregman_error_bound`, `sparse_bregman_error_bound_exists`, `sparseDual_pl_and_not_strongConvex` |
| **Sections 4.2–4.3** (lines 699–907): Theorem 4.4 (Eqs. (4.10)–(4.11)), Remark 4, `RARBK` (Algorithm 3), Lemma 4 (Eqs. (4.13)–(4.14)), Corollary 1, Eq. (4.16), Theorem 4.5, joint witness | [`LinearRestartRates.lean`](Papers/arxiv_2310_17338/LinearRestartRates.lean) | `bk_linear_convergence`, `bk_linear_convergence_lip_singleton`, `rarbkDualIter`, `rarbkPrimalD`, `rarbkPrimalX`, `rarbkPrimal_eq_dual`, `arbk_cond_restart_contraction`, `rarbk_fixed_linear_convergence`, `rarbk_fixed_exp_two`, `rarbk_doubling_linear_convergence`, `rarbk_doubling_linear_convergence_of_regularity`, `exists_sparse_linear_restart_witness` |
| **Formalization notes Counterexamples (Sections 3 & 4.2)** | [`ErrataCounterexamples.lean`](Papers/arxiv_2310_17338/ErrataCounterexamples.lean) | `not_th_linear_convergence_bk_avg_lip`, `not_arbk_primal_only_paper_U`, `not_dualObj_neg_sign_prose` |
| **Formalization notes Counterexamples (Section 4.3)** | [`RestartErrata.lean`](Papers/arxiv_2310_17338/RestartErrata.lean) | `not_lm_cond_restart_literal`, `not_th_linear_convergence_restart_without_i_le_p` |

## Mathematical & Formalization Design Notes

- **Genuine Hilbert and probability spaces**: Vectors and operators live on canonical `EuclideanSpace ℝ (Fin n)` and `Matrix.toEuclideanLin` continuous linear maps (`Papers.arxiv_2310_17338.matrixCLM`, `Papers.arxiv_2310_17338.blockMatrixCLM`), with coordinate sampling modeled over the infinite product coordinate probability measure `Optimization.iidSampleMeasure (Optimization.alphaBlockPMF L hL α)` (`MeasureTheory.Measure.infinitePi`).
- **Dual coercivity modulo $\ker(\mathbf{A}^\top)$**: Optimal dual solutions need not be bounded when $\mathbf{A}^\top$ has a nontrivial kernel. Both strong duality (`Papers.arxiv_2310_17338.exists_dualOpt_and_primalDual_eq`) and finiteness/attainment of the level-set radius $R_\alpha(y^0)$ (`Papers.arxiv_2310_17338.exists_eq_dualLevelSetRadius`) work on $(\ker \mathbf{A}^\top)^\perp$ using orthogonal projections (`Submodule.starProjection`) and dual invariance under $\ker \mathbf{A}^\top$ translations (`Papers.arxiv_2310_17338.dualObj_add_eq_of_mem_ker_adjoint`).
- **Explicit sparse error bound via polyhedral active cones**: `Papers.arxiv_2310_17338.sparse_bregman_error_bound` proves Eq. (4.8) from Example 4 directly by characterizing the dual optimal set as a polyhedron in $\mathbb{R}^m$, projecting onto it in Hilbert space, extracting a linearly independent active cone generating vector via Carathéodory representation, and pairing the resulting $\tilde\sigma_{\min}(\mathbf{A})$ lower bound with coordinate monotonicity of the soft-thresholding subdifferential.
- **Joint hypothesis satisfiability**: `Papers.arxiv_2310_17338.exists_sparse_linear_restart_witness` constructs a concrete consistent $3 \times 3$ linear system with $M = 2$ unbalanced blocks and $\lambda = 1$ verifying all regularity, nondegeneracy, and convergence hypotheses jointly.

## Verification Commands

From the repository root:

```bash
lake build PaperLib.Optimization.CoordinateDescent.{BlockDecomp,ProductSampling,GradientDominance,BlockDescent,AcceleratedDescent,RestartedDescent}
lake exe runLinter --no-build PaperLib.Optimization.CoordinateDescent.{BlockDecomp,ProductSampling,GradientDominance,BlockDescent,AcceleratedDescent,RestartedDescent}
lake exe module-system Papers.arxiv_2310_17338 PaperLib.Optimization.CoordinateDescent.{BlockDecomp,ProductSampling,GradientDominance,BlockDescent,AcceleratedDescent,RestartedDescent}
lake exe axioms --module Papers.arxiv_2310_17338
```
