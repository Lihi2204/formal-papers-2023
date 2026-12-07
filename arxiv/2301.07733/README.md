# Learning-Rate-Free Learning by D-Adaptation (`arXiv:2301.07733v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies in `arXiv:2301.07733v5` (`opt2022.tex`) identified during Lean 4 formalization, along with the amended Lean declarations and compiling counterexamples verified under standard Lean axioms.

### 1. Intermediate Data-Dependent Square-Root Term in Theorem 2

- **Source location**: `arXiv:2301.07733v5`, Theorem 2 (using the regularized step size in Eq. (1)) and its Appendix A restatement and proof.
- **Note**: Theorem 2 modifies the Dual Averaging step size to the regularized form $\gamma_{k+1} = 1 / \sqrt{G^2 + \sum_{i=0}^k \|g_i\|^2}$ (Eq. (1)), so that $1 / \gamma_{t+1} = \sqrt{G^2 + \sum_{k=0}^t \|g_k\|^2}$. In the intermediate data-dependent inequality
  $$f(\hat{x}_t) - f_* \le 16 \frac{\log_{2+}(d_{n+1}/d_0)}{n+1} D \sqrt{\sum_{k=0}^t \|g_k\|^2} \le 16 \frac{D G \log_{2+}(D/d_0)}{\sqrt{n+1}},$$
  the additive $G^2 +$ term under the square root is omitted in the middle expression. When $\|g_k\| \ll G$ over the first $n$ iterations, $\gamma_{k+1} \approx 1/G$ keeps $\hat{x}_t$ near $x_0$, making $f(\hat{x}_t) - f_*$ strictly larger than the unregularized middle expression.
- **Resolution & verification**:
  - **Counterexample**: `Papers.arxiv_2301_07733.exists_counterexample_unregularized_sqrt_nonasymp` (`NonAsymptotic.lean`) constructs a globally convex $G$-Lipschitz function on `EuclideanSpace ℝ (Fin 2)` satisfying all hypotheses of Theorem 2 for which the unregularized middle expression is strictly smaller than $f(\hat{x}_t) - f(x_*)$.
  - **Amended intermediate bound**: `Papers.arxiv_2301_07733.daRegAvgIterate_minRatioStep_suboptimality_le_sqrt_add` restores $G^2 + \sum_{k=0}^t \|g_k\|^2$ under the square root.
  - **Worst-case bound**: The right-hand worst-case rate $16 D G \log_{2+}(D/d_0) / \sqrt{n+1}$ in Theorem 2 holds verbatim with exact constant $16$ (`Papers.arxiv_2301_07733.daRegAvgIterate_minRatioStep_suboptimality_le`, proved via `two_div_daRegStepSize_add_sum_le`).

### 2. Step Nonnegativity Hypothesis in Lemma 15

- **Source location**: `arXiv:2301.07733v5`, Appendix B, Lemma 15, citing Lemma 4.13 of F. Orabona, *A Modern Introduction to Online Learning* (2019).
- **Note**: When quoting Orabona's Lemma 4.13, the hypothesis $a_t \ge 0$ for all $t$ is abbreviated to $a_0 \ge 0$ ("Let $a_t$ be a sequence with $a_0 \ge 0$ and $\phi$ be non-increasing for non-negative values"). Without $a_k \ge 0$ for $1 \le k \le n$, negative increments can move the partial sums $\sum_{i=0}^k a_i$ outside $[0, \infty)$ and violate $\sum_{k=1}^n a_k \phi(\sum_{i=0}^k a_i) \le \int_{a_0}^{\sum_{k=0}^n a_k} \phi(x)\,dx$ even for continuous $\phi$. In addition, Corollary 16 applies Lemma 15 to $\phi(x) = 1/x$, which is non-increasing on $(0, \infty)$ with $a_0 = G^2 > 0$.
- **Resolution & verification**:
  - **Counterexample**: `Papers.arxiv_2301_07733.exists_counterexample_integral_neg_step` (`GradientDescent.lean`) exhibits $a_0 = 0 \ge 0$, $a_1 = -1$, $n = 1$, and continuous $\phi(x) = \min(0, x)$ (constant $0$ on $[0, \infty)$) for which the sum equals $1$ while the integral equals $1/2$.
  - **Amended statements**: `Papers.arxiv_2301_07733.sum_Icc_mul_antitone_le_integral` proves the bound on $[0, \infty)$ under $0 \le a_k$ for all $k \le n$, and `Papers.arxiv_2301_07733.sum_Icc_mul_antitoneOn_Ioi_le_integral` proves the $(0, \infty)$ variant under $0 < a_0$ and $0 \le a_k$ used in Corollary 16 (`sum_norm_sq_div_add_sum_le_log`).

### 3. Two-Sided Coordinate Magnitude Bound in Proposition 20

- **Source location**: `arXiv:2301.07733v5`, Appendix C, Proposition 20 (Eq. (2)), citing J. Duchi, E. Hazan, and Y. Singer, *Adaptive Subgradient Methods for Online Learning and Stochastic Optimization*, JMLR 12 (2011).
- **Note**: Proposition 20 writes the coordinate condition as one-sided $G \ge g_{ij}$ rather than two-sided $|g_{ij}| \le G$ (equivalently $\|g_i\|_\infty \le G$, matching $G_\infty = \max_x \|\nabla f(x)\|_\infty$ in Theorem 4). Under one-sided $g_{ij} \le G$, large negative coordinates make $g_{ij}^2$ arbitrarily large and violate Eq. (2).
- **Resolution & verification**:
  - **Counterexample**: `Papers.arxiv_2301_07733.exists_counterexample_coord_bound_one_sided` (`CoordinateAdaGrad.lean`) refutes the one-sided hypothesis at $p = 1$, $n = 0$, $G = 1$, $g_0 = (-2)$.
  - **Formalized statement**: `Papers.arxiv_2301_07733.coord_sum_sq_div_sqrt_le` proves Eq. (2) under $|g_{kj}| \le G$.
  - **Proof-internal constant note in Theorem 4**: In the final step of the proof of Theorem 4 (Appendix C), bounding $\sqrt{G_\infty^2 + \sum_{k=0}^n g_{kj}^2} \le \sqrt{(n+2) G_\infty^2} \le \sqrt{2(n+1)} G_\infty$ introduces a factor of $\sqrt{2}$ in the finite-$n$ constant ($16\sqrt{2}$ in `exists_adaGradAvgIterate_suboptimality_le`), leaving the stated asymptotic $\mathcal{O}(p G_\infty D_\infty / \sqrt{n+1})$ conclusion of Theorem 4 (`adaGradAvgIterate_suboptimality_isBigO`) unchanged.

### 4. Initial Condition in Lemma 25 and $\sqrt{\beta_2}$ Prefactor in Appendix F

- **Source location**: `arXiv:2301.07733v5`, Appendix F, Lemma 25 and the Adam EMA weight derivation in Appendix F.
- **Discrepancies**:
  1. In Lemma 25, for sequences $u_{k+1} = u_k + c^{-k} g_k$ and $\hat{u}_{k+1} = c \hat{u}_k + (1 - c) g_k$ ($c > 0$), the identity $\hat{u}_{k+1} = c^k (1 - c) u_{k+1}$ at $k = 0$ expands to $c \hat{u}_0 + (1 - c) g_0 = (1 - c)(u_0 + g_0)$, which holds if and only if $c \hat{u}_0 = (1 - c) u_0$ rather than $\hat{u}_0 = (1 - c) u_0$. For zero initialization $u_0 = \hat{u}_0 = 0$ (used throughout Algorithm 5 and Appendix F), both conditions coincide.
  2. In Appendix F, $\hat{s}_{k+1} = \beta_2^{k/2} (1 - \sqrt{\beta_2}) s_{k+1}$ gives $\sqrt{\beta_2}\,\hat{s}_k = \beta_2^{k/2} (1 - \sqrt{\beta_2}) s_k$ at index $k$ (for all $k \ge 0$ since $s_0 = \hat{s}_0 = 0$). Applying the index-$(k+1)$ exponent to $s_k$ omits one factor of $\sqrt{\beta_2}$, so the exact accumulator and candidate identities carry a constant factor of $\sqrt{\beta_2}$:
     $$\sqrt{\beta_2}\,\hat{r}_{k+1} = \beta_2^{k/2}(1 - \sqrt{\beta_2})^2 r_{k+1}, \qquad \frac{r_{n+1}}{\|s_{n+1}\|_1} = \frac{\sqrt{\beta_2}\,\hat{r}_{n+1}}{(1 - \sqrt{\beta_2})\|\hat{s}_{n+1}\|_1}.$$
- **Resolution & verification**:
  - **Counterexamples**: `Papers.arxiv_2301_07733.exists_counterexample_ema_init` and `Papers.arxiv_2301_07733.exists_counterexample_adamRawDistCand_unscaled` (`AdamDerivation.lean`).
  - **Amended statements**: `Papers.arxiv_2301_07733.ema_eq_pow_mul_iff`, `Papers.arxiv_2301_07733.ema_eq_pow_mul_of_zero_init`, `Papers.arxiv_2301_07733.adamEmaAccum_succ_eq`, and `Papers.arxiv_2301_07733.adamRawDistCand_eq`.

## Source & Attribution

- **Title**: *Learning-Rate-Free Learning by D-Adaptation*
- **Author(s)**: Aaron Defazio, Konstantin Mishchenko
- **Copyright**: Copyright © 2023 Aaron Defazio, Konstantin Mishchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.07733 (`arXiv:2301.07733v5`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

This directory formalizes the mathematical theory, algorithms, convergence rates, and derivations in `arXiv:2301.07733v5` (`opt2022.tex`). Every declaration lives in `namespace Papers.arxiv_2301_07733` and is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or custom axioms.

- **Formalized mathematical content**: Sections 1–4, Section 6 (*Machine Learning Applications*: Algorithm 4, Algorithm 5), Appendix A (*Core Theory*), Appendix B (*Gradient Descent Variant*), Appendix C (*Coordinate-wise setting*), Appendix E (*Additional notes*: Theorem 24 and Subsection E.1 on the tighter hyper-gradient lower bound), and Appendix F (*Adam Derivation*).
- **Empirical / survey sections without mathematical theorems**: Section 5 (*Related Work*) surveys prior step-size literature, while Section 7 (*Experimental Results*) and Appendix D (*Parameter settings*) consist solely of empirical LIBSVM/deep-learning benchmark curves and hyperparameter tables.
- **Canonical carriers**: Hilbert subdifferentials (`Optimization.hilbertSubdiff`), global convexity (`ConvexOn ℝ Set.univ`), Lipschitz continuity (`LipschitzWith`), Euclidean spaces (`EuclideanSpace ℝ (Fin p)`), coordinate `ℓ₁`/`ℓ_∞` norms bridged to `PiLp 1` and `Pi`, diagonal positive-definite/semidefinite matrices (`Matrix.diagonal`, `Matrix.PosDef`, `Matrix.PosSemidef`), Bochner interval integrals (`intervalIntegral`), and asymptotic big-`O` bounds (`Asymptotics.IsBigO`).

Statement discrepancies identified during formalization, together with compiling counterexamples and exact amended statements, are documented in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source sections & results | Principal Lean declarations |
|:--- |:--- |:--- |
| `CoreTheory.lean` | Algorithm 1, Eq. (1), Appendix A (Lemma 5, Lemma 6, Theorem 7, Lemma 8, Proposition 9, Lemma 10) | `daIterate`, `daAvgIterate`, `daRegIterate`, `daRegAvgIterate`, `inner_sum_eq`, `weighted_suboptimality_le`, `distCand_le_dist`, `daDistBound_le_dist`, `norm_direction_succ_le`, `norm_daDir_succ_le`, `norm_daRegDir_succ_le`, `sum_norm_sq_div_sqrt_add_le`, `sum_regStepSize_mul_norm_sq_le`, `sum_daDistBound_mul_suboptimality_le`, `sum_daRegDistBound_mul_suboptimality_le` |
| `AsymptoticConvergence.lean` | Classical tightness (Section 2), Theorem 1, Appendix E (Theorem 24, hyper-gradient bound $\widetilde{d}_{n+1}$) | `classical_bound_tightness_eq_iff`, `daAvgIterate_suboptimality_isBigO`, `exists_daAvgIterate_suboptimality_isBigO_euclidean`, `daRegStepSize_mul_norm_daRegDir_le`, `tendsto_daRegDistBound_ge`, `hyperGradCand_le_dist`, `norm_daOpt2Dir_succ_le`, `daOpt2AvgIterate_suboptimality_isBigO` |
| `NonAsymptotic.lean` | Theorem 2, Lemma 11, unmodified stepsize bound (Section 2 & Appendix A) | `log2Plus`, `minRatioStep`, `distRatio_minRatioStep_le_four_mul_log2Plus`, `daRegAvgIterate_minRatioStep_suboptimality_le_sqrt_add`, `daRegAvgIterate_minRatioStep_suboptimality_le`, `exists_daRegAvgIterate_minRatioStep_suboptimality_le_euclidean`, `daAvgIterate_minRatioStep_suboptimality_le` |
| `GradientDescent.lean` | Algorithm 2, Theorem 3, Appendix B (Theorem 12, Lemma 13, Lemma 14, Lemma 15, Corollary 16, Lemma 17, Theorem 18) | `gdIterate`, `gdAvgIterate`, `gd_weighted_suboptimality_le_sub_inner`, `gd_neg_sum_inner_eq`, `norm_gdDir_succ_le`, `sum_Icc_mul_antitone_le_integral`, `sum_norm_sq_div_add_sum_le_log`, `sum_gdStepWeight_mul_suboptimality_le`, `gdAvgIterate_suboptimality_isBigO`, `gdAvgIterate_minRatioStep_suboptimality_le` |
| `CoordinateAdaGrad.lean` | Algorithm 3, Theorem 4, Appendix C (Lemma 19, Proposition 20, Lemma 21, Theorem 22, Lemma 23) | `adaGradIterate`, `adaGradAvgIterate`, `adaGradDiagMatrix`, `coord_inner_sum_le_of_posSemidef`, `coord_sum_sq_div_sqrt_le`, `coord_weighted_suboptimality_le`, `adaGradDistBound_le_vecLInfNorm`, `vecL1Norm_adaGradDir_succ_le`, `adaGradAvgIterate_suboptimality_isBigO_scale`, `adaGradAvgIterate_suboptimality_isBigO` |
| `AdamDerivation.lean` | Algorithm 4, Algorithm 5, Figure 1, Appendix F (Lemma 25, Adam EMA derivation), joint intended-domain witness | `dlbSgdIterate`, `dlbSgdDistCand_eq_two_mul_distCand`, `dlbAdamIterate`, `dlbAdamDiagMatrix_posDef`, `ema_eq_pow_mul_iff`, `ema_eq_pow_mul_of_zero_init`, `adamEmaAccum_succ_eq`, `adamRawDistCand_eq`, `abs_toy_dadaptation_verification`, `joint_dadaptation_intended_domain_witness` |
