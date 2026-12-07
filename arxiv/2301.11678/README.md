# Approximating Higher-Order Derivative Tensors Using Secant Updates (`arXiv:2301.11678v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Karl Welzel and Raphael A. Hauser, *Approximating Higher-Order Derivative Tensors Using Secant Updates* (`arXiv:2301.11678v2`, *SIAM Journal on Optimization*, 2024). All definitions and theorems live inside `namespace Papers.arxiv_2301_11678` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record verified discrepancies, clarified hypotheses, and minor typographical notes identified in the compiled LaTeX source of Karl Welzel and Raphael A. Hauser, *Approximating Higher-Order Derivative Tensors Using Secant Updates* (`arXiv:2301.11678v2`, `work.tex`), together with the corresponding Lean 4 theorems in `Papers.arxiv_2301_11678`.

### 1. Arithmetic Discrepancies Verified with Counterexamples

#### 1.1 Rosenbrock Third-Derivative Tensor Sign (Section 6, Eq. (6.2), `work.tex:906`)

- **Location**: Section 6, Eq. (6.2) (`work.tex:903–914`, specifically line 906).
- **Source statement**: For the two-dimensional Rosenbrock function
  $$f(x, y) = (1 - x)^2 + 100(y - x^2)^2,$$
  the displayed third-derivative tensor $D^3 f(x, y)$ prints $-2400x$ in the $(1, 1, 1)$ entry (0-indexed `(0, 0, 0)`):
  $$D^3 f(x, y) = \begin{pmatrix} \begin{pmatrix} -2400x & -400 \\ -400 & 0 \end{pmatrix} \; \begin{pmatrix} -400 & 0 \\ 0 & 0 \end{pmatrix} \end{pmatrix}.$$
- **Actual mathematical value**: Expanding $f(x, y) = 1 - 2x + x^2 + 100y^2 - 200x^2 y + 100x^4$ gives $\partial_x f = -2 + 2x - 400xy + 400x^3$, $\partial_{xx} f = 2 - 400y + 1200x^2$, and $\partial_{xxx} f = +2400x$ (positive rather than negative).
- **Lean formalization**: `iteratedFDeriv_rosenbrock_three` and `iteratedFDeriv_rosenbrock_three_basis` in [`NumericalAnalysis.lean`](Papers/arxiv_2301_11678/NumericalAnalysis.lean) formalize the true third derivative, and `rosenbrock_thirdDeriv_erratum_v2` evaluates $D^3 f(1, 1)(e_0, e_0, e_0) = 2400 \neq -2400$.

#### 1.2 First Explicit Summand in Example 4.2 (Section 4, Eq. (4.16c), `work.tex:437`)

- **Location**: Section 4, Example 4.2, Eq. (4.16c) (`work.tex:430–439`, within Eq. (4.16)).
- **Source statement**: For $p = 3$, $n = 2$, $\mathbf{s} = \mathbf{v} = \mathbf{e}_1$, and $\widetilde{\mathbf{C}} = \mathbf{1}_{2 \times 2 \times 2}$, the first summand $3 P_{\mathrm{sym}}(\mathbf{e}_1 \otimes \mathbf{1}_{2 \times 2})$ of the explicit update formula is written as
  $$\begin{pmatrix} \begin{pmatrix} 3 & 2 \\ 2 & 1 \end{pmatrix} \; \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \end{pmatrix},$$
  printing $1$ in the $(2, 2, 2)$ entry (0-indexed `(1, 1, 1)`).
- **Actual mathematical value**: Since $(\mathbf{e}_1 \otimes \mathbf{1}_{2 \times 2})_{ijk} = \delta_{i, 1}$, symmetrizing over all $6$ permutations of $(i, j, k)$ counts the number of indices equal to $1$:
  $$3 \bigl(P_{\mathrm{sym}}(\mathbf{e}_1 \otimes \mathbf{1}_{2 \times 2})\bigr)_{ijk} = \mathbf{1}_{i=1} + \mathbf{1}_{j=1} + \mathbf{1}_{k=1}.$$
  At $(i, j, k) = (2, 2, 2)$ (0-indexed `(1, 1, 1)`), none of the three indices equals $1$, so the true entry is $0$ rather than $1$. (The subsequent final display in Eq. (4.16d), `work.tex:462–471`, uses the true value $0$ and is unaffected.)
- **Lean formalization**: `exampleP3_firstSummand_basis` in [`SimpleExamples.lean`](Papers/arxiv_2301_11678/SimpleExamples.lean) establishes all eight entries $\mathbf{1}_{i=0} + \mathbf{1}_{j=0} + \mathbf{1}_{k=0}$, and `exampleP3_firstSummand_erratum_v2` proves that the $(1, 1, 1)$ entry equals $0$ and is not equal to $1$.

### 2. Clarified Hypotheses and Totalization Guards

#### 2.1 Nonzero-Step Hypothesis in Theorem 5.1 (Section 5.1, `work.tex:510–514`)

- **Location**: Section 5.1, Theorem 5.1 (`work.tex:510–522`).
- **Source statement**: For a $p$th-order polynomial ($D^p f(\mathbf{x}) = \mathbf{C}_*$ everywhere) and constant nonsingular weight matrix $\mathbf{W}_k = \mathbf{W}_*$, Theorem 5.1 states that after $n$ steps $\mathbf{s}_0, \dots, \mathbf{s}_{n-1}$ whose scaled steps $\mathbf{W}_*^{-1} \mathbf{s}_k$ are pairwise orthogonal, $\mathbf{C}_n = \mathbf{C}_*$.
- **Clarified hypothesis**: Pairwise orthogonality alone does not exclude a zero step $\mathbf{s}_k = \mathbf{0}$, because $\mathbf{0}$ is vacuously orthogonal to every vector in $\mathbb{R}^n$, whereas a zero step leaves the update unchanged ($\mathbf{P}_k = \mathbf{I}$, $\mathbf{C}_{k+1} = \mathbf{C}_k$) and prevents the $n$ orthogonal projections in Eq. (5.2) from annihilating $\mathbb{R}^n$ (and Theorem 4.1 itself assumes nonzero steps $\mathbf{s} \neq \mathbf{0}$).
- **Lean formalization**: `polynomial_finite_step_convergence` in [`GlobalConvergence.lean`](Papers/arxiv_2301_11678/GlobalConvergence.lean) makes the intended non-degeneracy condition explicit via `hne : ∀ k < n, x (k + 1) - x k ≠ 0` (alongside `hp : 1 ≤ p`).

#### 2.2 Nonzero-Step Guard in Quotient Forms of Theorem 5.6 (Section 5.4, `work.tex:758–770, 868`)

- **Lean formalization**: In [`DennisMoreConvergence.lean`](Papers/arxiv_2301_11678/DennisMoreConvergence.lean), the quotient forms `convergence_dennis_more`, `convergence_dennis_more_holder`, and `convergence_dennis_more_psb` include `hs : ∀ k, x (k + 1) - x k ≠ 0` to guard division by $\lVert \mathbf{s}_k \rVert_2 = 0$, while `convergence_dennis_more_isLittleO` proves the division-free asymptotic form $\lVert (\mathbf{C}_k - D^p f(\mathbf{x}_*))[\mathbf{s}_k] \rVert_F = o(\lVert \mathbf{s}_k \rVert_2)$ without requiring `hs`.

#### 2.3 Order Range and Global Lipschitz Hypothesis (Section 1, `work.tex:6`; Section 6.1, `work.tex:943–959`)

- **Lean formalization**: The main characterization and convergence theorems (`Theorem 4.1`, `Theorem 5.1`, `Theorem 5.4`, `Theorem 5.6`) are formalized for all `1 ≤ p` (strictly generalizing `p ≥ 2` to include `p = 1`), and `two_error_terms_secant_bound` in [`NumericalAnalysis.lean`](Papers/arxiv_2301_11678/NumericalAnalysis.lean) assumes a global `HasLipschitzIteratedFDeriv f p L` hypothesis on $D^p f$ where `work.tex:945` refers parenthetically to a `(local)` Lipschitz constant.

### 3. Minor Notational and Indexing Typos

- **Section 2 (`work.tex:44`)**: In the rank-one tensor evaluation display for a $p$-tensor $\mathbf{T} = \mathbf{v}_1 \otimes \dots \otimes \mathbf{v}_p \in \mathbb{R}^{\otimes^p n}$, the product $\prod_{i=1}^n \mathbf{v}_i^T \mathbf{s}_i$ uses upper limit $n$ instead of the tensor order $p$ ($\prod_{i=1}^p \mathbf{v}_i^T \mathbf{s}_i$).
- **Section 4, proof of Theorem 4.1 (`work.tex:242`)**: The uniqueness discussion for the low-rank factor $\mathbf{A}$ states $\mathbf{A} \in \mathbb{R}^{\otimes^p n}_{\mathrm{sym}}$; by order compatibility in $\mathbf{C}_+ = \mathbf{C}_\bullet + P_{\mathrm{sym}}(\mathbf{A} \otimes \mathbf{v})$, $\mathbf{A}$ is a symmetric $(p - 1)$-tensor ($\mathbb{R}^{\otimes^{p-1} n}_{\mathrm{sym}}$), matching Theorem 4.1(c) (`work.tex:182`) and Eq. (4.6b) (`work.tex:239`).
- **Section 4, Eq. (4.10) (`work.tex:294–297`)**: In the remark on SR1-like choices of $\mathbf{v}$, `argmin` (and "minimization problem") is written where `argmax` of $\lvert \langle (\widetilde{\mathbf{C}} - \mathbf{C}_\bullet)[\mathbf{s}], \otimes^{p-1} \mathbf{v} \rangle_F \rvert$ over $\lVert \mathbf{v} \rVert_2 = 1$ is intended (maximizing Frobenius alignment to find the best rank-one approximation of the symmetric $(p - 1)$-tensor $(\widetilde{\mathbf{C}} - \mathbf{C}_\bullet)[\mathbf{s}]$, matching the surrounding text's goal of aligning $\otimes^{p-1} \mathbf{v}$ as far as possible and finding the eigenvector for the largest absolute eigenvalue when $p = 3$).
- **Section 5.1, proof of Theorem 5.1 (`work.tex:520`)**: $\mathbf{W}_0^{-1} \mathbf{s}_0, \dots, \mathbf{W}_{n-1}^{-1} \mathbf{s}_{n-1}$ appears after assuming $\mathbf{W}_k = \mathbf{W}_*$ for all $k \in \mathbb{N}$.
- **Section 5.4, Eq. (5.28a) (`work.tex:817`)**: In the expansion of $\lVert (\mathbf{C}_{k+1} - \mathbf{C}_*)[\mathbf{W}_k]^p \rVert_F^2$, the trailing $\mathbf{E}_k[\mathbf{W}_k]$ omits the superscript $p$ ($\mathbf{E}_k[\mathbf{W}_k]^p$, which is restored in Eq. (5.28b), `work.tex:818`).
- **Section 6.1, Eqs. (6.3) and (6.5) (`work.tex:943, 956`, and prose at `work.tex:963`)**: In the general-$p$ truncation and cancellation discussion, $D^3 f(\mathbf{x}_k)$ is written where $D^p f(\mathbf{x}_k)$ is intended for arbitrary order $p$.

## Source & Attribution

- **Title**: *Approximating Higher-Order Derivative Tensors Using Secant Updates*
- **Author(s)**: Karl Welzel, Raphael A. Hauser
- **Copyright**: Copyright © 2023–2024 Karl Welzel, Raphael A. Hauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11678 (`arXiv:2301.11678v2`); DOI: https://doi.org/10.1137/23M1549687; *SIAM Journal on Optimization* Vol. 34 Iss. 1 (2024) pp. 893–917
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes all mathematical definitions, algebraic identities, four-way characterization theorem (Theorem 4.1), worked tensor examples (Example 4.2), global convergence theorems (Theorem 5.1 polynomial finite-step convergence, Lemmas 5.2–5.3 bounded deterioration, Theorem 5.4 and Lemma 5.5 convergence under uniform linear independence, Theorem 5.6 generalized Dennis–Moré condition, and its Hölder `(L, α)` variant), and analytical error/rounding bounds for the numerical experiments (Section 6). Empirical Python/SciPy trajectory plots in Section 6 are represented by their exact mathematical constituents (the 2D Rosenbrock function and its derivatives up to order 3, Higham floating-point cancellation bounds, the two-error-term secant truncation and rounding decomposition, and orthonormal directional mixing).
- **Formalization notes**: Two concrete arithmetic discrepancies in `arXiv:2301.11678v2` (Example 4.2, Eq. (4.16c), `work.tex:437` and Section 6, Eq. (6.2), `work.tex:906`), the explicit nonzero-step hypothesis added to Theorem 5.1 (`work.tex:510–514`), totalization guards and domain scope notes, and minor notational typos are documented in `## Formalization Notes`.

## Module Guide

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`TensorSpaces.lean`](Papers/arxiv_2301_11678/TensorSpaces.lean) | §2 (`work.tex:27–60`) | Symmetric multilinear `p`-tensors `Tensor n p`, `IsSymmetric`, symmetrizer `symmetrize`, contraction `applyVec` and `contractVecPow` |
| [`TensorOperations.lean`](Papers/arxiv_2301_11678/TensorOperations.lean) | §2, §4 (`work.tex:35–48, 72, 223–226, 239`) | Outer products `outerProd` / `outerPow`, multilinear matrix action `tensorMatMul`, matrix-tensor bridge `ofMatrix`, outer-product symmetrizer splitting |
| [`TensorNorms.lean`](Papers/arxiv_2301_11678/TensorNorms.lean) | §2, §4, §5.4 (`work.tex:61–80, 195, 798–832, 858`) | Frobenius inner product `frobInner` and norm `frobNorm`, operator-Frobenius bounds, unitary invariance, orthogonal hyperplane splitting, Householder alignment |
| [`StepProjections.lean`](Papers/arxiv_2301_11678/StepProjections.lean) | §5 (`work.tex:501–520, 624–692`) | Step projections `orthComplProj`, `scaledStepProj`, `conjStepProj`, ordered window products `windowMatProd`, `n`-step orthogonal annihilation, perturbation bounds |
| [`UniformLinearIndependence.lean`](Papers/arxiv_2301_11678/UniformLinearIndependence.lean) | §5.3–5.4 (`work.tex:599–606, 772–786, 846–848`) | `IsUniformlyLinearlyIndependent`, Moré–Trangenstein window-product contraction equivalence, condition-number summability, cyclic standard-basis witness `cyclicBasisIterates` |
| [`DerivativeAverages.lean`](Papers/arxiv_2301_11678/DerivativeAverages.lean) | §2, §3, §5, §6 (`work.tex:102–106, 138, 151–156, 539–570, 616, 876, 943`) | Path-averaged derivative tensor `averagedDerivTensor`, secant FTC `applyVec_averagedDerivTensor`, Lemma 5.2 convergence and Lipschitz/Hölder bounds, linear coordinate-change chain rule |
| [`HosuUpdates.lean`](Papers/arxiv_2301_11678/HosuUpdates.lean) | §3, §4 (`work.tex:160–162, 176–278`) | Weight-step criterion `exists_isUnit_weightStepVec_eq_iff`, `(HOSU)` definitions (`IsHosuMinimizer`, `hosuExplicit`, `hosuRecursive`, `hosuLowRankTensorVec`), sign/scale invariance, orthogonal annihilation |
| [`Characterization.lean`](Papers/arxiv_2301_11678/Characterization.lean) | §4 (`work.tex:176–292`) | Telescoping binomial secant identity `applyVec_hosuExplicitVec`, uniqueness of the low-rank factor, full four-way equivalence `characterization_equiv` (Theorem 4.1), `p = 2` SR1 specialization |
| [`SimpleExamples.lean`](Papers/arxiv_2301_11678/SimpleExamples.lean) | §4 (`work.tex:300–493`) | Worked examples for `p = 2, n = 3` and `p = 3, n = 2` (Example 4.2) and discrepancy witness `exampleP3_firstSummand_erratum_v2` |
| [`GlobalConvergence.lean`](Papers/arxiv_2301_11678/GlobalConvergence.lean) | §5.1–5.3, §5.4 (`work.tex:496–746, 815–832`) | Iterative sequence `hosuSeq`, Theorem 5.1 polynomial finite-step convergence, Lemma 5.3 error tensor `errorTensor`, Frobenius orthogonality, coordinate-rescaling invariance, Theorem 5.4 convergence under uniform linear independence |
| [`DennisMoreConvergence.lean`](Papers/arxiv_2301_11678/DennisMoreConvergence.lean) | §5.4 (`work.tex:748–887`) | Theorem 5.6 generalized Dennis–Moré condition (`convergence_dennis_more_isLittleO`, `convergence_dennis_more`), Hölder `(L, α)` variant, PSB specialization, joint non-vacuity witness |
| [`NumericalAnalysis.lean`](Papers/arxiv_2301_11678/NumericalAnalysis.lean) | §6 (`work.tex:889–1020`) | 2D Rosenbrock function and derivatives (`rosenbrock_thirdDeriv_erratum_v2`), Higham cancellation bound (Eq. (6.4)), two-error-term secant bound (Eq. (6.5)), stationary-point exception, directional mixing (Eq. (6.6)) |

## Source Correspondence

| Paper Reference (`arXiv:2301.11678v2`) | Lean Declaration(s) |
|:--- |:--- |
| Secant FTC (Section 3, Eqs. (3.3)–(3.4), `work.tex:151–158`) | `applyVec_averagedDerivTensor`, `applyVec_averagedDerivTensor_succ` |
| Update definition (Section 3, Eq. `(HOSU)`, `work.tex:160–162`) | `IsHosuMinimizer`, `hosuUpdate`, `isHosuMinimizer_iff_eq_hosuUpdate` |
| Characterization Theorem (Theorem 4.1, `work.tex:176–186`) | `characterization_equiv`, `existsUnique_hosuLowRankTensor`, `hosuUpdate_eq_hosuRecursive` |
| `v`-parameterization & SR1 (Section 4, `work.tex:274–291`) | `exists_isUnit_weightStepVec_eq_iff`, `hosuExplicitVec_smul`, `hosuExplicitVec_two_sr1` |
| Worked Examples (Example 4.2, `work.tex:300–493`) | `exampleP2_update_eq_ofMatrix`, `exampleP2_lowRank`, `exampleP3_update_basis`, `exampleP3_lowRank` |
| Polynomial Convergence (Section 5.1, Theorem 5.1, `work.tex:510–522`) | `polynomial_finite_step_convergence` |
| Averaged Derivative Convergence (Lemma 5.2, `work.tex:539–570`) | `tendsto_averagedDerivTensor`, `norm_averagedDerivTensor_sub_le_of_lipschitz` |
| Error Tensor Bound (Lemma 5.3 & Eq. (5.28b), `work.tex:572–593, 818`) | `errorTensor`, `opNorm_errorTensor_le`, `frobNorm_sq_hosuRecursive_sub_eq` |
| Projection Convergence (Lemma 5.5, `work.tex:632–652`) | `tendsto_scaledStepProj_sub`, `tendsto_conjStepProj_sub`, `projection_matrices_convergence` |
| Convergence under Uniform Linear Independence (Theorem 5.4, `work.tex:609–708`) | `convergence_of_uniformlyLinearlyIndependent`, `convergence_psb_of_uniformlyLinearlyIndependent` |
| Generalized Dennis–Moré Theorem (Theorem 5.6, `work.tex:763–886`) | `convergence_dennis_more_isLittleO`, `convergence_dennis_more`, `convergence_dennis_more_holder`, `convergence_dennis_more_psb` |
| Rosenbrock & Numerical Rounding Analysis (Section 6, Eqs. (6.2)–(6.6), `work.tex:902–1015`) | `iteratedFDeriv_rosenbrock_three`, `abs_cancellation_error_le`, `two_error_terms_secant_bound`, `stationary_point_cancellation_bound`, `norm_and_applyVec_orthonormal_mix` |
