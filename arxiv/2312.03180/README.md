# Image Reconstructions Using Sparse Dictionary Representations and Implicit, Non-Negative Mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Image reconstructions using sparse dictionary representations and implicit, non-negative mappings*
- **Author(s)**: Elizabeth Newman, Jack Michael Solomon, Matthias Chung
- **Copyright**: Copyright © 2023 Elizabeth Newman, Jack Michael Solomon, Matthias Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03180 (`arXiv:2312.03180v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all mathematical models, optimization formulations, iterative algorithms, descent and support-permanence theorems, forward/regularization operators, and finite-dimensional witnesses of `arXiv:2312.03180v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Variational inverse problems, dictionary synthesis, and patch dictionary learning** (Sections 1 and 2.2):
  - Variational objective $\frac{1}{2}\|Cy - b\|_2^2 + \mu \mathcal{R}(y)$ and $\ell^p$ finite-difference total variation regularizer $\|Ly\|_p$, including convexity proofs.
  - Non-negative dictionary synthesis $y = Gx$, non-uniqueness in the overcomplete regime $K > n$ on the strictly positive orthant, $\ell_0$ support count $\|x\|_0$ and failure of positive homogeneity, $\ell_0$-constrained sparse reconstruction and global minimizer attainment, and the non-negative LASSO relaxation $\min_{x \ge 0} \frac{1}{2}\|Ax - b\|_2^2 + \lambda\|x\|_1$ with unconditional global attainment ($\lambda > 0$) and KKT optimality conditions.
  - Reversible image patchification `patchify` partitioning an $(m_p p) \times (n_q q)$ image into $m_p n_q$ column-vectorized $p \times q$ patches, the pixel-reordering permutation matrix $P$, and the Kronecker global dictionary identity $\mathrm{vec}(Y) = P\,\mathrm{vec}(DX) = P(I \otimes D)\,\mathrm{vec}(X)$ whenever $\mathrm{patchify}(Y) = DX$.
  - Box-constrained non-negative patch dictionary learning (`dictBoxSet`, `nonnegMatrixSet`), separate convexity in $D$ and $X$, a concrete $2 \times 2$ joint non-convexity counterexample, global minimizer attainment for $\beta > 0$, and exact equivalence with the two-block ADMM extended-real indicator splitting.
- **Sparsity-Promoting MRNSD (`spMRNSD`) and non-descent geometry** (Section 3, "Sparsity-Promoting MRNSD" paragraph, and Section 4.4):
  - Shifted exponential reparameterization $x = e^z - \varepsilon$, soft thresholding $S_\gamma(x)$ and its MATLAB sign-max identity, the `spMRNSD` feasible step bound $u = \min_{s_i < -\lambda} \{-x_i / (s_i + \lambda)\}$, strict inclusion of standard MRNSD step intervals, pre-application identity $A S_{\alpha\lambda}(x + \alpha s)$, and unconditional scalar line-search attainment.
  - Algorithm 2 (`spMRNSD`) trajectory non-negativity, monotone least-squares decrease, zero-coordinate absorption, monotone support shrinkage, reduction to standard MRNSD at $\lambda = 0$, and concrete $\mathbb{R}^2$ witnesses demonstrating larger step sizes with sparser updates, smaller step sizes, and post-thresholding non-descent directions in $x$-space.
- **Sparsity-Promoting Non-Negative Mapping (`spNNGD`) and support permanence** (Section 3, "Sparsity-Promoting Non-negative Mapping" paragraph, and Section 5):
  - General pointwise non-negative reparameterizations $x = w(z)$ and exact Euclidean gradient chain rule $\nabla_z \frac{1}{2}\|Aw(z) - b\|_2^2 = \operatorname{diag}(w'(z)) A^\top (Aw(z) - b)$.
  - The $C^1$ sparsity-promoting mapping $w_{a,c}(z) = e^{a(z-c)} - a(z-c) - 1$ for $z > c$ and $0$ for $z \le c$, proving global non-negativity, exact zero-set characterization $w_{a,c}(z) = 0 \iff z \le c$, shared zero pattern $w'_{a,c}(z) = 0 \iff w_{a,c}(z) = 0$, continuous differentiability everywhere, and surjectivity onto $[0, \infty)$ for $a > 0$.
  - Algorithm 3 (`spNNGD`) descent in $z$-space, unconditional ray line-search attainment under trivial nonnegative kernel, permanent coordinate locking once $(w_{a,c}(z))_k = 0$ across all subsequent iterations, the Figure 3 $2 \times 2$ comparative toy problem, and the quadratic implicit mapping $x = z^2$.
- **Evaluation metrics, generalized Tikhonov NNLS, and imaging operators** (Section 4):
  - Relative residual, relative error, relative sparsity ($\mathrm{nnz}(x)/\mathrm{nnz}(y_{\mathrm{true}}) < 1$ storage reduction), and matrix density.
  - Generalized Tikhonov regularization $\frac{1}{2}\|Cy - b\|_2^2 + \mu\|Ly\|_2^2$ rewritten as an augmented NNLS problem, with strict convexity and unique non-negative minimization under the trivial joint kernel condition $\ker C \cap \ker L = \{0\}$.
  - 2D finite-difference smoothers (`pixelSmoother`, `patchBorderSmoother`, `patchSmoother`) with exact row/column counts and kernel characterizations, separable banded Gaussian Toeplitz blur (`bandedToeplitz1D`, `gaussianBlur2D`), row-orthonormal missing-pixel subsampling (`missingPixelMatrix`), and stacked multi-frame superresolution (`superresMatrix`, `superresRhs`).

Empirical floating-point timing curves and visual image renders from Section 4 are outside the scope of formal theorem proving, while every mathematical formulation, operator definition, metric, algorithmic step, and structural property underlying those experiments is formalized.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 & Section 2.2 | `Papers/arxiv_2312_03180/DictionaryModel.lean` | `variationalObj`, `tvRegularizer`, `dictSynthesize`, `nnzVec`, `sparseReconFeasible`, `nnLassoObj`, `isNNLassoOptimal_iff_kkt`, `patchify`, `patchPermMatrix`, `globalPatchDict`, `vec_eq_globalPatchDict_mulVec_of_patchify_eq`, `dictLearnObj`, `dictLearnAdmmObj`, `isDictLearnOptimal_iff_admm` |
| Section 3 ("Sparsity-Promoting MRNSD") & Section 4.4 | `Papers/arxiv_2312_03180/SparsityMRNSD.lean` | `shiftedExpMap`, `softThreshold_eq_piecewise`, `spMrnsdCandidate`, `spMrnsdBoundaryBound`, `exists_isSpMrnsdOptimalStep`, `spMrnsdStep`, `spMrnsdIter`, `antitone_nnzVec_spMrnsdIter`, `spMrnsd_nondescent_fin_two` |
| Section 3 ("Sparsity-Promoting Non-negative Mapping") & Section 5 | `Papers/arxiv_2312_03180/SparsityNNGD.lean` | `pointwiseMap`, `spNonnegMap`, `spNonnegMapDeriv_eq_zero_iff_spNonnegMap_eq_zero`, `contDiff_spNonnegMap`, `spNngdObj`, `spNngdDir`, `exists_isSpNngdOptimalStep_of_trivial_nonneg_ker`, `spNngdStep`, `spNngdIter`, `spNngdIter_apply_eq_of_spNonnegVec_eq_zero`, `fig3ConstrainedMin_isPrimalOptimal`, `quadImplicitMap` |
| Section 4 | `Papers/arxiv_2312_03180/ImagingOperators.lean` | `relResidual`, `relError`, `relSparsity`, `tikhonovImageObj`, `tikhonovAugMatrix`, `existsUnique_tikhonovImageObj_minimizer_of_trivial_joint_kernel`, `pixelSmoother`, `patchBorderSmoother`, `patchSmoother`, `bandedToeplitz1D`, `gaussianBlur2D`, `missingPixelMatrix`, `superresMatrix` |

## Formalization Notes

- **Figure 4(b) finite-difference row-count typos**:
  - For an $M \times N$ image, Figure 4(b) lists the Pixel Smoother dimensions as $[(N-1)M + M(N-1)] \times MN$, which is missing the $M$ vs. $N$ distinction in the first summand; `pixelSmoother` uses the corrected row count $(M-1)N + M(N-1)$.
  - For the Patch Border Smoother on $p \times q$ patches, Figure 4(b) lists dimensions $[(\frac{M}{p})(\frac{N}{q} - 1) + (\frac{N}{q})(\frac{M}{p} - 1)] \times MN$, omitting the boundary-length factors $p$ (along vertical seams) and $q$ (along horizontal seams) when $p > 1$ or $q > 1$. Matching Section 4.1's mathematical specification ("the difference between ... adjacent pixels at the boundary of patches"), `patchBorderSmoother` computes differences across all $p$ vertical-seam and $q$ horizontal-seam adjacent boundary pixel pairs, giving row count $p \frac{M}{p}(\frac{N}{q} - 1) + q \frac{N}{q}(\frac{M}{p} - 1) = M(\frac{N}{q} - 1) + N(\frac{M}{p} - 1)$.
- **Algorithm 3 (`spNNGD`) line-search domain and kernel hypothesis**:
  - Algorithm 3 states the step-size selection over the open ray $\alpha > 0$. Because the infimum on $(0, \infty)$ need not be attained (for example, at a stationary point where $\alpha = 0$ minimizes the objective), `exists_isSpNngdOptimalStep_of_trivial_nonneg_ker` optimizes over the closed ray $[0, \infty)$.
  - Attainment on $[0, \infty)$ also requires coercivity along the nonnegative image of the ray; `exists_isSpNngdOptimalStep_of_trivial_nonneg_ker` makes this explicit by assuming that $A$ has trivial nonnegative kernel ($\forall x \ge 0,\ Ax = 0 \implies x = 0$).
- **Section 5 quadratic implicit mapping gradient**:
  - For the quadratic reparameterization $x = z^2$ (`quadImplicitMap`), Section 5 informally writes $\operatorname{diag}(\frac{1}{2}\sqrt{x}) g$. The formal chain-rule theorem `hasGradientAt_quadImplicitObj` proves the exact Euclidean gradient $\operatorname{diag}(2z)\nabla_x f(z^2)$.
- **`spMRNSD` exact line-search descent vs. non-optimal non-descent**:
  - Section 4.4 observes that `spMRNSD` can step in a non-descent direction in $x$-space. The formalization distinguishes exact global line search from general feasible steps: `inner_spMrnsdStep_sub_primalGrad_nonpos` proves that an exact global minimizer $\alpha^* \in [0, u]$ of the scalar `spMRNSD` line-search problem satisfies $\langle x_{\text{next}} - x, \nabla f(x) \rangle \le 0$, whereas non-optimal feasible steps $\alpha \in [0, u]$ can indeed be non-descent in $x$-space, as demonstrated by `spMrnsd_nondescent_fin_two`.
- **`bandedToeplitz1D` and the Section 4.2 MATLAB footnote**:
  - Section 4.2 describes the blurring matrix as a banded Toeplitz operator with exponentially decaying bands, and its footnote specifies the MATLAB construction `C1 = toeplitz(exp(-(0:b-1) / (2 * sigma * sigma)), zeros(1, n - b)); C = kron(C1, C1);`, where the exponent uses the linear distance `0:b-1` rather than `(0:b-1).^2`. `bandedToeplitz1D` faithfully implements this literal MATLAB footnote formula.
