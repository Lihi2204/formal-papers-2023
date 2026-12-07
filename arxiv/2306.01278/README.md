# The Fisher Geometry and Geodesics of the Multivariate Normals, without Differential Geometry (`arXiv:2306.01278v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the multivariate normal (MVN) Fisher information geometry, Eriksen's
closed-form origin geodesic solution, special-case geodesics and distances, Loewner and
eigenvalue lower bounds, non-geodesic comparison paths, velocity approximations, parallel
transport, Jacobi fields, and geodesic shooting / adaptive path refinement.

## Source & Attribution

- **Title**: *The Fisher Geometry and Geodesics of the Multivariate Normals, without Differential Geometry*
- **Author(s)**: Brodie A. J. Lawson, Kevin Burrage, Kerrie Mengersen, Rodrigo Weber dos Santos
- **Copyright**: Copyright © 2023 Brodie A. J. Lawson, Kevin Burrage, Kerrie Mengersen, Rodrigo Weber dos Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.01278 (`arXiv:2306.01278v1`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formal mathematical definitions, identities, ODE derivations, inequalities, fixed-point
properties, and counterexamples in `MVNgeodesics.tex`
(`arXiv:2306.01278v1`: Sections 2.1–2.3.1, Tables 1–2, Sections 3.1–3.2, Sections 4.1–4.3, and
Supplementary Sections S.1–S.4 / Algorithms S1–S5) are formalized and proved with zero `sorry`
strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All
paper-specific declarations live strictly inside `namespace Papers.arxiv_2306_01278`, built on
canonical shared types (`EuclideanSpace ℝ ι`, `Matrix ι ι ℝ`, `ProbabilityTheory.multivariateGaussian`,
`TauCeti.Probability.multivariateGaussianPDFReal`, `Matrix.IsHermitian.eigenvaluesInc`,
`InformationTheory.klDiv`, `InformationTheory.jeffreysDiv`, `TauCeti.geometricMean`,
`TauCeti.gaussianInterpolationCovariance`, and `PaperLib.Analysis.Matrix.Loewner.PowerConcavity`).

Empirical Monte Carlo sampling experiments and numerical convergence plots reported in the paper
(such as the 5,000 random sampling trials summarized in Figures 4b, 6a–b, 8a–b, S2a–b, and S3) are
observational benchmark simulations rather than mathematical theorems and lie outside the scope of
deductive formalization.

Five compiled mathematical formula discrepancies found during formalization—along with their
repaired theorems and compiling genuine-carrier counterexamples—are documented in
[Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers.arxiv_2306_01278.*`, imported via `Papers.arxiv_2306_01278`)

| Module | Paper Scope | Key Formalized Results |
| :--- | :--- | :--- |
| [FisherMetric.lean](Papers/arxiv_2306_01278/FisherMetric.lean) | Section 2.1 | Gaussian log-density, directional score `mvnScore`, Fisher covariance (`mvnFisherInner`, `mvnFisherNormSq`) via Bartlett & fourth-moment identities, whitened Frobenius form, Cauchy–Schwarz |
| [AffineTransform.lean](Papers/arxiv_2306_01278/AffineTransform.lean) | Sections 2.1–2.3.1, Supp. S.1 | Affine parameter/tangent action, Fisher invariance, `P = S₀^{1/2} R` origin reduction, canonical target repair `mvnCanonicalCoord_mvnOriginTarget`, S.1 counterexample |
| [GeodesicEquations.lean](Papers/arxiv_2306_01278/GeodesicEquations.lean) | Section 2.2 | Second-order (`IsMVNGeodesic`) and first-order origin (`IsOriginFirstOrderGeodesic`) geodesic ODEs, equivalence, affine/time equivariance, constant Fisher speed |
| [EriksenExponential.lean](Papers/arxiv_2306_01278/EriksenExponential.lean) | Section 2.2 | Eriksen `(2d+1)×(2d+1)` matrix exponential `mvnEriksenExp`, positive definiteness, `mvnOriginGeodesic`, `mvnGeodesicFrom`, `G = (B² + 2 x xᵀ)^{1/2}`, `mvnMatrixCosh`/`Sinh`, pseudoinverse absorption |
| [OriginGeodesics.lean](Papers/arxiv_2306_01278/OriginGeodesics.lean) | Section 2.2 | Closed-form hyperbolic `δ(t)`/`Δ(t)`, half-angle Gram factorization, Schur identity `E₂₂ = 1 + ⟪δ, Δ⁻¹ δ⟫`, ODE verification, Fisher–Rao distance `mvnOriginGeodesicDist` and arc-length integral |
| [ScalarGeodesics.lean](Papers/arxiv_2306_01278/ScalarGeodesics.lean) | Section 2.3, Table 1, Supp. S.1 | Affine boundary-value reduction, initial-velocity pushforward, Poincaré / axis-aligned scalar hyperbolic identities, rank-one orthogonal-complement decoupling |
| [SpecialCases.lean](Papers/arxiv_2306_01278/SpecialCases.lean) | Section 2.3, Tables 1–2, Supp. S.1 | Univariate, equal-mean, equal-variance, axis-aligned, and eigenspace-aligned straight-line geodesics & Fisher–Rao distances, plus Table 2 Row 4 & Supp. S.1 sign counterexamples |
| [CommonPaths.lean](Papers/arxiv_2306_01278/CommonPaths.lean) | Section 3.1 | Annealing path (reverse-KL optimality), moment-averaged paths (forward-KL optimality & `(1/4)` coefficient counterexample), 2-Wasserstein path (`gaussianInterpolationCovariance` & Fréchet barycenter) |
| [EigenvalueBounds.lean](Papers/arxiv_2306_01278/EigenvalueBounds.lean) | Sections 2.3.1 & 3.1 | General Loewner bound `Σ(1)^t ≤ Σ(t)` & sorted eigenvalue bounds `λ_i(Σ₁)^t ≤ λ_i(Σ(t))`, `Fin 2` variance-inflation witness, non-geodesicity of annealing/moment/Wasserstein paths |
| [ProjectionPath.lean](Papers/arxiv_2306_01278/ProjectionPath.lean) | Section 3.2, Supp. S.3 | Calvo–Oller SPD embedding, ambient geodesic `P^t`, manifold departure witness, Schur-complement projection path, and initial-velocity approximation |
| [VelocityApproximations.lean](Papers/arxiv_2306_01278/VelocityApproximations.lean) | Section 3.2, Supp. S.2 | Small-`x` Taylor approximation & Sherman–Morrison–Woodbury identity, component-wise eigenvector approximation, axis-aligned exactness, and printed `γ_j` counterexample |
| [ParallelTransport.lean](Papers/arxiv_2306_01278/ParallelTransport.lean) | Section 4.1, Alg. S5 | Parallel transport ODEs, Fisher inner-product conservation, auto-parallelism of geodesics, Fréchet Jacobi field sensitivity, and optimal Fisher-projection stepsize |
| [Shooting.lean](Papers/arxiv_2306_01278/Shooting.lean) | Sections 4.1–4.2, Algs. S1, S4 | Origin-whitened residual pushforward, Euclidean residual, guarded damped shooting step, exact geodesic fixed point, and active non-solution step witness |
| [SymmetrizedKL.lean](Papers/arxiv_2306_01278/SymmetrizedKL.lean) | Sections 2.2 & 4.1, Alg. S4 | Symmetrized KL divergence `mvnSymKL` = `(1/2) jeffreysDiv`, faithfulness, affine invariance, and local `(1/2) ds²` quadratic Fisher limit |
| [PathRefinement.lean](Papers/arxiv_2306_01278/PathRefinement.lean) | Section 4.3, Algs. S2–S3 | Uniform path refinement, two-step midpoint sub-curves, initial velocity recovery, and adaptive dyadic point/velocity culling |

### Supporting Reusable Library Module

- `PaperLib.Analysis.Matrix.Loewner.PowerConcavity` ([PaperLib/Analysis/Matrix/Loewner/PowerConcavity.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/Loewner/PowerConcavity.lean)):
  Loewner–Bendat–Sherman `[0, 1]` operator power concavity, Hansen's operator Jensen inequalities for isometries, Weyl eigenvalue monotonicity, and sharp `Fin 2` counterexamples outside `[0, 1]`, proved under standard Lean axioms.

## Formalization Notes

This document records the compiled mathematical statement discrepancies identified while formalizing
`MVNgeodesics.tex` (`arXiv:2306.01278v1`), together with the
repaired statements and compiling genuine-carrier counterexamples proved in Lean 4 under standard
Lean axioms.

### Statement Discrepancies

1. **Table 2, Row 4 — Axis-aligned Fisher–Rao distance uses `D_{kk}` instead of `Δ_t = D_{kk}⁻¹`**
   - **Compiled location**: `MVNgeodesics.tex`, Table 2, line 312
     (`arXiv:2306.01278v1`).
   - **Discrepancy**: Table 2 Row 4 writes the axis-aligned Fisher–Rao distance as
     $\sqrt{\frac{1}{2}\operatorname{arcosh}^2\!\left(1 + \frac{(\delta_t^2 - 2 D_{kk}^2 + 2 D_{kk})^2 + 8\delta_t^2 D_{kk}^2}{8 D_{kk}^3}\right) + \frac{1}{2}\sum_{j \neq k} (\log D_{jj})^2}$,
     substituting the target variance $D_{kk}$ in place of the precision $\Delta_t = 1 / D_{kk}$
     used in Table 1 (line 296) and the univariate row (Table 2 Row 1, line 308).
   - **Repaired statement**: Replacing $D_{kk}$ by $\Delta_t = D_{kk}^{-1}$ inside `Real.arcosh`
     yields the exact geodesic distance `mvnOriginGeodesicDist_mvnAxisAlignedVelocity` in
     [SpecialCases.lean](Papers/arxiv_2306_01278/SpecialCases.lean).
   - **Counterexample**: `exists_counterexample_table2_row4_axisAlignedDist` in
     [SpecialCases.lean](Papers/arxiv_2306_01278/SpecialCases.lean) constructs `d = ![2, 1]`, `k = 0`, `δ_t = 1` on
     `Fin 2`, where the printed expression evaluates to $\sqrt{\frac{1}{2}\operatorname{arcosh}^2(105/64)}$
     whereas the actual geodesic distance is $\sqrt{\frac{1}{2}\operatorname{arcosh}^2(21/4)}$.

2. **Section 3.1, `\eqref{moment_path}` — Extra `1/4` factor in the moment-averaged covariance path**
   - **Compiled location**: `MVNgeodesics.tex`, Section 3.1, `\label{moment_path}` (line 366) and
     line 385 (`arXiv:2306.01278v1`).
   - **Discrepancy**: Line 366 prints the moment-averaged covariance trajectory as
     $\Sigma(t) = (1 - t)\Sigma_0 + t\Sigma_1 + \frac{1}{4} t(1 - t)(\mu_1 - \mu_0)(\mu_1 - \mu_0)^T$,
     while line 385 (citing Grosse et al., 2013) asserts that the moment-averaged path is
     forward-KL optimal ($\arg\min_{(\mu,\Sigma)} (1-t) D_{\mathrm{KL}}(p_0 \| q) + t D_{\mathrm{KL}}(p_1 \| q)$).
     The exact second moment of the $(1 - t, t)$ Gaussian mixture carries coefficient $t(1 - t)$
     (equaling $\frac{1}{4}$ only at the midpoint $t = \frac{1}{2}$, whereas $\frac{1}{4} t(1 - t)$
     gives $\frac{1}{16}$ at $t = \frac{1}{2}$).
   - **Repaired statement**: `mvnForwardKLMomentPath` (with coefficient `t * (1 - t)`) uniquely
     minimizes the `(1 - t, t)` forward-KL objective among all positive-definite MVNs
     (`forwardKL_mvnForwardKLMomentPath_le` and `forwardKL_eq_mvnForwardKLMomentPath_iff` in
     [CommonPaths.lean](Papers/arxiv_2306_01278/CommonPaths.lean)).
   - **Counterexample**: `exists_counterexample_paperMomentPath_forwardKL` in
     [CommonPaths.lean](Papers/arxiv_2306_01278/CommonPaths.lean) proves on `Fin 2` with `μ₀ = 0`, `μ₁ = (2, 0)`,
     `S₀ = Matrix.equicorr (Fin 2) (1/2)`, and `S₁ = Matrix.equicorr (Fin 2) (-1/2)` that at
     `t = 1/2`, `mvnForwardKLMomentPath` achieves strictly smaller `(1 - t, t)` forward-KL
     divergence than `mvnPaperMomentPath`.

3. **Section 3.2, `\eqref{MVNgeodesics_approx}` — Missing square in component-wise `γ_j`**
   - **Compiled location**: `MVNgeodesics.tex`, Section 3.2, display under `\label{MVNgeodesics_approx}`,
     line 449 (`arXiv:2306.01278v1`).
   - **Discrepancy**: Line 449 prints
     $\gamma_j = \sqrt{\alpha_j^2 + 8 (\mathbf{v}_j^T \boldsymbol{\delta}_t) \lambda_j^2}$,
     omitting the square on $(\mathbf{v}_j^T \boldsymbol{\delta}_t)$ that appears in Table 1
     (line 296) and Supplement S.1 (line 724). Without this square, the component-wise
     approximation fails to be exact even for diagonal axis-aligned targets with
     $\mathbf{v}_j^T \boldsymbol{\delta}_t > 0$ (and loses sign symmetry in $\mathbf{v}_j$).
   - **Repaired statement**: Squaring $(\mathbf{v}_j^T \boldsymbol{\delta}_t)$ in
     `mvnEigenBasisApproxVelocity` restores `±v_j` sign-flip invariance and exact recovery of every
     axis-aligned geodesic (`mvnOriginGeodesic_mvnEigenBasisApproxVelocity_diagonal` in
     [VelocityApproximations.lean](Papers/arxiv_2306_01278/VelocityApproximations.lean)).
   - **Counterexample**: `exists_counterexample_paperEigenApprox` in
     [VelocityApproximations.lean](Papers/arxiv_2306_01278/VelocityApproximations.lean) evaluates the printed formula
     `mvnPaperEigenBasisApproxVelocity` on `Fin 2` with `S_t = I`, standard basis `v`, `λ = (1, 1)`,
     and `μ_t = (2, 0)` (all radicals and `arcosh` arguments strictly positive), proving that the
     printed velocity misses `(μ_t, I)` whereas the repaired formula reaches `(μ_t, I)` exactly.

4. **Supplementary Section S.1 — Uninverted covariance in canonical target `(δ_t, Δ_t)`**
   - **Compiled location**: `MVNgeodesics.tex`, Supplementary Section S.1, line 646
     (`arXiv:2306.01278v1`).
   - **Discrepancy**: Line 646 writes
     $\delta_t = R^T \Sigma_0^{-1/2} \Sigma_1^{-1} (\mu_1 - \mu_0)$ and
     $\Delta_t = R^T \Sigma_0^{-1/2} \Sigma_1 \Sigma_0^{-1/2} R$. Since
     $(\mu_t, \Sigma_t) = (R^T \Sigma_0^{-1/2}(\mu_1 - \mu_0), R^T \Sigma_0^{-1/2}\Sigma_1\Sigma_0^{-1/2} R)$
     in `\eqref{affine_target}` and canonical coordinates are $(\delta_t, \Delta_t) = (\Sigma_t^{-1}\mu_t, \Sigma_t^{-1})$,
     the exact expressions invert $\Sigma_t$ to give
     $\delta_t = R^T \Sigma_0^{1/2} \Sigma_1^{-1} (\mu_1 - \mu_0)$ and
     $\Delta_t = R^T \Sigma_0^{1/2} \Sigma_1^{-1} \Sigma_0^{1/2} R$.
   - **Repaired statement**: `mvnCanonicalCoord_mvnOriginTarget` in
     [AffineTransform.lean](Papers/arxiv_2306_01278/AffineTransform.lean).
   - **Counterexample**: `exists_counterexample_supp_origin_canonical_target` in
     [AffineTransform.lean](Papers/arxiv_2306_01278/AffineTransform.lean) exhibits `Fin 2` positive-definite covariances
     `S₀ = 4 • I`, `S₁ = 2 • I`, `μ₀ = 0`, `μ₁ = (1, 1)`, `R = I` where both components of the
     printed formula differ from `mvnCanonicalCoord (mvnOriginTarget μ₀ S₀ R μ₁ S₁)`.

5. **Supplementary Section S.1 — Minus sign on off-axis `log D_{jj}` terms in `B`**
   - **Compiled location**: `MVNgeodesics.tex`, Supplementary Section S.1, line 762
     (`arXiv:2306.01278v1`).
   - **Discrepancy**: Line 762 writes
     $\mathbf{B} = \frac{\alpha}{\gamma} G \mathbf{e}_k \mathbf{e}_k^T - \sum_{j \neq k} \log D_{jj}\, \mathbf{e}_j \mathbf{e}_j^T$
     with a minus sign before the off-axis sum, contradicting line 751 ($B = \log \Sigma_t$) and
     Table 1 Row 4 (line 294, $\bigl(\frac{\alpha}{\gamma} g I - \log D\bigr) e_k e_k^T + \log D$).
     Because $\Delta_{jj}(1) = \exp(-B_{jj})$ when $\delta_j = 0$, the minus sign yields
     $\Sigma_{jj}(1) = D_{jj}^{-1}$ instead of $D_{jj}$.
   - **Repaired statement**: `mvnAxisAlignedVelocity` and `mvnOriginGeodesic_mvnAxisAlignedVelocity_one`
     in [SpecialCases.lean](Papers/arxiv_2306_01278/SpecialCases.lean) use `+ ∑_{j ≠ k} log D_{jj} e_j e_jᵀ`.
   - **Counterexample**: `exists_counterexample_supp_axisAligned_sign` in
     [SpecialCases.lean](Papers/arxiv_2306_01278/SpecialCases.lean) exhibits `d = ![1, 2]`, `k = 0`, `δ_t = 0` on `Fin 2`,
     where the printed formula produces terminal covariance `diag(1, 1/2)` rather than `diag(1, 2)`.

### Minor Typographical and Notational Notes

- **Supp. S.2, line 786 (`MVNgeodesics.tex`)**: Prints $\bx \approx (\bI - \bDelta)^{-1} - \log(\bDelta_t)\bdelta_t$,
  where missing parentheses/subscript format the multiplicative factor $(-\log \bDelta_t)$ like a
  subtraction; `mvnTaylorApproxVelocity_fst_eq_canonical` in
  [VelocityApproximations.lean](Papers/arxiv_2306_01278/VelocityApproximations.lean) formalizes the product
  $(\bI - \bDelta_t)^{-1} (\log \bSigma_t) \bdelta_t = (\bI - (\bI - \bSigma_t)^{-1}) (\log \bSigma_t) \bSigma_t^{-1}\bmu_t$
  matching `\eqref{taylor_approximation}` (line 436) and line 791.
- **Alg. S1, line 851 (`MVNgeodesics.tex`)**: Writes $\bp_t$ for the target point $\btheta_t$.
- **Alg. S3, line 911 (`MVNgeodesics.tex`)**: Writes $N \gets 2^{m+1}$ for the $(2^m + 1)$-point
  dyadic grid described in Section 4.3 (line 591) and halved by $N \gets (N - 1)/2 + 1$ on line 933.
- **Alg. S5, line 1006 (`MVNgeodesics.tex`)**: Writes $\bp_{\bmu}^T$ inside `parallelRHS` for
  $\bg_{\bmu}^T = \bmu(t)^T$.
