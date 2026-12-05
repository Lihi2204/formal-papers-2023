# Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations

Lean 4 formalization of Shun-ichi Amari and Takeru Matsuda, *Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations* (`arXiv:2307.12508v3`).

## Formalization Notes

Source manuscript: Shun-ichi Amari and Takeru Matsuda, *Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations*, `arXiv:2307.12508v3` (`IGWS_v3.tex`).

### 1. Off-Diagonal Scale Tangent and Sylvester Right-Hand Side Symmetry in Theorem 1

- **Location**: `IGWS_v3.tex`, Section 5 (`IGWS_v3.tex:574`), Theorem 1 (`\label{theorem_moment}`, lines 624--629 and proof lines 653--676).
- **Statement in manuscript**: Restricting $\Lambda \in \mathrm{Sym}^+(d)$ to symmetric positive-definite matrices (`IGWS_v3.tex:574`), Theorem 1 differentiates along $\partial / \partial \Lambda_{ij}$ using the rank-one matrix $\bm{e}_i \bm{e}_j^\top$ and defines $L = \Lambda \bm{e}_i \bm{e}_j^\top + \bm{e}_i \bm{e}_j^\top \Lambda$ (lines 628, 658, 667), solving the Sylvester equation $\Lambda^2 A + A \Lambda^2 = -L$ and applying Lemma 1 and Lemma 2 (`\label{lem:sylvester}`, which assumes a symmetric right-hand side) to $\frac{1}{2} \bm{x}^\top A \bm{x}$.
- **Mathematical correction**: For $i \neq j$, the rank-one matrix $\bm{e}_i \bm{e}_j^\top$ is not symmetric, so differentiation along $\bm{e}_i \bm{e}_j^\top$ leaves the manifold $\mathrm{Sym}^+(d)$ and $L = \Lambda \bm{e}_i \bm{e}_j^\top + \bm{e}_i \bm{e}_j^\top \Lambda$ is not symmetric in general (when $\Lambda$ does not commute with $\bm{e}_i \bm{e}_j^\top$), making the Sylvester solution $A$ non-symmetric as well. Differentiating along the symmetric coordinate tangent $E_{ij}^{\mathrm{sym}} := \frac{1}{2}(\bm{e}_i \bm{e}_j^\top + \bm{e}_j \bm{e}_i^\top)$ on $\mathrm{Sym}^+(d)$ (which coincides with $\bm{e}_i \bm{e}_i^\top$ on the diagonal $i = j$) replaces $L$ by its symmetric part
  $$L_{\mathrm{sym}} = \Lambda E_{ij}^{\mathrm{sym}} + E_{ij}^{\mathrm{sym}} \Lambda = \frac{1}{2}(L + L^\top),$$
  ensuring $A$ is symmetric and the Poisson score equation holds for every $(i, j)$.
- **Counterexample and Lean 4 formalization**: For $d = 2$, $\Lambda = \operatorname{diag}(2, 1) \in \mathrm{Sym}^+(2)$, and $(i, j) = (0, 1)$, the rank-one matrix $E_{01} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ is non-symmetric, $L = \Lambda E_{01} + E_{01} \Lambda = \begin{pmatrix} 0 & 3 \\ 0 & 0 \end{pmatrix}$ is non-symmetric, and the unique Sylvester solution $A = \begin{pmatrix} 0 & -3/5 \\ 0 & 0 \end{pmatrix}$ of $\Lambda^2 A + A \Lambda^2 = -L$ is non-symmetric. This counterexample and the symmetrized score theorem are formalized in `Papers/arxiv_2307_12508/EllipticalModel.lean` as `Papers.arxiv_2307_12508.ellipticalLambdaScore_asymmetric_counterexample`, `Papers.arxiv_2307_12508.ellipticalLambdaScoreMatrix`, `Papers.arxiv_2307_12508.ellipticalLambdaScore`, and `Papers.arxiv_2307_12508.wassersteinScore_elliptical_lambda`.

### 2. Matrix Transpose Order in the Wasserstein--Cramér--Rao Inequality (`\eqref{eq:WCR}` and Appendix A)

- **Location**: `IGWS_v3.tex`, Section 6, Equation `\eqref{eq:WCR}` (lines 820--826), and Appendix A (lines 1240--1246).
- **Statement in manuscript**: With the Jacobian matrix defined at line 825 as
  $$J := \frac{\partial}{\partial \theta} \mathbb{E}_\theta[\hat{\bm{\theta}}] = \left(\frac{\partial}{\partial \theta_b} \mathbb{E}_\theta[\hat{\theta}_a]\right)_{ab},$$
  Equation `\eqref{eq:WCR}` (line 821) writes
  $$\operatorname{Var}_\theta^{\mathrm{W}}(\hat{\bm{\theta}}) \succeq J^\top G_{\mathrm{W}}(\theta)^{-1} J,$$
  while Appendix A (lines 1241 and 1245) sets $\bm{b} = G_{\mathrm{W}}(\theta)^{-1} J \bm{a}$ and writes $\bm{a}^\top J G_{\mathrm{W}}(\theta)^{-1} J \bm{a} \le \bm{a}^\top \operatorname{Var}_\theta^{\mathrm{W}}(\hat{\bm{\theta}}) \bm{a}$.
- **Mathematical correction**: By the definition $J_{ab} = \partial_{\theta_b} \mathbb{E}_\theta[\hat{\theta}_a]$ (line 825) and Appendix A's own intermediate identity `\eqref{App1}` (line 1226),
  $$\sum_{i,j} a_i b_j \frac{\partial}{\partial \theta_j} \mathbb{E}_\theta[\hat{\theta}_i] = \bm{a}^\top J \bm{b} = (J^\top \bm{a})^\top \bm{b}.$$
  Setting $\bm{b} = G_{\mathrm{W}}(\theta)^{-1} J^\top \bm{a}$ yields $\bm{a}^\top J \bm{b} = \bm{b}^\top G_{\mathrm{W}}(\theta) \bm{b} = \bm{a}^\top J G_{\mathrm{W}}(\theta)^{-1} J^\top \bm{a}$, so the Cauchy--Schwarz bound `\eqref{CS2}` implies
  $$\operatorname{Var}_\theta^{\mathrm{W}}(\hat{\bm{\theta}}) \succeq J G_{\mathrm{W}}(\theta)^{-1} J^\top$$
  (with the transpose on the right factor rather than the left factor, matching the standard Fisher Cramér--Rao inequality for non-symmetric Jacobians $J$).
- **Counterexample and Lean 4 formalization**: For $d = m = 2$, the standard Gaussian location family $p(\bm{x}; \bm{\theta}) = (2\pi)^{-1} \exp(-\|\bm{x} - \bm{\theta}\|^2/2)$ (where $G_{\mathrm{W}}(\bm{\theta}) = I_2$), and the linear estimator $\hat{\bm{\theta}}(x_1, x_2) = (x_2, 0)$, one has $\mathbb{E}_{\bm{\theta}}[\hat{\bm{\theta}}] = (\theta_2, 0)$, so
  $$J = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}, \qquad \operatorname{Var}_{\bm{\theta}}^{\mathrm{W}}(\hat{\bm{\theta}}) = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}.$$
  Here $J G_{\mathrm{W}}(\bm{\theta})^{-1} J^\top = \operatorname{diag}(1, 0) = \operatorname{Var}_{\bm{\theta}}^{\mathrm{W}}(\hat{\bm{\theta}})$, whereas $J^\top G_{\mathrm{W}}(\bm{\theta})^{-1} J = \operatorname{diag}(0, 1)$, so $\operatorname{Var}_{\bm{\theta}}^{\mathrm{W}}(\hat{\bm{\theta}}) - J^\top G_{\mathrm{W}}(\bm{\theta})^{-1} J = \operatorname{diag}(1, -1)$ is not positive semidefinite. This counterexample and the corrected inequality are formalized in `Papers/arxiv_2307_12508/RobustnessAndWCR.lean` as `Papers.arxiv_2307_12508.wassersteinCramerRao_printed_transpose_counterexample` and `Papers.arxiv_2307_12508.wassersteinCramerRao_posSemidef`.

## Source & Attribution

- **Title**: *Information Geometry of Wasserstein Statistics on Shapes and Affine Deformations*
- **Author(s)**: Shun-ichi Amari, Takeru Matsuda
- **Copyright**: Copyright © 2023 Shun-ichi Amari, Takeru Matsuda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.12508 (`arXiv:2307.12508v3`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and proofs in `IGWS_v3.tex` (`arXiv:2307.12508v3`) are formalized in Lean 4 inside `namespace Papers.arxiv_2307_12508` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sections 1--3 (`Defs.lean`, `AffineDeformation.lean`)**: Standard shapes (`IsStandardShape`), spherically symmetric waveforms (`IsSphericallySymmetric`), affine deformations (`affineDeformDensity`), coordinate-transformation invariance of Amari's `α`-divergence (`alphaDiv_pushforward_diffeo`) and Kullback--Leibler divergence (`klDivDensity_pushforward_diffeo`), Fisher score and Fisher--Rao metric (`fisherScore_eq_div`, `integral_mul_fisherScore_eq_zero`, `fisherMetric_symm`, `fisherMetric_posSemidef`), and the continuity/Poisson equation and Wasserstein information metric (`weightedDiv_eq_add_laplacianVec`, `isWassersteinScore_iff_continuity`, `wassersteinMetric_symm`, `wassersteinMetric_posSemidef`, `wassersteinMetric_eq_neg_weightedDiv`).
- **Section 4 (`AffineDeformation.lean`)**: Mean and covariance transformation under affine deformations (`integral_affineDeformDensity`, `isProbabilityDensity_affineDeformDensity`, `firstMoment_affineDeformDensity`, `secondCenteredMoment_affineDeformDensity`) and the orthogonal decomposition of shape and location under the `L²`-Wasserstein divergence (`wassersteinDiv_translate_add`, `wassersteinDiv_withDensity_translate_add`).
- **Section 5 (`EllipticalModel.lean`, `## Formalization Notes`)**: Gradient and Euclidean Laplacian of symmetric quadratic forms (Lemma 1: `gradient_quadForm`, `laplacianVec_quadForm`), existence, uniqueness, symmetry, and trace identity for the positive-definite Sylvester equation (Lemma 2: `existsUnique_sylvester_posDef`, `sylvesterPosDefSol_spec`, `sylvesterPosDefSol_isSymm`, `sylvesterPosDefSol_trace`), quadratic Wasserstein scores for elliptically symmetric deformation models (Theorem 1: `wassersteinScore_elliptical_mu`, `wassersteinScore_elliptical_lambda`, `wassersteinScore_elliptical_lambda_of_sq`, plus the `2 × 2` off-diagonal symmetrization witness `ellipticalLambdaScore_asymmetric_counterexample`), shape-invariance of the Wasserstein moment estimator (Corollary 1: `wassersteinEstimator_elliptical_eq_moment`), coincidence with the Gaussian maximum-likelihood estimator (Theorem 2: `gaussian_mle_eq_wassersteinEstimator`), `L²`-orthogonality between the elliptical family `M_f` and the standard shape manifold `F_S` at `(0, I)` in the Wasserstein metric (Theorem 3: `ellipticalModel_orthogonal_standardShapes_at_origin`), and order-statistic moment invariance for the 1D location-scale minimum-Wasserstein estimator (`oneDim_minWasserstein_loc_eq_sampleMean`).
- **Section 6 & Appendix A (`RobustnessAndWCR.lean`, `## Formalization Notes`)**: First- and second-order additive isotropic noise expansions (`tendsto_noisy_mean_sub_div_sq`, `tendsto_noisy_prod_sub_div_sq`), the leading `O(σ²)` noise-sensitivity characterization of the Wasserstein covariance and its Laplacian-covariance correction (Theorem 4: `wassersteinCov_eq_noise_sensitivity`, `wassersteinCov_eq_noise_sensitivity_of_const_laplacian`), and the Cauchy--Schwarz proof of the Wasserstein--Cramér--Rao inequality (`integral_inner_sq_le_of_quad_nonneg`, `wassersteinCramerRao_quadForm`, `wassersteinCramerRao_posSemidef`) together with an explicit counterexample (`wassersteinCramerRao_printed_transpose_counterexample`) for the transposed matrix product printed in `\eqref{eq:WCR}`.

## Module Map

| File | Paper Section | Key Declarations (`Papers.arxiv_2307_12508`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2307_12508.lean` | Root export | Re-exports all modules of `Papers.arxiv_2307_12508` |
| `Papers/arxiv_2307_12508/Defs.lean` | Sections 1--6 | `IsStandardShape`, `IsSphericallySymmetric`, `affineDeformDensity`, `alphaDiv`, `klDivDensity`, `wassersteinDiv`, `fisherScore`, `fisherMetric`, `IsWassersteinScore`, `wassersteinMetric`, `wassersteinCov`, `sampleMean`, `sampleCovMatrix`, `isStandardShape_standardGaussianPDF` |
| `Papers/arxiv_2307_12508/AffineDeformation.lean` | Sections 2--4 | `alphaDiv_pushforward_diffeo`, `klDivDensity_pushforward_diffeo`, `integral_mul_fisherScore_eq_zero`, `isWassersteinScore_iff_continuity`, `wassersteinMetric_eq_neg_weightedDiv`, `firstMoment_affineDeformDensity`, `secondCenteredMoment_affineDeformDensity`, `wassersteinDiv_translate_add` |
| `Papers/arxiv_2307_12508/EllipticalModel.lean` | Section 5 | `gradient_quadForm`, `laplacianVec_quadForm`, `existsUnique_sylvester_posDef`, `sylvesterPosDefSol_trace`, `wassersteinScore_elliptical_mu`, `wassersteinScore_elliptical_lambda`, `wassersteinEstimator_elliptical_eq_moment`, `gaussian_mle_eq_wassersteinEstimator`, `ellipticalModel_orthogonal_standardShapes_at_origin`, `oneDim_minWasserstein_loc_eq_sampleMean`, `ellipticalLambdaScore_asymmetric_counterexample` |
| `Papers/arxiv_2307_12508/RobustnessAndWCR.lean` | Section 6, Appendix A | `tendsto_noisy_mean_sub_div_sq`, `tendsto_noisy_prod_sub_div_sq`, `wassersteinCov_eq_noise_sensitivity`, `wassersteinCov_eq_noise_sensitivity_of_const_laplacian`, `wassersteinCramerRao_quadForm`, `wassersteinCramerRao_posSemidef`, `wassersteinCramerRao_printed_transpose_counterexample` |
| `## Formalization Notes` | Formalization Notes | Mathematical corrections and counterexamples for `arXiv:2307.12508v3` |
