# Data-driven Discovery of Invariant Measures (`arXiv:2308.15318v2`)

Lean 4 formalization of Jason J. Bramburger and Giovanni Fantuzzi, *Data-driven Discovery of Invariant Measures* (`arXiv:2308.15318v2`, *Proceedings of the Royal Society A*, 2024).

## Formalization Notes

### 1. Logistic Map Equation in Section 6.1 (Equation (6.1))

- **Location**: Section 6.1 ("The Logistic Map"), Equation (6.1) (`arXiv:2308.15318v2`, `00-content.tex`, line 521).
- **Compiled statement**: Equation (6.1) displays the scalar logistic map on $X = [-1, 1]$ as
  $$x_{n+1} = 2x_n - 1,$$
  and subsequently states that its invariant physical measure on $[-1, 1]$ has the arcsine density $\rho_*(x) = \frac{1}{\pi\sqrt{1 - x^2}}$ with first moment $y_1 = 0$, that $x = -0.5$ is a fixed point, and that $x \approx -0.93969, 0.17365, 0.76604$ form a period-3 orbit.
- **Note**: The linear map $f_{\mathrm{lit}}(x) = 2x - 1$ lacks the square on $x_n$:
  1. It does not map $[-1, 1]$ into $[-1, 1]$, since $f_{\mathrm{lit}}(-1) = -3 \notin [-1, 1]$.
  2. $x = -1/2$ is not a fixed point, since $f_{\mathrm{lit}}(-1/2) = -2 \neq -1/2$.
  3. It does not preserve the arcsine density $\rho_*(x) = (\pi\sqrt{1 - x^2})^{-1}$ on $[-1, 1]$, since $\int_{-1}^1 (2x - 1)\rho_*(x)\,\mathrm{d}x = -1 \neq 0 = \int_{-1}^1 x\rho_*(x)\,\mathrm{d}x$.
- **Counterexamples and formal repair**: Verified in `Papers/arxiv_2308_15318/Examples.lean`:
  - Disproofs for `literalLogisticMap x = 2 * x - 1`: `literalLogisticMap_neg_one`, `literalLogisticMap_not_mapsTo_Icc`, `literalLogisticMap_neg_half_ne`, `integral_literalLogisticMap_mul_arcsineDensity`, and `literalLogisticMap_not_preserve_arcsine_first_moment`.
  - Adjusted formulation `logisticMap x = 2 * x ^ 2 - 1` (the quadratic Chebyshev logistic map on $[-1, 1]$): `logisticMap_mapsTo_Icc`, `logisticMap_fixed_neg_half`, `logisticMap_fixed_one`, `logisticMap_iterate_three_p3_0` (exact period-3 orbit $\{\cos(2\pi/9), \cos(4\pi/9), \cos(8\pi/9)\}$), `integral_arcsineDensity`, `integral_mul_arcsineDensity`, `hasDerivAt_arcsineCDF`, and `arcsine_density_invariant_logisticMap`.

### 2. Finite-Order Compactness and Strict-Feasibility Hypotheses in Proposition 4.1 and Theorem 4.3

- **Location**: Section 4.2 (Proposition 4.1) and Section 4.3 (Theorem 4.3) (`arXiv:2308.15318v2`).
- **Context**: The proof of Theorem 4.3 asserts that for every $k$ and every $\ell \geq dk$, the moment LMI set $\{y \in \mathbb{R}^{\ell_x} : y_0 = 1,\ M(\sigma_j y) \succeq 0\ \forall j = 0, \dots, J\}$ is compact directly from Assumption 2.2. At a fixed finite truncation order $\ell$, however, compactness can fail when $\ell$ is odd (leaving degree-$\ell$ moments unconstrained by the even-degree diagonal entries of $M(y)$) or when the Archimedean certificate for $R^2 - |x|^2$ only appears at polynomial degree strictly greater than $\ell$. In addition, strict positive definiteness of all localizing moment matrices $M(\sigma_j \bar{y}) \succ 0$ requires each defining polynomial $\sigma_j$ to be nonzero.
- **Formalized hypotheses** (`Papers/arxiv_2308_15318/DataConvergence.lean`):
  - `ae_eventually_exists_measureSDPDataStrictlyFeasible` (Proposition 4.1) and `ae_tendsto_subseq_isMeasureSDPDataOptimal` (Theorem 4.3) include the non-degeneracy hypothesis `hσ : ∀ j : Fin J, S.sigma j ≠ 0`.
  - `isCompact_momentLmiSet` and `ae_tendsto_subseq_isMeasureSDPDataOptimal` (Theorem 4.3) include `hl_even : Even l` and `hball : ∃ j₀ : Fin J, S.sigma j₀ = (S.R : MvPolynomial (Fin n) ℝ) ^ 2 - ∑ i : Fin n, X i ^ 2` (making explicit the ball inequality $R^2 - |x|^2 \geq 0$ noted in the remark following Assumption 2.2), under which compactness of `momentLmiSet S l` and almost-sure subsequence convergence are proved rigorously.

### 3. Nonzero Multi-Index Convention and Reduced Constraint Matrix in Assumption 4.1(1) and Proposition 4.1

- **Location**: Section 4.1 (Assumption 4.1(1)) and Section 4.2 (proof of Proposition 4.1) (`arXiv:2308.15318v2`).
- **Context**: Assumption 4.1(1) states that for every integer $p$ and multi-indices $\alpha_1, \dots, \alpha_p \in \mathbb{N}_0^n$, the polynomials $[f(x)]^{\alpha_1} - x^{\alpha_1}, \dots, [f(x)]^{\alpha_p} - x^{\alpha_p}$ and $1$ are linearly independent; for $\alpha = 0$, however, $[f(x)]^0 - x^0 = 0$, which is linearly dependent with $1$. Likewise, in the proof of Proposition 4.1, appending the normalization row $e^\top$ beneath $A_{k\ell}$ to form $B = \begin{bmatrix} A_{k\ell} \\ e^\top \end{bmatrix}$ retains the identically zero $\alpha = 0$ row of $A_{k\ell}$, preventing $B$ from having full row rank.
- **Formalized convention** (`Papers/arxiv_2308_15318/EDMDConvergence.lean`):
  - `PolyMapIndependentIncrements` excludes $\alpha = 0$, capturing the intended linear independence of $\{[f(x)]^\alpha - x^\alpha : \alpha \neq 0\}$ together with $1$.
  - `reducedExtendedInvarianceMatrix` (and its data-driven counterpart `reducedApproxLieMatrix`) replaces the identically zero $\alpha = 0$ row with the normalization row $e^\top$ (with right-hand side `reducedConstraintRhs k` equal to $1$ at $\alpha = 0$ and $0$ elsewhere), yielding an equivalent linear constraint system whose $k_x \times \ell_x$ matrix has full row rank (`rank_reducedExtendedInvarianceMatrix`).

## Source & Attribution

- **Title**: *Data-driven Discovery of Invariant Measures*
- **Author(s)**: Jason J. Bramburger, Giovanni Fantuzzi
- **Copyright**: Copyright © 2024 Jason J. Bramburger, Giovanni Fantuzzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15318 (`arXiv:2308.15318v2`); DOI: https://doi.org/10.1098/rspa.2023.0627; *Proceedings of the Royal Society A*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, theorems, and example verifications in `Papers.arxiv_2308_15318` are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Analytical results**: Sections 2–5 and the analytical properties of the examples in Section 6 (invariant probability measures, Koopman and Perron–Frobenius operators, convexity and extreme points = ergodic measures, physical measures and Birkhoff polynomial averages, moment characterization of invariance, `MeasureLP`, `MeasureSDP`, `MeasureSDPExtended`, signed measure recovery and weak-star convergence, rectangular EDMD matrices, exact recovery on unisolvent polynomial snapshots, Theorem 2.1, Theorem 4.1, Theorem 4.2, Proposition 4.1, Theorem 4.3, the Section 4.4 counterexample without strict feasibility, continuous-time ODE / stochastic-map / SDE Lie derivatives, and the analytical results for the logistic map, stochastic double-well Fokker–Planck PDE, and Rössler Poincaré return-map periodic orbits) are formalized in full.
- **Numerical experiments**: The MATLAB/YALMIP/MOSEK numerical tables and empirical figures in Section 6 (Tables 1–3 and Figures 2–10) are computational benchmarks rather than mathematical theorems and are outside the theorem scope.
- **Note**: Equation (6.1) in Section 6.1 prints the logistic map as $x_{n+1} = 2x_n - 1$ instead of $x_{n+1} = 2x_n^2 - 1$; see [Formalization Notes](#formalization-notes) and `Papers/arxiv_2308_15318/Examples.lean`.

## Module Map

- `Papers/arxiv_2308_15318.lean` — Root module re-exporting all submodules under `Papers.arxiv_2308_15318`.
- `Papers/arxiv_2308_15318/InvariantDynamics.lean` — Section 2.1 and Section 5: invariant probability measures (`IsInvariantProbMeasure`), Koopman (`koopmanOp`) and Perron–Frobenius (`perronFrobeniusOp`) operators, convexity (`convex_invariantProbMeasureSet`) and extreme-point ergodicity (`ergodic_iff_mem_extremePoints`), physical measures (`IsPhysicalMeasure`, `birkhoffPolyAverage_tendsto_of_isPhysicalMeasure`, `convexOn_physicalMomentCost`), and continuous-time ODE, discrete-time stochastic, and Itô SDE Lie derivatives (`odeLieDerivative`, `stochasticMapLieDerivative`, `sdeLieDerivative`, `finiteStepApproxLieMatrix`).
- `Papers/arxiv_2308_15318/MomentSDP.lean` — Section 2.2 and Section 3: polynomial maps (`PolyMapData`), Archimedean basic semialgebraic sets (`SemialgebraicArchimedeanData`, `isCompact_domain`), moment characterization of invariance (`isInvariant_iff_momentInvarianceSystem`), infinite-dimensional `MeasureLP` and finite-order relaxations `MeasureSDP` and `MeasureSDPExtended`, relaxation soundness (`MeasureLPFeasible.truncation_feasible`), and signed measure recovery with weak-star convergence (`recoveredDensityPoly`, `recoveredSignedMeasure`, `tendsto_integral_recoveredDensityPoly`).
- `Papers/arxiv_2308_15318/EDMDMatrices.lean` — Section 3 and Section 4.4 exact recovery: full-row-rank Moore–Penrose pseudoinverse formula `B.pinv = Bᵀ * (B * Bᵀ)⁻¹` and sequential continuity (`eventually_rank_eq_and_tendsto_pinv`), EDMD snapshot matrices `P` and `Q`, approximate Koopman and Lie operators (`approxKoopmanMatrix`, `approxLieMatrix`, `approxLieOp`), `MeasureSDPData`, and exact recovery `L_{kℓ} = A_{kℓ}` on unisolvent polynomial samples (`approxLieMatrix_eq_extendedInvarianceMatrix_of_rank_eq`).
- `Papers/arxiv_2308_15318/SDPConvergence.lean` — Theorem 2.1 (Korda, Henrion, and Mezić, 2021, Theorem 2) and Theorem 4.1: uniform moment bounds from Archimedean certificates (`exists_archimedean_degree_bound`), compactness and optimizer attainment for `MeasureSDP` and `MeasureSDPExtended`, Riesz–Markov representation of moment limits (`measure_of_moment_limits`), and subsequence and unique-optimizer convergence (`tendsto_subseq_measureSDPExtended_optimal`, `tendsto_subseq_measureSDP_optimal`, `tendsto_measureSDPExtended_optimal_of_unique`, `tendsto_measureSDP_optimal_of_unique`).
- `Papers/arxiv_2308_15318/EDMDConvergence.lean` — Section 4.1: Assumptions 4.1–4.3 (`HasNonAlgebraicSupport`, `PolyMapIndependentIncrements`), positive definiteness of moment and localizing moment matrices (`posDef_momentMatrix_measureRieszFunctional`, `posDef_localizingMomentMatrix_measureMoment`), full row rank of the reduced constraint matrix (`rank_reducedExtendedInvarianceMatrix`), strong-law convergence of EDMD Gram matrices (`ae_tendsto_edmdGramMatrixP`, `ae_tendsto_edmdCrossMatrixQP`), and Theorem 4.2 (`ae_tendsto_approxLieOp_and_l2_orthogonality`).
- `Papers/arxiv_2308_15318/DataConvergence.lean` — Sections 4.2–4.4: almost-sure strict feasibility (`ae_eventually_exists_measureSDPDataStrictlyFeasible`, Proposition 4.1), compactness of the Archimedean moment LMI set (`isCompact_momentLmiSet`), infinite-data convergence of `MeasureSDPData` optimizers to `MeasureSDPExtended` optimizers (`ae_tendsto_subseq_isMeasureSDPDataOptimal`, Theorem 4.3), and the Section 4.4 counterexample without strict feasibility (`failureMomentRegion_exact_optimal`, `failureMomentRegion_perturbed_optimal`).
- `Papers/arxiv_2308_15318/Examples.lean` — Section 6: joint non-vacuity witness (`logisticDiracMeasure_measureLPFeasible`), logistic map formalization note verification and adjusted formulation (`2x^2 - 1`), arcsine invariant density and CDF (`integral_arcsineDensity`, `hasDerivAt_arcsineCDF`, `arcsine_density_invariant_logisticMap`), period-3 orbit (`logisticMap_iterate_three_p3_0`), Remark 6.1 non-extremality of convex combinations (`logisticMap_dirac_midpoint_invariant_not_extreme`), stochastic double-well stationary Fokker–Planck PDE (`doubleWell_stationary_fokker_planck`), symmetries, and peaks, and Rössler Poincaré return-map periodic-orbit correspondence (`poincare_periodic_orbit_correspondence`).
