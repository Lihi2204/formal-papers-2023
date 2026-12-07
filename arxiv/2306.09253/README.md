# MinMax Networks (`arXiv:2306.09253v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Winfried Lohmiller, Philipp Gassert, and Jean-Jacques Slotine,
*MinMax Networks* (`arXiv:2306.09253v1`). All results in this formalization are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See
[Formalization Notes](#formalization-notes) for statement clarifications, sign/indexing conventions,
and explicit counterexamples characterizing where unconstrained or unweighted formulations require
KKT projection, metric-orthogonal updates, tangent-subspace contraction, or normalized step sizes.

## Source & Attribution

- **Title**: *MinMax Networks*
- **Author(s)**: Winfried Lohmiller, Philipp Gassert, Jean-Jacques Slotine
- **Copyright**: Copyright © 2023 Winfried Lohmiller, Philipp Gassert, Jean-Jacques Slotine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.09253 (`arXiv:2306.09253v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Structure

All declarations live inside `namespace Papers.arxiv_2306_09253` on canonical
`EuclideanSpace ℝ`, `Matrix`, `TauCeti.IsConvexPolyhedron`, and
`Optimization.NonlinearProgram.IsKKTPoint` carriers:

1. **`Papers.arxiv_2306_09253.Defs`** (Sections 1 & 3):
   - MinMax network architecture (`NeuronKind`, `basicNeuronEval`, `neuronEval`, `networkEval`,
     `networkEval_split_min_max`) and weighted quadratic error cost (`quadraticCost`).
   - Active basic-neuron selectors (`IsActiveBasicIndex`, `exists_activeBasicIndex`),
     edge-staying linear inequality conditions (`EdgeStayFeasible`,
     `edgeStayFeasible_iff_isActiveBasicIndex`), and sparse activation vectors (`activationVec`,
     `sum_inner_activationVec_eq_networkEval`).
   - Stacked Hilbert parameter space (`ParamIdx`, `paramPack`, `paramUnpack`,
     `activationParamVec`), edge-constraint normals (`EdgeConstraintIdx`,
     `edgeConstraintNormal`), unconstrained and fixed-piece gradient steps
     (`unconstrainedGradStep`, `fixedPieceUnconstrainedStep`), parameter-space contraction
     operator and matrix (`paramContractionOp`, `paramContractionMatrix`,
     `toEuclideanLin_paramContractionMatrix`), and measurement Gram matrix
     (`measurementGramMatrix`).

2. **`Papers.arxiv_2306_09253.ConstrainedStep`** (Section 2, Definitions 1–2):
   - Linear inequality constraints (`linearConstraintVal`, `IsFeasibleState`, `feasibleSet`,
     `isClosed_feasibleSet`, `convex_feasibleSet`, `isConvexPolyhedron_feasibleSet`) and active
     constraint index sets (`activeConstraints`, Definition 1).
   - Constrained projection transitions (`IsConstrainedStep`, variational characterization
     `isConstrainedStep_eq_convexProj_variational`, firm non-expansiveness
     `isConstrainedStep_norm_sub_le`, existence `exists_isConstrainedStep`, and KKT bridge
     `isConstrainedStep_to_isKKTPoint`).
   - LP-optimal Lagrange multipliers (`IsAdmissibleMultiplier`, Definition 2), single-constraint and orthogonal-normal bridges, and
     non-orthogonal counterexamples (`def1_def2_inconsistent_nonorthogonal`,
     `def1_def2_contraction_fails_nonorthogonal`).

3. **`Papers.arxiv_2306_09253.TangentContraction`** (Section 2, Eq. `\label{eq:constvirtMdiff}` & Eq. `\label{eg:genJacdis}`):
   - Active tangent subspace (`activeTangentSubspace`), orthonormal tangent basis
     (`IsTangentBasis`, `exists_isTangentBasis`), virtual-displacement tangent projection
     (`virtual_displacement_mem_activeTangentSubspace`, `exists_reduced_virtual_displacement`),
     and differential metric contraction bounds (`IsTangentMetricUpperContracting`,
     `IsTangentMetricContracting`, `isTangentMetricContracting_iff_matrix_basis`, Loewner
     positive-semidefinite matrix characterization `isTangentMetricContracting_iff_posSemidef`).
   - Virtual displacement bounds (`virtual_displacement_metric_upper_bound`,
     `virtual_displacement_metric_two_sided`), piecewise-$C^1$ path-integral contraction
     (`path_integral_contraction`, `piecewise_path_constrained_contraction`), and Riemannian
     path-integral geodesic distance equality (`metric_path_integral_ge_norm`,
     `metric_geodesic_distance_eq_norm`).

4. **`Papers.arxiv_2306_09253.ConstrainedContraction`** (Section 2, Theorem 1):
   - Metric-orthogonal updates (`IsMetricConstrainedStep`), tangent-subspace Lipschitz bound on
     the feasible polyhedron (`norm_sub_le_of_tangent_upper_contracting`), global exponential
     trajectory contraction (`discrete_constrained_contraction_metric`,
     `discrete_constrained_contraction_metric_of_step_rates`, `discrete_constrained_contraction`,
     Theorem 1), and two-sided unconstrained tangent rates
     (`discrete_unconstrained_metric_lower_bound`).

5. **`Papers.arxiv_2306_09253.ContractionCounterexamples`** (Section 2, Theorem 1 boundary cases):
   - Counterexamples characterizing non-isotropic metrics under Euclidean updates
     (`nonisotropic_metric_euclidean_step_expansion_counterexample`), state-dependent metrics
     under discrete jumps (`state_dependent_metric_constrained_expansion_counterexample`), and
     active-constraint lower-bound collapse
     (`discrete_constrained_lower_bound_fails_under_active_constraint`).

6. **`Papers.arxiv_2306_09253.MinMaxSpectral`** (Section 3, differential & spectral duality):
   - Fréchet derivatives of `fixedPieceCost` and strictly active `quadraticCost`
     (`hasFDerivAt_fixedPieceCost`, `hasFDerivAt_quadraticCost_of_strictActive`), and measurement
     estimation dynamics (`measurement_error_unconstrained_step`,
     `weighted_measurement_error_unconstrained_step`).
   - Edge-constraint KKT equivalence (`isFeasibleState_edgeConstraintNormal_iff`,
     `minmaxConstrainedStep_to_isKKTPoint`), exact feature-map / Gram-matrix operator duality
     (`featureMap`, `paramContractionOp_eq_one_sub_adjoint_comp`,
     `measurementGramMatrix_eq_comp_adjoint`), intertwining identities
     (`paramContractionOp_comp_featureMap_adjoint`, `featureMap_comp_paramContractionOp`),
     operator-norm bridges (`paramContractionOp_opNorm_le_gram_of_injective`,
     `gram_opNorm_le_paramContractionOp_of_adjoint_injective`,
     `paramContractionOp_opNorm_eq_gram_of_card_eq`), and rank-nullity unit-eigenvalue theorems
     (`paramContractionOp_exists_eigenvalue_one_of_card_lt`,
     `measurementGramMatrix_exists_eigenvalue_one_of_card_lt`).
   - Positive semidefiniteness (`measurementGramMatrix_posSemidef`), Cauchy–Schwarz quadratic
     form bound (`measurementGramMatrix_quad_le`), and symmetric quadratic operator-norm bridge
     (`opNorm_le_of_symmetric_quad_le`).

7. **`Papers.arxiv_2306_09253.MinMaxSpectralConvergence`** (Section 3, step-size & measurement-space convergence):
   - Sharp step-size operator norm bounds (`paramContractionOp_opNorm_le_one_of_stepSize`,
     `measurementGramMatrix_opNorm_le_one_of_stepSize`), subspace and projected strict contraction
     (`paramContractionOp_strict_contraction_of_gram_lower`,
     `starProjection_paramContractionOp_strict_contraction_of_gram_lower`), and unconstrained
     measurement-space exponential convergence and two-sided rate
     (`minmax_measurement_error_convergence`, `minmax_measurement_error_two_sided_rate`).

8. **`Papers.arxiv_2306_09253.SpectralCounterexamples`** (Section 3, spectral obstructions):
   - Counterexamples showing active edge constraints violate measurement-space upper and lower
     rates (`measurement_space_rate_fails_under_active_constraint`,
     `measurement_space_lower_rate_fails_under_active_constraint`), unused basic neurons yield
     unit eigenvalue (`paramContractionOp_inactive_eigenvalue_one`), and multiple smooth global
     minima exist across distinct active pieces (`minmax_multiple_equilibria_across_pieces`).

9. **`Papers.arxiv_2306_09253.MinMaxNetwork`** (Section 3, constrained MinMax dynamics & topology rules):
   - Constrained MinMax parameter updates (`IsConstrainedMinMaxStep`,
     `isConstrainedMinMaxStep_implies_edgeStayFeasible`,
     `isConstrainedMinMaxStep_eq_unconstrainedGradStep_of_feasible`) and global exponential
     parameter contraction for fixed, switching, and tangent-subspace trajectories
     (`minmax_constrained_learning_contraction`,
     `minmax_constrained_learning_contraction_switching`,
     `minmax_constrained_learning_contraction_of_tangent`).
   - Basic-neuron duplication and neuron/basic-neuron pruning and initialization invariances
     (`neuronEval_snoc_duplicate`, `neuronEval_snoc_inactive`, `networkEval_snoc_zero_neuron`).

10. **`Papers.arxiv_2306_09253.MinMaxConvergence`** (Section 3, Theorem 2 equilibrium & convergence):
    - Existence, uniqueness, and variational optimality of constrained equilibria under
      tangent-subspace and global contraction (`exists_unique_constrained_minmax_equilibrium_of_tangent`,
      `exists_unique_constrained_minmax_equilibrium`, `quadraticCost_le_of_constrained_equilibrium`,
      `quadraticCost_sub_equilibrium_le_of_tangent`, `quadraticCost_sub_equilibrium_le`), Theorem 2 global exponential convergence in tangent, operator-norm, and Gram
      regimes (`minmax_constrained_learning_convergence_of_tangent`,
      `minmax_constrained_learning_convergence`, `minmax_constrained_learning_convergence_of_gram`,
      `minmax_measurement_error_convergence_of_constrained_unconstrained`,
      `minmax_unconstrained_learning_two_sided_rate`), and step-size corollaries
      (`minmax_constrained_learning_nonexpansive_of_stepSize`,
      `minmax_constrained_learning_of_stepSize`).

11. **`Papers.arxiv_2306_09253.MinMaxNetworkCounterexamples`** (Section 3, Theorem 2 boundary cases):
    - Active-constraint boundary counterexamples
      (`minmax_constrained_equilibrium_nonzero_fderiv_counterexample`,
      `minmax_constrained_lower_bound_fails_under_active_constraint`) and a concrete witness
      (`minmax_tangent_equilibrium_beyond_global_opNorm_witness`) showing tangent-subspace
      convergence when `1 ≤ ‖paramContractionOp‖` globally.

12. **`Papers.arxiv_2306_09253.Examples`** (Examples 1.1, 3.1, 3.2, 3.3, 3.4 & step-size remark):
    - Exact algebraic and `networkEval` realizations of the 2D unit pyramid
      (`unitPyramid_eq_depth2_relu`, `unitPyramid_eq_minmax_corrected`,
      `unitPyramid_networkEval_eq`, Example 1.1), convex vs. concave edge learning
      (`edgeLearning_convex_and_concave_side`, Example 3.1), 1D polygon
      (`polygon1DMinMax_eq_target`, `polygon1DMinMax_vertices`, `polygon1D_networkEval_eq`,
      Example 3.2), 2D 2-neuron architecture (`example3_3_2D_architecture`, Example 3.3), and 8D
      $\ell^\infty$ norm (`linfty8D_eq_minmax`, `linfty8D_networkEval_eq`, Example 3.4), together
      with sign and step-size counterexamples (`unitPyramid_printed_signs_ne_at_zero`,
      `unitPyramid_printed_signs_networkEval_eq_two`, `stepSize_without_sqrtM_counterexample`).

13. **`Papers.arxiv_2306_09253.ContractionWitnesses`** (Non-vacuity witnesses):
    - Joint active-constraint and two-sided metric witnesses invoking Theorems 1 and 2
      (`contraction_theorems_joint_witness`, `euclidean_and_two_sided_metric_witness`,
      `minmax_learning_joint_witness`).

14. **`Papers.arxiv_2306_09253.SpectralWitnesses`** (Spectral & switching witnesses):
    - Joint non-vacuity witnesses for tangent-subspace projection, step-size bounds, concave-side
      measurement convergence, switching schedules, and two-sided rates
      (`minmax_tangent_and_stepsize_witness`,
      `minmax_measurement_error_convergence_concave_witness`,
      `minmax_switching_and_twosided_witness`).

## Formalization Notes

All references below are to `MinMaxNetworks.tex`
(`arXiv:2306.09253v1`).

1. **Definition 2 LP Multipliers vs. KKT Convex Projection (`ConstrainedStep.lean`)**:
   - **Location**: `MinMaxNetworks.tex`, Definition 1 (`\label{def:equalconstraintdis}`,
     lines 296–302), Definition 2 (`\label{def:activeconstraintdis}`, lines 312–320), and
     Theorem 1 (`\label{th:theoremFdis}`, lines 359–378).
   - **Mathematical detail**: Definition 2 selects $\lambda_l \le 0$ ($l \in \mathcal{A}$) by
     maximizing $\sum_{l \in \mathcal{A}} \lambda_l$ subject to feasibility. When $|\mathcal{A}| = 1$
     (`isConstrainedStep_implies_isAdmissibleMultiplier_of_single`,
     `isAdmissibleMultiplier_implies_isConstrainedStep_of_single`) or when the active constraint
     normals are pairwise orthogonal (`isAdmissibleMultiplier_of_orthogonal_isConstrainedStep`), this
     LP coincides with the Euclidean convex projection / KKT step (`IsConstrainedStep`,
     `isConstrainedStep_to_isKKTPoint`). For general non-orthogonal active normals,
     `def1_def2_inconsistent_nonorthogonal` proves that the active-set fixed point
     $\mathcal{A} = \mathrm{activeConstraints}$ with LP-optimal multipliers can fail to exist even
     when a unique constrained projection step exists, and `def1_def2_contraction_fails_nonorthogonal`
     proves that LP-optimal multipliers can expand distances and violate Theorem 1's contraction
     rate. Formalizing `IsConstrainedStep` via Euclidean / ${\bf M}$-orthogonal KKT projection
     preserves uniqueness, existence, and global exponential contraction unconditionally.

2. **Metric-Orthogonal Updates, State-Dependent Metrics, and Lower Bounds in Theorem 1 (`TangentContraction.lean`, `ConstrainedContraction.lean`, `ContractionCounterexamples.lean`)**:
   - **Location**: `MinMaxNetworks.tex`, Theorem 1 (`\label{th:theoremFdis}`, lines 350, 364, 370–378).
   - **Mathematical detail**:
     - For a non-isotropic positive-definite metric ${\bf M}^{i+1} \succ 0$
       (${\bf M}^{i+1} \ne c {\bf I}$), `nonisotropic_metric_euclidean_step_expansion_counterexample`
       shows that Euclidean constrained steps (`IsConstrainedStep`, adding $\sum \lambda_l {\bf g}_l$)
       can strictly expand the ${\bf M}$-distance, whereas metric-orthogonal updates
       (`IsMetricConstrainedStep`, adding $\sum \lambda_l ({\bf M}^{i+1})^{-1} {\bf g}_l$) satisfy
       global ${\bf M}$-contraction (`discrete_constrained_contraction_metric`,
       `discrete_constrained_contraction_metric_of_step_rates`).
     - Although Theorem 1 states a state-dependent metric ${\bf M}({\bf x}^i, i)$ and geodesic path
       length, in discrete time a single finite constrained jump outside the feasible set can
       strictly expand geodesic distance under a spatially varying metric even when the
       unconstrained map is globally contractive (`state_dependent_metric_constrained_expansion_counterexample`
       for $M(x) = (1 + 99/(1 + x_2^2)) I_2$). Theorem 1 is therefore formalized for arbitrary
       time-varying spatially constant metrics ${\bf M}^i \succ 0$ (where
       `metric_path_integral_ge_norm` and `metric_geodesic_distance_eq_norm` prove that the
       path-integral distance equals the ${\bf M}^i$-norm).
     - The lower rate $\sigma_{\min}$ holds along constraint-free / unconstrained tangent segments
       (`discrete_unconstrained_metric_lower_bound`), whereas active constraints can collapse
       distinct trajectories to distance $0$ in a single step
       (`discrete_constrained_lower_bound_fails_under_active_constraint`).
     - In Eq. (`\label{eg:genJacdis}`, line 372), the rectangular tangent basis matrix
       ${\bf G}_\parallel$ appears with transposed placement
       ${\bf G}_\parallel^T {\bf M}^i {\bf G}_\parallel^T$ on the outer bounds and
       ${\bf G}_\parallel \frac{\partial {\bf f}}{\partial {\bf x}^i}^T {\bf M}^{i+1} \frac{\partial {\bf f}}{\partial {\bf x}^i} {\bf G}_\parallel^T$
       in the middle; `IsTangentMetricContracting`, `isTangentMetricContracting_iff_matrix_basis`,
       and `isTangentMetricContracting_iff_posSemidef` formalize the dimensionally matching quadratic
       forms ${\bf G}_\parallel^T {\bf M}^i {\bf G}_\parallel$ and
       ${\bf G}_\parallel^T {\bf J}^T {\bf M}^{i+1} {\bf J} {\bf G}_\parallel$.

3. **Parameter-Space vs. Measurement-Space Contraction, Equilibrium Stationarity, and Lower Bounds in Theorem 2 (`MinMaxSpectral.lean`, `MinMaxSpectralConvergence.lean`, `SpectralCounterexamples.lean`, `MinMaxNetwork.lean`, `MinMaxConvergence.lean`, `MinMaxNetworkCounterexamples.lean`)**:
   - **Location**: `MinMaxNetworks.tex`, Section 3, Theorem 2
     (`\label{th:1Dv2dis}`, lines 435–485).
   - **Mathematical detail**:
     - Theorem 2 states that constrained learning converges globally exponentially to
       $\frac{\partial V}{\partial \hat{\bf W}_j} = {\bf 0}$ and that this point is unique when
       $\sigma_{\max} < 1$. When edge constraints are active at the boundary of the feasible cone,
       the unique constrained equilibrium `WStar`
       (`exists_unique_constrained_minmax_equilibrium_of_tangent`,
       `exists_unique_constrained_minmax_equilibrium`) is a KKT / variational minimum
       (`fixedPieceCost_le_of_constrained_equilibrium`) whose unconstrained gradient need not vanish
       (`minmax_constrained_equilibrium_nonzero_fderiv_counterexample` exhibits a realizable
       $N = 1$ system with augmented inputs $(1, x'_m)$ and target $y(x') = -|x'|$ having
       `‖paramContractionOp‖ ≤ 7 / 8 < 1`, unique constrained equilibrium
       `WStar = fun _ _ ↦ !₂[-3 / 2, 0]`, and
       `fderiv fixedPieceCost (paramPack WStar) ≠ 0`).
     - In parameter space (`eq:Oii`), constrained MinMax updates contract globally at rate
       $\sigma_{\max}$ (`minmax_constrained_learning_contraction`,
       `minmax_constrained_learning_contraction_of_tangent`,
       `minmax_constrained_learning_convergence_of_tangent`,
       `minmax_constrained_learning_convergence`) and excess cost $V(\hat{\bf W}^k) - V(\hat{\bf W}^*)$
       decays exponentially (`quadraticCost_sub_equilibrium_le_of_tangent`,
       `quadraticCost_sub_equilibrium_le`), even when edge constraints activate ($\lambda_l < 0$) or
       when `1 ≤ ‖paramContractionOp‖` globally outside `activeTangentSubspace`
       (`minmax_tangent_equilibrium_beyond_global_opNorm_witness`). Along constraint-free
       active-piece-preserving trajectories, the two-sided $\sigma_{\min}$/$\sigma_{\max}$ rate holds
       (`minmax_unconstrained_learning_two_sided_rate`), whereas active edge constraints can merge
       distinct trajectories and violate the $\sigma_{\min}$ lower bound
       (`minmax_constrained_lower_bound_fails_under_active_constraint`).
     - Between parameter space (`eq:Oii`, $I - \Phi^* \Phi$) and measurement space (`eq:ii1al`,
       $I - \Phi \Phi^*$), `paramContractionOp_opNorm_eq_gram_of_card_eq`,
       `paramContractionOp_opNorm_le_gram_of_injective`, and
       `gram_opNorm_le_paramContractionOp_of_adjoint_injective` establish exact norm equality/bounds
       when the active feature map `featureMap` has full rank (`minmax_constrained_learning_convergence_of_gram`),
       while `paramContractionOp_exists_eigenvalue_one_of_card_lt`,
       `measurementGramMatrix_exists_eigenvalue_one_of_card_lt`, and
       `paramContractionOp_inactive_eigenvalue_one` show why underdetermined parameter spaces
       ($M < \mathrm{card}(\mathrm{ParamIdx})$ or unused basic neurons) always have eigenvalue $1$
       in parameter space even when measurement-space errors contract
       (`minmax_measurement_error_convergence`).
     - In measurement space (`eq:ii1al`), `minmax_measurement_error_convergence`,
       `minmax_measurement_error_two_sided_rate`, and
       `minmax_measurement_error_convergence_of_constrained_unconstrained` prove the upper and
       two-sided singular-value rates of ${\bf I} - {\bf K}$ when unconstrained steps remain
       edge-feasible (such as on the concave side), whereas active edge constraints ($\lambda_l < 0$)
       can violate both the upper bound (`measurement_space_rate_fails_under_active_constraint`) and
       the lower bound (`measurement_space_lower_rate_fails_under_active_constraint`). Moreover,
       `minmax_multiple_equilibria_across_pieces` exhibits distinct smooth global minima across
       different active-piece assignments $k^*$, complementing uniqueness within each fixed-piece
       edge-feasible polyhedron.

4. **Measurement-Count Factor in the Sufficient Step-Size Remark (`MinMaxSpectral.lean`, `MinMaxSpectralConvergence.lean`, `Examples.lean`)**:
   - **Location**: `MinMaxNetworks.tex`, Section 3, line 486 (immediately
     following Theorem 2).
   - **Mathematical detail**: The remark states that $0 < \alpha_m \le \frac{1}{J |{\bf x}_m^i|}$
     guarantees contraction in ${\bf I}_{nm} - \sum_{j=1}^J \alpha_n {\bf A}_j^T({\bf x}_n^i) {\bf A}_j({\bf x}_m^i) \alpha_m$
     (`eq:ii1al`). When $M > J$, this per-measurement bound does not control the spectral norm of
     the $M \times M$ Gram matrix ${\bf K}$ (`stepSize_without_sqrtM_counterexample`: for
     $J = 1, M = 3, N = 1$ with distinct augmented inputs ${\bf x}_0 = (1, 0)$,
     ${\bf x}_1 = (1, 3/4)$, ${\bf x}_2 = (1, -3/4)$ and $\alpha = (1, 4/5, 4/5)$ satisfying
     $0 < \alpha_m = \frac{1}{J \|{\bf x}_m\|}$, we have
     $\|{\bf I} - {\bf K}\|_{\mathrm{op}} \ge 32 / 25 > 1$). `measurementGramMatrix_quad_le`,
     `measurementGramMatrix_opNorm_le_one_of_stepSize`, and
     `paramContractionOp_opNorm_le_one_of_stepSize` prove that $0 \le \alpha_m$ and
     $\alpha_m \|{\bf x}_m\| \le \frac{1}{\sqrt{M J}}$ (more generally
     $J \sum_{m=1}^M \alpha_m^2 \|{\bf x}_m\|^2 \le 1$) guarantees $0 \preceq {\bf K} \preceq {\bf I}$,
     $\|{\bf I} - {\bf K}\|_{\mathrm{op}} \le 1$, and $\|P\|_{\mathrm{op}} \le 1$.

5. **Sign and Indexing Conventions in Examples (`Examples.lean`, `Defs.lean`)**:
   - **Location**: `MinMaxNetworks.tex`, Example 1.1 (`\label{ex:20}`, lines 268–271),
     Eqs. (`eq:minmax`) and (`eq:hatyx`) (lines 227, 447), input augmentation (lines 389, 441), and
     Example 3.3 (`\label{ex:fff}`, line 580).
   - **Mathematical detail**:
     - In Example 1.1 (`\label{ex:20}`, lines 268–271), the printed basic neurons $\hat{z}_{12}, \dots, \hat{z}_{15}$
       of $\hat{y}_{1\max}$ have $+1$ intercepts matching $\hat{z}_{21}, \dots, \hat{z}_{24}$ of
       $\hat{y}_{2\min}$, which yields constant sum $2$ (`unitPyramid_printed_signs_ne_at_zero`,
       `unitPyramid_printed_signs_networkEval_eq_two`); consistent with Figure 1(c)
       (`figures_minmax/y1max.eps`), using $-1$ intercepts yields exact equality with the unit
       pyramid (`unitPyramid_eq_minmax_corrected`, `unitPyramid_networkEval_eq`).
     - In Eqs. (`eq:minmax`) and (`eq:hatyx`), the second summation starts at $j = J_{\min}$ rather
       than $j = J_{\min} + 1$ (`networkEval_split_min_max` sums over `Fin J` tagged by `NeuronKind`).
     - Line 389 writes the augmented input vector as $({\bf x}'^T, 1)^T$ whereas line 441 writes
       $(1, {\bf x}'^T)^T$; `Defs.lean` parameterizes weights over arbitrary `EuclideanSpace ℝ (Fin (N + 1))`,
       and `Examples.lean` places the constant bias coordinate in slot `0` matching line 441.
     - In Example 3.3 (`\label{ex:fff}`, line 580), the second neuron is written $\hat{y}_{2\max}$ in
       text while Figure 4(f) (`figures_minmax/y2min_ex_new.eps`) correctly labels it convex neuron
       $\hat{y}_{2\min}$ (`example3_3_2D_architecture`), and throughout the text "convex"/"concave"
       labels follow the epigraph/hypograph convention opposite to the $\min$/$\max$ operator names.
