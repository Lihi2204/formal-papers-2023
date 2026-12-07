# Error Bounds in Nonlinear Model Predictive Control with Linear Differential Inclusions of Parametric-Varying Embeddings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2310.01049v1` (*Error Bounds in Nonlinear Model Predictive Control
with Linear Differential Inclusions of Parametric-Varying Embeddings* by Dimitrios S. Karachalios,
Maryam Nezami, Georg Schildbach, and Hossameldin S. Abbas).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified while formalizing
**Dimitrios S. Karachalios, Maryam Nezami, Georg Schildbach, and Hossameldin S. Abbas**, *"Error
Bounds in Nonlinear Model Predictive Control with Linear Differential Inclusions of
Parametric-Varying Embeddings"* (`arXiv:2310.01049v1`, submitted 2023-10-02,
`main.tex`). Each entry cites the exact compiled source location in
`arXiv:2310.01049v1`, explains the mathematical discrepancy, points to a machine-checked
counterexample satisfying all standing assumptions of the paper, and describes the repaired
statement proved in Lean.

---

### 1. Intermediate Point in the Multivariable Mean Value Theorem and Error Propagation

- **Source location (`arXiv:2310.01049v1`)**:
  - Section 2, Theorem 2.1 (`main.tex`, lines 218–225);
  - Section 3.2, error propagation derivation and Eq. (17) (`main.tex`, lines 282–293).
- **Note**:
  Theorem 2.1 states that for any multivariable function
  $g : \mathbb{R}^n \to \mathbb{R}^m$ defined over a nonsingleton segment $[x_1, x_2] \subset
  \mathbb{R}^n$ that is continuous on $[x_1, x_2]$ and differentiable on $(x_1, x_2)$, there exists
  a single intermediate point $\xi \in (x_1, x_2)$ such that
  \[
    g(x_2) = g(x_1) + \nabla g(\xi)(x_2 - x_1).
  \]
  In Section 3.2, Eq. (17), this identity is applied to the $n_x$-dimensional
  nonlinear LPV operator $g(x) = \sigma(x)x : \mathbb{R}^{n_x} \to \mathbb{R}^{n_x}$ to obtain a
  single point $\xi_{i|k} \in (x_{i+1|k-1}, x_{i|k})$ satisfying
  $g(x_{i|k}) = g(x_{i+1|k-1}) + \nabla g(\xi_{i|k})(x_{i|k} - x_{i+1|k-1})$.

  While a single intermediate point exists when $m = 1$ (`scalar_mean_value_theorem`) or
  $n = m = 1$ (`mvt_fin_one`), for $n, m \ge 2$ each output coordinate $g_r$ admits its own
  intermediate point $\xi_r \in (x_1, x_2)$ by the one-dimensional mean value theorem, and no single
  point $\xi \in (x_1, x_2)$ need simultaneously satisfy all $m$ row equations—even for smooth
  polynomial LPV operators.
- **Lean counterexamples**:
  1. `Papers.arxiv_2310_01049.exists_not_single_xi_mvt_fin_two` and
     `Papers.arxiv_2310_01049.exists_smooth_not_single_xi_mvt_fin_two` in
     `Papers/arxiv_2310_01049/LpvMpc.lean` exhibit the smooth map
     $g(x) = (x_1^3,\, x_1^2 x_2)^\top$ on $x_1 = (0, 1)^\top \neq x_2 = (1, 2)^\top$ (continuous
     and differentiable everywhere on $\mathbb{R}^2$), showing that no single
     $\xi \in \mathrm{openSegment}\,\mathbb{R}\,x_1\,x_2$ satisfies
     $g(x_2) = g(x_1) + \nabla g(\xi)(x_2 - x_1)$.
  2. `Papers.arxiv_2310_01049.exists_not_single_xi_error_propagation` in
     `Papers/arxiv_2310_01049/ErrorTubes.lean` realizes this same map as an exact 2-state LPV
     operator $g(x) = \sigma(x)x$ ($n_x = 2$, $n_u = 1$, $n_p = 1$, $A_{c0} = 0$, $A_{c1} = I_2$,
     $\rho(x) = x_1^2$, $x_{\mathrm{prev}} = (0, 1)^\top \neq x = (1, 2)^\top$,
     $\hat{x} = (0, 0)^\top$, $\hat{p} = \rho(x_{\mathrm{prev}}) = 0$), proving that no single
     $\xi \in \mathrm{openSegment}\,\mathbb{R}\,x_{\mathrm{prev}}\,x$ satisfies the one-step error
     propagation equation.
- **Amended formulation and validity of the downstream error tubes**:
  - `Papers.arxiv_2310_01049.rowwise_mean_value_theorem` (`LpvMpc.lean`) and
    `Papers.arxiv_2310_01049.error_propagation_rowwise_mvt` (`ErrorTubes.lean`) formalize the
    coordinatewise mean value theorem using `rowwiseJacobian g ξ`, whose $r$-th row is evaluated
    at a row-dependent point $\xi_r \in \mathrm{openSegment}\,\mathbb{R}\,x_{\mathrm{prev}}\,x$.
  - `Papers.arxiv_2310_01049.error_propagation_single_xi_of_row` (`ErrorTubes.lean`) proves that
    whenever all output coordinates of $g(x) = \sigma(x)x$ except a single coordinate $r_0$ vanish
    identically, the rowwise identity reduces to a single intermediate point $\xi = \xi_{r_0}$ (which
    applies directly to the unbalanced disk benchmark in `disk_error_propagation_eq`).
  - Furthermore, because `jacobianPolytope` bounds each Jacobian entry $(r, s)$ uniformly over all
    $z \in \mathrm{openSegment}\,\mathbb{R}\,x_{\mathrm{prev}}\,x$, every rowwise Jacobian matrix
    lies inside the same entrywise matrix box `[Jlo, Jhi]`. Thus
    `rowwiseJacobian_mulVec_mem_jacobianPolytope` and `lpvmpc_state_mem_box_error_tube`
    (`ErrorTubes.lean`) establish the exact polytopic error-tube inclusion of Eq. (18)
    in arbitrary state dimension $n_x$ without any single-$\xi$ assumption.

---

### 2. Omitted Matrix Factor $A_{c1}$ in the Appendix Unbalanced Disk Operator and Jacobian

- **Source location (`arXiv:2310.01049v1`)**:
  - Appendix (`main.tex`, lines 508–536), compared against Appendix Eq. (24) (`main.tex`, lines
    498–507), Appendix Eq. (25) (`main.tex`, lines 539–559), and Section 4 (`main.tex`, lines
    374–392).
- **Note**:
  In Appendix Eq. (24), the closed-loop state matrix of the unbalanced disk
  with $x = [\theta, \omega]^\top$ is decomposed as
  \[
    A_c(\rho(\theta))
    = \underbrace{\begin{bmatrix} 1 & t_s \\ \delta & \eta \end{bmatrix}}_{A_{c0}}
    + \underbrace{\begin{bmatrix} 0 & 0 \\ \gamma & 0 \end{bmatrix}}_{A_{c1}} \sinc(\theta),
  \]
  so the state-dependent matrix in Section 3.1, Eq. (15), is
  $\sigma(x) = \sinc(\theta) A_{c1}$. When writing $g(x) = \sigma(x)x$ explicitly at lines
  511–528, however, the matrix factor $A_{c1}$ is omitted, giving
  \[
    g(x) = \sinc(\theta)\begin{bmatrix} \theta \\ \omega \end{bmatrix}
    = \begin{bmatrix} \sin(\theta) \\ \omega\,\sinc(\theta) \end{bmatrix},
  \]
  and differentiating that expression at lines 530–536 gives
  \[
    J(x) = \nabla g(x) = \begin{bmatrix}
      \cos(\theta) & 0 \\
      \frac{\omega}{\theta}\bigl(\cos(\theta) - \sinc(\theta)\bigr) & \sinc(\theta)
    \end{bmatrix},
  \]
  which has a nonzero $(1, 1)$ entry $\cos(\theta)$ and a $0/0$ quotient $\omega/\theta$ at
  $\theta = 0$, whereas Eq. (25) and Section 4 use
  $G_1(\xi) = \begin{bmatrix} 0 & 0 \\ \gamma\cos(\xi^{(1)}) & 0 \end{bmatrix}$.
- **Lean counterexample**:
  `Papers.arxiv_2310_01049.exists_appendix_g_jacobian_mismatch` in
  `Papers/arxiv_2310_01049/UnbalancedDisk.lean` demonstrates on the paper's benchmark parameters
  `benchmarkDiskParams` (at $x = (1/2, 0)^\top$) that the Appendix expression
  $g_{\mathrm{Appendix}}(x) = (\sin x_0,\, x_1 \sinc x_0)^\top$ differs from
  `nonlinearOp (diskStateLpv benchmarkDiskParams).A (diskStateLpv benchmarkDiskParams).rho x` and
  that its Jacobian matrix differs from `diskG1 benchmarkDiskParams (x 0)`.
- **Formalized statement**:
  Retaining $A_{c1}$ in $\sigma(x) = \sinc(x_0) A_{c1}$ yields
  \[
    g(x) = A_{c1}\sinc(x_0)x = \begin{bmatrix} 0 \\ \gamma \sin(x_0) \end{bmatrix}
  \]
  (`Papers.arxiv_2310_01049.disk_nonlinearOp_eq`), which is differentiable everywhere on
  $\mathbb{R}^2$ without any singularity at $x_0 = 0$
  (`Papers.arxiv_2310_01049.disk_differentiableAt_nonlinearOp`), has exact Jacobian `diskG1 P (x 0)`
  everywhere (`Papers.arxiv_2310_01049.disk_jacobianMatrix_eq`), and yields the exact one-step
  error propagation equation (`Papers.arxiv_2310_01049.disk_error_propagation_eq`) and
  receding-horizon error-tube inclusion (`Papers.arxiv_2310_01049.disk_error_tube_inclusion`)
  matching Eq. (25) and Section 4.

## Source & Attribution

- **Title**: *Error Bounds in Nonlinear Model Predictive Control with Linear Differential Inclusions of Parametric-Varying Embeddings*
- **Author(s)**: Dimitrios S. Karachalios, Maryam Nezami, Georg Schildbach, Hossameldin S. Abbas
- **Copyright**: Copyright © 2023 Dimitrios S. Karachalios, Maryam Nezami, Georg Schildbach, Hossameldin S. Abbas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.01049 (`arXiv:2310.01049v1`, submitted 2023-10-02); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formal definition, dynamical equivalence, quadratic program convexity property, error-dynamics
identity, polytopic linear differential inclusion (LDI) enclosure, receding-horizon error-tube
inclusion theorem, and unbalanced-disk regulator model in the compiled manuscript
(`main.tex`, Sections 2–4 and Appendix) is formalized in **Lean with
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external
megatheorem axioms, and zero unproven conjecture hypotheses:

- **Polytopic LDI enclosures over coordinate hyperrectangles (`PolytopicLdi`)**:
  Closed coordinate boxes $\prod_k [a_k, b_k]$, their $2^d$ Boolean-indexed corners, equality with
  the convex hull of corners, convex-hull enclosure under general coordinatewise affine maps, and
  explicit finite vertex representations for fixed-matrix ($\le 2^n$ vertices) and interval-matrix
  bilinear ($\le 2^{mn + n}$ vertices) matrix-vector products.
- **LPV embeddings, LQR pre-stabilization, LPVMPC quadratic programs, and MVT (`LpvMpc`)**:
  Discrete-time nonlinear state evolutions, exact affine LPV embeddings (`LpvEmbedding` and
  `StateLpvEmbedding`), LQR + MPC feedback splitting $u_k = K x_k + u_k^{\mathrm{MPC}}$, positive
  semidefinite quadratic stage/terminal costs, half-space polytopic state/input constraints,
  convexity of the feasible control set and finite-horizon QP cost, iterative scheduling updates and
  convergence residuals, and multivariable mean value theorems (including both the coordinatewise
  theorem and concrete 2D counterexamples to single-point vector MVT).
- **Error dynamics and recursive Minkowski-sum error tubes (`ErrorTubes`)**:
  Exact decomposition of the prediction error $e_{i|k} = x_{i|k} - \hat{x}_{i|k}$ into nominal
  closed-loop propagation $A_{c0} e_{i|k}$, scheduling mismatch
  $\hat{\sigma}_{i|k}(x_{i+1|k-1} - \hat{x}_{i|k})$, and nonlinear operator increment
  $g(x_{i|k}) - g(x_{i+1|k-1})$; rowwise MVT propagation; single-intermediate-point collapse when
  at most one output coordinate of $g$ is nonzero; polytopic enclosures $\mathbb{V}_{i|k}$ ($\le
  2^{n_x}$ vertices) and $\mathbb{W}_{i|k}$ ($\le 2^{n_x(n_x+1)}$ vertices); recursive Minkowski-sum
  error tubes $\mathbb{E}_{i+1|k} = (A_{c0}\mathbb{E}_{i|k}) \oplus \mathbb{V}_{i|k} \oplus
  \mathbb{W}_{i|k}$ and finite vertex sets; and deterministic state inclusion theorems
  $x_{i|k} \in \hat{x}_{i|k} \oplus \mathbb{E}_{i|k}$.
- **Unbalanced disk regulator benchmark (`UnbalancedDisk`)**:
  All benchmark physical and MPC parameters (Tables I and II of `main.tex`), continuous-time LPV
  matrices and Forward Euler discretization, exact state-dependent LPV embedding with
  $p(\theta) = \sinc(\theta)$, closed-loop affine decomposition $A_{c0} + \sinc(\theta) A_{c1}$,
  global differentiability and exact Jacobian of $g(x) = [0, \gamma \sin(\theta)]^\top$ (with a
  benchmark witness highlighting the omitted $A_{c1}$ factor in the Appendix formula), two-vertex
  polytopes $\mathbb{W}$ and $\mathbb{V}_{i|k}$, full receding-horizon error-tube inclusion, and a
  verified 10-step closed-loop rollout witness on the benchmark system.

Empirical simulation plots and QP execution timings in Figures 1–3 of `main.tex` are numerical
experiments in the source paper (and the figure PDFs are not bundled in the staged TeX source); all
underlying mathematical equations and deterministic error bounds are formalized in full.

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2310.01049v1`) | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Polytopic LDI convex-hull machinery | `Papers.arxiv_2310_01049.PolytopicLdi` | `boxSet`, `cornerVec`, `boxCorners`, `card_boxCorners_le`, `boxSet_eq_convexHull_boxCorners`, `IsCoordAffine`, `IsCoordAffine.image_boxSet_subset_convexHull`, `linearBoxVertices`, `card_linearBoxVertices_le`, `mulVec_mem_linearBoxVertices_hull`, `bilinearBoxVertices`, `card_bilinearBoxVertices_le`, `mulVec_mem_bilinearBoxVertices_hull` |
| Section 2 (Eqs. (1)–(10), Theorem 2.1) | `Papers.arxiv_2310_01049.LpvMpc` | `nonlinearTrajectory`, `LpvEmbedding`, `StateLpvEmbedding`, `trajectory_eq_of_embeds`, `LpvEmbedding.closedLoopA0`, `LpvEmbedding.closedLoopMat`, `step_add_lqr_eq_closedLoop`, `quadWeightNormSq`, `halfSpacePolytope`, `predictedTrajectory`, `trueTrajectory`, `LpvMpcProblem`, `convex_feasibleControls`, `convexOn_cost_feasibleControls`, `initSchedule`, `scheduleFromTraj`, `scheduleResidualSq`, `shiftSchedule`, `errorState`, `jacobianMatrix`, `scalar_mean_value_theorem`, `rowwise_mean_value_theorem`, `mvt_fin_one`, `exists_not_single_xi_mvt_fin_two`, `exists_feasible_posSemidef_lpvMpcProblem` |
| Section 3 (Eqs. (11)–(18)) | `Papers.arxiv_2310_01049.ErrorTubes` | `error_step_eq`, `sigmaMat`, `stateSigma`, `nonlinearOp`, `error_dynamics_eq`, `error_decomposition_eq`, `rowwiseJacobian`, `error_propagation_rowwise_mvt`, `error_propagation_single_xi_of_row`, `exists_not_single_xi_error_propagation`, `mismatchPolytope`, `jacobianPolytope`, `errorTube`, `errorTubeVertices`, `errorTube_eq_convexHull_errorTubeVertices`, `error_mem_errorTube`, `state_mem_predicted_add_errorTube_iff`, `lpvmpc_state_mem_error_tube`, `lpvmpc_state_mem_box_error_tube`, `exists_nonempty_box_error_tube` |
| Section 4 & Appendix (Tables I–II, Eqs. (20), (24), (25)) | `Papers.arxiv_2310_01049.UnbalancedDisk` | `UnbalancedDiskParams`, `benchmarkDiskParams`, `benchmarkQ`, `benchmarkR`, `benchmarkGx`, `benchmarkHx`, `benchmarkGu`, `benchmarkHu`, `benchmarkMpcProblem`, `diskContA`, `diskContB`, `diskDiscA`, `diskDiscB`, `diskDiscA_eq_euler`, `diskDiscB_eq_euler`, `diskNonlinearStep`, `diskStateLpv`, `diskStateLpv_embeds`, `diskGamma`, `diskDelta`, `diskEta`, `diskAc0`, `diskAc1`, `disk_closedLoopMat_eq`, `disk_nonlinearOp_eq`, `diskG1`, `diskG2`, `disk_jacobianMatrix_eq`, `exists_appendix_g_jacobian_mismatch`, `disk_error_propagation_eq`, `diskW`, `diskV`, `disk_error_tube_inclusion`, `benchmark_disk_nonvacuity_witness` |
| Top-level paper export | `Papers.arxiv_2310_01049` | Re-exports all four paper modules |
