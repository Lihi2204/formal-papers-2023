# Optimal Worst-Risk Minimization in Structural Equation Models with Random Coefficients (`arXiv:2307.15350v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip Kennerberg and Ernst C. Wit, *"Optimal worst-risk minimization in structural equation models with random coefficients"* (`arXiv:2307.15350v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Discrepancies identified between the compiled LaTeX source `arXiv_version.tex` (`arXiv:2307.15350v3`, submitted 2023-07-28, lines 1–1071) and formal proof verification under standard Lean axioms, together with the corresponding Lean counterexamples and amended statements in `Papers/arxiv_2307_15350/`.

### 1. Section 2.1 — Matrix product order in nonlinear transfer fitting (`lines 146, 228`)

- **Source statement**: In `arXiv:2307.15350v3`, Section 2.1 states that solving $(I - B)^{-1} C = D$ for full-rank $(p+1) \times (p+1)$ matrices $C, D$ is equivalent to $B = I - D^{-1} C$ (line 146), and similarly writes $B' = I - D'^{-1} C$ for the extended system (line 228).
- **Note**: Matrix multiplication is non-commutative in general; when $C$ and $D$ do not commute ($D C \neq C D$), substituting $B = I - D^{-1} C$ yields $(I - B)^{-1} C = C^{-1} D C \neq D$. The exact inverse identity is $(I - B)^{-1} C = D \iff B = I - C D^{-1}$ (with $I - B = C D^{-1}$ invertible).
- **Lean counterexample**: `Papers.arxiv_2307_15350.fitTransferMatrix_wrong_order_counterexample` (`SEM.lean`) exhibits explicit invertible $2 \times 2$ real matrices $C, D$ with $\det C \neq 0$, $\det D \neq 0$, and $I - (I - D^{-1} C)$ invertible such that $(I - (I - D^{-1} C))^{-1} C \neq D$.
- **Amended formalization**: `fitTransferMatrix_eq_iff`, `fitTransferMatrix_solves_nonlinear`, and `fitTransferMatrix_extended_solves_nonlinear` (`SEM.lean`) prove the equivalence with $B = I - C D^{-1}$ and construct the exact SEM embedding.

### 2. Section 2.2 — Proposition 1, part 3 conditional expectation identity (`lines 317–320, 327–335`)

- **Source statement**: Proposition 1, part 3 states that if $B$ is independent of $A_1, \dots, A_k$ (with $(\varepsilon_A, A)$ independent of $B$), then the condition $\mathbb{E}_A[\varepsilon A \mid B] = 0$ is equivalent to $\varepsilon \mathbb{E}_A[A] = 0$ a.s., asserting $\mathbb{E}_A[\varepsilon_A A \mid B] = \varepsilon_A \mathbb{E}_A[A]$ a.s. (lines 319, 329–333).
- **Note**: Pulling $\varepsilon_A$ outside the conditional expectation $\mathbb{E}[\cdot \mid B]$ requires $\varepsilon_A$ to be $\sigma(B)$-measurable. Under joint independence $(\varepsilon_A, A) \perp B$ and $\varepsilon_A \perp A$, one instead has $\mathbb{E}[\varepsilon_A \cdot A \mid B] = \mathbb{E}[\varepsilon_A] \cdot \mathbb{E}[A]$ a.s. Whenever $\mathbb{E}[\varepsilon_A] = 0$, the conditional cross-moment $\mathbb{E}[\varepsilon_A A^\top \mid B]$ vanishes even if $\varepsilon_A \neq 0$ and $\mathbb{E}[A] \neq 0$ everywhere.
- **Lean counterexample**: `Papers.arxiv_2307_15350.prop1_part3_counterexample` (`SEM.lean`) constructs a probability space on `Bool` ($p = 1$) with $B \equiv \frac{1}{2} I_2$ ($B \neq 0$, $I - B$ invertible), $\varepsilon(\mathrm{true}) = (1, 1)$, $\varepsilon(\mathrm{false}) = (-1, -1)$, and $A \equiv (1, 1)$ satisfying $(\varepsilon, A) \perp B$, $\varepsilon \perp A$, $\mathbb{E}[\varepsilon A^\top \mid B] = 0$ a.s., and $\mathbb{E}[\varepsilon \cdot A \mid B] = 0$ a.s., yet $\mathbb{E}[A] \neq 0$ and $\varepsilon(\omega) \cdot \mathbb{E}[A] \neq 0$ for every $\omega$.
- **Amended formalization**: `condExp_dotProduct_of_indep` (`SEM.lean`) proves $\mathbb{E}[\varepsilon \cdot A \mid B] = \mathbb{E}[\varepsilon] \cdot \mathbb{E}[A]$ a.s. under independence, and `condExp_dotProduct_of_measurable` proves $\mathbb{E}[\varepsilon \cdot A \mid B] = \varepsilon \cdot \mathbb{E}[A]$ a.s. when $\varepsilon$ is $\sigma(B)$-measurable.

### 3. Section 3 — Proposition 2 worst-risk decomposition without shift orthogonality (`lines 369–466`)

- **Source statement**: Proposition 2 asserts (Eq. (3.8), lines 446–448) that for every $\tau \ge -1/2$ and $\beta \in \mathbb{R}^p$,
  $$\sup_{F_A \in C^{1+\tau}} R_A(\beta) = \frac{1}{2} R_+^{w^*}(\beta) + \frac{1+2\tau}{2} R_\Delta^{w^*}(\beta),$$
  using the identity $R_{A_{w^*}}(\beta) = \sum_{i=1}^k (w^*_i)^2 R_{A_i}(\beta)$ for $A_{w^*} = \sum_{i=1}^k w^*_i A_i$.
- **Note**: Expanding $R_{A_w}(\beta) = \mathbb{E}[(v \cdot (\varepsilon + \sum_i w_i A_i))^2]$ produces cross terms $2 \sum_{i < j} w_i w_j \mathbb{E}[(v \cdot A_i)(v \cdot A_j)]$. Unless the shifts $A_i$ across distinct environments are orthogonal (e.g. $\mathbb{E}[A_i A_j^\top \mid B] = 0$ a.s. for $i \neq j$), $R_{A_w}(\beta)$ can strictly exceed $\sum_i w_i^2 R_{A_i}(\beta)$, so $\sup_{A' \in C^{1+\tau}} R_{A'}(\beta)$ can strictly exceed the right-hand side of Proposition 2 (Eq. (3.8)). (In addition, matching $R_+^w + \gamma R_\Delta^w$ in Eq. (3.11) and Section 4 with $2((1 + \tau) R_{A_w} - \tau R_O)$ fixes $\gamma = 1 + 2\tau$.)
- **Lean counterexample**: `Papers.arxiv_2307_15350.prop2_correlated_shifts_counterexample` (`WorstRisk.lean`) exhibits a $p = 1, k = 2$ SEM on `Bool` with $B \equiv \frac{1}{2} I_2$, $\varepsilon \in \{\pm(1,1)\}$, $A_1 = A_2 \equiv (1/2, 0)$, $\tau = 0$, and $\beta = 0$, where $\frac{1}{2} R_+^{w}(0) + \frac{1}{2} R_\Delta^{w}(0) = 5$ for every $w \in \mathcal{W}$, while $w = (1/\sqrt{2}, 1/\sqrt{2}) \in \mathcal{W}$ gives $A_w \equiv (\sqrt{2}/2, 0) \in C^1(B)$ with $R_{A_w}(0) = 6 = \sup_{A' \in C^1(B)} R_{A'}(0) > 5$.
- **Amended formalization**: `worstRisk_sup_general` (`WorstRisk.lean`) establishes the general identity $\sup_{A' \in C^{1+\tau}} R_{A'}(\beta) = \max_{w \in \mathcal{W}} ((1+\tau) R_{A_w}(\beta) - \tau R_O(\beta))$ without cross-environment orthogonality; `worstRisk_sup_eq_of_riskOrthogonal` and `worstRisk_sup_eq_of_condOrthogonal` recover Proposition 2's decomposition (Eq. (3.8)) under explicit cross-environment orthogonality assumptions.

### 4. Appendix A — Lemma 4 missing non-vanishing discriminant hypothesis (`lines 735–740`)

- **Source statement**: Lemma 4 states that any nonzero polynomial $P_{\theta_{i,j}}(\lambda)$ on $\mathbb{R} \times \Theta \times \Theta$ has simple roots in $\lambda$ outside a set of Lebesgue measure zero in $\Theta \times \Theta$, arguing that its discriminant is a nonzero polynomial on $\Theta \times \Theta$.
- **Note**: A nonzero multivariate polynomial viewed in $\mathbb{R}[\lambda]$ over $\Theta \times \Theta$ need not have a nonzero $\lambda$-discriminant; if its discriminant is identically zero, its roots fail to be simple at every parameter value $\theta$.
- **Lean counterexample**: `Papers.arxiv_2307_15350.exists_nonzero_mvPoly_all_double_root` (`RealRoots.lean`) shows that $P(\theta, \lambda) = (\lambda - \theta_{i_0})^2$ is nonzero as a polynomial in $\lambda$ over `MvPolynomial (Fin n) ℝ`, has identically zero discriminant, has a repeated root at $\lambda = \theta_{i_0}$ for every $\theta \in \mathbb{R}^n$, and has non-separable parameter set equal to all of $\mathbb{R}^n$ (volume $\top$).
- **Amended formalization**: `volume_nonSeparable_locus_eq_zero_of_discr_ne_zero` and `volume_nonSeparable_locus_eq_zero` (`RealRoots.lean`) add the non-vanishing discriminant (or single-point separability) hypothesis and prove Lebesgue measure zero of the non-separable locus.

### 5. Section 4.1 & Appendix A — Theorem 1 constructive candidate reduction (`lines 521–525, 909–916`)

- **Source statement**: The constructive candidate formula in Theorem 1 (Eq. (4.14), lines 521–525; restated in Appendix A, Part 2, Step 1, lines 909–916) asserts that for all $k \ge 1$ and $\tau \ge -1/2$, the worst-risk minimizer $\hat{\beta}_\gamma(\mathbf{n})$ (and population counterpart $\beta_\gamma$) lies in the finite candidate set $\hat{B}_{\mathrm{inf}}(\mathbf{n}) \cup \hat{B}_{\mathrm{int}}(\mathbf{n})$, where $\hat{B}_{\mathrm{int}}(\mathbf{n})$ consists of critical points of $\hat{R}_{A_i}(\beta) - \lambda(\hat{R}_{A_i}(\beta) - \hat{R}_{A_j}(\beta))$ along $\{\hat{R}_{A_i} = \hat{R}_{A_j}\}$.
- **Note**: Two independent obstructions arise for the literal $\tau$-independent candidate set outside `(k = 1)` and `(k = 2, τ = 0)`:
  1. **When $k \ge 2$ and $\tau \neq 0$**: The active shifted risks are $h_i(\beta) = (1 + \tau) R_{A_i}(\beta) - \tau R_O(\beta)$, whose intersection $\{h_i = h_j\}$ agrees with $\{R_{A_i} = R_{A_j}\}$, but minimizing $h_i$ along $\{R_{A_i} = R_{A_j}\}$ solves $\nabla R_{A_i} - \mu(\nabla R_{A_i} - \nabla R_{A_j}) = \frac{\tau}{1+\tau} \nabla R_O$, which is generally disjoint from the $\tau$-independent Lagrange candidates solving $\nabla R_{A_i} - \lambda(\nabla R_{A_i} - \nabla R_{A_j}) = 0$. For $k = 2$, this first obstruction is completely repaired by forming the pairwise Lagrange candidates from the shifted risk parameters `shiftedEnvParam τ θ₀ (θ i)` instead of raw `θ i`.
  2. **When $k \ge 3$ (even at $\tau = 0$)**: In dimension $p \ge 2$, the Carathéodory KKT active set of the minimax problem $\min_\beta \max_{1 \le i \le k} h_i(\beta)$ can have cardinality $3 \le p + 1$ with $0 \in \mathrm{int}(\mathrm{conv}\{\nabla h_i(\beta^*) : i = 1, 2, 3\})$, so the unique global minimizer $\beta^*$ lies in no $h_i$-inflexion point and no two-environment Lagrange candidate set.
- **Lean counterexamples**:
  - `Papers.arxiv_2307_15350.sem_constructive_thm1_tau_ne_zero_counterexample` and `open_ball_constructive_thm1_tau_ne_zero_counterexample` (`Counterexamples.lean`) construct a genuine $k = 2, p = 2, \tau = 1$ SEM on `Fin 3 → Bool` with $B = \frac{1}{2} I_3$, $\mathbb{E}[\varepsilon A_i^\top \mid B] = 0$, positive-definite $G^i - G^O$ and $2G^i - G^O$, and unique global minimizer $\beta^* = (0, 10) \notin \text{constructiveCandidateSet}$, persisting on an open positive-Lebesgue-measure parameter neighborhood containing regular pairs `φ ∉ pairFullNullSet 2`.
  - `Papers.arxiv_2307_15350.sem_constructive_thm1_k_three_counterexample` and `open_ball_constructive_thm1_k_three_counterexample` (`Counterexamples.lean`) construct a genuine $k = 3, p = 2, \tau = 0$ SEM on `Fin 3 → Bool` with unique global minimizer $\beta^* = (0, 0) \notin \text{constructiveCandidateSet}$, persisting on an open positive-Lebesgue-measure parameter neighborhood.
- **Amended formalization**:
  - Existence, uniqueness, and strong SLLN consistency of the global plug-in minimizer hold for all $k \ge 1$ and $\tau \ge -1/2$ (`Estimation.lean`: `existsUnique_argmin_worstRiskSupOfParam`, `ae_tendsto_globalPlugInMinimizer`, `ae_tendsto_semGlobalPlugInMinimizer`).
  - The literal constructive finite-candidate reduction and consistency are proved for $k = 1$ (all $\tau \ge -1/2$) and $k = 2, \tau = 0$ (`ConstructiveEstimator.lean`: `constructiveArgmin_eq_worstRiskMinimizersOfParam_of_one`, `constructiveArgmin_eq_worstRiskMinimizersOfParam_of_two_zero`, `ae_tendsto_semConstructiveEstimator_of_one`, `ae_tendsto_semConstructiveEstimator_of_two_zero`).
  - For $k = 2$ and **all $\tau \ge -1/2$**, applying the pairwise Lagrange construction to `shiftedEnvParam τ θ₀ (θ i)` (`ShiftedEstimator.lean`: `shiftedConstructiveArgmin_eq_worstRiskMinimizersOfParam_of_two`, `volume_shiftedPairFullNullSet`, `ae_tendsto_semShiftedConstructiveEstimator_of_two`) recovers exact finite-set reduction and strong consistency outside a Lebesgue-null pair set (and `exists_regular_shifted_repairs_literal_tau_ne_zero` verifies that `shiftedConstructiveArgmin` succeeds on regular points inside the exact $\tau = 1$ open ball where the literal `constructiveArgmin` fails).

### 6. Section 4.2 — Lagrange root magnitude bound omits constant term $u = 0$ (`line 568`)

- **Source statement**: Line 568 states that all real roots of $\hat{\tilde{P}}(\lambda) = \sum_{u=0}^{p-1} \hat{e}_u \lambda^u$ lie in $[-R_n, R_n]$ with $R_n = 1 \vee \sum_{u=1}^{p-2} |\hat{e}_u / \hat{e}_{p-1}|$ (with sum starting at $u = 1$).
- **Note**: Omitting the $u = 0$ constant term $|\hat{e}_0 / \hat{e}_{\mathrm{deg}}|$ allows polynomials with large constant term and small non-leading non-constant terms to have real roots strictly outside $[-R_n, R_n]$.
- **Lean counterexample**: `Papers.arxiv_2307_15350.lagrangeBound_missing_const_counterexample` (`RootBisection.lean`) exhibits $P_1(X) = X - 5$ (root $5$) and $P_2(X) = X^2 - 4$ (roots $\pm 2$), both of which satisfy $1 \vee \sum_{1 \le u < \deg P} |c_u / c_{\deg P}| = 1 < |r|$.
- **Amended formalization**: `lagrangeBound` includes all indices $u < \mathrm{natDegree}(P)$, and `abs_le_lagrangeBound` (`RootBisection.lean`) proves $|r| \le \mathrm{lagrangeBound}(P)$ for all real roots $r$ of nonzero $P$.

### 7. Section 4.2 — Rump separation bound omits $|D(\tilde{P})|$ and misstates polynomial degree (`lines 568–571`)

- **Source statement**: Lines 568–571 write $\tilde{P}$ as a polynomial of degree $p - 1$ and state Rump's root-separation lower bound $\Delta$ with signed discriminant $D(\tilde{P})$ (without absolute value) and degree $p - 1$.
- **Note**:
  1. For $\tilde{P}(\lambda) = \det(M^{i,j}(\lambda))^2 g(M^{i,j}(\lambda)^{-1} C^{i,j}(\lambda))$, $\det(M^{i,j}(\lambda))$ has degree up to $p$ and $\mathrm{adj}(M^{i,j}(\lambda)) C^{i,j}(\lambda)$ has entries of degree up to $p$, so $\tilde{P}(\lambda)$ generically has degree $2p$, not $p - 1$.
  2. Real polynomials with non-real conjugate roots can have strictly negative discriminant $D(\tilde{P}) < 0$, making the unsigned formula negative rather than a valid positive separation lower bound.
- **Lean counterexamples**:
  - `Papers.arxiv_2307_15350.rump_unsigned_discr_neg_counterexample` (`RootBisection.lean`) verifies that $P(X) = X^4 - 1$ is separable with real roots $\pm 1$ and discriminant $P.\mathrm{discr} = -256 < 0$.
  - `Papers.arxiv_2307_15350.lagrangePoly_natDegree_two_mul_witness` (`PencilGenericity.lean`) constructs an explicit symmetric positive-definite `diagonalPairParam` whose cleared polynomial `lagrangePolyAt` has exact degree $2p > p - 1$ for every $p \ge 1$.
- **Amended formalization**: `realRootSepBound` (`RootBisection.lean`) uses $|P.\mathrm{discr}|$ and $P.\mathrm{natDegree}$ via Mahler's separation bound (`realRootSepBound_pos`, `realRootSepBound_le_abs_sub`), and `natDegree_lagrangePolyAt_le` (`MatrixPencil.lean`) establishes $\deg \tilde{P} \le 2p$.

### 8. Section 4.2 & Theorem 2 — Printed mesh count and `(p - 1) * (n₁ ∧ n₂)` bisection bound (`lines 572–577`)

- **Source statement**: Line 572 divides $[-R_n, R_n]$ into $m_n = 2 \lceil R_n / (\hat{\Delta} + \varepsilon) \rceil$ subintervals of equal length, asserting $|I_u| < \Delta$; Theorem 2 (line 576) states that Algorithm 1 computes at most $(p - 1)(\mathbf{n}(1) \wedge \mathbf{n}(2))$ bisections in total.
- **Note**:
  1. Because $\hat{\Delta} + \varepsilon > \hat{\Delta}$ and $2 R_n / m_n$ can lie in $[\hat{\Delta}, \hat{\Delta} + \varepsilon]$ when $R_n \le \hat{\Delta} + \varepsilon$, the printed count $m_n$ can equal $2$, giving mesh width $R_n \ge \Delta$ and missing roots inside the same half-interval.
  2. At $p = 1$, $(p - 1)(n_1 \wedge n_2) = 0$, whereas the cleared Lagrange polynomial $\tilde{P}$ generically has degree $2p = 2$, can have $2$ distinct irrational real roots, and causes `gridBisectStepCount` / `totalBisectStepCount` to execute $2c > 0$ bisections for every iteration count $c > 0$ (moreover, the total count depends on the bisection iteration schedule $c$ and number of pairs $\binom{k}{2}$, not sample sizes $n_1 \wedge n_2$).
- **Lean counterexamples**:
  - `Papers.arxiv_2307_15350.mesh_formula_misses_roots_counterexample` (`BisectionCounterexamples.lean`) shows for $P(X) = (X - 1/4)(X - 1/2)$ (`sortedRealRoots P = [1/4, 1/2]`, `lagrangeBound P = 1`, `0 < Δ ≤ 1/4`) that both $(R = 1, \varepsilon = 1)$ and $(R' = 2, \varepsilon' = 2)$ yield $m_n = 2$, step size $> \Delta$, and `gridRootApprox = []` for all $c$.
  - `Papers.arxiv_2307_15350.sem_bisection_bound_p_one_counterexample` (`BisectionCounterexamples.lean`) constructs a regular $p = 1, k = 2$ SEM on `Fin 3 → Bool` (`IsRegularPairParam`) whose cleared polynomial $93 X^2 + 124 X + 33$ has degree $2$, two distinct irrational real roots, and `totalBisectStepCount θ (fun _ _ ↦ M) c = 2 * c > 0 = (1 - 1) * min n₁ n₂` for every $c > 0$ and every root-isolating mesh $M$ (`adaptiveGridCount P` included).
- **Amended formalization**: `adaptiveGridCount P = ⌈2 * (lagrangeBound P + 1) / realRootSepBound P⌉ + 1` ensures strict mesh separation (`two_mul_lagrangeBound_add_one_div_adaptiveGridCount_lt`), `totalBisectStepCount_adaptive_le` (`BisectionEstimator.lean`) proves `totalBisectStepCount θ (fun i j ↦ adaptiveGridCount ...) c ≤ (k.choose 2) * (2 * p) * c` (`≤ 2 * p * c` for $k = 2$), consistency of the literal `bisectionArgmin` is proved for $k = 1$ (all $\tau \ge -1/2$) and $k = 2, \tau = 0$ (`BisectionEstimator.lean`), and the $\tau$-shifted adaptive bisection estimator `shiftedBisectionArgmin` (`ShiftedEstimator.lean`) extends the `≤ 2 * p * c n` bound and strong consistency to $k = 2$ for all $\tau \ge -1/2$.

## Source & Attribution

- **Title**: *Optimal worst-risk minimization in structural equation models with random coefficients*
- **Author(s)**: Philip Kennerberg, Ernst Wit
- **Copyright**: Copyright © 2023 Philip Kennerberg, Ernst Wit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.15350 (`arXiv:2307.15350`); arXiv math.ST (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

All definitions and theorems are isolated inside `namespace Papers.arxiv_2307_15350`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Full generality ($k \ge 1$, $\tau \ge -1/2$)**:
  - Random-coefficient SEMs, exact nonlinear system embedding (`B = I - C D⁻¹`) and dimension extension, shift spaces $C^\gamma_w(B)$, and Proposition 1 (`SEM.lean`).
  - Quadratic risk decomposition, Gram-matrix definiteness, and Proposition 2 worst-risk minimax envelope over $C^{1+\tau}(B)$ (`RiskDecomp.lean`, `WorstRisk.lean`), including the exact active-weight characterization and repaired cross-environment shift-orthogonality hypotheses.
  - Second-moment Euclidean parameterization, affine matrix pencils `M^{i,j}(λ)` and `C^{i,j}(λ)`, cleared Lagrange polynomial `lagrangePoly` of degree $\le 2p$, and generic measure-zero regularity of every environment pair (`MatrixPencil.lean`, `RealRoots.lean`, `PencilGenericity.lean`, `LagrangeKKT.lean`).
  - Strict convexity, coercivity, uniqueness of the worst-risk minimizer `worstRiskMinimizers`, and strong SLLN consistency of the global plug-in minimizer (`Estimation.lean`).
  - Carathéodory KKT active-set characterization (`kkt_caratheodory_of_isMinOn`) and Lagrange multiplier necessity on quadratic level sets (`LagrangeKKT.lean`).
- **Scoped constructive & bisection reductions (Theorem 1, Algorithm 1, Theorem 2)**:
  - The literal finite-candidate reduction (`constructiveArgmin`), strong consistency (`Theorem 1`), repaired adaptive grid-bisection estimator (`bisectionArgmin`, `Theorem 2`), and repaired step-count bound `(k.choose 2) * (2 * p) * c` are proved for **`k = 1` (all $\tau \ge -1/2$)** and **`k = 2, \tau = 0`** (`ConstructiveEstimator.lean`, `BisectionEstimator.lean`).
  - For **`k = 2` and all $\tau \ge -1/2$**, applying the pairwise Lagrange and adaptive-bisection constructions to `shiftedEnvParam τ θ₀ (θ i)` (`shiftedConstructiveArgmin`, `shiftedBisectionArgmin` in `ShiftedEstimator.lean`) yields exact finite-candidate reduction, `≤ 2 * p * c n` bisections, and strong SLLN/SEM consistency outside the Lebesgue-null locus `shiftedPairFullNullSet`.
  - For the literal $\tau$-independent candidate set at $k \ge 2, \tau \neq 0$, and for all pairwise-only reductions at $k \ge 3$ (even at $\tau = 0$), explicit regular SEM and open positive-Lebesgue-measure counterexamples prove that `constructiveCandidateSet` can miss the unique global minimizer (`Counterexamples.lean`).
- **Parameterization convention**: Sections 3–4 of `arXiv:2307.15350v3` alternate between $\gamma$ and $1 + \tau$ ($\tau \ge -1/2$): in Proposition 2, $(1 + \tau) R_{A_w} - \tau R_O = \frac{1}{2} R_+^w + \frac{1 + 2\tau}{2} R_\Delta^w$ matches $\gamma = 1 + 2\tau$, whereas Section 4 occasionally writes $G_+ + \gamma G_\Delta$ alongside $(1 + \tau)\hat{R}_{A_i} - \tau\hat{R}_O$. The Lean modules standardize on $\tau : \mathbb{R}$ (`-1 / 2 ≤ τ` / `0 ≤ 1 + τ`, with `shiftedEnvParam τ θ₀ θ = (1 + τ) • θ - τ • θ₀`).

## Module Map

| Module | Paper Sections | Key Contents |
| --- | --- | --- |
| [`SEM.lean`](Papers/arxiv_2307_15350/SEM.lean) | Sec 2, 2.1, 2.2 (Prop 1) | `semSolution`, `fitTransferMatrix_eq_iff`, `InShiftSpaceDir`, `prop1_part3_counterexample` |
| [`MatrixPencil.lean`](Papers/arxiv_2307_15350/MatrixPencil.lean) | Sec 4.1, App A (Def 1) | `EnvParam`, `PairParam`, `affineCovMatrix`, `affineTargetVec`, `lagrangePoly` |
| [`RealRoots.lean`](Papers/arxiv_2307_15350/RealRoots.lean) | App A (Lemmas 1–4) | `sortedRealRoots`, `tendsto_sortedRealRoots_getElem`, `volume_nonSeparable_locus_eq_zero`, `volume_common_root_locus_eq_zero` |
| [`RiskDecomp.lean`](Papers/arxiv_2307_15350/RiskDecomp.lean) | Sec 3 | `unitSphereWeights`, `predRisk`, `sem_predRisk_decomp`, `sem_gramPlus_add_smul_gramDelta_posDef` |
| [`RootBisection.lean`](Papers/arxiv_2307_15350/RootBisection.lean) | Sec 4.2 | `lagrangeBound`, `realRootSepBound`, `gridRootApprox_spec`, `gridRootApprox_lagrange_mahler` |
| [`PencilGenericity.lean`](Papers/arxiv_2307_15350/PencilGenericity.lean) | App A (Lemmas 5–7, Steps 3–4) | `pencilNullSet`, `generic_pencil_rank_and_row_decomp`, `generic_pencil_inconsistent_on_det_zero`, `generic_lagrangePoly_separable_and_coprime` |
| [`WorstRisk.lean`](Papers/arxiv_2307_15350/WorstRisk.lean) | Sec 3 (Prop 2) | `worstRisk_sup_general`, `worstRisk_sup_eq_of_riskOrthogonal`, `worstRisk_sup_eq_of_condOrthogonal`, `prop2_correlated_shifts_counterexample` |
| [`MomentEstimation.lean`](Papers/arxiv_2307_15350/MomentEstimation.lean) | Sec 4, 4.1 | `empCovSecondMoment`, `empEnvParam`, `shiftedEnvParam`, `worstRiskSupOfParam`, `ae_tendsto_multiEnvParam` |
| [`Estimation.lean`](Papers/arxiv_2307_15350/Estimation.lean) | Sec 4.1 (Thm 1 Part 1) | `existsUnique_argmin_worstRiskSupOfParam`, `tendsto_argmin_of_tendsto_envParam`, `ae_tendsto_semGlobalPlugInMinimizer` |
| [`LagrangeKKT.lean`](Papers/arxiv_2307_15350/LagrangeKKT.lean) | App A (Part 2 Steps 2–3) | `kkt_caratheodory_of_isMinOn`, `lagrange_multiplier_exists_of_isMinOn_eq`, `IsRegularPairParam`, `pairFullNullSet`, `eventually_isRegularPairParam` |
| [`ConstructiveEstimator.lean`](Papers/arxiv_2307_15350/ConstructiveEstimator.lean) | Sec 4.1 (Thm 1, App A Part 2) | `inflexionPoint`, `constructiveCandidateSet`, `constructiveArgmin_eq_worstRiskMinimizersOfParam_of_{one,two_zero}`, `ae_tendsto_semConstructiveEstimator_of_{one,two_zero}` |
| [`BisectionEstimator.lean`](Papers/arxiv_2307_15350/BisectionEstimator.lean) | Sec 4.2 (Alg 1, Thm 2) | `adaptiveGridCount`, `bisectionArgmin`, `totalBisectStepCount_adaptive_le`, `ae_tendsto_semBisectionEstimator_of_{one,two_zero}` |
| [`Counterexamples.lean`](Papers/arxiv_2307_15350/Counterexamples.lean) | Sec 4.1 (Thm 1) | `sem_constructive_thm1_tau_ne_zero_counterexample`, `open_ball_constructive_thm1_tau_ne_zero_counterexample`, `sem_constructive_thm1_k_three_counterexample`, `open_ball_constructive_thm1_k_three_counterexample` |
| [`BisectionCounterexamples.lean`](Papers/arxiv_2307_15350/BisectionCounterexamples.lean) | Sec 4.2 (Thm 2) | `mesh_formula_misses_roots_counterexample`, `sem_bisection_bound_p_one_counterexample` |
| [`ShiftedEstimator.lean`](Papers/arxiv_2307_15350/ShiftedEstimator.lean) | Sec 4.1–4.2 (Thms 1–2, `k = 2, ∀ τ ≥ -1/2`) | `shiftedConstructiveArgmin`, `shiftedPairFullNullSet`, `volume_shiftedPairFullNullSet`, `shiftedBisectionArgmin`, `ae_tendsto_semShiftedConstructiveEstimator_of_two`, `ae_tendsto_semShiftedBisectionEstimator_of_two`, `exists_regular_shifted_repairs_literal_tau_ne_zero` |

## Verification

Build the full paper package and check linters, module visibility, and axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2307_15350.ShiftedEstimator Papers.arxiv_2307_15350.BisectionCounterexamples
lake exe axioms --module Papers.arxiv_2307_15350.ShiftedEstimator
lake exe axioms --module Papers.arxiv_2307_15350.BisectionCounterexamples
```
