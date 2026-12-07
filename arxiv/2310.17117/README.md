# Formalization of `arxiv-2310.17117`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Chenghua Duan, Chun Liu, and Xingye Yue,
*The Cumulative Distribution Function Based Method for Random Drift Model*
(`CDF20231015.tex`, `arXiv:2310.17117v1`), formalized in
`Papers/arxiv_2310_17117/*.lean` (`namespace Papers.arxiv_2310_17117`).

## Formalization Notes

All source locations refer to `CDF20231015.tex` (`arXiv:2310.17117v1`).
The substantive statement discrepancies below are accompanied by compiling Lean 4 counterexamples on
canonical objects satisfying the paper's assumptions, together with the verified formulations proved
in the formalization.

---

### 1. Drift Sign and Boundary Division in the Weak-Solution Definition (Section 1, Eq. (1.1), Eq. (1.5), and Definition 1.1, line 361)

- **Source location**: `CDF20231015.tex`, Section 1, Definition 1.1 (line 361; also invoked in
  Theorem 1.2, line 369).
- **Note**: In the spatial adjoint integrand of Definition 1.1,
  the source writes
  $$x(1 - x)\left(\partial_{xx} \phi(t,x) + \frac{M(x)}{x(x - 1)} \partial_x \phi(t,x)\right),$$
  instead of $+ M(x)\,\partial_x \phi(t,x)$ (or equivalently $+\frac{M(x)}{x(1 - x)}$ on $(0, 1)$).
  Because $x(1 - x)\frac{M(x)}{x(x - 1)} = -M(x)$ on $(0, 1)$, this reverses the sign of the
  first-order drift term in the backward Kolmogorov operator $\mathcal{K}_M^* \phi =
  x(1 - x)\phi'' + M(x)\phi'$, and is undefined by division by zero at the endpoints $x \in \{0, 1\}$
  where mutation drifts are nonzero.
- **Counterexamples**:
  1. `Papers.arxiv_2310_17117.kimura_classicalSteadyState_wrongSign_counterexample`
     (`Papers/arxiv_2310_17117/ContinuousModel.lean`, standard Lean axioms): for the two-way
     mutation drift $M(x) = (1 - x) - 2x$, the $C^\infty$ probability density $f_\infty(x) = 2(1 - x)$
     on $[0, 1]$ satisfies $\mathcal{K}_M f_\infty = 0$ on $\mathbb{R}$ and zero boundary flux
     $\mathcal{J}_M f_\infty(0) = \mathcal{J}_M f_\infty(1) = 0$, hence induces a genuine weak
     steady state and stationary weak solution (`TauCeti.PDE.IsKimuraWeakSolution`), while strictly
     violating the reversed-drift-sign identity `TauCeti.PDE.IsKimuraWrongSignWeakSolution`.
  2. `TauCeti.PDE.not_isKimuraWeakSolution_wrongSign_conservation` and
     `TauCeti.PDE.exists_isKimuraWrongSignWeakSolution_dirac_mid`
     (`PaperLib/Analysis/PDE/KimuraDrift/WeakPillar.lean`): for selection drift
     $M(x) = x(1 - x)$ ($\eta = 0, \beta = 1$) and $f_0 = \delta_{1/2}$, any reversed-drift-sign
     trajectory converging to $a^\infty \delta_0 + b^\infty \delta_1$ forces
     $b^\infty = (e^{1/2} - 1)/(e - 1)$ instead of the true fixation probability
     $e^{1/2}/(e^{1/2} + 1) = \theta_{0,1}(1/2)$.
- **Formalized statement**: `TauCeti.PDE.kimuraBackwardOp` defines
  $(\mathcal{K}_M^* \varphi)(x) = x(1 - x)\,\varphi''(x) + M(x)\,\varphi'(x)$ globally on
  $\mathbb{R}$, verified by the formal-adjoint integration-by-parts theorem
  `TauCeti.PDE.integral_kimuraForwardOp_mul_eq_neg_integral_mul_kimuraBackwardOp`.

---

### 2. Explicit Unit-Mass Normalization in Theorem 1.2 (Section 1, Eq. (1.2) and Theorem 1.2, lines 327, 369)

- **Source location**: `CDF20231015.tex`, Section 1, Theorem 1.2 (line 369) and Eq. (1.2) (line 327).
- **Note**: Theorem 1.2 states $f_0 \in \mathcal{BM}^+([0, 1])$ while implicitly normalizing the
  initial mass to $1$ via Eq. (1.2) ($\int_0^1 f(0, x)\,dx = 1$) and writing
  $a^\infty = 1 - \int_0^1 f_0(x)\theta(x)\,dx$. In the formalization,
  `Papers.arxiv_2310_17117.kimura_selection_wellPosed` and
  `Papers.arxiv_2310_17117.kimura_pureDrift_wellPosed` make this unit-mass hypothesis explicit via
  `[IsProbabilityMeasure f₀]` (specializing `TauCeti.PDE.chalubSouza_kimura_prob` and
  `TauCeti.PDE.chalubSouza_kimura_pureDrift`, while `TauCeti.PDE.chalubSouza_kimura_weak_solution`
  handles general finite Borel measures `IsFiniteMeasure f₀`).

---

### 3. Strict Positivity of `B⁻¹` for the Reducible Step Matrix (Section 3, Theorem 3.1, lines 706–723)

- **Source location**: `CDF20231015.tex`, Section 3, proof of Theorem 3.1 (lines 706–723).
- **Note**: After showing that $\mathbf{B}$ has strictly positive diagonal
  entries $b_{ii} > 0$, nonpositive off-diagonals $b_{i,i\pm 1} \le 0$, and strict row diagonal
  dominance margin $1 > 0$, the proof concludes *"Then $\mathbf{B}$ is a M-matrix, i.e., any entry
  of the inverse matrix $\mathbf{B}^{-1}$ is positive."* Because the boundary rows $i = 0$ and
  $i = K$ satisfy $b_{00} = b_{KK} = 1$ and $b_{01} = b_{K,K-1} = 0$, the matrix $\mathbf{B}$ is
  reducible, so $\mathbf{B}^{-1}$ is entrywise **nonnegative** ($\mathbf{B}^{-1} \ge 0$) rather
  than strictly entrywise positive. (Unconditional $\ell_\infty$ stability, positivity preservation,
  and $[0, 1]$-invariance require only $\mathbf{B}^{-1} \ge 0$ and $\|\mathbf{B}^{-1}\|_\infty \le 1$,
  so the theorem statement itself holds.)
- **Counterexamples**:
  - `Papers.arxiv_2310_17117.rFdmStepMatrix_inv_zero_one_eq_zero`
    (`Papers/arxiv_2310_17117/RevisedScheme.lean`): for all $K \ge 2$, $\tau > 0$, and every drift
    $M : \mathbb{R} \to \mathbb{R}$, `(rFdmStepMatrix K τ M)⁻¹ 0 1 = 0`.
  - `Papers.arxiv_2310_17117.rFdmStepMatrix_pureDrift_inv_one_zero_eq_zero`
    (`Papers/arxiv_2310_17117/RevisedScheme.lean`): in the pure-drift case $M \equiv 0$, boundary
    decoupling also forces `(rFdmStepMatrix K τ 0)⁻¹ 1 0 = 0`.
- **Formalized statement**: `Papers.arxiv_2310_17117.isNonsingularMMatrix_rFdmStepMatrix` and
  `Papers.arxiv_2310_17117.isMonotone_rFdmStepMatrix` establish that `rFdmStepMatrix K τ M`
  is a nonsingular M-matrix and monotone matrix (`0 ≤ (B⁻¹) i j` for all $i, j$), yielding
  `norm_rFdmIter_le`, `rFdmIter_nonneg`, `rFdmIter_mem_Icc`, and `rFdmIter_monotone` for arbitrary
  drift $M : \mathbb{R} \to \mathbb{R}$ (without requiring the single sign-change index $i^*$ assumed
  on line 693).

---

### 4. Initial-Data Symmetry in Unweighted Expectation Non-Conservation (Section 4.1, Example 3, lines 967–970)

- **Source location**: `CDF20231015.tex`, Section 4.1, Example 3 (lines 967–970).
- **Statement note**: Under selection drift $M(x) = x(1 - x)(-4x + 2)$, the scheme
  `rFdmStep` generally does **not** conserve the unweighted discrete expectation
  $\mathcal{E}_h^n$ (while symmetric initial distributions centered at $1/2$, such as
  `![0, 1/4, 3/4, 1]`, preserve $\mathcal{E}_h = 1/2$ by odd symmetry around $x = 1/2$).
- **Witness**: `Papers.arxiv_2310_17117.selection_not_conserves_discreteExpectation_witness`
  (`Papers/arxiv_2310_17117/ExamplesAndComparison.lean`) exhibits an explicit monotone CDF
  `F₀ = ![0, 1/2, 3/4, 1]` on $K = 3, \tau = 1$ with
  `discreteExpectation 3 (rFdmStep 3 1 (kimuraSelectionDrift (-4) 2) F₀) ≠ discreteExpectation 3 F₀`.

---

### 5. Minor Typographical and Scope Notes Verified in Formalization

- **Eq. (1.2) (Section 1, line 327)**: prints $\int_0^1 f(t,x)\,dt$ for the
  spatial integral $\int_0^1 f(t,x)\,dx$.
- **Case 3 parameter range (Section 1, Eq. (1.8)–(1.9), line 435)**: restricts $\gamma, \mu \in (0, 1)$,
  where both endpoints have negative power-law singularities; existence and uniqueness of the Beta
  steady state extend identically to all $\gamma, \mu > 0$
  (`Papers.arxiv_2310_17117.kimura_twoWayMutation_weakSteadyState_iff`).
- **Example 5, Table 5 footnote (Section 4.2, line 1247)**: prints $F_1^N$ and $F_1^{2N}$ inside the
  ratio for $\mu$ instead of $F_{K-1}^N$ and $F_{K-1}^{2N}$ (formalized via
  `Papers.arxiv_2310_17117.boundaryPowerLawExponent` and
  `boundaryPowerLawExponent_eq_of_powerLaw`).

---

### 6. Absorbing-Boundary Time-Dependent Conservation in Case 1 (Section 1, Eq. (1.2)–(1.4))

- **Source location**: `CDF20231015.tex`, Section 1, Eq. (1.2)–(1.4) (lines 325–345).
- **Note**: For general $C^1$ drift $M$ admitting global smooth zero-flux densities $f(t, x)$
  (such as two-way mutation $M(x) = (1 - x) - 2x$, witnessed unconditionally by
  `Papers.arxiv_2310_17117.classicalConservation_nonvacuity_witness`), differentiating under the
  integral sign and integrating by parts directly yield $\frac{d}{dt}\int_0^1 f(t, x)\,dx = 0$ and
  $\frac{d}{dt}\int_0^1 f(t, x)\,\theta(x)\,dx = 0$ (`hasDerivAt_integral_of_kimuraForwardPDE`,
  `hasDerivAt_integral_mul_of_kimuraForwardPDE`, and their integrated forms). In Case 1 (natural
  selection $M(x) = x(1 - x)(\eta x + \beta)$ and pure drift $M \equiv 0$), however, $M$ vanishes
  at $x \in \{0, 1\}$, so nontrivial solutions lose mass through boundary fluxes into absorbing
  Dirac atoms $a(t)\,\delta_0 + b(t)\,\delta_1$ ($a'(t) = -\mathcal{J}_M(r(t))(0)$,
  $b'(t) = \mathcal{J}_M(r(t))(1)$).
- **Formalized statements**: Alongside the spatial operator identities
  (`integral_kimuraForwardOp_eq_zero`, `integral_kimuraForwardOp_mul_fixationProb_eq_zero`,
  `integral_kimuraForwardOp_mul_id_eq_zero`) and general zero-flux PDE conservation theorems,
  Case 1 time-dependent conservation is formalized in two non-vacuous forms:
  1. **Interior density with absorbing boundary atoms**
     (`hasDerivAt_integral_add_atoms_of_kimuraForwardPDE`,
     `hasDerivAt_integral_fixationProb_mul_add_atoms_of_kimuraForwardPDE`,
     `hasDerivAt_integral_id_mul_add_atoms_of_kimuraForwardPDE_pureDrift`, and their integrated
     counterparts, witnessed by `pureDrift_atoms_nonvacuity_witness`).
  2. **Global measure-valued weak solution conservation**
     (`kimura_selection_weakSolution_conservation_hasDerivAt`).

## Source & Attribution

- **Title**: *The Cumulative Distribution Function Based Method for Random Drift Model*
- **Author(s)**: Chenghua Duan, Chun Liu, and Xingye Yue
- **Source**: [https://arxiv.org/abs/2310.17117](https://arxiv.org/abs/2310.17117) (`arXiv:2310.17117v1`, staged source `CDF20231015.tex`)
- **Copyright**: Copyright © 2023 Chenghua Duan, Chun Liu, and Xingye Yue (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2310_17117/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope & Foundations

- **Complete standard-axioms verification**:
  All formalized results across `ContinuousModel.lean`, `RevisedScheme.lean`, and
  `ExamplesAndComparison.lean`—including the Section 1 classical conservation laws (spatial
  operator integrals, time-dependent $\frac{d}{dt}$ / integrated identities for zero-flux classical
  solutions with general $C^1$ drift, interior densities coupled with boundary fixation atoms, and
  global measure-valued Case 1 weak solutions), cited background Theorem 1.2 (`kimura_selection_wellPosed` and
  `kimura_pureDrift_wellPosed`, specializing `TauCeti.PDE.chalubSouza_kimura_prob` and
  `TauCeti.PDE.chalubSouza_kimura_pureDrift` from `PaperLib/Analysis/PDE/KimuraDrift/WeakPillar.lean`,
  which are proved unconditionally without axioms beyond standard Lean axioms), the $C^\infty$
  counterexample to Definition 1.1, Cases 2–3 weak steady-state characterizations, the `rFDM`
  discrete scheme (Theorems 3.1–3.2: nonsingular M-matrix structure, $\ell_\infty$ stability,
  positivity and $[0, 1]$-invariance, CDF monotonicity, total probability and pure-drift
  expectation conservation), Muller's ratchet discrete steady state, and Sections 4–5 analytical
  comparisons with `sFDM`—are proved in Lean 4 under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.
- **Numerical simulations**: Empirical floating-point error tables (`Tables 1–6`) and simulation
  plots from Sections 4–5 are formalized via exact symbolic error functionals (`discreteL2Error`,
  `discreteLInfError`, `fixationErrorLeft`, `fixationErrorRight`), analytical $\theta$-moment
  identities, discrete steady-state theorems, and exact power-law recovery identities rather than
  floating-point ODE runs.

## Reusable Theory Modules

General analytical and matrix-theoretic infrastructure built for this formalization lives in:

| Module | Topic | Highlights |
|:--- |:--- |:--- |
| `PaperLib/Analysis/PDE/KimuraDrift/Basic.lean` | 1D Kimura / Wright–Fisher PDE | Diffusion/selection/mutation operators, formal-adjoint IBP, fixation probability ODE & uniqueness, `IsKimuraWeakSolution`, `IsKimuraWeakSteadyState`, CDF moment IBP, boundary-Dirac witnesses |
| `PaperLib/Analysis/PDE/KimuraDrift/WeakPillar.lean` | Chalub–Souza well-posedness & sharpness | Unconditionally proved `chalubSouza_kimura_weak_solution`, probability & pure-drift specializations (`chalubSouza_kimura_prob`, `chalubSouza_kimura_pureDrift`), boundary-Dirac verification, and wrong-sign & non-vanishing-drift sharpness witnesses |

## Paper Submodules (`Papers/arxiv_2310_17117/`)

| Module | Source Coverage | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2310_17117/ContinuousModel.lean` | Section 1 (Eq. (1.1)–(1.10)) | Spatial & time-dependent classical conservation (`hasDerivAt_integral_of_kimuraForwardPDE`, `hasDerivAt_integral_mul_of_kimuraForwardPDE`, `hasDerivAt_integral_fixationProb_mul_add_atoms_of_kimuraForwardPDE`, `hasDerivAt_integral_id_mul_add_atoms_of_kimuraForwardPDE_pureDrift`, `kimura_selection_weakSolution_conservation_hasDerivAt`) with non-vacuity witnesses, Theorem 1.2 (`kimura_selection_wellPosed`, `kimura_pureDrift_wellPosed`), smooth counterexample to Definition 1.1, Case 2 $\delta_1$ iff (`kimura_oneWayMutation_weakSteadyState_iff`), Case 3 Beta existence & moment-recursion uniqueness (`kimura_twoWayMutation_weakSteadyState_iff`) |
| `Papers/arxiv_2310_17117/RevisedScheme.lean` | Sections 2–3 | Grid & `rFDM` ($a_{1/2} = a_{K-1/2} = 0$), Z-/P-/nonsingular M-matrix proofs for arbitrary drift $M$, $\ell_\infty$ stability, positivity, `[0, 1]`-invariance, CDF monotonicity via increment M-matrix, zero-entry counterexamples for `B⁻¹`, total probability & pure-drift expectation conservation, interior boundary decoupling, steady-state plateaus |
| `Papers/arxiv_2310_17117/ExamplesAndComparison.lean` | Sections 4–5 | Discrete error metrics, uniform/Gaussian pure-drift conservation (Examples 1–2), selection $\theta$-moment IBP & unweighted non-conservation witness (Example 3), Muller's ratchet exact discrete steady state (Example 4), two-way recovery & power-law extraction (Example 5), `sFDM` boundary discrepancies $\Lambda_1$/$\Lambda_{K-1}$, pure-drift expectation loss, and strict monotonicity of `sFDM` steady states |

## Verification

Built and checked over Lean `v4.36.0` (`warningAsError = true`, `lake exe runLinter`,
`lake exe module-system`, `lake exe axioms`, and static hygiene checks), with zero `sorry`s. See
`## Formalization Notes` for documented source discrepancies.
