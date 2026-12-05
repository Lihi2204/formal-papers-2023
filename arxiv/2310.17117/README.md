# Formalization of `arxiv-2310.17117`

Lean 4 (`v4.36.0`, `module` system) formalization of Chenghua Duan, Chun Liu, and Xingye Yue,
*The Cumulative Distribution Function Based Method for Random Drift Model*
(`CDF20231015.tex`, `arXiv:2310.17117`), exported via
`Papers.arxiv_2310_17117`.

## Formalization Notes

All source locations refer to `CDF20231015.tex` (`arXiv:2310.17117`).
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
  `TauCeti.PDE.chalubSouza_kimura_pureDrift`).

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

## Source & Attribution

- **Title**: *The Cumulative Distribution Function Based Method for Random Drift Model*
- **Author(s)**: Chenghua Duan, Chun Liu, and Xingye Yue
- **Source**: [https://arxiv.org/abs/2310.17117](https://arxiv.org/abs/2310.17117) (`arXiv:2310.17117`, staged source `CDF20231015.tex`)
- **Copyright**: Copyright © 2023 Chenghua Duan, Chun Liu, and Xingye Yue (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2310.17117.lean` and `Papers/arxiv-2310.17117/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and statement discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Scope & Foundations

- **Discrete scheme, conservation laws, and steady states (under standard Lean axioms)**:
  All results in `RevisedScheme.lean` and `ExamplesAndComparison.lean` (revised finite-difference
  method `rFDM`, nonsingular M-matrix structure, $\ell_\infty$ stability, positivity and
  `[0, 1]`-invariance, CDF monotonicity, total probability and pure-drift expectation conservation,
  Muller's ratchet discrete steady state, standard finite-difference `sFDM` boundary discrepancies
  $\Lambda_1$/$\Lambda_{K-1}$, and non-existence of interior plateaus in `sFDM`), together with
  all classical Section 1 conservation laws, the $C^\infty$ counterexample to
  Definition 1.1, and the existence and uniqueness of Case 2 ($\delta_1$) and
  Case 3 (Beta distribution) continuous weak steady states in `ContinuousModel.lean`, are proved in
  Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Continuous selection-drift PDE pillar (Section 1, Theorem 1.2)**:
  `Papers.arxiv_2310_17117.kimura_selection_wellPosed` and
  `Papers.arxiv_2310_17117.kimura_pureDrift_wellPosed` specialize the allowlisted external
  pillar `TauCeti.PDE.chalubSouza_kimura_weak_solution` (Chalub–Souza 2009, global measure-valued
  well-posedness, interior parabolic smoothing, and exponential boundary-Dirac convergence) via
  `TauCeti.PDE.chalubSouza_kimura_prob` and `TauCeti.PDE.chalubSouza_kimura_pureDrift`
  (`PaperLib/Analysis/PDE/KimuraDrift/WeakPillar.lean`).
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
| `PaperLib/Analysis/PDE/KimuraDrift/WeakPillar.lean` | Chalub–Souza pillar & sharpness | Canonical `chalubSouza_kimura_weak_solution` `megatheorem`, `@[megatheorem_corollary]` probability & pure-drift specializations, unconditional boundary-Dirac verification, and wrong-sign & non-vanishing-drift sharpness witnesses |
| `PaperLib/Analysis/PDE/KimuraDrift.lean` | Topic re-export | Umbrellas `Basic` and `WeakPillar` under `TauCeti.PDE` |

## Paper Submodules (`Papers/arxiv-2310.17117/`)

| Module | Source Coverage | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2310_17117/ContinuousModel.lean` | Section 1 (Eq. (1.1)–(1.10)) | Mass & $\theta$-moment conservation, Theorem 1.2 (`kimura_selection_wellPosed`, `kimura_pureDrift_wellPosed`), smooth counterexample to Definition 1.1, Case 2 $\delta_1$ iff (`kimura_oneWayMutation_weakSteadyState_iff`), Case 3 Beta existence & moment-recursion uniqueness (`kimura_twoWayMutation_weakSteadyState_iff`) |
| `Papers/arxiv_2310_17117/RevisedScheme.lean` | Sections 2–3 | Grid & `rFDM` ($a_{1/2} = a_{K-1/2} = 0$), Z-/P-/nonsingular M-matrix proofs for arbitrary drift $M$, $\ell_\infty$ stability, positivity, `[0, 1]`-invariance, CDF monotonicity via increment M-matrix, zero-entry counterexamples for `B⁻¹`, total probability & pure-drift expectation conservation, interior boundary decoupling, steady-state plateaus |
| `Papers/arxiv_2310_17117/ExamplesAndComparison.lean` | Sections 4–5 | Discrete error metrics, uniform/Gaussian pure-drift conservation (Examples 1–2), selection $\theta$-moment IBP & unweighted non-conservation witness (Example 3), Muller's ratchet exact discrete steady state (Example 4), two-way recovery & power-law extraction (Example 5), `sFDM` boundary discrepancies $\Lambda_1$/$\Lambda_{K-1}$, pure-drift expectation loss, and strict monotonicity of `sFDM` steady states |
| `Papers/arxiv_2310_17117.lean` | Umbrella (`Papers.arxiv_2310_17117`) | Re-exports `ContinuousModel`, `RevisedScheme`, and `ExamplesAndComparison` |

## Verification

Built and checked over Lean `v4.36.0` (`warningAsError = true`, `lake exe runLinter`,
`lake exe module-system`, and static hygiene checks), with zero `sorry`s. See
`## Formalization Notes` for documented source discrepancies.
