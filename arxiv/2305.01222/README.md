# SOS Construction of Compatible Control Lyapunov and Barrier Functions

Lean 4 formalization of:

> Michael Schneeberger, Florian Dörfler, and Silvia Mastellone,
> *"SOS Construction of Compatible Control Lyapunov and Barrier Functions"*,
> `arXiv:2305.01222v1` (2023).

## Formalization Notes

The following formalization notes document three minor mathematical discrepancies identified in the compiled LaTeX source (`ifacconf.tex`, `arXiv:2305.01222v1`) during formalization:

### 1. Radial Unboundedness of Positive-Definite Polynomials in Lemma 1

- **Source location**: `ifacconf.tex`, Section 3.1, Lemma 1 (`\label{lem:clf_stability}`, lines 399–409).
- **Note**: The proof of Lemma 1 asserts that any polynomial $V(x)$ positive definite with respect to $x^*$ is radially unbounded ($\lim_{\|x\| \to +\infty} V(x) = +\infty$), and uses this property to deduce global asymptotic stability of the closed-loop system on $\mathbb{R}^n$. In dimension $n \ge 2$, positive definiteness of a multivariate polynomial does not imply radial unboundedness.
- **Explicit counterexamples (`counterexamplePoly_isPosDefWrt_not_radiallyUnbounded`, `not_isGloballyAsymptoticallyStableIn_of_isCLFSOSCertificate`)**:
  1. `counterexamplePoly_isPosDefWrt_not_radiallyUnbounded` shows that the bivariate polynomial
     $$V(x_0, x_1) = (x_0^2 x_1 - x_0)^2 + x_1^2$$
     is positive definite w.r.t. $x^* = (0, 0)$ (`IsPosDefWrt (polyEval V) 0`), yet $V(r, r^{-1}) = r^{-2} \to 0$ as $r \to +\infty$, so $\{x \in \mathbb{R}^2 \mid V(x) \le 1\}$ is unbounded.
  2. `not_isGloballyAsymptoticallyStableIn_of_isCLFSOSCertificate` directly refutes the global asymptotic stability conclusion of Lemma 1 without compact sublevels: for $V(x_0, x_1) = x_0^2 + x_1^2(x_0 - 1)^2$ (`IsPosDefWrt (polyEval V) 0`) on the 2-state, 2-input integrator system ($f = 0, G = I_2$) with $s_1(x) = 1 + x_0^{10} + x_1^{10}$, `IsCLFSOSCertificate` holds everywhere on $\mathbb{R}^2$, yet the closed-loop trajectory starting at $(2, 2)$ remains inside the horn $\{x_0 \le 2,\; x_1 \ge 2,\; (x_0 - 1)x_1^2 \ge 1\}$ for all $t \ge 0$ and never converges to $0$.
- **Resolution in Lean**:
  - Closed-loop equilibrium (`IsCLFSOSCertificate.isEquilibrium_of_isPosDefWrt`), local asymptotic stability at $x^*$ (`isLocallyAsymptoticallyStable_of_clf_dissipation`, `IsCLFSOSCertificate.isLocallyAsymptoticallyStable`), and asymptotic stability on compact forward-invariant safe sets (`isGloballyAsymptoticallyStableIn_of_compact_invariant`, `compatible_clf_cbf_stability_and_safety`, `IsCompatibleSOSCertificate.safety_and_stability`, `UnifiedSOSProgram.Feasible.safety_and_stability`) hold unconditionally without radial unboundedness or an extra equilibrium assumption.
  - Global asymptotic stability on all of $\mathbb{R}^n$ (`isGloballyAsymptoticallyStableIn_univ_of_compact_sublevel`, `IsCLFSOSCertificate.isGloballyAsymptoticallyStableIn_of_compact_sublevel`) is formalized without an extra equilibrium binder and with the explicit hypothesis that every sublevel set $\{z \in \mathbb{R}^n \mid V(z) \le c\}$ is compact (equivalently, that $V$ is radially unbounded).

### 2. Strict vs. Non-Strict Sublevel Inclusion in Section 4.1 (Eqs. (23)–(25))

- **Source location**: `ifacconf.tex`, Section 4.1, lines 547–571 (Eqs. (23)–(25), `\label{eq:initial_set_subset_wi}`–`\label{eq:wi_sos}`).
- **Clarification & counterexample (`not_isSafe_of_isCompatibleSOSCertificate`)**: Section 4.1 writes $\{x \mid w_i(x) \ge 0,\; -B_i(x) \ge 0\} = \emptyset$ (Eq. (24)) as an equivalent reformulation of $\{x \mid B_i(x) \le 0\} \subseteq \{x \mid w_i(x) \le 0\}$ (Eq. (23)). Over $\mathbb{R}^n$, $\{w_i \ge 0\} \cap \{B_i \le 0\} = \emptyset$ is equivalent to the strict interior inclusion $\{x \mid B_i(x) \le 0\} \subseteq \{x \mid w_i(x) < 0\}$, which is strictly stronger than $\{x \mid B_i(x) \le 0\} \subseteq \{x \mid w_i(x) \le 0\}$. Without $s_{4,i}(x) > 0$ on $\{B_i(x) = 0\}$, the SOS certificate $B_i - s_{4,i} w_i \in \Sigma[x]$ (Eq. (25)) does not imply $\{B_i \le 0\} \subseteq \{w_i \le 0\}$ or `IsSafe` (`not_isSafe_of_isCompatibleSOSCertificate` provides an explicit 2-state, 1-input `IsCompatibleSOSCertificate` counterexample with $w_0 = x_0^2 + x_1^2 - 1$, $s_{4,0} = x_1^2$, and $B_0 = s_{4,0} w_0$, where $(2, 0) \in \{B_0 \le 0\} \setminus \{w_0 \le 0\}$). In Lean (`barrierSublevelSet_subset_of_sos`, `IsCompatibleSOSCertificate.isSafe_and_stability`, `UnifiedSOSProgram.Feasible.isSafe_and_stability`, and `OperatingRegionSOSProgram.Feasible.isSafeOn`), we prove that adding $s_{4,i}(x) > 0$ on $\{B_i(x) = 0\}$ yields `barrierSublevelSet B i ⊆ barrierSublevelSet w i` and full `IsSafe` / `IsSafeOn`.

### 3. Constant Term in the Operating-Region Ellipsoid of Section 7 (Eqs. (37)–(38))

- **Source location**: `ifacconf.tex`, Section 7, lines 934–944 (Eqs. (37)–(38)).
- **Note**: In Section 7, the allowable set $\mathcal{X}_a = \{x \in \mathbb{R}^3 \mid w_1(x) \le 0,\; w_2(x) \le 0\}$ (Eq. (37)) is inscribed in the cylinder $[-0.8, 0.2] \times \{x_2^2 + x_3^2 \le 1.2^2\}$, and Eq. (38) defines the outer operating region $\mathcal{X}_{\mathrm{op}} = \{x \mid r(x) \le 0\}$ using
  $$r(x) = (x_1 / 0.8)^2 + (x_2 / 1.2)^2 + (x_3 / 1.2)^2 - 1.8.$$
  Because $(x_1 / 0.8)^2 \le 1$ and $(x_2 / 1.2)^2 + (x_3 / 1.2)^2 \le 1$ independently on $\mathcal{X}_a$, their sum reaches $2.0$ near the rim $(-0.8, \pm 1.2, 0)$ rather than $1.8$.
- **Explicit counterexample & corrected bound**:
  - In `dcAcAllowableSet_not_subset_dcAcOperatingRegion`, we verify that $x = (-0.79, 1.19, 0) \in \mathcal{X}_a$ satisfies $r(x) = (-0.79 / 0.8)^2 + (1.19 / 1.2)^2 - 1.8 > 0$, so $\mathcal{X}_a \not\subseteq \{x \mid r(x) \le 0\}$.
  - In `dcAcAllowableSet_subset_ellipsoid`, we prove that replacing the constant $1.8$ by $2.0$ gives the sharp circumscribing ellipsoid: every $x \in \mathcal{X}_a$ satisfies $(x_1 / 0.8)^2 + (x_2 / 1.2)^2 + (x_3 / 1.2)^2 \le 2.0$, i.e., `polyEval dcAcOperatingRegionPoly x ≤ 0.2`.

## Source & Attribution

- **Title**: SOS Construction of Compatible Control Lyapunov and Barrier Functions
- **Authors**: Michael Schneeberger, Florian Dörfler, Silvia Mastellone
- **Copyright**: Copyright © 2023 Michael Schneeberger, Florian Dörfler, and Silvia Mastellone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.01222 (`arXiv:2305.01222v1`, `math.OC`, 2 May 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source material and this adaptation are provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2305_01222.lean`, `Papers/arxiv_2305_01222/*.lean`, and `Papers/arxiv_2305_01222/README.md`) is an AI-generated adaptation translating the mathematical definitions, propositions, lemmas, theorems, and proofs of the preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems in this formalization are proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2305_01222`, covering the mathematical content of Sections 2–7 of `ifacconf.tex` (`arXiv:2305.01222v1`):

- **Section 2 (Preliminaries)**: polynomial evaluation and positive definiteness on `EuclideanSpace ℝ (Fin n)`, polynomial control-affine systems $\dot{x} = f(x) + G(x) u$, the 3-state, 2-input DC/AC power converter model, Positivstellensatz (Theorem 1), and Putinar's Positivstellensatz (Theorem 2).
- **Section 3 (CLFs & CBFs)**: Control Lyapunov Functions (Definition 1), CLF SOS certificates and rational feedback $u(x) = p(x)/s_1(x)$, local and global asymptotic stability (Lemma 1, with compact-sublevel hypothesis documented in `## Formalization Notes`), Control Barrier Functions (Definition 2), Putinar CBF SOS necessity under Assumption 1, and forward invariance (Lemma 2).
- **Section 4 (Multiple CBFs & Compatibility)**: multi-barrier safe sets $\mathcal{X}_s = \bigcap_i \{B_i \le 0\}$, allowable sets $\mathcal{X}_a = \{w_i \le 0\}$, control-sharing property for multiple CBFs and safety under Assumption 2 (Lemma 3), compatible CLF–CBF control-sharing (Definition 4), and unified closed-loop safety and asymptotic stability (Proposition 1).
- **Section 5 (Unified SOS Program)**: affine Gram-matrix SDP parameterization of sum-of-squares polynomials, quadratic regularization objective, and the unified SOS optimization program (`UnifiedSOSProgram`).
- **Section 6 (Alternating Algorithm & Main Algorithm)**: alternating bilinear SOS optimization (`BilinearSOSProblem`), recursive feasibility and monotone non-increasing cost sequence (Lemma 4), and the operating-region SOS program on $\mathcal{X}_{\mathrm{op}} = \{x \mid r(x) \le 0\}$.
- **Section 7 (DC/AC Converter Simulation Setup)**: compactness of the DC/AC power converter allowable set (verifying Assumption 2) and its inclusion in the operating region $\mathcal{X}_{\mathrm{op}}$. (Numerical SDP solver iterations and time-domain trajectory plots in Section 7 are empirical computational experiments rather than symbolic mathematical theorems and are out of scope.)

## Module Structure

| Module | Paper Section(s) | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2305_01222.lean` | Root export | Public re-export of all five modules |
| `Papers/arxiv_2305_01222/Positivstellensatz.lean` | Sections 2, 3, 4 | `PolyControlSystem`, `dcAcConverterSystem`, `positivstellensatz_weak`, `putinar_positivstellensatz`, `rationalController`, `IsCLFSOSCertificate`, `IsCBFSOSCertificate`, `IsCompatibleSOSCertificate` |
| `Papers/arxiv_2305_01222/SOSProgram.lean` | Section 5 | `LinearParamGramMatrix`, `sosProgramCost`, `UnifiedSOSProgram`, `UnifiedSOSProgram.Feasible`, `exists_feasible_unifiedSOSProgram` |
| `Papers/arxiv_2305_01222/CLFStability.lean` | Sections 2.1, 3.1 | `IsSafe`, `IsSafeOn`, `IsCLF`, `isLocallyAsymptoticallyStable_of_clf_dissipation`, `IsCLFSOSCertificate.isEquilibrium_of_isPosDefWrt`, `IsCLFSOSCertificate.isLocallyAsymptoticallyStable`, `isGloballyAsymptoticallyStableIn_univ_of_compact_sublevel`, `IsCLFSOSCertificate.isGloballyAsymptoticallyStableIn_of_compact_sublevel`, `not_isGloballyAsymptoticallyStableIn_of_isCLFSOSCertificate` |
| `Papers/arxiv_2305_01222/CBFCompatibility.lean` | Sections 3.2, 4 | `IsCBF`, `putinar_cbf_sos_of_isCompact_zeroSet`, `IsCBFSOSCertificate.isForwardInvariant_barrierSublevelSet`, `multiple_cbf_safety`, `HasCLFCBFControlSharing`, `compatible_clf_cbf_stability_and_safety`, `IsCompatibleSOSCertificate.isSafe_and_stability`, `UnifiedSOSProgram.Feasible.isSafe_and_stability`, `not_isSafe_of_isCompatibleSOSCertificate`, `exists_multiCBF_controlSharing_witness`, `counterexamplePoly_isPosDefWrt_not_radiallyUnbounded` |
| `Papers/arxiv_2305_01222/AlternatingAlgorithm.lean` | Sections 6, 7 | `BilinearSOSProblem`, `AlternatingSequence`, `AlternatingSequence.feasible`, `AlternatingSequence.antitone_cost`, `exists_alternatingSequence_witness`, `operatingRegion`, `OperatingRegionSOSProgram`, `OperatingRegionSOSProgram.Feasible.isSafeOn`, `OperatingRegionSOSProgram.toBilinearSOSProblem`, `OperatingRegionSOSProgram.isFeasible_toBilinearSOSProblem_iff`, `exists_operatingRegionSOSProgram_feasible_witness`, `isCompact_dcAcAllowableSet`, `dcAcAllowableSet_subset_ellipsoid`, `dcAcAllowableSet_not_subset_dcAcOperatingRegion` |

See `## Formalization Notes` for mathematical notes and statement clarifications identified during formalization.
