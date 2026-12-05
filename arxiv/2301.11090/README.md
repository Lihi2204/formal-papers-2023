# Self-similar axisymmetric flows with swirl (`arXiv:2301.11090v1`)

Lean 4 formalization of **Theodoros Katsaounis, Ioanna Mousikou, and Athanasios E. Tzavaras**,
*"Self-similar axisymmetric flows with swirl"*, `arXiv:2301.11090v1` (2023).

## Formalization Notes

Reference source: `KMT-HYP2022.tex` (`arXiv:2301.11090v1`).

### 1. Regularity class $W^{1,1}((\xi_0, \infty))$ vs. $W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ (Proposition 1, Theorem 1, Theorem 2)

- **Source statement**: In Section 3.2.1 (Proposition 1), Section 3.2.2 (Theorem 1), and Section 4.2 (Theorem 2), weak solutions of the inviscid self-similar Euler system (5a)–(5c) are stated with global Sobolev regularity $\theta \in W^{1,1}((0, \infty))$ (or $W^{1,1}((\xi_0, \infty))$).
- **Note**: Every nontrivial continuous solution of (6) or (13) with $\frac{V_0^2}{2} + E_0 > 0$ has the explicit form $\theta(\xi) = \pm\sqrt{2 k_0 (\phi(\xi) - \phi(\xi_0))}$ ($k_0 > 0$) and converges to the strictly positive constant $\sqrt{2 k_0 (\frac{1}{2} - \phi(\xi_0))} > 0$ as $\xi \to \infty$, so $\theta \notin L^1((\xi_0, \infty))$. This is formalized in `Papers.arxiv_2301_11090.not_integrableOn_sqrt_eulerPhi_shift` and `Papers.arxiv_2301_11090.not_integrableOn_continuousConicalStreamPos`.
- **Formalization**: We define `Papers.arxiv_2301_11090.IsWeakSelfSimilarEulerOn` using local Sobolev regularity $\theta \in W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$ (`LocallyIntegrableOn θ (Ioi ξ₀) volume`, `LocallyIntegrableOn U (Ioi ξ₀) volume`, and weak derivative $\theta' = -U$ on $(\xi_0, \infty)$), which strictly generalizes $W^{1,1}((\xi_0, \infty))$. All nontrivial continuous solutions (6) and (13) are genuine weak solutions in this class (`Papers.arxiv_2301_11090.isWeakSelfSimilarEulerOn_continuousConicalStreamPos`), and Proposition 1, Theorem 1, and Theorem 2 hold without change in this strictly wider class.

### 2. Exclusion $\sigma \neq 0$ in Theorem 2 when $\xi_0 < 0$ (Section 4.2, Theorem 2)

- **Source statement**: Theorem 2 (Section 4.2) asserts non-existence of a single-point discontinuous weak solution on a conical domain $(\xi_0, \infty)$ with a discontinuity at $\sigma \in (\xi_0, \infty)$, without explicitly excluding $\sigma = 0$ when $\xi_0 < 0$. The proof in Section 4.2 divides by $\sigma$ in (15) and analyzes only $\sigma > 0$.
- **Discrepancy and counterexamples**: When $\xi_0 < 0$ and the discontinuity lies at the interior equatorial plane $\sigma = 0 \in (\xi_0, \infty)$, the momentum jump condition $[\theta^2 - \xi (\theta^2/2)']_0 = 0$ is satisfied identically whenever $\theta(0) = 0$, decoupling the one-sided derivatives $(\theta^2/2)'(0-)$ and $(\theta^2/2)'(0+)$. We prove two explicit single-point discontinuous weak solutions on $(-1, \infty)$ with genuine jumps at $\sigma = 0$ that satisfy the Euler ODEs (5a)–(5c) on $(-1, 0)$ and $(0, \infty)$, all boundary conditions of Theorem 2 ($\theta(-1) = 0$, $V(-1+) = V_0$, $P(-1+) = E_0 + (\frac{V_0^2}{2} + E_0)\frac{-1}{\sqrt{2}}$, $\theta'(\infty) = 0$), and all Rankine–Hugoniot jump conditions (10) at $\sigma = 0$:
  1. `Papers.arxiv_2301_11090.theorem_2_counterexample_at_zero`: a non-vanishing two-cell solution in $W^{1,1}_{\mathrm{loc}}((-1, \infty)) \times (BV \cap L^\infty)^2$ matching (14) with $k_- = -1$, $k_+ = \sqrt{2} + \frac{1}{2}$, $\theta < 0$ on $(-1, 0)$, $\theta > 0$ on $(0, \infty)$, $V(0-) = 0 \neq 1 = V(0+)$, and $(\theta^2/2)'(0-) = -1 \neq \sqrt{2} + \frac{1}{2} = (\theta^2/2)'(0+)$.
  2. `Papers.arxiv_2301_11090.theorem_2_counterexample_at_zero_global_W11`: a compactly-supported solution in literal global $W^{1,1}((-1, \infty)) \times (BV \cap L^\infty)^2$ ($\theta, U \in L^1((-1, \infty))$) with $\theta > 0$ on $(-1, 0)$, $\theta = 0$ on $[0, \infty)$, $V(0-) = 2 \neq \sqrt{4 - 2\sqrt{2}} = V(0+)$, and $(\theta^2/2)'(0-) = -1 \neq 0 = (\theta^2/2)'(0+)$.
- **Formalization**: Theorem 2 holds sharply for every $\sigma \in (\xi_0, \infty)$ with $\sigma \neq 0$ (`Papers.arxiv_2301_11090.theorem_2_no_single_point_discontinuous_conical_solution`), including the previously unanalyzed regimes $\xi_0 < \sigma < 0$ and $\xi_0 = -\sigma < 0$ (no $\xi_0^2 \neq \sigma^2$ restriction is required).

### 3. Pointwise one-sided trace hypothesis for $(\theta^2/2)'$ in Proposition 1

- **Source statement**: Proposition 1 (Section 3.2.1) derives the four integral balance identities (8) on every $(a, b) \subset (0, \infty)$, where (8c) evaluates the one-sided limits of $\theta^2 - \xi (\theta^2/2)' + P$ at $a-$ and $b+$.
- **Formalization**: While $\theta \in W^{1,1}_{\mathrm{loc}}$ (taking the continuous representative of $\theta$) and $P \in BV \cap L^\infty$ ensure one-sided limits for $\theta$ and $P$, evaluating classical pointwise one-sided limits of `deriv (fun ξ => θ ξ ^ 2 / 2)` requires a mild trace condition beyond essential BV limits. In `Papers.arxiv_2301_11090.IsWeakSelfSimilarEulerOn`, we record this explicitly via the field `exists_limits_half_sq_deriv`, asserting that `deriv (fun ξ => θ ξ ^ 2 / 2)` admits left and right limits at every $\sigma \in (\xi_0, \infty)$. All continuous solutions (6) and (13) as well as all piecewise-smooth discontinuous candidates (7), (11), and (14) satisfy this condition automatically.

### 4. Explicit non-degeneracy hypothesis $\theta \neq 0$ on smooth cells in Theorems 1 and 2

- **Source statement**: Throughout Sections 3.1–4.2, the swirl equation $V'\theta = 0$ (5b) is used to deduce that $V$ is constant on each smooth region under the standing non-degeneracy assumption $\theta \neq 0$ away from boundary and jump points. Without this assumption, the trivial flow $\theta \equiv 0$ allows an arbitrary swirl jump at $E_0 = -V_0^2/2$.
- **Formalization**: In the ODE-derived theorems `Papers.arxiv_2301_11090.theorem_1_no_single_point_discontinuous_solution` and `Papers.arxiv_2301_11090.theorem_2_no_single_point_discontinuous_conical_solution`, this standing assumption is stated explicitly by requiring differentiability and $\theta(\xi) \neq 0$ on each open smooth cell ($(0, \sigma)$ and $(\sigma, \infty)$ in Theorem 1; $(\xi_0, \sigma)$ and $(\sigma, \infty)$ in Theorem 2).

## Source & Attribution

- **Title**: *Self-similar axisymmetric flows with swirl*
- **Author(s)**: Theodoros Katsaounis, Ioanna Mousikou, Athanasios E. Tzavaras
- **Copyright**: Copyright © 2023 Theodoros Katsaounis, Ioanna Mousikou, Athanasios E. Tzavaras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11090 (`arXiv:2301.11090v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, theorems, and proofs in `arXiv:2301.11090v1` are
formalized in `namespace Papers.arxiv_2301_11090` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Two minor repairs — the generalization from global
$W^{1,1}$ to $W^{1,1}_{\mathrm{loc}}$ so that the continuous Euler families (6) and (13) inhabit
the weak solution class, and the sharp exclusion $\sigma \neq 0$ in Theorem 2 when $\xi_0 < 0$
(accompanied by explicit $W^{1,1}_{\mathrm{loc}}$ and global $W^{1,1}$ counterexamples at
$\sigma = 0$) — together with the explicit trace and non-degeneracy conventions are documented in
[Formalization Notes](#formalization-notes).
Numerical experiment descriptions in Section 2.2 (three qualitative flow regimes observed when
integrating the viscous boundary-value ODE system numerically) and vector-field plots (Fig. 1) are
contextual prose/illustrations accompanying the analytical ODE formulations and exact inviscid
theorems, which are formalized in full.

## Module Map

| Module | Paper Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2301_11090/Defs.lean` | Section 2 & Section 3.1 | Cylindrical axisymmetric Navier–Stokes equations (2a)–(2d), bridge to `TauCeti.PDE.IsAxisymmetricEulerMomentumAt` and `TauCeti.PDE.IsAxisymmetricDivergenceFreeAt` at $\nu = 0$, parabolic scaling invariance, stationary self-similar ansatz in $\xi = z/r$ (unnumbered display in Section 2.2), stream function $\theta(\xi) = W(\xi) - \xi U(\xi)$, coupled self-similar Navier–Stokes ODE system (3), boundary-value reformulation (4), Goldshtik–Shtern / Serrin coordinate transformation, and inviscid self-similar Euler ODE system (5a)–(5c). |
| `Papers/arxiv_2301_11090/EulerProfile.lean` | Section 3.1 | Canonical Euler profile function $\phi(\xi) = \xi \sqrt{1+\xi^2} - \xi^2$ (`eulerPhi`), derivatives $\phi'(\xi) > 0$ and $-4 < \phi''(\xi) < 0$, strict monotonicity, strict concavity secant bounds, ODE identity $\xi(1+\xi^2)\phi'(\xi) - (1+2\xi^2)\phi(\xi) = -\xi^2$, and the continuous self-similar Euler solution family (6) ($\theta^2(\xi) = 2 k_0 \phi(\xi)$, $V(\xi) = V_0$, $k_0 = E_0 + V_0^2/2 > 0$). |
| `Papers/arxiv_2301_11090/WeakEulerJump.lean` | Section 3.2.1 | Weak self-similar Euler solutions on $(\xi_0, \infty)$ of regularity class $\theta \in W^{1,1}_{\mathrm{loc}}((\xi_0, \infty))$, $V, P \in BV((\xi_0, \infty)) \cap L^\infty((\xi_0, \infty))$ (`IsWeakSelfSimilarEulerOn`), **Proposition 1** (`proposition_1_weak_euler_balance`, Eq. (8)), Rankine–Hugoniot jump conditions (10) (`HasEulerJumpConditionsAt`, `hasEulerJumpConditionsAt_of_isWeakSelfSimilarEulerOn`, `continuous_at_jump_of_stream_ne_zero`), and piecewise weak-derivative helpers. |
| `Papers/arxiv_2301_11090/EulerODEUniqueness.lean` | Sections 3.1, 3.2, 4.1, 4.2 | Integrating-factor general solution of (5a)–(5c) on open convex intervals (`selfSimilarEulerODE_general_form`), boundary-value uniqueness on $(a, \infty)$ and $(a, b)$ (`selfSimilarEulerODE_Ioi_of_bc`, `selfSimilarEulerODE_Ioo_of_bc`) deriving (6), (13), (11), and (14) directly from the ODEs, $W^{1,1}_{\mathrm{loc}}$ weak-solution verification (`isWeakSelfSimilarEulerOn_eulerPhi_shift`), and global $L^1$ non-integrability (`not_integrableOn_sqrt_eulerPhi_shift`). |
| `Papers/arxiv_2301_11090/HalfLineDiscontinuous.lean` | Section 3.2.2 | Piecewise discontinuous candidate (7) / (11) on $(0, \infty)$, auxiliary function $J(\xi) = \phi(\xi) - \phi(\sigma) - \frac{\phi(\sigma)}{\sigma^2}(\xi^2 - \sigma^2)$ (`halfLineAuxJ`, `halfLineAuxJ_pos`), jump ratio relation (12) (`halfLineJumpRatio`, `halfLineJumpRatio_neg`, `jump_relation_j2_iff`), and ODE-derived **Theorem 1** (`theorem_1_no_discontinuous_halfLine_euler`, `theorem_1_no_single_point_discontinuous_solution`). |
| `Papers/arxiv_2301_11090/ConicalFlows.lean` | Section 4.1 & Section 4.2 | Continuous conical solutions (13) on $[\xi_0, \infty)$ (`continuousConicalStreamPos`, `continuousConicalPressure`, `isSelfSimilarEulerODEAt_continuousConicalStreamPos`), conical jump relation (15) (`conicalJumpRatio`, `conicalScaledJumpRHS`, `conical_jump_relation_eq`, `conicalScaledJumpRHS_neg`), and auxiliary functions $F(\xi)$ (`conicalSlopeF`) and $J_{\mathrm{con}}(\xi)$ (`conicalAuxJ`, `conicalAuxJ_pos_of_abs_lt`, `conicalAuxJ_neg_of_lt_neg`). |
| `Papers/arxiv_2301_11090/ConicalDiscontinuous.lean` | Section 4.2 | Discontinuous conical candidate (14) (`IsConicalDiscontinuousEulerCandidate`), sharp ODE-derived **Theorem 2** for all $\sigma \in (\xi_0, \infty) \setminus \{0\}$ (`theorem_2_no_discontinuous_conical_euler`, `theorem_2_case_analysis_contradiction`, `theorem_2_no_single_point_discontinuous_conical_solution`), intended-domain $W^{1,1}_{\mathrm{loc}}$ non-vacuity (`isWeakSelfSimilarEulerOn_continuousConicalStreamPos`, `exists_nontrivial_continuous_conical_euler_solution`), and global $L^1$ failure (`not_integrableOn_continuousConicalStreamPos`). |
| `Papers/arxiv_2301_11090/ConicalZeroJumpProfile.lean` | Section 4.2 (Note 2) | Left-cell profile $y_-(\xi) = -(\phi(\xi) - \phi(-1)\xi^2)$ (`conicalZeroLeftProfile`), strict concavity and positivity on $(-1, 0)$, global $L^1((-1, 0))$ derivative integrability, and piecewise $BV \cap L^\infty$ regularity helpers across $\sigma = 0$. |
| `Papers/arxiv_2301_11090/ConicalZeroJumpCounterexample.lean` | Section 4.2 (Note 2) | Explicit single-point discontinuous weak solutions on $(-1, \infty)$ with genuine jumps at $\sigma = 0$, proving sharpness of $\sigma \neq 0$ in Theorem 2 when $\xi_0 < 0$: non-vanishing two-cell $W^{1,1}_{\mathrm{loc}}$ counterexample (`theorem_2_counterexample_at_zero`) and compactly-supported literal global $W^{1,1}$ counterexample (`theorem_2_counterexample_at_zero_global_W11`). |
| `Papers/arxiv_2301_11090.lean` | Umbrella | Re-exports all modules of `Papers.arxiv_2301_11090`. |
