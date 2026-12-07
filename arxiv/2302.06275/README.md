# Random Walk with Heterogeneous Sojourn Time (`arXiv:2302.06275v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source: `SojournTime_arxiv.tex` (`arXiv:2302.06275v1`,
Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee, *Random walk with heterogeneous sojourn time*,
*Journal of Dynamics and Differential Equations*, DOI: `10.1007/s10884-025-10409-7`).

### 1. Interface Gradient Compatibility in Lemma 3.2 (`SojournTime_arxiv.tex`, lines 428–442)

- **Compiled statement**: Lemma 3.2 asserts that for any $w_0 \in W^{2,\infty}(\mathbb{R})$
  and all small $\varepsilon > 0$,
  $$\|\partial_y w^\varepsilon(t, \cdot)\|_{L^\infty(\mathbb{R}^+ \times \mathbb{R})} + \|\partial_t w^\varepsilon(t, \cdot)\|_{L^\infty(\mathbb{R}^+ \times \mathbb{R})} \le C$$
  for a constant $C$ depending only on $\|w_0\|_{W^{2,\infty}(\mathbb{R})}$, asserting in the proof
  that $|L_0^j| + |Q_0^j| \le C \|w_0\|_{W^{2,\infty}(\mathbb{R})}$.
- **Discrepancy**: On the non-uniform spatial grid $y^j$ ($\Delta y^j = 2\varepsilon$ for $j < 0$
  and $\Delta y^j = \varepsilon$ for $j \ge 0$), the cell averages near the interface expand as
  $L_0^{-1} = \frac{3}{4} w_0'(0) + O(\varepsilon)$ and $L_0^0 = w_0'(0) + O(\varepsilon)$.
  Consequently, the interface second difference quotients form an $O(1/\varepsilon)$ dipole:
  $$Q_0^0 = \frac{L_0^0 - L_0^{-1}}{2\varepsilon} = \frac{w_0'(0)}{8\varepsilon} + O(1), \qquad Q_0^{-1} = -\frac{w_0'(0)}{8\varepsilon} + O(1).$$
  While the spatial gradient bound $\|\partial_y w^\varepsilon\|_{L^\infty} \le \|w_0'\|_{L^\infty}$
  holds unconditionally (`ae_abs_deriv_interpW_y_le`), the time derivative $\partial_t w^\varepsilon$
  on $(0, 2\varepsilon^2) \times (0, \varepsilon/2)$ satisfies
  $\partial_t w^\varepsilon(t, y) = \frac{1 - y/\varepsilon}{2} Q_0^0 + \frac{y/\varepsilon}{2} Q_0^1$,
  which diverges as $\varepsilon \to 0^+$ whenever $w_0'(0) \neq 0$.
- **Counterexample, Sharp Repair, and Unconditional Downstream Theorems**:
  1. **Standing-hypothesis $C_c^\infty(\mathbb{R})$ counterexample**:
     `Papers.arxiv_2302_06275.bumpCounterexampleW0` in `InterfaceAnalysis.lean` satisfies all
     standing hypotheses (2.6) ($w_0 \in C_c^\infty(\mathbb{R}) \subseteq W^{2,\infty}(\mathbb{R})$,
     $v_0 = \tau w_0 \ge 0$, $\int_{\mathbb{R}} v_0 = 1$) with $w_0'(0) > 0$.
     `Papers.arxiv_2302_06275.counterexample_lemma_misc_deriv_t_unbounded` and
     `Papers.arxiv_2302_06275.counterexample_lemma_misc_eLpNorm_unbounded` prove under standard
     Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that for every $M \in \mathbb{R}$
     and $\varepsilon_0 > 0$, there exists $0 < \varepsilon < \varepsilon_0$ such that the classical
     time derivative $\partial_t w^\varepsilon(t, y)$ exists and exceeds $M$ throughout
     $(0, 2\varepsilon^2) \times (0, \varepsilon/2)$, and its $L^\infty((0,\infty) \times \mathbb{R})$
     norm exceeds $M$. (See also `counterexample_diffQuotQ_zero_unbounded` in
     `ContinuumInterp.lean`.)
  2. **Sharp repair of Lemma 3.2**: Adding the interface compatibility condition
     $w_0'(0) = 0$ gives uniform $\varepsilon$-independent bounds on both $\partial_y w^\varepsilon$
     and $\partial_t w^\varepsilon$ (`ae_abs_deriv_interpW_t_le_of_deriv_zero`,
     `lemma_misc_repaired_deriv_bounds` in `InterfaceAnalysis.lean`, and
     `lipschitzOnWith_interpW_of_w2inf_deriv_zero` in `ContinuumInterp.lean`).
  3. **All downstream theorems hold without $w_0'(0) = 0$**: Subtracting the $O(\varepsilon)$
     interface step $h_\varepsilon(j) = \frac{\varepsilon}{2} w_0'(0)\,\mathbf{1}_{j < 0}$
     (`interfaceShift`, `shiftedDiscreteW`, `shiftedInterpW` in `InterfaceAnalysis.lean`) cancels
     the interface dipole exactly while altering the discrete evolution by at most
     $\frac{\varepsilon}{2}|w_0'(0)| \to 0$ uniformly. Consequently,
     Proposition 3.1, Corollary 3.1, Theorem 4.1, and Theorem 4.2 are all proved unconditionally
     without assuming $w_0'(0) = 0$ (and are non-vacuously instantiated on `bumpCounterexampleW0`
     with $w_0'(0) \neq 0$ in `exists_nondegenerate_weakSolution` and
     `exists_nondegenerate_thmL1L2`).

### 2. Proof-Display Scaling Factor in Theorem 4.2(2) (`SojournTime_arxiv.tex`, lines 590–593)

- In the proof display of Theorem 4.2(2) (lines 590–593), rewriting
  $e(t_{2\ell}; w_1^{\varepsilon_i}) = \frac{1}{2} \int_{\mathbb{R}} \tau(y) (w_1^{\varepsilon_i})^2\,dy$
  in terms of $\tilde p_\ell^j = 2\varepsilon_i w_\ell^j$ omits the scalar factors $\frac{1}{2}$
  and $\frac{1}{2\varepsilon_i}$. The theorem statement $e(t; w) \le e(0; w)$ is unaffected and is
  proved directly from discrete quadratic contraction $\sum_j (w_\ell^j)^2 \le \sum_j (w_0^j)^2$
  (`tsum_sq_discreteW_le` in `DiscreteEstimates.lean`; `energyW_le_init`, `energyV_le_init`,
  `thmL1L2_of_contDiff` in `WeakEnergyDecay.lean`).

### 3. Interface Point Convention at $x = 0$

- Equation (1.1) defines the sojourn time $\tau(x) = 1$ for $x < 0$ and $\tau(x) = 2$ for
  $x \ge 0$, whereas equations (1.12), (2.1), and (5.2) state the piecewise definitions of $\tau$
  and $\gamma = 1/\tau$ only on $\{x < 0\}$ and $\{x > 0\}$. Throughout the formalization
  (`SojournGrid.lean`), we fix the convention of (1.1) with $\tau(0) = 2$ and $\gamma(0) = 1/2$,
  which aligns with the cell indexing $j \ge 0$ on $[0, \infty)$ and leaves all integral,
  distributional, and almost-everywhere identities unchanged since $\{0\}$ has Lebesgue measure
  zero.

## Source & Attribution

- **Title**: *Random walk with heterogeneous sojourn time*
- **Author(s)**: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee
- **Copyright**: Copyright © 2025 Jaywan Chung, Yong-Jung Kim, Min-Gi Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.06275v1 (`arXiv:2302.06275v1`, `arXiv:2302.06275`); DOI: https://doi.org/10.1007/s10884-025-10409-7; *Journal of Dynamics and Differential Equations*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2302.06275v1` (`SojournTime_arxiv.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization proves all mathematical definitions, analytical lemmas, propositions,
corollaries, theorems, half-line BVP derivations, explicit Green's function formulas, global
interface regularity, space-time distributional PDEs, Dirac-delta initial-data limits, and
steady-state identities in `SojournTime_arxiv.tex` (Sections 1–6)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2302_06275`.

- **Scope & Conditions**: All analytical results in Sections 2–5 ((2.3)–(2.8),
  Lemma 3.1, Lemma 3.2 counterexample and sharp repair,
  Proposition 3.1, Corollary 3.1, Definition 4.1 / (4.2),
  Theorem 4.1, Theorem 4.2, half-line BVPs (5.5)–(5.6) with
  boundary/initial limits and interface flux matching, Green's functions (5.7)–(5.11))
  and Section 6 steady-state identities ((6.3), (6.4), (6.5)) are
  formalized. Sections 5.2 and 6 empirical Monte Carlo histograms and the MATLAB simulation scripts
  in Appendix A are computational experiments rather than mathematical theorems.

## Module Map

- [`Papers/arxiv_2302_06275/`](Papers/arxiv_2302_06275/): directory containing the sixteen standalone formalization modules.
- [`SojournGrid.lean`](Papers/arxiv_2302_06275/SojournGrid.lean): sojourn time `τ(x)` ((1.1), (1.12), (2.1)),
  departing rate `γ(y) = 1 / τ(y)` ((5.2)), diffusivity `D(x) = 1 / (2 τ(x))` ((1.5)),
  non-Markovian to Markovian two-step reduction ((2.3), (2.4), (2.5)), and non-uniform spatial
  grid `y^j`.
- [`DiscreteWalk.lean`](Papers/arxiv_2302_06275/DiscreteWalk.lean): reduced Markovian transition operator, initial cell
  averages ((2.6), (2.7), (2.8)), difference quotients `L_ℓ^j` and `Q_ℓ^j` ((3.1), (3.2), (3.3),
  (3.4), (3.5)), and Lemma 3.1.
- [`DiscreteEstimates.lean`](Papers/arxiv_2302_06275/DiscreteEstimates.lean): discrete `ℓ²` energy contraction, finite
  propagation for compactly supported initial data, `ℓ¹` contraction, and second-moment bounds.
- [`ContinuumInterp.lean`](Papers/arxiv_2302_06275/ContinuumInterp.lean): four-level interpolations ((3.6)),
  interval-integral fundamental theorem identities, Lipschitz bounds, and `diffQuotQ` blow-up
  example (`counterexample_diffQuotQ_zero_unbounded`).
- [`InterfaceAnalysis.lean`](Papers/arxiv_2302_06275/InterfaceAnalysis.lean): `IsRW1Step` to `markovStep` reduction bridge
  and non-vacuity witness, classical `deriv` identities for `interpW`/`interpW3`/`interpW2`,
  unconditional `∂_y w^ε` bound, repaired Lemma 3.2, standing-hypothesis $C_c^\infty(\mathbb{R})$
  counterexample to Lemma 3.2 (`counterexample_lemma_misc_deriv_t_unbounded`,
  `counterexample_lemma_misc_eLpNorm_unbounded`), and discrete interface-correction shift
  (`shiftedDiscreteW`, `shiftedInterpW`) eliminating `w₀'(0) = 0` from all downstream theorems.
- [`Compactness.lean`](Papers/arxiv_2302_06275/Compactness.lean): Arzelà–Ascoli uniform convergence on compact sets and
  sequential `L^∞` weak-$*$ compactness for actual Mathlib derivatives `∂_y w^{ε_i}` and
  `∂_y w_3^{ε_i}` (Proposition 3.1, Corollary 3.1) without requiring `w₀'(0) = 0`.
- [`DiscretizationIBP.lean`](Papers/arxiv_2302_06275/DiscretizationIBP.lean): temporal integration by parts (without
  `w₀'(0) = 0`), discrete spatial summation by parts, and interface/regular cell error bounds.
- [`WeakSolution.lean`](Papers/arxiv_2302_06275/WeakSolution.lean): distributional weak-solution definitions enforcing
  both the weak PDE and the distributional spatial derivative `w_y = ∂_y w`
  (Definition 4.1 / (4.2), (4.1), (4.3)), parabolic-scale convergence
  (Theorem 4.1) in both $W^{2,\infty}$ and direct $C_c^\infty(\mathbb{R})$ form without
  `w₀'(0) = 0`, and non-degenerate non-vacuity witness (`exists_nondegenerate_weakSolution`).
- [`WeakEnergyDecay.lean`](Papers/arxiv_2302_06275/WeakEnergyDecay.lean): strong `L¹` and `L²` convergence of
  piecewise-constant interpolants, probability mass conservation, smooth-solution and weak-solution
  energy dissipation (Theorem 4.2) without `w₀'(0) = 0`, and non-vacuity witness
  (`exists_nondegenerate_thmL1L2`).
- [`HalfLineBVP.lean`](Papers/arxiv_2302_06275/HalfLineBVP.lean): 1D heat and complementary error kernels and interior
  PDEs for half-line Dirichlet initial-boundary value problem solutions ((5.5), (5.6)).
- [`HalfLineBVPLimits.lean`](Papers/arxiv_2302_06275/HalfLineBVPLimits.lean): Dirichlet boundary limits (`y → 0±`),
  initial-data limits (`t → 0⁺`), explicit spatial derivative formulas `w_y`, interface flux
  matching integral equation, Dirac-delta box evaluation, `g_n(t) → (√2 - 1) / √(π t)`, and
  non-vacuity witness (`exists_nondegenerate_halfLineBVP`).
- [`GreensKernel.lean`](Papers/arxiv_2302_06275/GreensKernel.lean): explicit Green's function kernels `W(t, y; a)` and
  `G(t, x; a)` ((5.7), (5.8), (5.9), (5.10)), positivity, Duhamel change-of-variables identity,
  and interface limit at `y = 0`.
- [`GreensKernelPDE.lean`](Papers/arxiv_2302_06275/GreensKernelPDE.lean): global spatial continuity across `y = 0`,
  interior PDEs away from the interface, diffusivity rescaling ((5.11)), and steady-state
  mass proportionality ((6.3), (6.4)).
- [`GreensRegularity.lean`](Papers/arxiv_2302_06275/GreensRegularity.lean): closed-form Gaussian evaluation of
  `greensBoundaryTerm`, global spatial regularity `W(t, ·; a), γ(·) G(t, ·; a) ∈ C¹(ℝ) ∩ C^∞(ℝ \ {0})`,
  interface flux matching `W_y(t, 0+) = W_y(t, 0-)`, and fixed-time spatial distributional PDE
  across `x = 0` ((5.1), (5.3)).
- [`GreensInitialData.lean`](Papers/arxiv_2302_06275/GreensInitialData.lean): global `L¹(ℝ)` integrability, unit mass at
  `a = 0`, and Dirac-delta initial-data limits as `t → 0⁺` for `G(t, x; a)`, `τ(y) W(t, y; a)`,
  `W(t, y; a)` (`a ≠ 0` and `a = 0`), and `G_D(t, x; a)` ((5.1), (5.3), (5.4), (5.11)).
- [`GreensDistributional.lean`](Papers/arxiv_2302_06275/GreensDistributional.lean): unit probability mass
  `∫ G(t, x; a) dx = 1` for all `a : ℝ`, full space-time distributional weak PDEs for (5.1)
  and (5.11) with Dirac-delta initial data, and Section 6 steady-state verification and
  sinusoidal sojourn time ((6.3), (6.5)).
