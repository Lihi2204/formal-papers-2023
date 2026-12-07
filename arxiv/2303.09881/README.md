# On a Frank-Wolfe Approach for Abs-smooth Functions (`arXiv:2303.09881v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timo Kreimeier, Sebastian Pokutta, Andrea Walther, and Zev Woodstock,
*On a Frank-Wolfe Approach for Abs-smooth Functions* (`arXiv:2303.09881v2`,
https://arxiv.org/abs/2303.09881).

## Scope

All mathematical definitions, examples, propositions, theorems, corollaries, subproblem structural
properties, and benchmark formulations in `arXiv:2303.09881v2` are formalized and proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Open conjecture**: The authors' open convergence conjecture for local subproblem minimizers
  without convexity (Section 3.2 and Section 5) is defined as a named predicate
  `Papers.arxiv_2303_09881.LocalMinSubproblemConvergenceConjecture : Prop` rather than assumed as an
  axiom.
- **Empirical figures and runtime tables**: The numerical timing and iteration-count plots in
  Section 4 (Figures 1–5) are empirical experiments rather than mathematical theorems; the
  underlying benchmark objectives, feasible sets, initial points, exact global minimizers, and
  convexity of incremental abs-linearizations are formalized in `Examples.lean`, `Benchmarks.lean`,
  and `Lasso.lean`.

## Module Map

### Paper Formalization (`Papers/arxiv_2303_09881/`)

- [`Defs.lean`](Papers/arxiv_2303_09881/Defs.lean): First-order minimality (`IsFirstOrderMinimal`), pointwise and supremum
  generalized Frank-Wolfe gap (`genFrankWolfeGapAt`, `genFrankWolfeGap`, and smooth reduction),
  subproblem optimality (`IsASFWSubproblemSol`), vanilla Frank-Wolfe (`IsVanillaFWSequence`,
  Algorithm 1), Abs-Smooth Frank-Wolfe (`IsASFWSequence`, Algorithm 2), monotone and short-step
  ASFW variants (`IsMonotoneASFWSequence`, `IsShortStepASFWSequence`, Remark 2.6(2)–(3)), one-step
  Adapted Active Signature Method (`IsOneStepAASMSol`, `IsOneStepAASMSequence`, Algorithm 3), and
  `LocalMinSubproblemConvergenceConjecture`.
- [`Optimality.lean`](Papers/arxiv_2303_09881/Optimality.lean): Local directional-derivative characterization
  (Proposition 1.6), smooth generalized Frank-Wolfe gap reduction, first-order minimality from
  vanishing generalized Frank-Wolfe gap (Theorem 2.1), global optimality for convex abs-smooth
  functions (Corollary 2.2), and subproblem sign properties (Corollary 2.3).
- [`Convergence.lean`](Papers/arxiv_2303_09881/Convergence.lean): Quadratic piecewise-linear remainder bound
  (Theorem 1.4), per-step and telescoped gap bounds (Lemma 2.4), open-loop
  $\mathcal{O}(1/\sqrt{t})$ convergence (Theorem 2.5), fixed-horizon, monotone, and short-step ASFW
  convergence (Remark 2.6(1)–(3)), $\mathcal{O}(1/t)$ objective convergence for
  $\alpha_t = 2/(t+2)$ under star-convexity and convex abs-linearizations, and Lemma 3.1 /
  $\mathcal{O}(1/\sqrt{t})$ gap convergence for one-step AASM.
- [`Subproblem.lean`](Papers/arxiv_2303_09881/Subproblem.lean): Section 3.1 polyhedrality of AASM slices
  $\overline{P}_\sigma \cap C$, affine LP representability on each signature domain, unregularized
  subproblem minimizer existence on compact sets, finite termination bound $m \le 3^s$ under
  strict descent, exact subproblem optimality when $\Delta f(\bar{x}; \cdot)$ is convex, and
  Section 3.2 signature-domain trapping with a concrete 1D counterexample showing one iteration of
  AASM does not suffice for first-order minimality.
- [`Examples.lean`](Papers/arxiv_2303_09881/Examples.lean): Section 1.1 examples ($\ell_1$ norm, ReLU, complementarity
  reformulation), Example 1.2 ($f(x) = \max(0, x_0, 2x_0 + 1)$), Examples 1.3 and 1.5 (Mifflin II
  abs-smooth form, incremental abs-linearization, and global convexity), Section 4.1
  Rosenbrock-Nesterov II, Section 4.2.3 nonconvex Rosenbrock-Nesterov I, and Section 4.2.4 Chained
  Crescent 1.
- [`Benchmarks.lean`](Papers/arxiv_2303_09881/Benchmarks.lean): Section 4.2.1 MAXQ benchmark (`maxqFun`) with convexity and
  exact global minimizers on $C_1$, $C_2$, and $C_3$, and Section 4.2.2 Chained LQ benchmark
  (`chainedLQFun`, `chainedLQForm`, `chainedLQAbsLinearize`).
- [`Lasso.lean`](Papers/arxiv_2303_09881/Lasso.lean): Section 4.3 constrained LASSO benchmark (`lassoFun`, `lassoForm`,
  `lassoAbsLinearize`) and non-degenerate intended-domain ASFW sequence witnesses on compact convex
  hypercubes.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2303_09881/ErrataCounterexamples.lean): Machine-checked counterexamples and
  sharpness witnesses covering the missing minus sign in Remark 2.6(3), necessity of the factor $2$
  in Theorem 2.5's step-size sum bound, failure of Theorem 1.4 at regularity $d = 1$, and failure
  of the Section 2.3 $\alpha_t = 2/(t+2)$ star-convexity rate without convexity of
  $\Delta f(x_t; \cdot)$; see `## Formalization Notes`.

### Reusable Library Modules (`PaperLib/Optimization/Nonconvex/AbsSmooth/`)

- `PaperLib/Optimization/Nonconvex/AbsSmooth/AbsLinear.lean`: Ternary `SignValue`, abs-linear
  forms `Optimization.AbsLinearForm`, recentering, signatures, open/closed polyhedral signature
  domains (`TauCeti.IsConvexPolyhedron`), and affine branch maps.
- `PaperLib/Optimization/Nonconvex/AbsSmooth/Forms.lean`: $C^d$ abs-smooth forms
  `Optimization.AbsSmoothForm`, `Optimization.IsAbsSmooth`, smooth/abs-linear embeddings,
  algebraic/lattice closure (`smul`, `add`, `neg`, `sub`, `abs`, `max`, `min`, `relu`, `l1Norm`),
  and the three-stage maximum witness `Optimization.threeStageMaxAbsSmoothForm`.
- `PaperLib/Optimization/Nonconvex/AbsSmooth/Calculus.lean`: Incremental abs-linearization
  `AbsSmoothForm.absLinearize`, Lipschitz continuity, positive homogeneity, directional-derivative
  convergence, local exactness on polyhedral pieces, and the quadratic remainder bound
  `AbsSmoothForm.exists_quadratic_approx_on_compact`.

## Formalization Notes

The notes below record minor typographical and hypothesis discrepancies identified while formalizing
`arXiv:2303.09881v2` (*On a Frank-Wolfe Approach for Abs-smooth Functions*, by Timo Kreimeier,
Sebastian Pokutta, Andrea Walther, and Zev Woodstock). Each item admits a sharp repair under which
all downstream results hold. (In addition, `ErrataCounterexamples.lean` includes
`theorem25_step_sum_counterexample` as a sharpness witness confirming that the factor of $2$ in
Theorem 2.5's bound $\sum_{k=0}^{t-1} (1 + k)^{-1/2} \le 2\sqrt{t}$ cannot be improved to
$\sqrt{t}$.)

### 1. Complementarity Reformulation Sign (Section 1.1)

- **Compiled statement**: In Section 1.1, the paper writes the complementarity reformulation
  $\min(x, y) = 0$ as
  $$\min(x, y) = 0.5(x + y + |x - y|).$$
- **Mathematical issue**: For all $x, y \in \mathbb{R}$,
  $$0.5(x + y + |x - y|) = \max(x, y),$$
  whereas $\min(x, y) = 0.5(x + y - |x - y|)$. Thus $0.5(x + y + |x - y|) = 0$ holds if and only
  if $\max(x, y) = 0$, not $\min(x, y) = 0$.
- **Formalized counterexample and repair** (`Papers/arxiv_2303_09881/Examples.lean`):
  - `half_add_add_abs_eq_max` proves `0.5 * (x + y + |x - y|) = max x y`.
  - `not_complementarity_iff_half_add_add_abs_eq_zero` proves that `0.5 * (x + y + |x - y|) = 0`
    is equivalent to `max x y = 0` rather than `min x y = 0`.
  - `min_eq_half_add_sub_abs` and `complementarity_iff_min_eq_zero` formalize the amended identity
    $\min(x, y) = 0.5(x + y - |x - y|)$ and its equivalence to $\min(x, y) = 0$.

### 2. Missing Minus Sign in the Short-Step Size Formula (Remark 2.6(3))

- **Compiled statement**: In Remark 2.6(3), the adaptive short-step size is printed as
  $$\alpha_t = \min\left\{1,\, \frac{\Delta f(x_t; v_t - x_t)}{2\gamma \|v_t - x_t\|_2^2}\right\}.$$
- **Mathematical issue**: By Corollary 2.3, $\Delta f(x_t; v_t - x_t) \le 0$ at any subproblem
  solution $v_t$. Without a minus sign in the numerator, whenever $\Delta f(x_t; v_t - x_t) < 0$
  and $\gamma > 0$, the ratio is strictly negative, so $\alpha_t < 0$, which violates
  $\alpha_t \in [0, 1]$, can move $x_{t+1} = x_t + \alpha_t(v_t - x_t)$ outside the feasible set
  $C$, and increases $f$. The intended formula is
  $$\alpha_t = \min\left\{1,\, \frac{-\Delta f(x_t; v_t - x_t)}{2\gamma \|v_t - x_t\|_2^2}\right\}.$$
- **Formalized counterexample and repair**:
  - `errata2_unnegated_shortStep_counterexample`
    (`Papers/arxiv_2303_09881/ErrataCounterexamples.lean`) constructs a convex abs-smooth instance
    ($f(x) = x_0$ on $C = [-1, 1]$ from $x_0 = 1$) where for every $\gamma > 0$ the un-negated
    formula produces $\alpha_0 = -1/(4\gamma) < 0$, steps outside $C$, and strictly increases
    $f$.
  - `IsShortStepASFWSequence` (`Papers/arxiv_2303_09881/Defs.lean`) and
    `shortStep_asfw_convergence_explicit` / `shortStep_asfw_convergence`
    (`Papers/arxiv_2303_09881/Convergence.lean`) formalize the negated short-step rule and prove
    feasibility, monotonicity, and $\mathcal{O}(1/\sqrt{t})$ convergence.

### 3. Regularity Requirement $d \ge 2$ for Theorem 1.4 and Downstream Rates (Definition 1.1, Theorem 1.4, Theorem 2.5, Remark 2.6, Section 3.2)

- **Compiled statement**: Following Definition 1.1, the paper remarks that "any value of
  $d \ge 1$ suffice[s]" for the results derived in the paper, and states Theorem 1.4 (citing
  Griewank [Gr13, Proposition 1]) without explicitly restricting to $d \ge 2$.
- **Mathematical issue**: Every $C^1$ function belongs to $\mathcal{C}^1_{\mathrm{abs}}(\mathbb{R}^n)$
  (with $s = 0$ switching variables). Without Lipschitz continuous derivatives (or $C^2$
  regularity, $d \ge 2$), the quadratic remainder bound
  $|f(x) - f(\bar{x}) - \Delta f(\bar{x}; x - \bar{x})| \le \gamma \|x - \bar{x}\|^2$ of
  Theorem 1.4 fails: for $f(x) = x_0 \sqrt{|x_0|} \in C^1(\mathbb{R}) \subseteq
  \mathcal{C}^1_{\mathrm{abs}}(\mathbb{R})$, $\Delta f(0; x) = 0$ while
  $|f(x) - f(0) - \Delta f(0; x)| = |x_0|^{3/2}$, so no $\gamma > 0$ bounds the remainder
  quadratically on any neighborhood of $0$.
- **Formalized counterexample and repair**:
  - `theorem14_d_eq_1_counterexample` (`Papers/arxiv_2303_09881/ErrataCounterexamples.lean`)
    constructs `c1CounterexampleForm : AbsSmoothForm 1 1 0` ($f(x) = x_0\sqrt{|x_0|}$) on
    $D = (-1, 1) \subset K = [-1, 1]$ and proves that no $\gamma > 0$ satisfies Theorem 1.4.
  - `exists_piecewiseLinear_quadratic_approx`, `exists_quadratic_approx_on_compact_convex`,
    `openLoop_asfw_convergence`, `fixedHorizon_asfw_convergence`, `monotone_asfw_convergence`,
    `openLoop_asfw_starConvex_rate`, and `oneStep_aasm_convergence`
    (`Papers/arxiv_2303_09881/Convergence.lean`), as well as
    `LocalMinSubproblemConvergenceConjecture` (`Papers/arxiv_2303_09881/Defs.lean`), require the
    sharp regularity `2 ≤ d` matching Griewank [Gr13, Proposition 1]. Meanwhile, all `_explicit`
    convergence theorems, Lemma 2.4 (`asfw_step_gap_bounds`, `asfw_sum_gap_bounds`), and
    `shortStep_asfw_convergence` (which take the quadratic remainder bound `happrox` directly)
    hold for `1 ≤ d` (or arbitrary `d`).

### 4. Convexity of $\Delta f(x_t; \cdot)$ in the $\alpha_t = 2/(t+2)$ Rate under Star-Convexity (Section 2.3)

- **Compiled statement**: At the end of Section 2.3, the paper remarks that for the open-loop step
  size $\alpha_t = 2/(t+2)$, $\mathcal{O}(1/t)$ objective convergence "can be proven to hold
  under the convexity-type inequality $\Delta f(x_t; x_* - x_t) \le f(x_*) - f(x_t)$".
- **Mathematical issue**: At each iteration, Algorithm 2 (ASFW) minimizes the *scaled* subproblem
  $v_t \in \arg\min_{v \in C} \Delta f(x_t; \alpha_t (v - x_t))$. Comparing $v_t$ against $x_*$
  yields $\Delta f(x_t; \alpha_t(v_t - x_t)) \le \Delta f(x_t; \alpha_t(x_* - x_t))$. Because
  $\Delta f(x_t; \cdot)$ is only *locally* positively homogeneous in general (Proposition 1.6), the
  inequality $\Delta f(x_t; \alpha_t(x_* - x_t)) \le \alpha_t \Delta f(x_t; x_* - x_t)$ needed to
  apply $\Delta f(x_t; x_* - x_t) \le f(x_*) - f(x_t)$ can fail when $\Delta f(x_t; \cdot)$ is
  nonconvex.
- **Formalized counterexample and repair**:
  - `starConvex_rate_without_convex_absLinearize_counterexample`
    (`Papers/arxiv_2303_09881/ErrataCounterexamples.lean`) constructs a $C^d$ ($d \ge 2$)
    abs-smooth 1D polynomial `starCounterexampleForm d` on $C = [0, 1]$ with unique global
    minimizer $x_* = 0$ and a valid ASFW sequence with $\alpha_t = 2/(t+2)$ satisfying
    $\Delta f(x_t; x_* - x_t) \le f(x_*) - f(x_t)$ at every $t \in \mathbb{N}$, yet
    $x_t = 1$ and $f(x_t) - f(x_*) = 1/16 > 0$ for all $t \ge 1$.
  - `openLoop_asfw_starConvex_rate_explicit` and `openLoop_asfw_starConvex_rate`
    (`Papers/arxiv_2303_09881/Convergence.lean`) supply the standing convexity assumption
    `hconv : ∀ t : ℕ, ConvexOn ℝ Set.univ (R.absLinearize (x t))` (cf. Remark 2.6(3) and
    Section 3.1) and prove $f(x_t) - f(x_*) \le 4\gamma D^2 / (t + 2) = \mathcal{O}(1/t)$.


## Source & Attribution

- **Title**: On a Frank-Wolfe Approach for Abs-smooth Functions
- **Authors**: Timo Kreimeier, Sebastian Pokutta, Andrea Walther, Zev Woodstock
- **Preprint**: `arXiv:2303.09881v2` (https://arxiv.org/abs/2303.09881)
- **Copyright**: Copyright © 2023 Timo Kreimeier, Sebastian Pokutta, Andrea Walther, Zev Woodstock
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided without warranties of any kind under Section 5 of the CC BY 4.0
  Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated adaptation translating the mathematical definitions, statements, and proofs of
  `arXiv:2303.09881v2` into Lean 4.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is
  implied.
