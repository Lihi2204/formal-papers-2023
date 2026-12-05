# On a Frank-Wolfe Approach for Abs-smooth Functions (`arXiv:2303.09881v2`)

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

### Paper Formalization (`Papers/arxiv-2303.09881/`)

- [`Papers/arxiv-2303.09881.lean`](Papers/arxiv_2303_09881/Umbrella.lean): Umbrella module re-exporting all
  declarations in `namespace Papers.arxiv_2303_09881`.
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
  $\alpha_t = 2/(t+2)$ under star-convexity, and Lemma 3.1 / $\mathcal{O}(1/\sqrt{t})$ gap
  convergence for one-step AASM.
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
- [`ErrataCounterexamples.lean`](Papers/arxiv_2303_09881/ErrataCounterexamples.lean): Machine-checked counterexample
  refuting the missing minus sign in Remark 2.6(3), together with a sharp lower-bound witness
  showing that the factor of $2$ in Theorem 2.5's step-size sum bound is necessary; see
  `## Formalization Notes`.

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

The notes below record typographical sign slips identified while formalizing
`arXiv:2303.09881v2` (*On a Frank-Wolfe Approach for Abs-smooth Functions*, by Timo Kreimeier,
Sebastian Pokutta, Andrea Walther, and Zev Woodstock). Both items are minor typographical sign
slips whose intended statements hold after standard repair. (In addition,
`ErrataCounterexamples.lean` includes `theorem25_step_sum_counterexample` as a sharpness witness
confirming that the factor of $2$ in Theorem 2.5's bound
$\sum_{k=0}^{t-1} (1 + k)^{-1/2} \le 2\sqrt{t}$ cannot be improved to $\sqrt{t}$.)

### 1. Complementarity Reformulation Sign (Section 1.1)

- **Compiled statement**: In Section 1.1, the paper writes the complementarity reformulation
  $\min(x, y) = 0$ as
  $$\min(x, y) = 0.5(x + y + |x - y|).$$
- **Mathematical issue**: For all $x, y \in \mathbb{R}$,
  $$0.5(x + y + |x - y|) = \max(x, y),$$
  whereas $\min(x, y) = 0.5(x + y - |x - y|)$. Thus $0.5(x + y + |x - y|) = 0$ holds if and only
  if $\max(x, y) = 0$, not $\min(x, y) = 0$.
- **Formalized counterexample and repair** (`Papers/arxiv-2303.09881/Examples.lean`):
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
    (`Papers/arxiv-2303.09881/ErrataCounterexamples.lean`) constructs a convex abs-smooth instance
    ($f(x) = x_0$ on $C = [-1, 1]$ from $x_0 = 1$) where for every $\gamma > 0$ the un-negated
    formula produces $\alpha_0 = -1/(4\gamma) < 0$, steps outside $C$, and strictly increases
    $f$.
  - `IsShortStepASFWSequence` (`Papers/arxiv-2303.09881/Defs.lean`) and
    `shortStep_asfw_convergence_explicit` / `shortStep_asfw_convergence`
    (`Papers/arxiv-2303.09881/Convergence.lean`) formalize the negated short-step rule and prove
    feasibility, monotonicity, and $\mathcal{O}(1/\sqrt{t})$ convergence.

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
