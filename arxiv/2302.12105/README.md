# Formalization of `arXiv:2302.12105v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *A subgradient method with constant step-size for $\ell_1$-composite optimization*  
**Authors**: Alessandro Scagliotti and Piero Colli Franzone  
**Journal**: *Bollettino dell'Unione Matematica Italiana* (2023), DOI `10.1007/s40574-023-00389-1`  
**Formalized source version**: `arXiv:2302.12105v2` (`sub_arxiv_2.tex`)  
**Lean umbrella**: [`Papers.arxiv_2302_12105`](Papers/arxiv_2302_12105/)

## Source & Attribution

- **Title**: *A subgradient method with constant step-size for $\ell_1$-composite optimization*
- **Author(s)**: Alessandro Scagliotti, Piero Colli Franzone
- **Copyright**: Copyright © 2023 Alessandro Scagliotti, Piero Colli Franzone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.12105 (`arXiv:2302.12105v2`); DOI: https://doi.org/10.1007/s40574-023-00389-1; Boll Unione Mat Ital (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean modules compile without `sorry` and depend solely on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

- **Introduction and Sections 1–3 (full analytical coverage)**: Every definition, subdifferential
  characterization, algorithm, descent estimate, finite-step 1D stabilization contrast,
  nonsmooth Polyak–Łojasiewicz relaxation, per-step comparison theorem, and linear convergence
  result in the Introduction and Sections 1–3 is formalized directly on `EuclideanSpace ℝ (Fin n)`.
- **Section 4 (analytical problem families and 2D benchmark)**: All four composite objective
  families (symmetric quadratic, sparse least-squares, logistic regression, and LogSumExp) are
  formalized with verified $C^1$ regularity, closed-form gradients, convexity, Lipschitz gradient
  bounds, strong convexity or failure of strong convexity, and linear convergence (in the strongly
  convex case). All analytical claims for the two-dimensional benchmark problem (parameter
  `c = 17 / 20`, weight `γ = 1`, initial point `(19 / 20, 1 / 2)`, unique minimizer `(1, 0)`,
  subdifferential `{0} × [0, 2]`, `0 ∉ intrinsicInterior`, and `(12 / 13) ^ k` convergence for both
  `subgradIter` and `accPosIter`) are proved in full. Stochastic Monte Carlo generation, plotted
  trajectories, and baseline comparisons against ISTA, restarted FISTA, and diminishing-step
  subgradient schemes are outside the formalization scope. (Note: the simulation prose in
  `sub_arxiv_2.tex:926` omits the exponent `^{-1}` in its sampling probability expression, whereas
  the regularized logistic loss formula used in `logisticSmooth` matches lines 929–933 verbatim.)
- **Errata**: Two minor typographical discrepancies in Section 3 of `arXiv:2302.12105v2` are
  documented, witnessed by Lean counterexamples on strongly convex $C^1$ $L$-smooth 2D quadratic
  objectives, and repaired in [Formalization Notes](#formalization-notes).

## Module Overview

| Section | Source location (`sub_arxiv_2.tex`) | Lean module | Summary |
| :--- | :--- | :--- | :--- |
| Core definitions | Sections 1–3 (`lines 145–842`) | [Defs.lean](Papers/arxiv_2302_12105/Defs.lean) | `minNormSubgrad`, `l1Composite`, `coordSubdiff`, sign partitions, `IsAdmissibleDecreaseDir`, `absSubgradIter`, Algorithm 1 (`subgradStep`, `subgradIter`), `subgradRate`, and Algorithm 2 (`accSubphase`, `accMomPhase`, `accDirDeriv`, `accStep`, `accIter`, `accPosIter`) |
| Preliminaries | Section 1 (`lines 134–383`) | [Preliminaries.lean](Papers/arxiv_2302_12105/Preliminaries.lean) | Minimal-norm subgradient existence/uniqueness, nonsmooth PL inequality, $\ell_1$-composite subdifferential & soft-thresholding, coordinate sign partition, directional decrease lemma |
| Subgradient method | Intro (`lines 91–102`), Section 2 (`lines 386–736`) | [SubgradientMethod.lean](Papers/arxiv_2302_12105/SubgradientMethod.lean) | 1D oscillation on `|x|`, constant-step sign-crossing algorithm `subgradStep`/`subgradIter`, 1D exact stabilization at `0`, linear convergence & PL relaxation |
| Accelerated method | Section 3 (`lines 740–900`) | [AcceleratedMethod.lean](Papers/arxiv_2302_12105/AcceleratedMethod.lean) | Conservative inertial method invariants, per-step decrease vs `subgradStep`, linear convergence |
| Section 3 errata | Section 3 (`lines 813, 837`) | [AcceleratedErrata.lean](Papers/arxiv_2302_12105/AcceleratedErrata.lean) | Literal manuscript models and 2D strongly convex quadratic counterexamples |
| Quadratic & regression examples | Section 4 (`lines 910–924`) | [ExamplesQuad.lean](Papers/arxiv_2302_12105/ExamplesQuad.lean) | Smooth regularizers `quadSmooth` and `leastSquaresSmooth` ($C^1$, gradients, Lipschitz bounds, strong convexity & underdetermined failure) |
| Logistic, LogSumExp & 2D benchmark | Section 4 (`lines 925–990`) | [ExamplesBenchmark.lean](Papers/arxiv_2302_12105/ExamplesBenchmark.lean) | `logisticSmooth`, `logSumExpSmooth`, and 2D boundary-subdifferential benchmark `benchmark2dObj` |

## Key Formalized Results

### Core Definitions (`Defs.lean`) & Preliminaries (`Preliminaries.lean`)

- `Papers.arxiv_2302_12105.minNormSubgrad`, `existsUnique_minNormSubgrad`,
  `existsUnique_minNormSubgrad_sq`: Metric projection of `0` onto `Optimization.hilbertSubdiff f x`,
  shown nonempty, compact, and uniquely norm- and squared-norm-minimizing for finite-dimensional
  convex functions.
- `Papers.arxiv_2302_12105.existsUnique_isMinOn_and_nonSmoothPL`, `hilbertSubdiff_sub_half_norm_sq`:
  Existence and uniqueness of the global minimizer and the nonsmooth Polyak–Łojasiewicz inequality
  `f x - f xstar ≤ 1 / (2 * μ) * ‖minNormSubgrad f x‖ ^ 2`.
- `Papers.arxiv_2302_12105.l1Composite`, `hilbertSubdiff_l1Composite_eq`, `coordSubdiff`,
  `minNormSubgrad_l1Composite_apply`: Composite $\ell_1$ objective `g x + γ * ∑ i, |x i|`, exact
  subdifferential formula, and coordinatewise soft-thresholding formula for
  `minNormSubgrad (l1Composite g γ) x` (–).
- `Papers.arxiv_2302_12105.posCoords`, `negCoords`, `zeroCoords`, `IsAdmissibleDecreaseDir`,
  `l1Composite_direction_decrease`: Coordinate sign partition and directional quadratic upper
  bound along admissible displacements.

### Constant-Step Subgradient Method (`SubgradientMethod.lean`)

- `Papers.arxiv_2302_12105.absSubgradIter`, `exists_pos_le_abs_absSubgradIter`,
  `eventually_oscillates_absSubgradIter`: Strict uniform separation from `0` and eventual
  2-periodic oscillation of `x - h * Real.sign x` on `|x|` when `0 < h` and `x₀ ∉ h * ℤ`.
- `Papers.arxiv_2302_12105.subgradTemp`, `signCrossCoords`, `subgradPhase1Pt`, `subgradPhase2Dir`,
  `subgradPhase2Pt`, `subgradStep`, `subgradIter`: Complete formalization of the constant-step
  sign-crossing subgradient algorithm.
- `Papers.arxiv_2302_12105.exists_subgradIter_eq_zero_of_one_dim`: Contrast theorem proving that on
  `x ↦ γ * |x|` (`0 < γ`), every trajectory stabilizes identically at `0` after finitely many steps.
- `Papers.arxiv_2302_12105.subgradRate`, `l1Composite_subgradIter_sub_le_of_pl`,
  `existsUnique_isMinOn_and_subgradIter_lin_conv`: Global linear convergence with rate
  `max (1 - μ / L) (1 + μ / L)⁻¹ ∈ (0, 1)` at step size `h = 1 / L`,
  plus the convex + nonsmooth PL relaxation ( + Remark).

### Accelerated Conservative Subgradient Method (`AcceleratedMethod.lean` & `AcceleratedErrata.lean`)

- `Papers.arxiv_2302_12105.accSubphase`, `accMomPhase`, `accDirDeriv`, `accStep`, `accIter`,
  `accPosIter`: Two-phase conservative inertial algorithm with coordinate sign-clipping and adaptive
  momentum restart.
- `Papers.arxiv_2302_12105.l1Composite_accStep_le_subgradStep_of_differentiable`,
  `l1Composite_accStep_le_subgradStep`, `l1Composite_accPosIter_succ_le_subgradStep`: Per-step
  dominance over `subgradStep` from every `(q₀, p)` for convex $C^1$ (and merely differentiable) `g`.
- `Papers.arxiv_2302_12105.l1Composite_accPosIter_sub_le`,
  `existsUnique_isMinOn_and_accPosIter_lin_conv`: Global linear convergence at step size `1 / L`
  for $\mu$-strongly convex $C^1$ `g` with $L$-Lipschitz gradient.
- `Papers.arxiv_2302_12105.errata_literal_dirDeriv_counterexample`,
  `errata_literal_line27_counterexample`, `errata_literal_line27_init_counterexample`: Exact
  two-dimensional rational counterexamples establishing the need for the two typographical repairs.

### Section 4 Objective Families and 2D Benchmark (`ExamplesQuad.lean` & `ExamplesBenchmark.lean`)

- `Papers.arxiv_2302_12105.quadSmooth`, `strongConvexOn_quadSmooth`,
  `lipschitzWith_gradient_quadSmooth`, `quadSmooth_subgradIter_lin_conv`: Symmetric
  positive-definite quadratic objective family.
- `Papers.arxiv_2302_12105.leastSquaresSmooth`, `lipschitzWith_gradient_leastSquaresSmooth`,
  `not_strongConvexOn_leastSquaresSmooth_of_lt`: Least-squares regression objective and failure of
  strong convexity in the underdetermined regime `m < n`.
- `Papers.arxiv_2302_12105.logisticSmooth`, `lipschitzWith_gradient_logisticSmooth`,
  `not_strongConvexOn_logisticSmooth`, `Papers.arxiv_2302_12105.logSumExpSmooth`,
  `lipschitzWith_gradient_logSumExpSmooth`, `not_strongConvexOn_logSumExpSmooth`: Logistic
  regression and LogSumExp objective families, with global bounded-gradient non-strong-convexity
  proofs for positive dimension `[NeZero n]`.
- `Papers.arxiv_2302_12105.benchmark2dObj`, `benchmark2dMin`, `benchmark2dInit`,
  `hilbertSubdiff_benchmark2dObj_min`, `coordSubdiff_benchmark2dObj_min_one`,
  `isMinOn_benchmark2dObj_iff`, `zero_mem_and_not_mem_intrinsicInterior_benchmark2dObj`,
  `benchmark2dObj_subgradIter_lin_conv`, `benchmark2dObj_accPosIter_lin_conv`: Full verification
  of the two-dimensional benchmark at `c = 17 / 20`, `γ = 1`.

## Formalization Notes

This note records two minor typographical discrepancies in Section 3 of
`sub_arxiv_2.tex` (`arXiv:2302.12105v2`), together with the
repaired Lean definitions in [Defs.lean](Papers/arxiv_2302_12105/Defs.lean) / [AcceleratedMethod.lean](Papers/arxiv_2302_12105/AcceleratedMethod.lean)
and verifying counterexamples in [AcceleratedErrata.lean](Papers/arxiv_2302_12105/AcceleratedErrata.lean).

### 1. Directional Derivative Sign on Negative Coordinates (`sub_arxiv_2.tex:837`)

- **Source location**: `arXiv:2302.12105v2`, Section 3, Remark defining
  $\widetilde \partial f(q')$, equation  (`sub_arxiv_2.tex:837`, cf.
  `sub_arxiv_2.tex:887–891` in the proof of Proposition ).
- **Discrepancy**: The second branch of  prints
  $$\widetilde \partial_i f(q') := \partial_i g(q') + \gamma \qquad \mbox{if } (q_i < 0) \lor (q'_i < 0),$$
  repeating `+ γ` instead of `- γ`. In the proof of Proposition 
  (`sub_arxiv_2.tex:889–891`), the auxiliary smooth convex function
  $\tilde f(z) = g(z) + \gamma \sum_{i \in \xi^+} z_i - \gamma \sum_{i \in \xi^-} z_i$
  has partial derivative $\partial_i g(q') - \gamma$ for $i \in \xi^-$, and the descent check relies
  on $\nabla \tilde f(q') = \widetilde \partial f(q')$.
- **Lean counterexample**: `Papers.arxiv_2302_12105.errata_literal_dirDeriv_counterexample` in
  [AcceleratedErrata.lean](Papers/arxiv_2302_12105/AcceleratedErrata.lean) constructs
  `errataSmooth1 x = 1 / 2 * (x 0 + 12) ^ 2 + 2 * (x 1) ^ 2`
  on `EuclideanSpace ℝ (Fin 2)` with `γ = 10 > 0`, `μ = 1 > 0`, `L = 4 > μ`, $C^1$ regularity,
  `1`-strong convexity, `4`-Lipschitz gradient, and step size `h = 1 / 4 = 1 / L`. Starting from
  `x₀ = ![-7 / 4, 0]` with `p₀ = 0`, at iteration `k = 3` of the literal directional-derivative
  method `accIterLiteralDirDeriv`, the literal `+ γ` branch returns the wrong sign in the restart
  inner product, skips the restart, and outputs `![-2219 / 1024, 0]`, giving strictly higher
  objective value than `subgradStep` from `s₃.1` (`![-2087 / 1024, 0]`), contrary to the claim of
  Proposition .
- **Repaired formalization**: `Papers.arxiv_2302_12105.accDirDeriv` uses `gradient g q' i - γ` on
  the second branch `(q i < 0 ∨ q' i < 0)`, under which
  `Papers.arxiv_2302_12105.l1Composite_accStep_le_subgradStep_of_differentiable`,
  `Papers.arxiv_2302_12105.l1Composite_accStep_le_subgradStep`, and
  `Papers.arxiv_2302_12105.existsUnique_isMinOn_and_accPosIter_lin_conv` hold unconditionally.

### 2. Sign-Change Index Set in the Momentum Phase (`sub_arxiv_2.tex:813`)

- **Source location**: `arXiv:2302.12105v2`, Section 3, Algorithm
  , line 27 (`sub_arxiv_2.tex:813`, inside lines 26–30 at
  `sub_arxiv_2.tex:812–816`; cf. `sub_arxiv_2.tex:841` and `sub_arxiv_2.tex:870`).
- **Discrepancy**: Line 26 checks whether `∃ i ∈ {1, ..., n}` satisfies `sign(q'_i · q_i) < 0`,
  but line 27 collects indices via `J ← { i | sign(q'_i · x_i) < 0 }`, using `x_i` in place of
  `q_i`. Both the well-definedness remark (`sub_arxiv_2.tex:841`: `sign(q_i · q'_i) ≥ 0` for all
  `i`) and the proof of Proposition  (`sub_arxiv_2.tex:870`) depend on
  projecting every coordinate where `q'` reverses the sign of `q`. Furthermore, `x_i` at line 27
  could refer either to the current iterate `x_i^k` or to the un-indexed initial guess `x_i^0`.
- **Lean counterexamples**: Both interpretations fail on `Papers.arxiv_2302_12105.errataSmooth2`
  (`errataSmooth2 x = 5 / 2 * (x 0) ^ 2 + 4 * x 0 * x 1 + 5 / 2 * (x 1) ^ 2 - 54 * x 0 - 46 * x 1`),
  which satisfies `0 < 50`, `0 < 1 < 9`, $C^1$ regularity, `1`-strong convexity, and `9`-Lipschitz
  gradient, at step size `h = 1 / 9 = 1 / L`:
  - `Papers.arxiv_2302_12105.errata_literal_line27_counterexample` (`x_i = x_i^k`,
    `accIterLiteralMomCurr`): starting from `x₀ = ![1, 2]`, at `k = 1` we obtain
    `s₁ = (0, ![-3, -6])`, `q = ![4 / 9, 0]`, and `q' 0 = -5 / 9`, so
    `Real.sign (q 0 * q' 0) = -1 < 0`, violating `0 ≤ sign(q 0 · q' 0)` and causing the positive
    and negative clauses of  to overlap with distinct values
    `gradient errataSmooth2 q' 0 + 50 ≠ gradient errataSmooth2 q' 0 - 50`.
  - `Papers.arxiv_2302_12105.errata_literal_line27_init_counterexample` (`x_i = x_i^0`,
    `accIterLiteralMomInit`): starting from `x₀ = ![-1, -30]`, at `k = 2` we obtain
    `q = ![308 / 81, 0]` and `q' 0 = -196 / 81`, again giving `Real.sign (q 0 * q' 0) = -1 < 0`
    and overlapping clauses.
- **Repaired formalization**: `Papers.arxiv_2302_12105.accMomPhase` filters the zeroing set by
  `Real.sign (qRaw i * q i) < 0`, restoring `Papers.arxiv_2302_12105.accMomPhase_sign_nonneg` and
  `Papers.arxiv_2302_12105.accDirDeriv_branches_trichotomy`.
