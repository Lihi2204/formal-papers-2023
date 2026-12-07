# `arxiv-2302.10573`: Convex Scalarizations of the MVSK Portfolio Selection Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andries Steenkamp, *"Convex scalarizations of the
mean-variance-skewness-kurtosis problem in portfolio selection"*, `arXiv:2302.10573v1`
(`MVSK.tex`).

## Scope

All declarations live in `namespace Papers.arxiv_2302_10573` across the modules in
[`Papers/arxiv_2302_10573/`](Papers/arxiv_2302_10573/) and compile with zero `sorry`s under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical coverage**: Sections 1.4 (multi-objective optimization and Eq. (6)), 2.1–2.3, 3
  (Sections 3.1–3.2 and cardinality-constrained sparse decomposition), 4.1–4.3
  (global and local-ball Beck Theorem 10.34 FISTA `O(1 / k^2)` specializations, full 4-moment and
  unconditional quartic MVSK FISTA rates, projection, sub-problem warm-start and sparse optimizer
  sets `W_\Delta, W_\square, W_{\Delta,k}, W_{\square,k}`, empirical estimators and simplex/cube
  bounds, simplex grid bijection and cardinality, objective rescaling and `\eta`-superior
  trade-offs), and 5 (positive-interior signomial reformulation).
- **Numerical experiments & heuristics**: S&P 500 empirical dataset visualizations, volume
  estimates, and warm-start heuristic motivation in Sections 4.1 (`MVSK.tex:789-810,838-847`) and
  4.4 (`MVSK.tex:977-1225`) are empirical/illustrative; their mathematical structures (sparse
  warm-start candidate sets, sub-problem FISTA optimizer sets, objective rescaling, and bounds) are
  formalized.
- **Discrepancies & repairs**: Six mathematical discrepancies in `arXiv:2302.10573v1` were identified,
  formally refuted via standard-Lean-axioms counterexamples, and repaired with sharp statements in
  [Formalization Notes](#formalization-notes) (including the missing outer `(-1)^k` sign in `MVSK.tex:1255`, refuted
  by `signomial_literal_ideal_infeasible_counterexample` and repaired via `mvskRawIdeal`,
  `signomial_minkowski_identity_mvsk`, `signomial_minkowski_mvsk_witness`, and
  `minkowskiScalarization_mvsk_isNeat_of_pos`). Note also that at `MVSK.tex:779`, the FISTA rate
  calls `L_F` the Lipschitz constant of `F_\lambda`, whereas Beck Theorem 10.34 requires
  Lipschitz continuity of `\nabla F_\lambda` (satisfied globally for quadratic MVSK and on bounded
  `3r`-balls for general quartic MVSK).

## Module Map

| Module | Contents |
|---|---|
| [`Multiobjective.lean`](Papers/arxiv_2302_10573/Multiobjective.lean) | Section 1.4: neatness, Lemma 1, Lemma 2, Theorem 3 (in `\le 0` and `\ge 0` conventions), Proposition 4, and mixed-sign KKT counterexamples. |
| [`MvskModel.lean`](Papers/arxiv_2302_10573/MvskModel.lean) | Sections 2 & 3 preamble: `portfolioSimplex`, `portfolioBox`, `portfolioCube`, moments `f_1..f_4`, tensors `V, S, K`, PSD/convexity of `f_1, f_2, f_4`, `-f_3` non-convexity, MVSK & scalarization. |
| [`HessianAndCalculus.lean`](Papers/arxiv_2302_10573/HessianAndCalculus.lean) | Gradients, `\Phi_\lambda`, `\Psi_\lambda`, Hessian `H(F_\lambda)`, Corollary 5, line derivatives, second-derivative convexity & strict convexity bridges. |
| [`ConvexRegions.lean`](Papers/arxiv_2302_10573/ConvexRegions.lean) | Section 3.1: Lemma 6, random-return necessity counterexample, Observation 7, Corollary 8, Corollary 9 (strict convexity), Observation 10 counterexample & tangent-space repair, `\hat{\Delta}, \Lambda_+, \Lambda(a,b)`, joint non-vacuity witness. |
| [`SparseMvsk.lean`](Papers/arxiv_2302_10573/SparseMvsk.lean) | Sparse MVSK domains (Eqs. (17) and (26)), support & correlation thresholds, sparse vs. dense Pareto witness, Lemma 11 (Eq. (25)) & cardinality specialization (Eq. (28)), sparse convexity & bound monotonicity. |
| [`FistaIndicatorRate.lean`](Papers/arxiv_2302_10573/FistaIndicatorRate.lean) | Section 4.1: indicator bridge (`MonotoneOperator.indicatorEReal`), global Beck Theorem 10.34 FISTA `O(1 / k^2)` specialization (`fista_indicator_rate_of_smooth_convex`), and `3r`-ball localized specialization (`fista_indicator_rate_of_smooth_convex_closedBall`). |
| [`FistaConvergence.lean`](Papers/arxiv_2302_10573/FistaConvergence.lean) | Section 4.1: full 4-moment / unconditional quartic / Markowitz quadratic MVSK FISTA `O(1 / k^2)` rates on simplex, cube, sub-simplex, and sub-cube, projection, warm-start candidates, and sub-problem sparse optimizer sets `W_\Delta, W_\square, W_{\Delta,k}, W_{\square,k}` (`IsSparseFistaOptimizer`, canonical nonemptiness and full-support sub-problem theorem). |
| [`ExperimentsAndGrid.lean`](Papers/arxiv_2302_10573/ExperimentsAndGrid.lean) | Sections 1.4, 4.2–4.3, 5: empirical multi-sum counterexample & repaired estimators/bounds, grid bijection & `\binom{43}{3} = 12341`, objective rescaling & `\eta`-superior bounds, Minkowski scalarization & MVSK neatness, literal ideal refutation & repaired signomial identity/witness. |

## Source & Attribution

- **Title**: *Convex scalarizations of the mean-variance-skewness-kurtosis problem in portfolio selection*
- **Author(s)**: Andries Steenkamp
- **Copyright**: Copyright © 2023 Andries Steenkamp (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10573 (`arXiv:2302.10573v1`); arXiv q-fin.PM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (`provided without warranties`, Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint, including formalized counterexamples and sharp repairs for six mathematical discrepancies documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All items below record discrepancies found during formalization in compiled claims of
Andries Steenkamp, *"Convex scalarizations of the mean-variance-skewness-kurtosis problem in
portfolio selection"*, `arXiv:2302.10573v1` (`MVSK.tex`). Each entry
includes a counterexample or exact disproof formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) together with the corresponding sharp repair.

1. **KKT constraint-sign mismatch and gradient typo (Eqs. (9)–(10), Theorem 3, Proposition 4,
   `MVSK.tex:290,302,308,324-327`)**
   - **Discrepancy**: `MVSK.tex:290` defines the feasible set via inequalities `g_j(x) \ge 0`, while
     `MVSK.tex:302` prints `\langle \nabla f_j(x^*), v \rangle \le 0` instead of `\nabla g_j(x^*)`
     and `MVSK.tex:302,308` retain the `g_j(x) \le 0` sign conventions (`\le 0` in Eq. (10)
     and `+ \sum_{j \in [q]} \eta_j \nabla g_j(x^*) = 0` in stationarity).
   - **Disproofs**:
     - `Papers.arxiv_2302_10573.theo_KKT_mixed_sign_counterexample` (`Multiobjective.lean`): with
       `n = p = q = 1`, `f_1(x) = g_1(x) = x_0`, and `x^* = 0`, `x^*` is Pareto optimal on
       `geFeasibleSet g = [0, \infty)` and satisfies `NoImprovingKTDirGe f g 0`, yet no `\lambda > 0`
       and `\eta \ge 0` satisfy `\lambda_1 \nabla f_1(0) + \eta_1 \nabla g_1(0) = 0`.
     - `Papers.arxiv_2302_10573.prop_KKT_convex_mixed_sign_counterexample` (`Multiobjective.lean`):
       with `n = 1, p = 2, q = 1`, `f(x) = (-x_0, x_0)`, `g_1(x) = x_0`, `x^* = 0`,
       `\lambda = (2/3, 1/3)`, and `\eta = (1/3)`, convexity and the `+ \eta \nabla g_1` KKT
       equation hold, yet `x^* = 0` does not minimize `F_\lambda(x) = -(1/3) x_0` on `[0, \infty)`.
   - **Repair**: Both self-consistent conventions are proved in `Multiobjective.lean`:
     `ehrgott_kkt_le` and `globalMin_of_isKuhnTuckerTriple_of_convex` (`g_j \le 0`, matching Ehrgott
     2005 Theorem 3.25), and `ehrgott_kkt_ge` and `globalMin_of_isPositiveKKTGe_of_convex`
     (`g_j \ge 0` with `0 \le \langle \nabla g_j(x^*), v \rangle` and
     `- \sum_j \eta_j \nabla g_j = 0`).

2. **Necessity direction of Lemma 6 fails for random returns (`MVSK.tex:525-536`)**
   - **Discrepancy**: Lemma 6 states an `"if and only if"` characterization for
     `\Phi_\lambda(R, w) \ge 0` for all `w \in \Delta^n` in terms of conditions (i)–(iv) on the
     bounds `[\underline{R}_{\Delta^n}, \overline{R}_{\Delta^n}]`. For deterministic `r`, the linear
     image `\{\langle r, w \rangle : w \in \Delta^n\}` equals `[\min_i r_i, \max_i r_i]`, so both
     directions hold. For a random vector `R`, `\langle R(\omega), w \rangle` need not take values
     throughout the convex hull of its range, so necessity (`\Rightarrow`) fails even when
     `\lambda > 0` and `\mathbb{E}[R] = 0`.
   - **Disproof**: `Papers.arxiv_2302_10573.pos_coef_random_necessity_counterexample`
     (`ConvexRegions.lean`): on `(Bool, fairBoolMeasure)` with `R false = (-1, -1)`,
     `R true = (1, 1)`, and `\lambda = (5/12, 1/4, 1/4, 1/12) > 0`, `\langle R, w \rangle \in [-1, 1]`
     attains both endpoints `\pm 1` and `0 \le \Phi_\lambda(R, w)` everywhere on `\Delta^2`, yet
     `posCoefCond lam (-1) 1` is false (`\Psi_\lambda(3/4) = -1/32 < 0`).
   - **Repair**: Sharp `"iff"` is proved for `\Psi_\lambda` on `[a, b]` (`psiPoly_nonnegOn_Icc_iff`)
     and for deterministic vectors on `\Delta^n` and `[-1, 1]^n`
     (`phiScalar_nonnegOn_portfolioSimplex_iff`, `phiScalar_nonnegOn_portfolioCube_iff`); random
     sufficiency (`\Leftarrow`) and resulting convexity theorems are proved in
     `phiScalar_ae_nonneg_of_posCoefCond` and `convexOn_scalarizedMvsk_of_posCoefCond`.

3. **Necessity direction of Observation 10 fails on the simplex (Eq. (22), `MVSK.tex:600-606`)**
   - **Discrepancy**: Observation 10 asserts that `F_\lambda` is convex on `\Delta^n` if and only if
     `\lambda_3 \le \max \{ \gamma \ge 0 : \forall w \in \Delta^n, H(F_{(\lambda_1,\lambda_2,\gamma,\lambda_4)})(w) \succeq 0 \}`
     over all directions in `\mathbb{R}^n`. Necessity fails because convexity of `F_\lambda` on
     `\Delta^n` only constrains the Hessian on the tangent hyperplane `\{v \in \mathbb{R}^n : \sum_i v_i = 0\}`.
   - **Disproof**: `Papers.arxiv_2302_10573.observation9_necessity_counterexample`
     (`ConvexRegions.lean`): on `Fin 4` uniform measure with centered returns
     `R = [(1,-1), (-3,-1), (2,1), (0,1)]`, positive definite `covMatrix R \mu`, and
     `\lambda = (0, 0, 1, 0) \in \Delta^4`, `F_\lambda(w) = (9/2) w_0^2` is strictly convex on
     `\Delta^2`, yet at `w_0 = (1, 0)` and `u = (1, -4)` we have
     `u^T H(F_\lambda)(w_0) u = -45 < 0`, and no `\gamma \ge \lambda_3 = 1` makes the full
     Hessian PSD across `\Delta^2`.
   - **Repair**: Sufficiency (`\Leftarrow`) is proved in
     `convexOn_portfolioSimplex_of_le_hessianPSD`, and the exact `"iff"` characterization via
     positive semidefiniteness on `{v | ∑ i, v i = 0}` is proved in
     `convexOn_portfolioSimplex_iff_tangent_hessian`.

4. **Literal empirical moment tensor formulas vanish identically (Eq. (31), `MVSK.tex:889-891`)**
   - **Discrepancy**: `MVSK.tex:889-891` writes empirical covariance, skewness, and kurtosis with
     independent multi-indices (`\sum_{p,q} T_{i,p} T_{j,q}`, `\sum_{p,q,r} T_{i,p} T_{j,q} T_{k,r}`,
     `\sum_{p,q,r,s} T_{i,p} T_{j,q} T_{k,r} T_{\ell,s}`) rather than diagonal single sums over
     `p \in [m]`. Since `\sum_{p \in [m]} T_{i,p} = 0` for `m > 0`, each multi-sum factors and
     vanishes identically for every return matrix `\tilde T`.
   - **Disproofs**: `empCovLiteral_eq_zero`, `empSkewLiteral_eq_zero`, `empKurtLiteral_eq_zero`, and
     `exists_nonconstant_empCovLiteral_eq_zero_and_empCov_ne_zero` (`Ttilde = ![![1, -1]]`, where
     `empCovLiteral = 0` while `empCov 0 0 = 2`) in `ExperimentsAndGrid.lean`.
   - **Repair**: Single-sum empirical estimators `empCov`, `empSkew`, `empKurt`, linked to
     `unifFinMeasure m` via `empCov_eq_smul_covMatrix`, `empSkew_eq_skewMatrix`,
     `empKurt_eq_kurtMatrix`, with PSD proofs `empCov_posSemidef` (`2 \le m`) and
     `empKurt_posSemidef` (`0 < m`).

5. **Grid cardinality off-by-one at `s = 40` (Section 4.3, `MVSK.tex:919`)**
   - **Discrepancy**: `MVSK.tex:919` reports `|\widehat{\Delta}_{[40]}| = 11480` for mesh
     denominator `s = 40`. The true cardinality of `\Delta^4_{[s]}` and `\widehat{\Delta}_{[s]}` is
     `\binom{s + 3}{3}`, giving `\binom{43}{3} = 12341` at `s = 40`; the value `11480 = \binom{42}{3}`
     is the cardinality at `s = 39` (`40` grid points per coordinate instead of `41`).
   - **Disproofs**: `card_hatDeltaGrid_40` (`= 12341`), `card_hatDeltaGrid_40_ne_11480` (`\ne 11480`),
     and `card_hatDeltaGrid_39` (`= 11480`), proved from the general formulas `card_simplexGrid4`
     and `card_hatDeltaGrid` in `ExperimentsAndGrid.lean`.

6. **Ideal-value sign omission in the Minkowski and signomial reformulation (`MVSK.tex:1255,1260`)**
   - **Discrepancy**: `MVSK.tex:1255` defines the utopia values as
     `f_k^* := \min_{w \in \Delta} (-1)^k f_k(w)` without an outer `(-1)^k` factor, and
     `MVSK.tex:1260` states the exponential constraints
     `\exp(v_k) = (-1)^k f_k(\exp(u)) + (-1)^{k+1} f_k^*`. For the maximized objectives
     `k \in \{1, 3\}`, omitting the outer `(-1)^k` flips `f_1^*` to `-\max_{\Delta} f_1` and
     `f_3^*` to `-\max_{\Delta} f_3`, making the signomial equality constraint infeasible.
   - **Disproof**: `Papers.arxiv_2302_10573.signomial_literal_ideal_infeasible_counterexample`
     (`ExperimentsAndGrid.lean`): for `n = 2`, `M = (1, 1)`, and `R = 0`,
     `mvskRawIdealLiteral M R \mu (\Delta^2) 0 = -1` and every `w \in \Delta^2` gives literal RHS
     `-2 < 0`, so no `(u, v)` satisfies the literal `MVSK.tex:1260` system.
   - **Repair**: Repaired ideal vector `mvskRawIdeal` (`(-1)^k \inf_{w \in S} (-1)^k f_k(w)` in
     1-based indexing), nonnegativity on compact domains (`signomial_rhs_nonneg_of_mem_portfolioSimplex`),
     specialized identity `signomial_minkowski_identity_mvsk`, strict-positivity / inhabitation
     witness `signomial_minkowski_mvsk_witness`, and MVSK neatness theorem
     `minkowskiScalarization_mvsk_isNeat_of_pos` concluding `MvskParetoOptimal`.
