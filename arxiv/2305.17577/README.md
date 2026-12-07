# Reaching an equilibrium of prices and holdings of goods through direct buying and selling (`arXiv:2305.17577v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Deride, A. Jofré, and R. T. Rockafellar, *"Reaching an equilibrium of prices and holdings of goods through direct buying and selling"* (`arXiv:2305.17577v1`; source file `Trading.tex`, dated 23 January 2023).

## Source & Attribution

- **Title**: *Reaching an equilibrium of prices and holdings of goods through direct buying and selling*
- **Author(s)**: J. Deride, A. Jofré, R. T. Rockafellar
- **Copyright**: Copyright © 2023 J. Deride, A. Jofré, R. T. Rockafellar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.17577 (`arXiv:2305.17577v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All compiled definitions, lemmas, theorems, algorithms, and deterministic model analyses from Sections 2–5 are formalized in `namespace Papers.arxiv_2305_17577` on `EuclideanSpace ℝ (Fin (n + 1))` with numéraire money at index `0`.
- **Theorem 2 `(4.2)` discrepancy and repair**: The unamended bilateral utility-improvement inequality `(4.2)` of **Theorem 2** (`Trading.tex:942–954`) does not hold uniformly when seller and buyer premiums differ (`δ_{i₁ j} ≠ δ_{i₂ j}`). A genuine-carrier counterexample on admissible Cobb-Douglas utilities is proved in `Papers.arxiv_2305_17577.theorem2_unamended_counterexample`, and the sharp repaired statement (`μ δ_{i₁ j} min(δ_{i₁ j}, δ_{i₂ j})` and `μ δ_{i₂ j} min(δ_{i₁ j}, δ_{i₂ j})`, matching `(4.2)` whenever `δ_{i₁ j} = δ_{i₂ j}` and preserving all of **Theorem 3** and Algorithm 1 convergence) is proved in `Papers.arxiv_2305_17577.trading_utility_improvement_bound`. See [Formalization Notes](#formalization-notes) for full details.
- **Computational runs**: Random-order simulation outputs (Example 1 Table 2, the `n + 1 = 100` timing benchmark, Example 2 Tables 4–5 BTS runs, and the Table 7 float runs) report empirical Python simulations; the underlying model hypotheses, Walrasian linear system `(5.3)` with its exact rational solution for Example 2, and the structural boundary stagnation analysis for Example 3 are formally verified in `Papers/arxiv_2305_17577/ExamplesAndErrata.lean`.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2305_17577/Defs.lean) | Core definitions `(2.3)`, `(2.4)–(2.6)`, `(2.8)–(2.21)`, `(3.1)–(3.4)`, `(3.6)`, `(3.12)`, `(4.1)`, `(4.3)`, `(4.13)`, and `IsTradingTrajectory`. |
| [`MarginalUtility.lean`](Papers/arxiv_2305_17577/MarginalUtility.lean) | Section 2: convexity of `essentialOrthant`, strict monotonicity `(2.6)`, ray compactness `(2.7)`, seller/buyer derivatives and first-order characterizations `(2.11)–(2.21)`. |
| [`EquilibriumCharacterization.lean`](Papers/arxiv_2305_17577/EquilibriumCharacterization.lean) | Section 3: trade well-posedness, supply conservation `(3.12)`, strict Pareto step, **Theorem 1** (`(3.4)–(3.11)`), and First Welfare Theorem. |
| [`TradingBounds.lean`](Papers/arxiv_2305_17577/TradingBounds.lean) | Section 4 (part 1): compact convex invariant sets `(4.3)`, trajectory invariants, uniform derivative/Hessian bounds `(4.4)–(4.7)`, and sharpened **Theorem 2**. |
| [`Convergence.lean`](Papers/arxiv_2305_17577/Convergence.lean) | Section 4 (part 2) & Section 5 Algorithm 1: **Theorem 3** (`(4.10)–(4.13)`), extended zero-holding framework `(4.13)`, and `BTS` convergence & termination (`(5.1)`). |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2305_17577/ExamplesAndErrata.lean) | Section 5 & Theorem 2 Counterexample: Cobb-Douglas `(5.2)`, Walras system `(5.3)`, Examples 1–2 (`Tables 1`, `3`), Theorem 2 `(4.2)` counterexample, and Example 3 (`(5.4)–(5.9)`). |

## Source-to-Lean Correspondence

### Section 2: Marginal Utility and Price Thresholds (`Trading.tex:374–709`)

- Admissible holdings `(2.3)`, `(4.1)`, `(4.13)`: `essentialOrthant`, `positiveOrthant`, `restrictedEssentialOrthant`; convexity in `convex_essentialOrthant`, `convex_positiveOrthant`.
- Utility assumptions `(2.4)–(2.6)`: `IsAdmissibleUtility`, `strictMono_of_isAdmissibleUtility` `(2.6)`, `ray_upper_level_compact` `(2.7)`.
- Price thresholds `(2.8)`: `priceThreshold`, `priceThreshold_pos`, `priceThreshold_zero`, `priceThreshold_const_mul`.
- Seller problem `(2.9)–(2.15)`: `tradeStep`, `sellUtility`, `sellUtility_hasDerivAt`, `sellUtility_hasDerivAt_zero`, `seller_attractive_iff`, `IsSellerOptimalQty`, `sellerOptimalQty`, `exists_unique_sellerOptimalQty`, `sellerOptimalQty_threshold_spec`.
- Buyer problem `(2.16)–(2.21)`: `buyUtility`, `buyUtility_hasDerivAt`, `buyUtility_hasDerivAt_zero`, `buyer_attractive_iff`, `IsBuyerOptimalQty`, `buyerOptimalQty`, `exists_unique_buyerOptimalQty`, `buyerOptimalQty_threshold_eq`.

### Section 3: Bilateral Trading and Theorem 1 (`Trading.tex:711–875`)

- Bid-ask spreads & trades `(3.1)–(3.3)`: `askPrice`, `bidPrice`, `IsTradeAvailable`, `tradeQuantity`, `executeTrade`, `executeTrade_ne_agents`, `trade_price_bounds`, `tradeQuantity_pos`, `executeTrade_mem_essentialOrthant`, `executeTrade_strict_pareto_step`, `executeTrade_threshold_activated`.
- Supply conservation `(3.12)`: `totalSupply`, `executeTrade_totalSupply`.
- No-trade / unblocked conditions `(3.4)`, `(3.7)–(3.11)`: `IsNoTradeState`, `IsUnblockedState`, `isUnblockedState_iff_threshold_ge`, `equilibriumPrices` `(3.5)`, `isUnblockedState_iff_equal_max_threshold`, `budgetValue`, `budget_optimality_iff_threshold_conditions`.
- **Theorem 1** (`Trading.tex:766–791`): `IsPriceHoldingsEquilibrium` `(3.6)`, `theorem1_unblocked_is_equilibrium` (forward), `theorem1_equilibrium_is_unblocked` (converse), and `theorem1_equilibrium_prices_eq` (price formula `(3.5)` / `(3.11)`).
- First Welfare Theorem (`Trading.tex:332–336, 1135–1137`): `IsParetoOptimal`, `equilibrium_is_paretoOptimal`.

### Section 4: Bounds, Convergence, and Extension (`Trading.tex:878–1210`)

- Compact invariant sets `(4.3)`: `holdingInvariantSet`, `convex_holdingInvariantSet`, `isCompact_holdingInvariantSet`, `IsTradingTrajectory`, `trajectory_invariants`.
- Uniform bounds `(4.4)–(4.7)`: `ray_quadratic_lower_bound`, `exists_uniform_trading_curvature_bound`.
- **Theorem 2** (repaired `(4.2)` and `(4.8)–(4.9)`): `trading_utility_improvement_bound` (and literal counterexample `theorem2_unamended_counterexample`).
- **Theorem 3** (`Trading.tex:1051–1063`, `(4.10)–(4.13)`): `theorem3_finite_trades_at_fixed_premiums`, `theorem3_no_trade_threshold_gap` `(4.10)`, `admissibleUtility_strict_midpoint_of_eq`, `theorem3_convergence_to_equilibrium`.
- Zero-holding boundary extension `(4.13)` (`Trading.tex:1192–1210`): `IsExtendedUtility`, `isExtendedUtility_univ_empty`, `convex_restrictedEssentialOrthant`, `restrictedEssentialOrthant_eq_inter_subspace`, `restrictedEssentialOrthant_pos_off_inert`, `restrictedEssentialOrthant_no_inert_trade`, `restrictedEssentialOrthant_no_trade_thresholds`, `restrictedEssentialOrthant_equilibriumPrices_pos`, `restrictedEssentialOrthant_unblocked_iff`.

### Section 5: Algorithm 1 (`BTS`) and Examples 1–3 (`Trading.tex:1213–1617`)

- Algorithm 1 (`BTS`) and `(5.1)`: `btsAveragePrice`, `btsPriceStdDev`, `IsBTSTrajectory`, `isBTSTrajectory_isTradingTrajectory`, `isBTSTrajectory_delta_tendsto_zero`, `bts_convergence_and_termination`.
- Cobb-Douglas utilities `(5.2)` & Walras linear system `(5.3)`: `cobbDouglasUtility`, `cobbDouglasUtility_partialDeriv`, `cobbDouglasUtility_priceThreshold`, `cobbDouglasUtility_isAdmissibleUtility`, `walrasNormalizedExponents`, `IsWalrasCobbDouglasSolution`, `walrasEquilibriumHoldings`, `walrasCobbDouglas_totalSupply`, `walrasCobbDouglas_isPriceHoldingsEquilibrium`.
- **Example 1** (`Table 1`): `example1Exponents`, `example1InitHoldings`, `example1_joint_hypotheses`.
- **Example 2** (`Tables 3–5`): `example2Exponents`, `example2InitHoldings`, `example2_joint_hypotheses`, `example2_walras_solution_exists` (exact rational solution matching `Tables 4` and `5`).
- **Example 3** (`(5.4)–(5.9)`, `Tables 6–7`, `Trading-Fig1.pdf`, `Trading-Fig2.pdf`): `separableQuadUtility`, `separableQuadUtility_contDiffOn`, `separableQuadUtility_concaveOn`, `separableQuadUtility_partialDeriv_pos`, `separableQuadUtility_priceThreshold`, `separableQuadUtility_sellUtility_eq`, `separableQuadUtility_sellFeasible_iff`, `separableQuadUtility_buyUtility_eq`, `separableQuadUtility_buyFeasible_iff`, `example3_boundary_stagnation_mechanism`, `example3_boundary_satisfies_equilibrium_threshold`.

## Source Notes and Numerical Table Observations

- **Minor TeX subscript typos faithfully interpreted**: `Trading.tex:745` prints `\pi_k` for `\pi_j` in `(3.2)`; `Trading.tex:894` omits subscript `j` in `p_{i_2, }^-`; `Trading.tex:1399` prints `j-1,\ldots,n` for `j=1,\ldots,n` in `(5.3)`; and `Trading.tex:1391–1396` omits the factor `\tilde p_0` on `x_{i0}^0`, reuses `j` as summation index, and prints `x_{il}^0` for `x_{ik}^0` in the Walrasian linear system. Notice that substituting the exact rational `pTilde` and `pBarW` from `example2_walras_solution_exists` (which solves `IsWalrasCobbDouglasSolution` with `\tilde p_0` included) recovers the Walras entries in `Table 4` (`\bar p_1^W \approx 0.4921`, `\bar p_2^W \approx 0.4614`) and `Table 5` (`(13.02, 0.48, 0.50)` and `(6.62, 82.23, 9.16, 7.06, 4.13, 86.82)`) to four significant digits.
- **Example 3 Table 6 and Figures 1–2**: The caption of `Table 6` (`Trading.tex:1522–1523`) describes utility parameters and initial holdings (`\mu^\nu = 3\nu`), whereas its body repeats the `\nu = 0` and stalled price rows from `Table 7`; accordingly, `ExamplesAndErrata.lean` formalizes Example 3 parametrically over arbitrary parameters `(α_i, a_{ij}, b_{ij}, s_j)` satisfying `(5.4)–(5.5)`. In `Trading-Fig1.pdf` and `Trading-Fig2.pdf`, the stalled trajectory labeled `Trial 1` corresponds to `\nu = 2` in `Table 7` (ending at `(x̄_1)_1 = 0` with `p_{1,1} = 17.4484 < 21.0987 = p_{2,1}` and `p_{1,2} = p_{2,2} = 15.7335`). As recorded in `example3_boundary_satisfies_equilibrium_threshold`, at `p̄ = (1, 21.0987, 15.7335)` this boundary allocation already satisfies Theorem 1's equilibrium inequality `(3.11)`, while stalling Algorithm 1's equal-threshold `stdev < ε_p` stopping check (`example3_boundary_stagnation_mechanism`).

## Formalization Notes

Formalization notes for J. Deride, A. Jofré, and R. T. Rockafellar, *"Reaching an equilibrium of prices and holdings of goods through direct buying and selling"* (`arXiv:2305.17577v1`; compiled source `Trading.tex`, Version of 23 January 2023).

### Modeling Conventions and Standing Assumptions

- **Boundary $C^2$ regularity (`IsAdmissibleUtility`, `Defs.lean:103–112`; `IsExtendedUtility`, `Convergence.lean:571–585`)**: Footnote 1 (`Trading.tex:459–462`) interprets $C^2$ regularity at boundary points of $X_i = \mathrm{essentialOrthant}(J_i)$ as requiring the first and second derivatives on the interior $\mathbb{R}^{n+1}_{++}$ to extend uniquely to $X_i$. Because `partialDeriv` and the second-order conditions use unconstrained Fréchet derivatives (`fderiv`), `IsAdmissibleUtility` and `IsExtendedUtility` model this regularity via an open neighborhood `U` with `essentialOrthant J ⊆ U` and `ContDiffOn ℝ 2 u U`. Whenever all goods are essential (`J = Set.univ`, assumption `(4.1)` at `Trading.tex:925–927`, used in Theorems 2–3, Algorithm 1, and Examples 1–2), `essentialOrthant Set.univ = positiveOrthant n` is already open, so this condition coincides identically with $C^2$ regularity on $X_i$; for partial essential-goods sets such as Example 3 (`J = {0}`), the separable utility `separableQuadUtility` extends naturally to `{x | 0 < x.ofLp 0}`.
- **Positive total supply in Theorem 1 (`theorem1_equilibrium_prices_eq`, `EquilibriumCharacterization.lean:783–791`)**: Section 2 (`Trading.tex:538–539`) adopts the standing assumption that every good has positive total supply (`0 < totalSupply x j`). In an equilibrium `(x̄, p̄)` where a good `j ≠ 0` has `totalSupply x̄ j = 0` (`x̄_{ij} = 0` for all `i`), condition `(3.11)` only constrains `p_{ij}(x̄_i) ≤ p̄_j` and does not force `p̄_j = max_i p_{ij}(x̄_i)`. Accordingly, `theorem1_equilibrium_prices_eq` proves `equilibriumPrices u x̄ j ≤ p̄_j` unconditionally and states `0 < totalSupply x̄ j` explicitly for the equality `p̄_j = equilibriumPrices u x̄ j`, while `theorem1_unblocked_is_equilibrium` and `theorem1_equilibrium_is_unblocked` remain free of supply hypotheses.

### Statement Discrepancy: Theorem 2, Eq. `(4.2)` (`Trading.tex:942–954`)

#### Compiled Claim

Under the Section 2 utility assumptions `(2.4)–(2.6)` strengthened by `(4.1)` (`X_i = ℝ^{n+1}_{++}` for all agents `i`), Theorem 2 asserts that there exists `μ > 0`, depending only on the utilities `u_i` and initial holdings `x_i^0`, such that whenever a bilateral trade in good `j` occurs between seller `i₁` (with premium `δ_{i₁ j} > 0`) and buyer `i₂` (with premium `δ_{i₂ j} > 0`), the post-trade holdings `x'_{i₁}` and `x'_{i₂}` satisfy
$$
  u_{i₁}(x'_{i₁}) \geq u_{i₁}(x_{i₁}) + \mu\,\delta_{i₁ j}^2,
  \qquad
  u_{i₂}(x'_{i₂}) \geq u_{i₂}(x_{i₂}) + \mu\,\delta_{i₂ j}^2.
$$

#### Discrepancy and Mechanism

The proof of Theorem 2 (`Trading.tex:956–1043`) bounds the seller's and buyer's *individual* unconstrained ray maximizations `(4.8)–(4.9)` (`ξ_j^+(x_{i₁}, π_j)` and `ξ_j^-(x_{i₂}, π_j)`), giving utility improvements `≥ μ δ_{i₁ j}^2` and `≥ μ δ_{i₂ j}^2` along the two separate optimal rays. However, the executed trade in `(3.3)` moves both agents by the smaller quantity `ξ_j = min{ξ_j^+(x_{i₁}, π_j), ξ_j^-(x_{i₂}, π_j)}`. When `δ_{i₂ j} ≪ δ_{i₁ j}`, the buyer's optimal quantity `ξ_j^-` is `O(δ_{i₂ j})`, capping the executed trade quantity `ξ_j` at `O(δ_{i₂ j})`. Consequently, the seller's actual utility gain `u_{i₁}(x'_{i₁}) - u_{i₁}(x_{i₁})` is `O(δ_{i₂ j})` and cannot satisfy a uniform `μ δ_{i₁ j}^2` lower bound as `δ_{i₂ j} → 0^+` while `δ_{i₁ j}` remains bounded away from `0`.

#### Formal Counterexample

In `Papers/arxiv_2305_17577/ExamplesAndErrata.lean`, the theorem `Papers.arxiv_2305_17577.theorem2_unamended_counterexample` (proved strictly under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) refutes the literal universally quantified statement of `(4.2)` using genuine admissible utilities satisfying all standing and local hypotheses of Theorem 2:

- `m = 2` agents, `n = 1` non-money good (`ℝ^2_{++}`),
- symmetric Cobb-Douglas utilities `u_0(x) = u_1(x) = x_0^{1/4} x_1^{1/4}` (`cobbDouglasUtility_isAdmissibleUtility`),
- current and initial holdings `x = x^0` with `x_0^0 = (1, 1)` and `x_1^0 = (2, 1)`,
- given any claimed `μ > 0`, premiums `δ_{0,1} = 1 - δ_2` and `δ_{1,1} = δ_2 / 2` where `δ_2 = min(1 / 4, μ / 2)`, and trade price `π = 2 - δ_2 / 2`.

At these parameters, `1 + (1 - δ_2) = 2 - δ_2 < 2 - δ_2 / 2 = π ≤ 2 - δ_2 / 2` makes the trade available, while the buyer's optimal quantity is `ξ_1^- = δ_2 / (4 π) ≤ δ_2 / 7`. Hence the executed trade quantity satisfies `ξ ≤ δ_2 / 7`, bounding the seller's utility gain by `δ_2 / 28 ≤ μ / 56 < (9 / 16) μ ≤ μ δ_{0,1}^2`.

#### Sharp Repair and Downstream Completeness

In `Papers/arxiv_2305_17577/TradingBounds.lean`, `Papers.arxiv_2305_17577.trading_utility_improvement_bound` proves the sharp bound preserving both `(4.8)–(4.9)` and the executed-trade step:

- each agent's *individual* optimal ray trade `(2.14)` / `(2.20)` improves utility by at least `μ δ_{i₁ j}^2` and `μ δ_{i₂ j}^2`, respectively; and
- the *executed* bilateral trade `(3.3)` improves both agents' utilities by at least
  $$
    \mu\,\delta_{i₁ j}\,\min(\delta_{i₁ j}, \delta_{i₂ j})
    \quad\text{and}\quad
    \mu\,\delta_{i₂ j}\,\min(\delta_{i₁ j}, \delta_{i₂ j}).
  $$

This recovers `(4.2)` whenever `δ_{i₁ j} = δ_{i₂ j}` (in particular, in Algorithm 1 when uniform premiums are scaled by `λ`) as well as for whichever party has the smaller premium, and yields `μ δ_min^2` whenever all active premiums are bounded below by `δ_min > 0`. Every downstream theorem in Section 4 (`theorem3_finite_trades_at_fixed_premiums`, `theorem3_convergence_to_equilibrium`) and Section 5 (`bts_convergence_and_termination`) is therefore preserved and proved in full in `Papers/arxiv_2305_17577/Convergence.lean`.
