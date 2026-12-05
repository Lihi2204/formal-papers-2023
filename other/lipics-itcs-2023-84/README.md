# Fractional Certificates for Bounded Functions (`lipics-itcs-2023-84`)

Lean 4 (`v4.36.0`) formalization of *Fractional Certificates for Bounded Functions* by Shachar Lovett and Jiapeng Zhang (LIPIcs ITCS 2023, DOI `10.4230/LIPIcs.ITCS.2023.84`). All formalizable definitions and theorems of the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); Conjectures 1, 32, and 37 are modeled as explicit `Prop` predicates, and the reductions among them (Claims 33 and 38) are proved unconditionally as implications between those predicates.

## Source & Attribution

- **Title**: *Fractional Certificates for Bounded Functions*
- **Author(s)**: Shachar Lovett, Jiapeng Zhang
- **Copyright**: Copyright © Shachar Lovett and Jiapeng Zhang (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2023-84`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.84; LIPIcs ITCS 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Main Results

- [`Defs.lean`](Papers/lipics_itcs_2023_84/Defs.lean): Bounded Boolean-cube functions (`IsBoundedCube`, `HasDegreeLe` via `CslibFrontier.Foundations.BooleanAnalysis.LowDegree`), `ε`-sensitive blocks (`sensBlocksEps`), block sensitivity (`bsEps`, `bs`), fractional block sensitivity (`fbsEps`, via `pSmooth`), fractional certificate complexity (`fcEps`, via `pCover`), certificate complexity (`certEps`), convex-hull distances (`l2DistConv`, `lInftyDistConv`), small-block sensitivity (`IsSmallSensitive`), Boolean-cube conditioning (`subcube`, `condVar`), set influences (`infSet`, `maxInfSet`), and the open conjecture predicates (`AaronsonAmbainisConjecture`, `SmallCoalitionConjecture`, `TalagrandLInftyConjecture`).
- [`FractionalDuality.lean`](Papers/lipics_itcs_2023_84/FractionalDuality.lean): LP minimax duality (`pSmooth_eq_pCover`, `fbsEps_eq_fcEps`), the chain `bsEps ≤ fbsEps = fcEps ≤ certEps`, the product-of-intersections smooth distribution construction, and Example 9 (`example9_avg_bounds`).
- [`TalagrandCube.lean`](Papers/lipics_itcs_2023_84/TalagrandCube.lean): Talagrand's convex-distance inequality on `{0, 1}^n` (`talagrand_cube`, Theorem 31), proved inductively via the exponential-moment bound `sum_exp_l2DistSqConv_le`.
- [`IntegralityGap.lean`](Papers/lipics_itcs_2023_84/IntegralityGap.lean):
  - **Lemma 14** (`bs_le_four_mul_sq_degree`): `BS(f) ≤ 4 d^2` for `[0, 1]`-valued degree-`d` functions via symmetrization and Markov Brothers' inequality.
  - **Lemma 24** (`fbsEps_div_sqrt_le_bsEps`): `FBS_{3ε}(f) / √(FBS_ε(f)) ≤ 8 max(BS_ε(f), 1)`.
  - **Claim 25** (`claim25_literal_false`, `claim25_standing_nonvacuity`, `claim25_repaired`): counterexample at `n = 3` and repaired bound on `t ∈ [1, 3 (log_2 n)^4]`.
  - **Lemma 23**, **Theorem 15** (`fcEps_le_of_bs`), and **Theorem 13 / Theorem 2** (`fcEps_le_of_degree`, `theorem2_fcEps_degree_bound`): `FC_ε(f) ≤ 84934656 max(d, 1)^8 (log_2 n)^{16} / ε^4` for `2 ≤ n`.
- [`SmallSensitiveBlock.lean`](Papers/lipics_itcs_2023_84/SmallSensitiveBlock.lean):
  - **Lemma 28** (`inv_fcEpsAt_le_lInftyDistConv`) and **Lemma 29** (`sqrt_mul_lInftyDistConv_le_l2DistConv`).
  - **Claim 30** (`cubeVar_le_of_prob_ge`, `tail_card_ge_of_le_cubeVar`).
  - **Theorem 27 / Theorem 3** (`theorem27_smallSensitive_density`) and **Corollary 4** (`corollary4_smallSensitive_deg`).
- [`BoundedJunta.lean`](Papers/lipics_itcs_2023_84/BoundedJunta.lean): Total influence bound (`totalInfluence_le_degree`), L1 gradient bound (`sum_abs_derivative_le_two_mul_sq_degree`), coordinate-query potential identity (`half_sum_totalInfluence_update`), and bounded-function DFKO junta approximation (`dfko_junta_approx`).
- [`Conjectures.lean`](Papers/lipics_itcs_2023_84/Conjectures.lean): **Claim 33** (`aaronsonAmbainis_implies_smallCoalition`, `smallCoalition_implies_aaronsonAmbainis`, `aaronsonAmbainis_iff_smallCoalition`), proving equivalence of Conjecture 1 and Conjecture 32 via `avgBs_le_four_mul_sq_degree` and variance-based decision-tree grafting.
- [`HammingExamples.lean`](Papers/lipics_itcs_2023_84/HammingExamples.lean): **Example 34** (`example34_subcubes`) showing that high set influence blocks `L_∞` proximity, and **Example 35** (`example35_hamming_balls`) constructing complementary Hamming balls with small set influences and interior/boundary `L_∞` convex-hull distance separation.
- [`TalagrandLInfty.lean`](Papers/lipics_itcs_2023_84/TalagrandLInfty.lean): **Claim 38** (`talagrandLInfty_implies_aaronsonAmbainis`, `talagrandLInfty_implies_smallCoalition`) and the joint intended-domain witness (`witness_intended_domain`).

## Formalization Notes

1. **Claim 25 (`t ≤ (log_2 n)^4` interval endpoint at small `n`)**:
   - The source text writes that repeated factor-`3` scaling produces an index `t ≤ (log_2 n)^4` (using base-`2` logarithms in `theorem2_fcEps_degree_bound` / Theorem 15). At `n = 3`, `(log_2 3)^4 < 6.4`, whereas `m = 1` gives `t = 3^m = 3` and the first step reaching `3^1` vs `3^2` requires checking up to `3 * (log_2 n)^4`.
   - `Papers.lipics_itcs_2023_84.claim25_literal_false` exhibits a concrete `[0, 1]`-valued `f : BitString 3 → ℝ` and `ε = 1 / 4` satisfying all standing hypotheses (`Papers.lipics_itcs_2023_84.claim25_standing_nonvacuity`) for which `FBS_{3ε/t}(f)^{4/3} < FBS_{ε/t}(f)` on the entire interval `1 ≤ t ≤ (log_2 3)^4`.
   - Extending the upper endpoint to `1 ≤ t ≤ 3 * (log_2 n)^4` (`Papers.lipics_itcs_2023_84.claim25_repaired`) preserves every asymptotic polynomial constant in `Lemma 23`, `Theorem 15`, `Theorem 13`, and `Corollary 4`.
2. **Claim 30 (`0 ≤ a` nonnegativity hypothesis)**:
   - The variance bound `Var[X] ≤ 2 * (a + b)` for `X : {0, 1}^n → [0, 1]` with `Pr[X ≥ 𝔼[X] + a] ≤ b` requires `0 ≤ a` (already satisfied in all applications inside `Theorem 27` and `Claim 38`), which is stated explicitly in `cubeVar_le_of_prob_ge` and `tail_card_ge_of_le_cubeVar`.
3. **Claim 33 (self-contained proof of Conjecture 32 → Conjecture 1)**:
   - Rather than appealing to an external theorem for average block sensitivity of bounded degree-`d` polynomials, `Conjectures.lean` proves `avgBs_le_four_mul_sq_degree` directly via symmetrization and Markov Brothers' inequality, and constructs the approximating decision tree by recursive variance-reduction grafting (`DecisionTree.graft`).
4. **Claim 38 (dimension reduction and band-partition pigeonhole)**:
   - Applying Lemma 28 directly on `n` coordinates introduces a `(log n)^{16}` factor from `Theorem 13`. In `TalagrandLInfty.lean`, `dfko_junta_approx` compresses any `IsBoundedCube` degree-`d` function to `m = poly(d, 9^d, 1/ε)` coordinates (`junta_compress`), so `log m` is polynomial in `(d, 1/ε)`.
   - To avoid union-bounding over the exponentially many (`~ 9^d`) compressed coordinates when constructing low-influence level sets `X, Y`, `high_influence_of_talagrandLInfty` partitions the candidate threshold windows `[μ + ε', μ + 2ε']` and `[μ - 2ε', μ - ε']` into `M = poly(d, 1/ε)` sub-intervals and applies pigeonhole + Chebyshev's inequality across coordinates simultaneously.
