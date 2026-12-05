# Linear Query Approximation Algorithms for Non-monotone Submodular Maximization under Knapsack Constraint

Lean 4 (`v4.36.0`) formalization of the theoretical results in `arXiv:2305.10292` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing `Cslib.Algorithms.Lean.Submodular` (`IsSubmodular`, `marginalGain`, `modularSum`, `IsKnapsackFeasible`), `Cslib.Query` (`FreeM`, `ValueQuery`, `UpperBound`), and `CslibFrontier.Foundations.Data.List.EraseDups`.

All sound theoretical results of the paper — Equation (2), Lemma 1, Algorithm 1 (`LA`) with Lemma 2 and Theorem 1, Algorithm 2 (`LAR`) with Theorem 2, Algorithm 3 (`DLA`) with Lemmas 3–4 and Theorem 3, and Algorithm 4 (`RLA`) with Lemma 5, feasibility, and `O(n log(1 / ε) / ε)` query complexity — are formally proved without `sorry`. The expected `(4 + ε)`-approximation claim of Theorem 4 (`theo:rla`) does not hold as stated and is formally refuted on an explicit valid instance (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Linear Query Approximation Algorithms for Non-monotone Submodular Maximization under Knapsack Constraint*
- **Author(s)**: Canh V. Pham, Tan D. Tran, Dung T. K. Ha, My T. Thai
- **Copyright**: Copyright © 2023 Canh V. Pham, Tan D. Tran, Dung T. K. Ha, My T. Thai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.10292 (`arXiv:2305.10292`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2305_10292.lean` — Top-level export module.
- `Papers/arxiv_2305_10292/Preliminaries.lean` — Randomized value-oracle query tree (`RandValProg`), finite-support `PMF` expectation API (`pmfExpect`), Eq. (2) (`le_union_add_union_of_disjoint`), `optValue`, and Lemma 1 (`buchbinder_lemma_2_2`).
- `Papers/arxiv_2305_10292/LA.lean` — Algorithm 1 (`laAlg`, `laQuery`), Lemma 2 (`la_lemma_2`), and Theorem 1 (`la_theorem_1_approx`, `la_theorem_1_optValue`, `la_theorem_1_queries`, `laQuery_upperBound`).
- `Papers/arxiv_2305_10292/LAR.lean` — Algorithm 2 (`larAlg`, `larProg`) and Theorem 2 (`lar_theorem_2_approx`, `lar_theorem_2_optValue`, `evalRandProg_larProg`, `lar_theorem_2_queries`).
- `Papers/arxiv_2305_10292/DLABase.lean` — Algorithm 3 (`dlaAlg`, `dlaQuery`) definitions, Phase 2 bracket lemmas, and Theorem 3 query complexity (`dla_theorem_3_queries`, `dlaQuery_upperBound`, `dla_theorem_3_queries_asymp`).
- `Papers/arxiv_2305_10292/DLA.lean` — Algorithm 3 feasibility (`dlaAlg_feasible`), Lemma 3 (`dla_lemma_3`), Lemma 4 (`dla_lemma_4`), and Theorem 3 deterministic `(6 + ε)`-approximation (`dla_theorem_3_approx`, `dla_theorem_3_optValue`).
- `Papers/arxiv_2305_10292/RLA.lean` — Algorithm 4 (`rlaAlg`, `rlaProg`), feasibility (`rlaAlg_feasible`), Lemma 5 (`rla_lemma_5_a`, `rla_lemma_5_b`, `rla_lemma_5_a_stopT`, `rla_lemma_5_b_stopT`), and Theorem 4 query complexity (`evalRandProg_rlaProg`, `rla_theorem_4_queries`, `rla_theorem_4_queries_asymp`).
- `Papers/arxiv_2305_10292/RLARefutationBase.lean` — Directed-star-cut submodular objective (`starCut`), exact binomial `PMF` moments and Chebyshev inequality (`chebyshev_binomSumPMF`), counterexample instance (`RLACexElem`, `cexF`, `cexCost`, `cexList`, `optValue_cex`), and Phase 1 tail decomposition.
- `Papers/arxiv_2305_10292/RLARefutation.lean` — Unconditional refutation of Theorem 4's expected `(4 + ε)`-approximation claim (`rla_theorem_4_counterexample`, `not_rla_theorem_4_approx`) and non-degenerate intended-domain non-vacuity witness (`standing_hypotheses_nonvacuous`).

## Refuted Key Results

- **Theorem 4 (`theo:rla`, `main.tex:513-516`, `arXiv:2305.10292`) — expected `(4 + ε)`-approximation of Algorithm 4 (`RLA`)**: Formally disproved under all Section 3 standing hypotheses and under standard Lean axioms by `Papers.arxiv_2305_10292.rla_theorem_4_counterexample` and `Papers.arxiv_2305_10292.not_rla_theorem_4_approx` (with non-vacuity witness `Papers.arxiv_2305_10292.standing_hypotheses_nonvacuous`). Downstream results not formalized (depend on refuted Theorem 4): none (Theorem 4 is the terminal theoretical claim of the paper; its feasibility and `O(n log(1 / ε) / ε)` query complexity are valid and proved in `Papers.arxiv_2305_10292.rlaAlg_feasible`, `Papers.arxiv_2305_10292.rla_theorem_4_queries`, and `Papers.arxiv_2305_10292.rla_theorem_4_queries_asymp`).

## Formalization Notes

### Expected `(4 + ε)`-Approximation Claim in Theorem 4 (`theo:rla`, `main.tex:513-516`, `arXiv:2305.10292`)

Algorithm 4 (`RLA`, `main.tex:441-479`) runs the randomized Algorithm 2 (`LAR`) once to obtain a random baseline `S'` with value `Γ = f(S')`, sets the initial Phase 1 density threshold to `θ₀ = 16.034 * Γ / (4 ε' B)`, scans the ground set in decreasing geometric thresholds adding each qualifying element independently with probability `1/2`, and returns the best candidate over `S'`, `S_j`, and Phase 2 prefix augmentations.

Theorem 4 (`main.tex:513-516`) asserts that for every `ε ∈ (0, 1)`, `RLA` returns a `(4 + ε)`-approximation in expectation. However, the single call to `LAR` only guarantees `E[Γ] ≥ opt / 16.034`, not a deterministic lower bound on `Γ`. On the explicit non-monotone directed-star-cut instance `cexF` over `RLACexElem` (`B = 1`, `ε = 1/2`, `m = 2,000,000`, `q = 200,000`, optimal value `optValue = 1.87 * m = 3,740,000` achieved by `cexOptSet = O_hit ∪ O_miss`):

1. With probability `p = √2 - 1 ≈ 0.4142`, the blocking element `k₀` enters `V_p` in `LAR`, collapsing `S' = {k₀}` and `Γ = 1`. Phase 1 then begins at `θ₀ = 80.17`, allowing the low-value decoy block `D` (density `100`) to qualify and fill the budget `B = 1` with high probability, yielding conditional expected value `< 102`.
2. On the complementary event `k₀ ∉ V_p` (probability `1 - p ≈ 0.5858`), `LAR` collects `≈ p m` items from `O_hit` and rejects `O_miss`, giving `Γ ≈ p m`. In Phase 1, `k₀` still qualifies first: with probability `1/2` it enters `S₁` and caps the output at `Γ ≈ 0.4142 m`, and with probability `1/2` it does not enter `S₁`, leaving every optimal item to enter `S_j` with probability at most `1/2`, so the conditional expectation is at most `≈ 0.6832 m`.
3. Combining both branches yields `E[f(RLA)] < 0.4003 m`, hence `(4 + 1/2) * E[f(RLA)] < 1.8014 m < 1.87 m = optValue`, proved unconditionally in `Papers.arxiv_2305_10292.rla_theorem_4_counterexample` and `Papers.arxiv_2305_10292.not_rla_theorem_4_approx` (with the non-vacuity of the shared standing hypotheses witnessed independently on `Fin 4` by `Papers.arxiv_2305_10292.standing_hypotheses_nonvacuous`).

Correspondingly, the analysis in `main.tex:517-608` treats `Γ ≥ opt / 16.034` as holding deterministically (`main.tex:523-530`) and drops the random stopping-time event indicator `I_{T = i}` when evaluating expectations at `main.tex:596-604`.

### Modeling Conventions

- **Phase 2 threshold count**: In Algorithms 3 and 4 (`main.tex:367, 466`), `Δ = ⌈log(1 / ε') / ε'⌉` is instantiated with base-2 logarithm `Real.logb 2` (`dlaDelta`, `rlaDelta`), ensuring `ε' (1 + ε')^Δ ≥ 1` across all `ε' ∈ (0, 1)`.
- **Exact query complexity**: Deterministic queries (`LA`, `DLA`) are formalized via `Cslib.Query.FreeM (ValueQuery α ℝ)` and `Cslib.Query.UpperBound`; randomized queries (`LAR`, `RLA`) are formalized via `RandValProg` pairing `ValueQuery α ℝ` with Bernoulli coin flips, with worst-case query bounds over all coin outcomes and arbitrary oracles.

## Result Coverage

| Source label (`main.tex`:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Eq. (2) (`ine:sub`, `main.tex:236-238`) | `le_union_add_union_of_disjoint` | Submodular `f`, `f ≥ 0`, disjoint `X, Y`, arbitrary `T` | `f(T) ≤ f(T ∪ X) + f(T ∪ Y)` | `Cslib.Algorithms.Lean.Submodular.IsSubmodular` | Exact binder parity; standard Lean axioms | `FAITHFUL` |
| Lemma 1 (`lem:sub2`, `main.tex:240-243`) | `buchbinder_lemma_2_2`, `buchbinder_lemma_2_2_union` | Submodular `f`, `f ≥ 0`, `p ∈ [0, 1]`, marginal inclusion `≤ p` | `E[f(S)] ≥ (1 - p) f(∅)` and `E[f(O ∪ S)] ≥ (1 - p) f(O)` | `IsSubmodular`, `pmfExpect`, `PMF` | Exact binder parity; standard Lean axioms | `FAITHFUL` |
| Algorithm 1 & Lemma 2 (`alg:la`, `lem:la1`, `main.tex:262-296`) | `laAlg`, `laQuery`, `laAlg_feasible`, `la_lemma_2` | Submodular `f`, `f ≥ 0`, `f ∅ = 0`, `B > 0`, `0 < c e ≤ B`, feasible `O` | Feasibility plus `f(O ∪ X) ≤ 6 f(S) + f(Y)` and `f(O ∪ Y) ≤ 6 f(S) + f(X)` | `IsSubmodular`, `modularSum`, `ValueQuery` | Exact binder parity; non-vacuous via `standing_hypotheses_nonvacuous` | `FAITHFUL` |
| Theorem 1 (`theo:la1`, `main.tex:297-300`) | `la_theorem_1_approx`, `la_theorem_1_optValue`, `eval_laQuery_oracleOf`, `la_theorem_1_queries`, `laQuery_upperBound` | Submodular `f`, `f ≥ 0`, `f ∅ = 0`, `B > 0`, `0 < c e ≤ B` | `optValue ≤ 19 f(laAlg)` and `≤ 3n + 4` value-oracle queries | `laAlg`, `laQuery`, `optValue`, `UpperBound` | Exact binder parity; non-vacuous via `standing_hypotheses_nonvacuous` | `FAITHFUL` |
| Algorithm 2 & Theorem 2 (`alg:laran`, `theo:lar`, `main.tex:301-331`) | `larAlg`, `larProg`, `larAlg_feasible`, `lar_theorem_2_approx`, `lar_theorem_2_optValue`, `evalRandProg_larProg`, `lar_theorem_2_queries` | Submodular `f`, `f ≥ 0`, `f ∅ = 0`, `B > 0`, `0 < c e ≤ B` | Feasibility, `optValue ≤ 16.034 E[f(larAlg)]`, and `≤ 2n + 3` queries | `larAlg`, `larProg`, `larP`, `larAlpha`, `pmfExpect`, `optValue` | Exact binder parity; non-vacuous via `standing_hypotheses_nonvacuous` | `FAITHFUL` |
| Algorithm 3 & Lemma 3 (`alg:dla`, `lem:dla1`, `main.tex:344-392`) | `dlaAlg`, `dlaQuery`, `dlaAlg_feasible`, `dla_lemma_3` | Submodular `f`, `f ≥ 0`, `f ∅ = 0`, `B > 0`, `ε ∈ (0, 1)`, `0 < c e ≤ B`, feasible `O` with all `c e < (1 - ε') B` | Clauses (a)–(d) on `f(S)`, `f(O ∪ X')`, and `f(O ∪ Y')` | `dlaAlg`, `dlaEps'`, `dlaDelta`, `modularSum` | Exact binder parity; non-vacuous via `standing_hypotheses_nonvacuous` | `FAITHFUL` |
| Lemma 4 (`lem:dla2`, `main.tex:393-400`) | `dla_lemma_4` | Same standing hypotheses with `∃ r ∈ O, c r ≥ (1 - ε') B` | Clauses (e)–(h) on `f(S)`, `f(O ∪ X')`, and `f(O ∪ Y')` | `dlaAlg`, `dlaEps'`, `modularSum` | Exact binder parity; non-vacuous via `standing_hypotheses_nonvacuous` | `FAITHFUL` |
| Theorem 3 (`theo:dla`, `main.tex:401-405`) | `dla_theorem_3_approx`, `dla_theorem_3_optValue`, `eval_dlaQuery_oracleOf`, `dla_theorem_3_queries`, `dlaQuery_upperBound`, `dla_theorem_3_queries_asymp` | Submodular `f`, `f ≥ 0`, `f ∅ = 0`, `B > 0`, `ε ∈ (0, 1)`, `0 < c e ≤ B` | `optValue ≤ (6 + ε) f(dlaAlg)` and `O(n log(1 / ε) / ε)` queries | `dlaAlg`, `dlaQuery`, `optValue`, `UpperBound` | Exact binder parity; non-vacuous via `standing_hypotheses_nonvacuous` | `FAITHFUL` |
| Algorithm 4 & Lemma 5 (`alg:rla`, `lem:rla1`, `main.tex:441-512`) | `rlaAlg`, `rlaProg`, `rlaAlg_feasible`, `rla_lemma_5_a`, `rla_lemma_5_b`, `rla_lemma_5_a_stopT`, `rla_lemma_5_b_stopT` | `f ∅ = 0` (plus standing hypotheses for feasibility) | Feasibility and exact martingale identities for `X_e`, `Y_e` at fixed `i` and stopping time `T` | `rlaAlg`, `rlaX`, `rlaY`, `rlaStopT`, `pmfExpect` | Exact binder parity; non-vacuous via `standing_hypotheses_nonvacuous` | `FAITHFUL` |
| Theorem 4 — query complexity & feasibility (`theo:rla`, `main.tex:513-518`) | `rlaAlg_feasible`, `evalRandProg_rlaProg`, `rla_theorem_4_queries`, `rla_theorem_4_queries_asymp` | `0 < xs.length`, `ε ∈ (0, 1)` (plus standing cost hypotheses for feasibility) | Feasibility and `O(n log(1 / ε) / ε)` worst-case value-oracle queries | `rlaAlg`, `rlaProg`, `maxValueQueries` | Exact binder parity; standard Lean axioms | `FAITHFUL` |
| Theorem 4 — expected `(4 + ε)`-approximation (`theo:rla`, `main.tex:513-516`) | `rla_theorem_4_counterexample`, `not_rla_theorem_4_approx` | All Section 3 standing hypotheses (`IsSubmodular`, `f ≥ 0`, `f ∅ = 0`, `B > 0`, `0 < c e ≤ B`, `ε ∈ (0, 1)`) | Negation: explicit instance `(cexF, cexCost, 1, cexList)` at `ε = 1/2` with `(4 + 1/2) E[f(RLA)] < optValue` | `rlaAlg`, `optValue`, `starCut`, `RLACexElem` | All standing hypotheses satisfied; standard Lean axioms | `SOURCE_REFUTED (disproved by Papers.arxiv_2305_10292.not_rla_theorem_4_approx; logged in README.md ## Formalization Notes)` |
