# Forgetting 1-Limited Automata (`arXiv:2307.16700v1`)

Lean 4 formalization of *Forgetting 1-Limited Automata* by Giovanni Pighizzini and Luca
Prigioniero (`arXiv:2307.16700v1`, DOI `10.4204/EPTCS.388.10`), proved unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero
`admit`, zero `native_decide`, and zero megatheorems.

## Source & Attribution

- **Title**: *Forgetting 1-Limited Automata*
- **Author(s)**: Giovanni Pighizzini, Luca Prigioniero
- **Copyright**: Copyright © 2023 Giovanni Pighizzini, Luca Prigioniero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.16700v1 (`arXiv:2307.16700v1`); DOI: https://doi.org/10.4204/EPTCS.388.10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2307_16700` and are re-exported by
[`Papers/arxiv_2307_16700.lean`](Papers/arxiv_2307_16700/).

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2307_16700/Defs.lean) | Binary alphabet `BinSym`, `ForgettingLA` (`F-1-LA`), `TwoWayFA` (`2NFA`/`2DFA`), frontier invariant, run transport |
| [`Landau.lean`](Papers/arxiv_2307_16700/Landau.lean) | Landau's function `landau` (`F(n)`), `primePowSum`, exact values `F(12) = F(13) = 60` |
| [`Fooling.lean`](Papers/arxiv_2307_16700/Fooling.lean) | Myhill–Nerode bound, Birget's `1NFA` fooling-set bound, and **Lemma 1** (`lemma:fooling`) |
| [`DigraphPeriod.lean`](Papers/arxiv_2307_16700/DigraphPeriod.lean) | Finite digraph periodicity (SCC saturation and Brauer–Frobenius bound) |
| [`TransTable.lean`](Papers/arxiv_2307_16700/TransTable.lean) | Frozen-tape excursions `ZExcursion`, `transTable`, first-reachability decomposition |
| [`UnaryTwoWay.lean`](Papers/arxiv_2307_16700/UnaryTwoWay.lean) | Chrobak-style periodicity for nondeterministic unary two-way excursions |
| [`DetPeriod.lean`](Papers/arxiv_2307_16700/DetPeriod.lean) | Deterministic unary two-way transition-table periodicity (`0 < ℓ ≤ F(n)`) |
| [`ToOneWay.lean`](Papers/arxiv_2307_16700/ToOneWay.lean) | **Theorem 1** (`th:upperBoundF-LA`) and **Theorem 7** (`th:upperBoundDF-LA`) |
| [`SweepDivisibility.lean`](Papers/arxiv_2307_16700/SweepDivisibility.lean) | Prime-power factorization list and sweeping `2NFA` length-divisibility intersection |
| [`SweepFLA.lean`](Papers/arxiv_2307_16700/SweepFLA.lean) | Sharp sweeping `F-1-LA`/`D-F-1-LA` state-reuse intersection (`fla_inter_len_repaired`) |
| [`MarkedSweep.lean`](Papers/arxiv_2307_16700/MarkedSweep.lean) | `(n + 1)`-state end-marked sweeping construction and lower-bound transfer for Corollaries 2 and 4 |
| [`CaseOneDisproof.lean`](Papers/arxiv_2307_16700/CaseOneDisproof.lean) | General `F-1-LA` state-count obstructions for un-marked state reuse |
| [`MeyerFischer.lean`](Papers/arxiv_2307_16700/MeyerFischer.lean) | `L_{n, ℓ}`, Figure 1 automaton, **Theorem 2**, **Theorem 3**, and repaired **Corollary 1** |
| [`MeyerFischerLower.lean`](Papers/arxiv_2307_16700/MeyerFischerLower.lean) | **Theorems 4–6**, **Corollary 2**, and counterexamples for Theorem 3 Item 2 and Corollary 1 |
| [`DeterministicOptimality.lean`](Papers/arxiv_2307_16700/DeterministicOptimality.lean) | `J_{n, ℓ}`, Remark (line 903), **Theorems 8–9**, **Corollaries 3–4**, and counterexamples |
| [`TwoWaySeparation.lean`](Papers/arxiv_2307_16700/TwoWaySeparation.lean) | `E_n`, **Theorem 10** (`th:2DFA->F`), and explicit joint non-vacuity witnesses |
| [`TwoWaySeparationH.lean`](Papers/arxiv_2307_16700/TwoWaySeparationH.lean) | `H_{n, ℓ}`, Footnote (line 1120) `1NFA` lower bound, and **Theorem 11** |

## Theorem & Result Mapping

Line references refer to `main.tex` of `arXiv:2307.16700v1`.

| Paper item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 2 definitions, `F(n)` (`e:estF`, L379) | `ForgettingLA`, `TwoWayFA`, `landau`, `primePowSum` | Faithful |
| **Theorem 1** (`th:upperBoundF-LA`, L407) | `fla_to_oneWayNFA`, `fla_to_oneWayDFA` | Faithful |
| Figure 1 (`fig:mf`, L600) & `L_{n, ℓ}` | `meyerFischerNFA`, `meyerFischerLang`, `langL` | Faithful |
| **Theorem 2** (`th:Lnl-upperbound1`, L606) | `langL_oneWayDFA`, `langL_oneWayNFA` | Faithful |
| **Theorem 3** Item 1 (`th:Lnl-upperbound2`, L625) | `langL_sweeping_twnfa` | Faithful |
| **Theorem 3** Item 2 (`th:Lnl-upperbound2`, L625) | `not_exists_fla_langL_five_six`, `langL_sweeping_fla_repaired` | Repaired (see Notes) |
| **Theorem 3** Item 3 (`th:Lnl-upperbound2`, L625) | `langL_sweeping_twdfa`, `langL_sweeping_twdfa_all` | Faithful (`1 < ℓ`; all `0 < ℓ` via L662) |
| **Corollary 1** (`cor:Lnl-upperbound3`, L675) | `not_exists_fla_langL_landau_thirteen`, `langL_landau_fla_repaired` | Repaired (see Notes) |
| **Theorem 4** (`th:Lnl-lowerbound`, L690; Footnote L793) | `langL_oneWayDFA_lowerbound`, `mf_not_mem_b_cons` | Faithful |
| **Theorem 5** (`th:Lnl-lowerboundNFA`, L804) | `langL_oneWayNFA_lowerbound` | Faithful |
| **Theorem 6** (`thÑLnF(n)-lowerbound`, L818) | `langL_landau_lowerbound` | Faithful |
| **Corollary 2** (L849) | `corollary_two_fla_optimal` | Faithful (verbatim via `MarkedSweep`) |
| **Theorem 7** (`th:upperBoundDF-LA`, L866) | `dfla_to_oneWayDFA` | Faithful |
| Remark on `J_{n, ℓ}` `1DFA` upper bound (L903) | `langJ_oneWayDFA` | Faithful |
| **Theorem 8** (`th:lbJ`, L910) | `langJ_oneWayNFA_lowerbound`, `langJ_oneWayDFA_lowerbound` | Faithful |
| **Theorem 9** (`th:Jnl-LF`, L934) | `langJ_sweeping_twdfa`, `not_exists_fla_langJ_of_le`, `not_exists_fla_langJ_three_two`, `langJ_sweeping_dfla_repaired` | `2DFA` faithful; `D-F-1-LA` repaired (see Notes) |
| **Corollary 3** (`cor:Jnl-LF`, L958) | `not_exists_fla_langJ_landau_twelve`, `langJ_landau_dfla_repaired` | Repaired (see Notes) |
| **Corollary 4** (L968) | `corollary_four_dfla_optimal` | Faithful (verbatim via `MarkedSweep`) |
| **Lemma 1** (`lemma:fooling`, L1004) | `fla_card_ge_of_foolingSet` | Faithful |
| **Theorem 10** (`th:2DFA->F`, L1036) | `langE_twdfa_upperbound`, `langE_fla_lowerbound`, `theorem_ten_twdfa_vs_fla` | Faithful |
| **Theorem 11** (L1073) | `langH_landau_dfla` | Faithful |
| Footnote `1NFA` lower bound for `H_{n, ℓ}` (L1120) | `langH_oneWayNFA_lowerbound` | Faithful |
| Joint non-vacuity witnesses | `nonvacuity_forgettingLA`, `nonvacuity_twoWayFA` | Non-degenerate 2-state witnesses |

## Formalization Notes

During formalization of `arXiv:2307.16700v1`, a subtle boundary interaction was observed in the
state-reuse upper bounds for forgetting 1-limited automata (`F-1-LA` / `D-F-1-LA`) when no
dedicated end-of-word symbol is appended to the input alphabet.

In the paper's construction (Section 4, `th:Lnl-upperbound2`, `main.tex:625–673`; and Section 5,
`th:Jnl-LF`, `main.tex:934–956`), the automaton simulates an `n`-state first-sweep automaton `A`
(whose unique start and accepting state is `0`) on the input cells while overwriting each cell with
the frozen symbol `Z`, and then checks `ℓ ∣ |w|` via `r = ℓ.primeFactors.card` sweeping modulo
counters on the frozen tape, reusing the `n` states of `A`. On the first sweep, however, reaching
the right endmarker `◁` in any non-accepting state `q ∈ {1, …, n - 1}` of `A` must reject
immediately (otherwise words outside `L(A)` would enter the divisibility sweeps and be falsely
accepted). Unlike a `2NFA`/`2DFA` (which keeps the states of the first sweep disjoint from those
of the subsequent divisibility sweeps), in a state-reusing `F-1-LA`/`D-F-1-LA` the right endmarker
`◁` is never overwritten with `Z`, so transitions on `◁` cannot distinguish the first sweep from
later sweeps unless the left-to-right divisibility-check states that transition on `◁` are kept
disjoint from `{1, …, n - 1}`. There are `⌈r / 2⌉` such right-endmarker-active states across the
`r` prime-power sweeps (one per odd-indexed left-to-right sweep, plus the final traversal state
when `r` is odd). Consequently, for un-marked inputs over `{a, b}`, any state-reuse `F-1-LA` must
separate those `⌈r / 2⌉` states from the `n - 1` non-accepting first-sweep states unless the
first-sweep automaton has fewer than `n` distinguishable classes.

We formalize both exact counterexamples to the literal state counts stated in the source and the
sharp repaired upper bounds, all proved unconditionally under standard Lean axioms:

1. **Theorem 3, Item 2 (`th:Lnl-upperbound2`, `main.tex:625–637`, `arXiv:2307.16700v1`)**:
   - The stated `F-1-LA` bound `max(n, ∑ p_i^{k_i} + o)` (where `o = r % 2`) equals `5` at `n = 5`,
     `ℓ = 6` (`r = 2`, `∑ = 2 + 3 = 5`, `o = 0`), whereas `not_exists_fla_langL_five_six` proves
     that no `ForgettingLA` with `≤ 5` states accepts `L_{5, 6}` (using
     `CaseOneDisproof.fla_card_gt_of_eqlen_fooling_nonmem`).
   - **Sharp repair (`langL_sweeping_fla_repaired`, via `fla_inter_len_repaired`)**: for all
     `n > 0` and `ℓ > 0`, `L_{n, ℓ}` is accepted by a sweeping `ForgettingLA` (`NondetOnlyFirstSweep`)
     with `max (n + (r + 1) / 2) (primePowSum ℓ + r % 2)` states.
2. **Corollary 1 (`cor:Lnl-upperbound3`, `main.tex:675–683`, `arXiv:2307.16700v1`)**:
   - The stated bound is at most `n + 1` states, which equals `14` at `n = 13`
     (`F(13) = 60 = 2^2 · 3 · 5`, `r = 3`, `∑ = 4 + 3 + 5 = 12 ≤ 13`), whereas
     `not_exists_fla_langL_landau_thirteen` proves that no `ForgettingLA` with `≤ 14` states
     accepts `L_{13, F(13)}` (combining the `13`-element equal-length fooling set with small-period
     unary excursion pumping `zExcursion_pump_small` in `CaseOneDisproof.fla_card_gt_succ_of_eqlen_fooling_and_period`).
   - **Sharp repair (`langL_landau_fla_repaired`)**: for all `n > 0`, `L_{n, F(n)}` is accepted by
     a sweeping `ForgettingLA` (`NondetOnlyFirstSweep`) with at most `n + (r + 1) / 2` states
     (matching `n + 1` whenever `r ≤ 2`, and still `n + O(√(n / ln n)) = n + o(n)`).
3. **Theorem 9 (`th:Jnl-LF`, `main.tex:934–954`, `arXiv:2307.16700v1`)**:
   - The `2DFA` bound `n + ∑ p_i^{k_i} + o` holds verbatim (`langJ_sweeping_twdfa`).
   - For `D-F-1-LA` (`main.tex:938`), the stated bound is `max(n, ∑ p_i^{k_i} + o)`. Yet
     `not_exists_fla_langJ_of_le` proves that for every `n : ℕ` and `ℓ ≥ 2`, no `ForgettingLA`
     (even nondeterministic and non-sweeping) with `≤ n` states accepts `J_{n, ℓ}`. In particular,
     `not_exists_fla_langJ_three_two` refutes the literal bound at `n = 3, ℓ = 2` (where `r = 1`,
     `∑ = 2`, `o = 1`, so `max(3, 2 + 1) = 3`).
   - **Sharp repair (`langJ_sweeping_dfla_repaired`)**: for all `n, ℓ > 0`, `J_{n, ℓ}` is accepted
     by a sweeping `D-F-1-LA` with `max (n + (r + 1) / 2) (primePowSum ℓ + r % 2)` states.
4. **Corollary 3 (`cor:Jnl-LF`, `main.tex:958–961`, `arXiv:2307.16700v1`)**:
   - The stated bound is at most `n + 1` states, which equals `13` at `n = 12`
     (`F(12) = 60 = 2^2 · 3 · 5`, `r = 3`), whereas `not_exists_fla_langJ_landau_twelve` proves
     that no `ForgettingLA` with `≤ 13` states accepts `J_{12, F(12)}`.
   - **Sharp repair (`langJ_landau_dfla_repaired`)**: for all `n > 0`, `J_{n, F(n)}` is accepted by
     a sweeping `D-F-1-LA` with at most `n + (r + 1) / 2` states (again `n + o(n)`).
5. **Corollaries 2 and 4 (`main.tex:849`, `main.tex:968`) and Theorem 3 Item 3 (`main.tex:635, 662`)**:
   - Both **Corollary 2** (`corollary_two_fla_optimal`) and **Corollary 4**
     (`corollary_four_dfla_optimal`) are stated over an existential finite alphabet `Σ` and hold
     **verbatim** with the exact bound of at most `n + 1` states (via
     `MarkedSweep.fla_marked_inter_len` over the end-marked alphabet `Option BinSym`, where the
     explicit end-of-word symbol `none` separates first-sweep transitions from the right endmarker
     `◁` using only `1` extra state).
   - In **Theorem 3, Item 3**, the stated sweeping `2DFA` bound `2n + ∑ p_i^{k_i} + o`
     (`main.tex:635`) holds verbatim for every `1 < ℓ` (`langL_sweeping_twdfa`, where `r ≥ 1`).
     For all `0 < ℓ` (including `ℓ = 1`, where `r = 0`), the automaton in the first part of the
     proof (`main.tex:662`) has at most `2n + ∑ p_i^{k_i} + 2 - o` states
     (`langL_sweeping_twdfa_all`).
