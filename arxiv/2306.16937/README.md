# Formalization of arXiv:2306.16937

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anas Mifrani, *A Counterexample and a Corrective to the Vector Extension of
the Bellman Equations of a Markov Decision Process*.

## Formalization Notes

All observations below apply strictly to the compiled text of
`main.tex` (`arXiv:2306.16937v3`, dated `2023-06-29` in
`SOURCE_LICENSE.txt`; lines 1–803 before `\end{document}`).

### 1. Transposed Equality in Corollary 1 (`main.tex`, Section 3, line 205)

- **Source statement**: Corollary 1 states *"If $N = 2$ or $3$, then $e(U_t(s)) = V_t(s)$ for all
  $t \leq N$ and $s \in S$."*
- **Note**: The roles of $U_t(s)$ and $V_t(s)$ are transposed relative to Proposition 1 and
  line 202 (*"the White equations are valid when $N = 2$ or $3$"*). Because $U_t(s) = e(V_t(s))$
  already consists of Pareto-efficient elements, $e(U_t(s)) = U_t(s)$, which differs from $V_t(s)$
  whenever $V_t(s)$ contains at least one Pareto-dominated return.
- **Counterexample (`Sufficiency.lean`)**: `Papers.arxiv_2306_16937.VectorMDP.corollary1MDP` is a
  one-state, two-action, horizon-`2`, scalar (`m = 1`) MDP satisfying all standing assumptions,
  with action rewards `![0]` and `![1]` and terminal reward `![0]`. In
  `corollary1_literal_counterexample`, `![0] ∈ corollary1MDP.markovReturnSet 0 ()` while
  `Order.maximalElements (corollary1MDP.whiteSet 0 ()) = {![1]}`.
- **Amended formalization (`Sufficiency.lean`)**:
  `whiteSet_eq_maximalElements_markovReturnSet_of_horizon_le_three` proves
  `M.whiteSet t s = Order.maximalElements (M.markovReturnSet t s)` whenever `N = 2 ∨ N = 3`.

### 2. Omitted Partial-Order Hypotheses in Theorem 2 (`main.tex`, Section 5, lines 305–307)

- **Source statement**: Theorem 2 (attributed to White 1977) states: *"Let $R$ be a relationship on
  a set $X$. Define the efficient subset of $X$ as $e(X) = \{x \in X \mid yRx \implies y = x\}$. If
  $X$ is compact and $S(x) = \{y \in X \mid yRx\}$ is closed for all $x \in X$, then, for all
  $x \in X$, there exists $y \in e(X)$ such that $yRx$."*
- **Note**: Without assuming that $R$ is reflexive, transitive, and antisymmetric (i.e., a
  partial order), the conclusion fails on compact topological spaces with closed upper sections
  $S(x)$.
- **Counterexamples (`HistoryPolicies.lean`)**:
  - *Reflexivity omitted* (`theorem2_missing_refl_counterexample`): the empty relation on `Unit` is
    transitive and antisymmetric with closed upper sections, yet no `y` satisfies `False`.
  - *Transitivity omitted* (`theorem2_missing_trans_counterexample`): the reflexive `3`-cycle
    `Order.cycleFinThree` on `Fin 3` is reflexive and antisymmetric with closed upper sections, yet
    `Order.relMaximalElements Order.cycleFinThree Set.univ = ∅`.
  - *Antisymmetry omitted* (`theorem2_missing_antisymm_counterexample`): the universal relation
    `fun _ _ ↦ True` on `Bool` is reflexive and transitive with closed upper sections, yet
    `Order.relMaximalElements (fun _ _ : Bool ↦ True) Set.univ = ∅`.
- **Amended formalization (`HistoryPolicies.lean`)**: `white1977_compact_kernel_repaired` proves
  White's compact kernel theorem under reflexivity, transitivity, and antisymmetry.

### 3. Omitted Antisymmetry in Condition `(C1)` (`main.tex`, Section 7, lines 447–452)

- **Source statement**: Condition `(C1)` asks only that a relation `≥` on `ℝ^m` satisfy: (1)
  transitivity, (2) closedness of `{v ∈ V_t(s) | v ≥ u}` for `u ∈ V_t(s)`, (3) translation
  monotonicity `x ≥ y → (x + z) ≥ (y + z)`, and (4) nonnegative scaling monotonicity
  `a ≥ 0 → x ≥ y → ax ≥ ay` (with both `x, y ∈ ℝ^m` implicitly quantified), omitting
  antisymmetry and reflexivity.
- **Note**: Clauses (3) and (4) automatically imply reflexivity whenever the relation is
  nonempty (`a = 0` gives `0 ≥ 0`, and translation by `z` gives `z ≥ z`), and empty relations
  make the equations hold vacuously under determinism. However, omitting **antisymmetry** renders
  the literal `(C1)` statement false even under deterministic dynamics.
- **Counterexample (`GeneralOrders.lean`)**: `c1CounterexampleMDP` is a deterministic `3`-epoch,
  `2`-state, `2`-action, `2`-objective MDP paired with the preorder `c1CounterexampleRel y x := x 0 ≤ y 0`.
  `c1_literal_conditions_hold` verifies all four literal clauses of `(C1)`, while
  `c1_literal_counterexample` proves `c1CounterexampleMDP.relWhiteSet c1CounterexampleRel 0 0 = ∅`
  whereas `![2, 0] ∈ Order.relMaximalElements c1CounterexampleRel (c1CounterexampleMDP.markovReturnSet 0 0)`.
- **Amended formalization (`GeneralOrders.lean`)**:
  `IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c1_repaired` proves the result once
  antisymmetry is added alongside `(C1)` clauses (1)–(4).

### 4. Formalization Note on One-Decimal Displays in Sections 2 and 6 (`main.tex`, Eqs. (7)–(8), (30)–(31), line 135)

- **Observation**: The numerical lists in Eqs. (7)–(8), (30)–(31), and line 135 print values to one
  decimal place with mixed rounding/truncation (e.g., `(28.7, -2.0)` for exact `(115/4, -2) = (28.75, -2.0)`,
  `(30.0, -7.8)` for exact `(1921/64, -497/64) = (30.015625, -7.765625)`, `(27.3, 1.6)` for exact
  `(875/32, 53/32) = (27.34375, 1.65625)`, and `(25.8, 6.6)` for exact
  `(827/32, 213/32) = (25.84375, 6.65625)`).
- **Formalization treatment (`Counterexample.lean`)**: All mathematical claims of Sections 2 and 6
  hold verbatim using the exact dyadic rationals (`counterexampleMDP_whiteSet_zero_zero`,
  `counterexampleMDP_maximalElements_markovReturnSet_zero_zero`, `infeasibleVec_mem_whiteSet`,
  `infeasibleVec_notMem_markovReturnSet`).

## Source & Attribution

- **Title**: *A Counterexample and a Corrective to the Vector Extension of the Bellman Equations of
  a Markov Decision Process*
- **Author / Creator**: Anas Mifrani (Toulouse Mathematics Institute, University of Toulouse)
- **Copyright**: Copyright © 2023 Anas Mifrani (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2306.16937](https://arxiv.org/abs/2306.16937)
  (`arXiv:2306.16937`, dated `2023-06-29` in `SOURCE_LICENSE.txt`;
  no separate version suffix or metadata file is included in the staged source directory)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties under Section 5 of
  the CC BY 4.0 license; this formalization is likewise provided as-is without warranties.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2306_16937/` and this
  `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement of this adaptation by the original author is implied.

## Scope

This formalization covers all formalizable compiled definitions, lemmas, propositions, theorems,
corollaries, and concrete examples across Sections 1–7 of `main.tex`
(through `\end{document}` on line 803). Every theorem is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without extra axioms or open conjectures.

Three statement discrepancies in the compiled source text (Corollary 1, Theorem 2, and Section 7
condition `(C1)`) are documented alongside compiling Lean counterexamples and amended formulations
in `## Formalization Notes`, which also notes that exact dyadic rationals are used in place of the
one-decimal rounded displays in Sections 2 and 6.

## Section-to-Module Mapping

| Source section | Contents formalized | Lean module |
|:--- |:--- |:--- |
| Sec. 1 (Intro) & Model | `VectorMDP`, Markov/history policies (`P_W`, `P`), trajectory `PMF`s, White's equations, `(P)`/`(P')`, Prop. 3 | [`Defs.lean`](Papers/arxiv_2306_16937/Defs.lean) |
| Sec. 1 (`m = 1`), Sec. 2 (Eqs. (11)–(15)), Sec. 3, Sec. 4 | Lemma 1, Lemma 2, Prop. 1, Prop. 2, repaired Cor. 1 + literal disproof, scalar `m = 1` reduction, Assump. 1, Thm. 1, Cor. 2 | [`Sufficiency.lean`](Papers/arxiv_2306_16937/Sufficiency.lean) |
| Sec. 5 (Non-Markovian Policies) | Prop. 4 (`glueHistoryPolicy`), repaired Thm. 2 + axiom-sharpness disproofs, Lemma 4, Lemma 3, Prop. 5, Thm. 3, Thm. 4, Prop. 6, Thm. 5, Cor. 3 | [`HistoryPolicies.lean`](Papers/arxiv_2306_16937/HistoryPolicies.lean) |
| Sec. 2 & Sec. 6 (Examples) | `counterexampleMDP` (`U_1(s_1)` 13 vectors vs `e(V_1(s_1))` 6 vectors, infeasibility of `(1921/64, -497/64)`), disproof of White 1982, `detExampleMDP` | [`Counterexample.lean`](Papers/arxiv_2306_16937/Counterexample.lean) |
| Sec. 7 (General Orders) | Relation-parametric White equations, `(C2)` via Zorn's lemma, repaired `(C1)` with antisymmetry, counterexample to literal `(C1)` | [`GeneralOrders.lean`](Papers/arxiv_2306_16937/GeneralOrders.lean) |

## Key Formalized Declarations

- **Core model (`Papers.arxiv_2306_16937.VectorMDP`)**: finite nonempty state space `S`, topological
  action space `A` with compact nonempty `avail s`, horizon `N ≥ 2`, continuous vector rewards and
  transition probabilities, trajectory law `historyTrajPMF` with Bochner integral identity
  `historyExpectedReward_eq_integral`, and uniqueness theorems `IsWhiteSolution.eq_whiteSet` and
  `IsHistoryWhiteSolution.eq_historyWhiteSet`.
- **Counterexample (`Counterexample.lean`)**: `counterexampleMDP_whiteSet_zero_zero`,
  `infeasibleVec_mem_whiteSet`, `infeasibleVec_notMem_markovReturnSet`,
  `counterexampleMDP_not_hasPropertyP`,
  `counterexampleMDP_maximalElements_markovReturnSet_zero_zero`,
  `white1982_conjecture_disproof`, and
  `counterexampleMDP_maximalElements_historyReturnSet_zero_zero`.
- **Sufficiency criteria (`Sufficiency.lean`)**: `whiteSet_eq_maximalElements_markovReturnSet_of_hasPropertyP`
  (Prop. 1), `hasPropertyP_of_horizon_le_three` (Prop. 2),
  `whiteSet_eq_maximalElements_markovReturnSet_of_horizon_le_three` (Cor. 1),
  `hasPropertyP_of_dim_one` (`m = 1`), and `IsDeterministic.hasPropertyP` /
  `IsDeterministic.whiteSet_eq_maximalElements_markovReturnSet` (Thm. 1 / Cor. 2).
- **Corrective over state-history policies (`HistoryPolicies.lean`)**: `glueHistoryPolicy` /
  `historyExpectedReward_glueHistoryPolicy` (Prop. 4), `exists_strictMono_tendsto_weighted_sum`
  (Lemma 4), `exists_le_mem_maximalElements_historyReturnSet` (Lemma 3), `hasPropertyP'_all`
  (Thm. 3), `historyWhiteSet_eq_whiteSet` (Prop. 6), `whiteSet_eq_maximalElements_historyReturnSet`
  (Thm. 5), and `IsDeterministic.maximalElements_markovReturnSet_eq_historyReturnSet` (Cor. 3).
- **General ordering relations (`GeneralOrders.lean`)**:
  `IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c2` (`(C2)`),
  `IsDeterministic.relWhiteSet_eq_relMaximalElements_of_c1_repaired` (repaired `(C1)`), and
  `c1_literal_counterexample` (literal `(C1)` without antisymmetry).
