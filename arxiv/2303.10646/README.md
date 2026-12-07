# Metric Dimension Parameterized by Treewidth in Chordal Graphs (`arXiv:2303.10646`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nicolas Bousquet, Quentin Deschamps, and Aline Parreau,
*Metric dimension parameterized by treewidth in chordal graphs* (`arXiv:2303.10646`).

All definitions, structural lemmas, dynamic-programming transitions, executable FPT algorithms,
complexity bounds, and Theorem 1 (`thm:main`) are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with five local statement refinements
documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Metric dimension parameterized by treewidth in chordal graphs*
- **Author(s)**: Nicolas Bousquet, Quentin Deschamps, Aline Parreau
- **Copyright**: Copyright © 2023 Nicolas Bousquet, Quentin Deschamps, Aline Parreau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10646 (`arXiv:2303.10646v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.dist`, `SimpleGraph.cliqueNum`,
  `SimpleGraph.IsClique`, `SimpleGraph.induce`, `SimpleGraph.pathGraph`, `SimpleGraph.completeGraph`.
- **Cslib**: `Cslib.Algorithms.Lean.TimeM` (explicit tick-counted computational complexity monad).
- **PaperLib**:
  - `PaperLib.Combinatorics.GraphMinor.Treewidth` (`SimpleGraph.IsTreeDecomposition`,
    `SimpleGraph.treewidth`, `SimpleGraph.IsChordal.treewidth_eq_cliqueNum_sub_one`)
  - `PaperLib.Combinatorics.SimpleGraph.Chordal.Defs` (`SimpleGraph.IsChordal`,
    `SimpleGraph.IsSimplicial`, `SimpleGraph.IsPerfectElimination`)
  - `PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination`
    (`SimpleGraph.IsChordal.exists_isSimplicial`,
    `SimpleGraph.isChordal_iff_exists_isPerfectElimination`)
  - `PaperLib.Combinatorics.SimpleGraph.MetricDimension` (`SimpleGraph.IsMetricGenerator`,
    `SimpleGraph.metricDim`, `SimpleGraph.exists_finset_card_eq_metricDim`)
  - `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`SimpleGraph.IsTree.uniquePath`,
    `SimpleGraph.IsTree.IsAncestor`, `SimpleGraph.IsTree.IsChild`, `SimpleGraph.IsTree.sector`)

## Module Structure

All declarations live in `namespace Papers.arxiv_2303_10646` across the standalone modules in
`Papers/arxiv_2303_10646/`:

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `CliqueTree.lean` | §2.1 | `IsNiceNode`, `IsNiceCliqueTreeDecomp`, algebraic `NiceCliqueTree`, bridge `toIsNiceCliqueTreeDecomp`, `treewidth_eq_cliqueNum_sub_one_of_isChordal` |
| `CliqueTreeConstruction.lean` | §2.1 | PEO clique tree (`peoBag`, `peoParent`, `peoTree`), `niceCliqueTreeOfPEO`, repaired Lemmas 2 & 3 (`tree_dec_inter`, `tree_dec`, `≤ 3 * ω * n`) |
| `Resolving.lean` | §2.2 | Clique-separator isometry, Lemma 4 (`resolve_far`), Lemma 5 (`tech`), Lemma 6 (`resolve_close`), Corollary 7 (`resolve_dec`) |
| `EMD.lean` | §3.1, §3.2.1 | Distance vectors, traces, `ResolvesVec`, `EMDData`, `IsValidEMDInstance`, `IsEMDSolution`, `emdDim`, Lemma 17 (`correct`), Lemma 18 (`calcul_leaf`), `insideDist3` / `outsideDist3*` |
| `DPJoin.lean` | §3.2.2 | `resolve_dec_join`, repaired decidable `JoinCompat`, Lemmas 21 & 22 (`calcul_pair_ineq1`, `calcul_pair_ineq2`), Lemma 20 (`node_pair_main`) |
| `DPIntroduceForget.lean` | §3.2.3, §3.2.4 | `projTrace`, Lemma 25 (`resolved_outside`), repaired `IntroCompat1`/`IntroCompat2`, Lemmas 26–30 (`join_node1`–`join_node5`), Lemma 24 (`node_introduce_main`), `forgetExtendOuter`, repaired Lemma 34 (`resolved_outside2`), repaired `ForgetCompat`, Lemmas 35–36 (`calcul_forget1`–`calcul_forget2`), Lemma 33 (`node_forget_main`) |
| `PEOAlgorithm.lean` | §2.1, §4 | Universe-polymorphic `TimeM ℕ` combinators, `O(n^3)` PEO algorithm `buildPEOM`, `O(n^2)` per-root nice clique tree builder `precomputePEOTreeM` / `buildNiceCliqueTreeAtM` |
| `Algorithm.lean` | §3.3, §4 | Bottom-up `InsideCache`, Lemma 38 (`complexity_instance`), `imdAlgorithmM`, Corollary 39 (`complexiteIMD`), Lemma 37 (`multi`), **Theorem 1** (`thm:main`: `metricDimensionChordalM_spec`, `decideMetricDimensionChordalM_spec`) |
| `Counterexamples.lean` | — | Standard-Lean-axiom counterexamples for all five items in [Formalization Notes](#formalization-notes) and non-degenerate witnesses on `diamondGraph` |

## Statement Correspondence (`main.tex`)

All Lean names below are inside `namespace Papers.arxiv_2303_10646` unless qualified otherwise.

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Metric dimension, resolving set (§1, `L108-112`) | `SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`, `Resolves`, `SetResolves` | Reuses `PaperLib` metric dimension |
| **Theorem 1** (`thm:main`, `L128-130, 815-822`) | `metricDimensionChordalM`, `decideMetricDimensionChordalM`, `metricDimensionChordalM_spec`, `decideMetricDimensionChordalM_spec` | Exact `O(n^3 + n^2 * f(tw))` FPT computation and decision on all finite connected chordal graphs |
| Treewidth = `ω - 1` on chordal graphs (§1, `L132`) | `treewidth_eq_cliqueNum_sub_one_of_isChordal` | Delegates to `PaperLib` |
| **Definition 1** (`def_tree_decom`, `L172-179`) | `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.treewidth` | Reuses `PaperLib` |
| **Lemma 2** (`tree_dec_inter`, `L188-197`) | `exists_isNiceCliqueTreeDecomp`, `niceCliqueTreeOfPEO_spec` | Repaired size bound `≤ 3 * ω * n`; see Note 1 |
| **Lemma 3** (`tree_dec`, `L201-222`) | `exists_niceCliqueTree_rooted`, `exists_isNiceCliqueTreeDecomp_rooted`, `buildNiceCliqueTreeAtM_spec` | Repaired size bound `≤ 3 * ω * n` and `O(n^2)` per-root construction; see Note 1 |
| **Lemma 4** (`resolve_far`, `L240-247`) | `resolve_far_of_separates`, `resolve_far` | Faithful |
| **Lemma 5** (`tech`, `L251-259`) | `exists_closest_neighbor_on_path`, `closest_neighbor_on_shortest_path` | Faithful |
| **Lemma 6** (`resolve_close`, `L262-290`) | `resolve_close_step`, `resolve_close` | Faithful (fixes typo `(u,v)` for `(x,y)` in conclusion) |
| **Corollary 7** (`resolve_dec`, `L296-305`) | `resolve_dec_general`, `resolve_dec_components`, `resolve_dec`, `resolve_dec_join` | Faithful |
| **Definition 8** (vector editing `r\|m`, `r⁻`, `L316-323`) | `restrictVec`, `extendVec`, `extendErase`, `castVec` | Faithful |
| **Definition 9** (`d_{X_i}(x)`, `d_{≤ 2}(X_i)`, `L325-328`) | `distVec`, `insideDist2`, `insideDist2Strict`, `insideDist3` | Faithful |
| **Definition 10** (trace `Tr_K(x)`, `L331-336`) | `traceVec`, `IsValidTrace`, `isValidTrace_traceVec` | Faithful |
| **Definition 11** (`def_resolve_vec`, `L340-342`) | `ResolvesVec`, `SetResolvesVec` | Faithful |
| **Lemma 12** (Trace Resolution Lemma, `L344-350`) | `dist_eq_distToSet_add_vecMin_of_separates`, `resolves_iff_resolvesVec_of_separates` | Strengthened to `↔` |
| **Definitions 13–14** (`EMD` instance, `L352-370`) | `EMDData`, `IsValidEMDInstance`, `IsValidEMDData`, `isValidEMDData_iff` | Outer `D_pair` extended to `d(y, X_i) ≤ min p + 1 ≤ 3` (`Fin 5`); see Note 3 |
| **Definition 15** (`def_instance`, `L373-382`) | `IsEMDSolution` | Faithful |
| **Definition 16** (`def_dim`, `L385-387`) | `emdDim` | Faithful (`ℕ∞`) |
| **Lemma 17** (`correct`, `L393-395`) | `rootEMDInstance`, `minResolvingContaining`, `emdDim_root_eq_minResolvingContaining` | Faithful |
| **Lemma 18** (`calcul_leaf`, `L407-424`) | `emdDim_leaf` | Faithful |
| **Definition 19** (`compatible_pair`, `L432-449`) | `JoinCompat` | `(J5)` restricted to `insideDist2Strict`; see Note 2 |
| **Lemma 20** (`node_pair_main`, `L457-460`) | `emdDim_join_eq` | Proved under repaired `JoinCompat` |
| **Lemma 21** (`calcul_pair_ineq1`, `L463-486`) | `isEMDSolution_join_of_compat`, `emdDim_join_le` | Proved under repaired `JoinCompat` |
| **Lemma 22** (`calcul_pair_ineq2`, `L487-532`) | `exists_joinCompat_of_isEMDSolution`, `emdDim_join_ge` | Proved under repaired `JoinCompat`; see Note 2 |
| **Definition 23** (`compatible_introduce`, `L543-553`) | `IntroCompat1`, `IntroCompat2`, `projTrace` | Repaired `(I2)`, `(I4)`, `(I5)`; see Note 3 |
| **Lemma 24** (`node_introduce_main`, `L556-562`) | `emdDim_introduce_eq` | Proved under repaired `IntroCompat1`/`IntroCompat2` |
| **Lemma 25** (`resolved_outside`, `L565-579`) | `resolvesVec_introduce_iff` | Faithful (handles `r = (1,…,1,0)` via `projTrace`) |
| **Lemmas 26–30** (`join_node1`–`join_node5`, `L581-671`) | `isEMDSolution_introduce_of_compat1`, `isEMDSolution_introduce_of_compat2`, `emdDim_introduce_le`, `exists_introCompat1_of_isEMDSolution`, `exists_introCompat2_of_isEMDSolution` | Proved under repaired `IntroCompat1`/`IntroCompat2`; see Note 3 |
| **Definition 31** (`f`, `f⁻`, `f⁺`, `L682-684`) | `forgetExtendOuter` (and coordinate restriction on `insideDist2`) | Faithful |
| **Definition 32** (`compatible_forget`, `L689-699`) | `ForgetCompat` | Repaired `(F2)`, `(F3)`, `(F4)`; see Note 4 |
| **Lemma 33** (`node_forget_main`, `L702-706`) | `emdDim_forget_eq` | Proved under repaired `ForgetCompat` |
| **Lemma 34** (`resolved_outside2`, `L712-721`) | `resolvesVec_forget_iff` | Requires valid trace `IsValidTrace r`; see Note 4 |
| **Lemmas 35–36** (`calcul_forget1`, `calcul_forget2`, `L723-762`) | `isEMDSolution_forget_of_compat`, `exists_forgetCompat_of_isEMDSolution` | Proved under repaired `ForgetCompat`; see Note 4 |
| Algorithm `IMD` (§3.3, `L767-773`) | `buildInsideCacheM`, `dpSubtreeM`, `imdAlgorithmM` | Bottom-up `TimeM ℕ` implementation |
| **Lemma 37** (`multi`, `L779-785`) | `metricDim_eq_sInf_minResolvingContaining` | Requires `[Nontrivial V]`; `|V| ≤ 1` handled in `metricDimensionChordalM`; see Note 5 |
| **Lemma 38** (`complexity_instance`, `L793-804`) | `solveLeafInstanceM_time_le`, `solveJoinInstanceM_time_le`, `solveIntroduceInstanceM_time_le`, `solveForgetInstanceM_time_le` | Explicit `O(f(|X_i|))` tick bounds using `alphaBound k = 2^k * 2^{2^k} * 2^{2^k} * 2^{4^k * 5^k}` (`Fin 4 × Fin 5` `D_pair` space vs `4^{2k}` at `L791`) |
| **Corollary 39** (`complexiteIMD`, `L806-812`) | `imdAlgorithmM_spec` | Proves `≤ T.size * imdNodeFactor G.cliqueNum` (strengthening `O(n(T)^2 + n(T) * f(ω))`) |

## Formalization Notes

During formalization of `arXiv:2303.10646` (`main.tex`), five local
statements required sharp adjustments for full logical validity. All five are locally repairable
and the main result (**Theorem 1**, `thm:main`) holds unconditionally with the stated `O(n^3 + n^2 * f(ω))`
running time. Every literal discrepancy below is witnessed by a compiling standard-Lean-axiom
counterexample in `Papers/arxiv_2303_10646/Counterexamples.lean`.

### 1. Nice clique tree size bounds (Lemma 2 `tree_dec_inter`, `main.tex:188`; Lemma 3 `tree_dec`, `main.tex:201`)

- **Source statement**: Lemmas 2 (`tree_dec_inter`) and 3 (`tree_dec`) state that every `n`-vertex chordal
  graph admits a nice clique tree with at most `4n` (respectively `7n`) nodes and leaves of size
  `1`, constructible in `O(n)` time.
- **Discrepancy & counterexample**: On the connected chordal split graph `splitCounterexample k`
  (`2k` vertices: a `k`-clique `K` plus `k` independent vertices `b_j`, each adjacent to
  `K \ {v_j}`), the `k` maximal cliques `C_j = (K \ {v_j}) ∪ {b_j}` force `k` pairwise-disjoint
  sectors away from the bag containing `K`, at least `k - 1` of which must descend to a size-`1`
  leaf and therefore contain at least `k` nodes each. Thus every nice clique tree decomposition has
  at least `k * (k - 1)` nodes (`niceCliqueTreeDecomp_card_ge_of_splitCounterexample`), refuting
  `≤ 4n` at `k = 10` (`90 > 80`, `counterexample_literal_tree_dec_inter`) and `≤ 7n` at `k = 16`
  (`240 > 224`, `counterexample_literal_tree_dec`). Since every output tree has `Ω(n^2)` nodes on
  `splitCounterexample k`, no `O(n)`-time construction algorithm exists either.
- **Sharp repair & downstream preservation**: `niceCliqueTreeOfPEO_spec` constructs a valid nice
  clique tree rooted at `{r}` with at most `3 * ω * n` nodes, and `precomputePEOTreeM` +
  `buildNiceCliqueTreeAtM_spec` build each rooted nice clique tree in `O(n^2)` time after a single
  `O(n^3)` PEO computation (`buildPEOM_spec`). Because `buildInsideCacheM` and `dpSubtreeM` run in
  time `O(T.size * f(ω))` (linear rather than quadratic in `T.size`), substituting `T.size ≤ 3 * ω * n`
  absorbs the factor `3 * ω` into `mainFPTClique ω`, preserving the exact `O(n^3 + n^2 * f(ω))`
  bound of **Theorem 1** (`thm:main`).

### 2. Join compatibility condition `(J5)` (Definition 19 `compatible_pair`, `main.tex:446`; Lemma 22 `calcul_pair_ineq2`, `main.tex:487`; Lemma 20 `node_pair_main`, `main.tex:457`)

- **Source statement**: Condition `(J5)` quantifies over all `r₁ ∈ d_{≤ 2}(X_{i₁})` and
  `r₂ ∈ d_{≤ 2}(X_{i₂})`.
- **Discrepancy & counterexample**: Because `d_{≤ 2}(X_{i₁})` and `d_{≤ 2}(X_{i₂})` include the
  distance-`0` vectors of vertices `v ∈ X_i` lying in the shared bag, taking `r₁ = r₂ = d_{X_i}(v)`
  cannot lie in `D_pair(I₁)` or `D_pair(I₂)` (no vertex strictly outside either subtree has
  distance `0` to `v`), and no trace vector can resolve `(r₁, r₁)` (`not_literalJ5_of_valid`). On
  `P₃` rooted at the middle vertex, `emdDim(I₀) < ⊤` while the literal compatible family is empty
  (`counterexample_literal_join_J5`).
- **Sharp repair**: `JoinCompat` restricts `(J5)` to `insideDist2Strict` (`1 ≤ d(x, X_i), d(y, X_i) ≤ 2`,
  i.e., vertices strictly outside the shared bag `X_i`). Bag-vertex pairs are already covered by
  `(S1)` inside the respective subtrees, restoring both directions (`emdDim_join_le`,
  `emdDim_join_ge`, `emdDim_join_eq`).

### 3. Introduce compatibility (Definition 23 `compatible_introduce`, `main.tex:543-553`; Lemmas 27–30 `join_node2`–`join_node5`; Lemma 24 `node_introduce_main`) and outer `D_pair` range (Definition 14, `main.tex:365-367`)

- **Source statements & discrepancies**:
  1. Condition `(I2)` writes `r ∈ D_ext(I) → r⁻ ∈ D_ext(I₁)` rather than the reverse inclusion
     `D_ext(I₁) ⊆ projTrace '' D_ext(I)` (plus `(0,…,0)` in Type 2), allowing `I₂` to invent
     extra external traces not present in `I` (`counterexample_literal_join_node2` on `K₄`).
  2. Condition `(I5)` requires `(r, (0,…,0)) ∈ D_pair(I₁)`, whereas no vertex outside `T(X_j)` has
     distance `0` to `X_j` (`counterexample_literal_join_node4`). The actual distance vector of the
     introduced vertex `v` to `X_j` is `(1,…,1)` (and pairs `(v, x)` may alternatively be resolved
     by `D_ext(I)`).
  3. Condition `(I4)` in Type 1 demands `(p⁻, q⁻) ∈ D_pair(I₁)` even when `p(v) = 0` (`x = v ∉ T(X_j)`),
     and in Type 2 unconditionally demands `(p⁻, q⁻) ∈ D_pair(I₂)` even when `v ∈ S` already resolves
     `(x, y)` (i.e. `p(v) ≠ q(v)`), refuting literal Lemma 30 (`join_node5`) and Lemma 24
     (`node_introduce_main`) on `P₄` (`counterexample_literal_join_node5`).
  4. When moving from `X_i = X_j ∪ {v}` to `X_j`, an outer vertex `y ∉ T(X_i)` with
     `d(y, X_i) = 2` can have `d(y, X_j) = 3 > 2` (`counterexample_outer_dist_bound` on `P₅`).
- **Sharp repair**: `EMDData` tracks outer `D_pair` vectors up to `d(y, X_i) ≤ min p + 1 ≤ 3`
  (coordinates in `Fin 5`, raising the instance bound `alphaBound k` at `main.tex:791` from
  `2^k * 2^{2^k} * 2^{2^k} * 2^{4^{2k}}` to `2^k * 2^{2^k} * 2^{2^k} * 2^{4^k * 5^k}`), and
  `IntroCompat1` / `IntroCompat2` enforce the reversed `(I2)` inclusion via `projTrace`, the
  `(1,…,1)` / `D_ext(I)` clause in `(I5)`, the `p(v) = 0` (`SetResolvesVec I₁.dInt (1,…,1) q⁻`)
  branch in Type-1 `(I4)`, the `p(v) = q(v)` guard in Type-2 `(I4)`, and the `d(y, X_j) > min p⁻ + 1`
  branch via `resolve_far` (`I₁.D_int.Nonempty` / `I₂.D_int.Nonempty`). All introduce lemmas
  (Lemmas 24–30) hold under these repairs.

### 4. Forget compatibility (Lemma 34 `resolved_outside2`, `main.tex:712`; Definition 32 `compatible_forget`, `main.tex:689-699`; Lemmas 35–36 `calcul_forget1`, `calcul_forget2`; Lemma 33 `node_forget_main`)

- **Source statements & discrepancies**:
  1. Lemma 34 (`resolved_outside2`) states that any binary vector `r` with `r_v = 1` resolves
     `(x, y)` iff `r⁻` does. For the all-ones vector `r = (1,…,1)` (which is not a valid clique
     trace), this fails on `P₃` (`counterexample_literal_resolved_outside2`).
  2. Condition `(F2)` writes `r ∈ D_ext(I) → r|1 ∈ D_ext(I₁)` instead of the reverse inclusion
     `D_ext(I₁) ⊆ (·|1) '' D_ext(I)`, refuting literal Lemma 35 (`calcul_forget1`) on `K₃`
     (`counterexample_literal_calcul_forget1`).
  3. Condition `(F3)` omits the case `r = (0,…,0)` realized by a vertex whose trace on `X_j` is
     `(1,…,1,0)` (unique closest vertex `v`), refuting literal Lemma 36 (`calcul_forget2`) and
     Lemma 33 (`node_forget_main`) on `P₃` (`counterexample_literal_calcul_forget2`).
- **Sharp repair**: `resolvesVec_forget_iff` adds the valid-trace hypothesis `IsValidTrace r`
  (already guaranteed for `I.D_ext`), and `ForgetCompat` uses the reverse `(F2)` inclusion, adds the
  `r = (0,…,0) ∧ (1,…,1,0) ∈ I₁.D_int` disjunct to `(F3)`, and handles the `d(y, X_j) > min p' + 1`
  branch in `(F4)` via `I₁.D_int.Nonempty`. All forget lemmas (Lemmas 33–36) hold under these
  repairs.

### 5. Single-vertex edge case in Lemma 37 (`multi`, `main.tex:779-785`)

- **Source statement**: Lemma 37 (`multi`) asserts `dim(G) = min_{v ∈ V(G)} IMD(T(v))` for every
  connected graph `G`, assuming a minimum resolving set `S` is nonempty so one may pick `v ∈ S`.
- **Discrepancy & counterexample**: On the 1-vertex connected chordal graph `K₁` (`Fin 1`), the
  empty set is a resolving set (`G.metricDim = 0`), whereas every resolving set containing the
  unique vertex `0` has cardinality `1` (`counterexample_literal_multi_fin1`).
- **Sharp repair**: `metricDim_eq_sInf_minResolvingContaining` adds `[Nontrivial V]` (`|V| ≥ 2`),
  and the top-level algorithm `metricDimensionChordalM` handles `|V| ≤ 1` explicitly in `O(1)`
  time (returning `0`), so **Theorem 1** (`thm:main`) holds for all finite connected chordal graphs
  without cardinality restriction.

## Verification

Verified locally with:

- `lake build`
- `lake exe module-system Papers.arxiv_2303_10646.Algorithm Papers.arxiv_2303_10646.Counterexamples`
- `lake exe axioms --module Papers.arxiv_2303_10646.Algorithm --module Papers.arxiv_2303_10646.Counterexamples`
- `lake exe runLinter --no-build Papers.arxiv_2303_10646.Algorithm Papers.arxiv_2303_10646.Counterexamples`
