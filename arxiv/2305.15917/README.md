# A Fast Algorithm for Consistency Checking Partially Ordered Time

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Leif Eriksson and Victor Lagerkvist, *"A Fast Algorithm for
Consistency Checking Partially Ordered Time"* (`arXiv:2305.15917`, `v1`), verified entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`,
zero `native_decide`, and zero megatheorem or conjecture axioms.

## Source & Attribution

- **Title**: *A Fast Algorithm for Consistency Checking Partially Ordered Time*
- **Author(s)**: Leif Eriksson, Victor Lagerkvist
- **Copyright**: Copyright © 2023 Leif Eriksson, Victor Lagerkvist (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.15917 (`arXiv:2305.15917v1`, `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Highlights

All compiled definitions, lemmas, Example 11, and Theorem 24 (`thm:potfinal`) from
`main.tex` are formalized on genuine `Mathlib` partial orders
(`PartialOrder`, `LinearOrder`, `Finset`) and concrete `CslibFrontier` multi-tape Turing-machine
complexity classes (`Cslib.Complexity.P`, `ComputableInPolyTime`, `ComputableInFPTTime`,
`DecidableInTimeAndSpace`, `DecidableInTimeO`, `PolyTimeReducible`).

The main algorithmic result (**Theorem 24**, `thm:potfinal`) is established in two forms:

- `Papers.arxiv_2305_15917.pot_decidable_in_ptop_time_and_poly_space`: `PotLang` is decidable
  simultaneously in $O\!\left(\left(\frac{n!}{2^{\lfloor n/2 \rfloor}} + 1\right)(L+1)^e\right)$
  time and $O((L+1)^e)$ space on multi-tape Turing machines, where $n$ is the number of variables
  and $L$ is the encoding length.
- `Papers.arxiv_2305_15917.pot_decidable_in_02602_time`: `PotLang` is in
  `DecidableInTimeO` for $O^*((0.2602\,n)^n)$ time (with non-triviality witnessed by
  `potLang_nontrivial`).

## Formalization Notes

Five literal statements in `main.tex` (`arXiv:2305.15917`, `v1`) require
small, sharp repairs in order to hold as written. For each item below, the formalization proves a
compiling counterexample or disproof under standard Lean axioms on genuine carriers satisfying all
standing and local hypotheses, and then proves the sharp repaired statement and all downstream
results in full.

1. **Rule 2 sign in Definition 16 (`def:R_partial`, `main.tex:655`)**: The printed Rule 2 writes
   `R(P^{x < y}, f)` when `< ∉ (P ∘ f)(x, y)`. Adding `x < y` when `<` is forbidden forces `>` to
   be pruned as well and turns satisfiable instances unsatisfiable.
   - **Disproof**: `Papers.arxiv_2305_15917.rPartial_literal_rule2_unsound` constructs a
     2-variable `IsTOP` instance with `P ∘ f` consistent and `< ∉ (P ∘ f)(x, y)` where
     `P^{x < y} ∘ f` is inconsistent.
   - **Repair**: Rule 2 adds `x < y` when `> ∉ (P ∘ f)(x, y)` (equivalently `< ∉ (P ∘ f)(y, x)`),
     which is sound because every consistent `g` with `g x y ≠ .gt` extends to a linear order with
     `x < y`.

2. **Rule 3 standalone overlap vacuity in Definition 16 (`def:R_partial`, `main.tex:657`)**: The printed Rule 3
   looks for a link `L` such that no other link `L'` overlaps `L` in the opposite direction.
   Because reversing any link `(a_1, b_1) < ⋯ < (a_k, b_k)` yields the reversed link
   `(b_k, a_k) < ⋯ < (b_1, a_1)` in any symmetric multi-relational network, the literal condition
   never fires once `f` is symmetric.
   - **Disproof**: `Papers.arxiv_2305_15917.rPartial_literal_rule3_inert` proves for every
     `IsTOP` partial order `P`, every symmetric `f` (including every 3-consistent `f`), and every
     link `L`, the reversed list is a link overlapping `L` in the opposite direction.
   - **Repair**: Replace the standalone-link condition with the asymmetric path-chain set
     `U(P, f₁)` of incomparable pairs `(x, y)` with `IsPathChainPair P f₁ x y ∧ ¬ IsPathChainPair P f₁ y x`,
     matching the intended orientation of directed chains.

3. **Rule 3 unsoundness in the presence of equality `=` (Definition 16, `main.tex:657, 797-800`)**: The
   discussion at `main.tex:797-800` argues that chains satisfied by equality `=` do not affect the
   greedy reduction. However, even after 4-consistency closure and replacing standalone links by
   chains, an equality-satisfied chain in a 4-consistent TOP instance can block the greedy
   orientation of an incomparable pair `(x, y)` when `=` is allowed.
   - **Disproof**: `Papers.arxiv_2305_15917.rPartial_rule3_equality_unsound` exhibits an
     explicit 23-variable `IsPTOP` instance `p23` with a 4-consistent, globally consistent
     multi-relational network `P ∘ f = f` containing an incomparable pair `(x, y)` that is part of
     an unreversed chain (`IsChain` with no opposite chain) yet has `P^{x < y} ∘ f` inconsistent.
   - **Repair**: Use the asymmetric path-chain relation `IsPathChainPair` together with Lemma 20
     (`Papers.arxiv_2305_15917.no_forced_pair_of_no_pathChain`) and Lemma 23
     (`Papers.arxiv_2305_15917.exists_reducible_ptop`), which prove via a binary-counter
     `z`-swap potential (`ptopScore`) that every consistent instance has a PTOP reducible under
     the repaired deterministic reduction `rTotal`.

4. **Polynomial-time computability of literal chain membership in Lemma 19 (`lem:Rpoly`, `main.tex:707`)**:
   The proof of Lemma 19 (`lem:Rpoly`, `main.tex:707`) states that determining whether an incomparable
   pair `(x, y)` belongs to some chain (and in which directions) is doable in polynomial time.
   Under the paper's literal definition of `IsChain` (`main.tex:419-436`), deciding whether a
   given incomparable pair lies in a chain is NP-hard, even restricted to strict `IsTOP`
   instances whose multi-relational network is both 4-consistent and globally consistent.
   - **Disproof**: `Papers.arxiv_2305_15917.literal_chain_pair_npHard` establishes a
     polynomial-time many-one reduction (`PolyTimeReducible`) from `Cslib.Complexity.SATLang` to
     `LiteralChainPairLang`, with `satBuildInstance_fourConsistent_and_consistent` proving that
     every produced instance is a strict `IsTOP`, 4-consistent, and globally consistent.
   - **Repair**: Replace literal `IsChain` membership in `rTotal` by the path-chain DAG
     reachability predicate `IsPathChainPair`, whose bit-matrix implementation `pathChainPairMat`
     is proved polynomial-time computable in `computableInPolyTime_pathChainPairMat`, yielding
     polynomial-time computability of the full repaired deterministic reduction `rTotalMat`
     (`Papers.arxiv_2305_15917.computableInPolyTime_rTotalMat`).

5. **Stirling constant `0.2601` in Theorem 24 (`thm:potfinal`, `main.tex:212, 266, 805`)**: Theorem 24
   (`main.tex:805`, echoed as `0.26` at `main.tex:212, 266`) claims
   $O^*(n! / 2^{n/2}) \subseteq O^*((0.2601\,n)^n)$. By Stirling's formula,
   $\left(n! / 2^{n/2}\right)^{1/n} \sim \frac{n}{e\sqrt{2}}$, and
   $1 / (e\sqrt{2}) \approx 0.2601300475 > 0.2601$, so $(n! / 2^{n/2}) / (0.2601\,n)^n$ grows
   exponentially and cannot be bounded by any polynomial in $n$.
   - **Disproof**: `Papers.arxiv_2305_15917.stirling_02601_counterexample` proves unconditionally
     that $0.2601 < 1 / (e\sqrt{2})$ and that for every $C, k \in \mathbb{N}$ there exists $n$
     with $C(n+1)^k (0.2601\,n)^n < n! / 2^{\lfloor n/2 \rfloor}$.
   - **Repair**: `Papers.arxiv_2305_15917.numPTOPs_le_02602` proves
     $n! / 2^{\lfloor n/2 \rfloor} \le 4 (n+1) (0.2602\,n)^n$ for all $n$, and
     `Papers.arxiv_2305_15917.pot_decidable_in_02602_time` establishes Theorem 24 with the sharp
     rounded constant `0.2602`.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Definition 1 (`partialorder`, `main.tex:290-300`) | `PartialOrder`, `LinearOrder`, `inducedRel` (`Defs.lean`) | Both define partial orders and total orders on a set `S` and the induced basic relation among `{<, >, ∥, =}`. | Exact 1:1 correspondence; `inducedRel` maps `a < b` to `.lt`, `b < a` to `.gt`, `a = b` to `.eq`, and incomparability to `.par`. | Canonical Mathlib `PartialOrder` and `LinearOrder` plus `PotRel` inductive with 4 constructors. | Verified `inducedRel_eq_{lt,gt,eq,par}_iff`, `inducedRel_self`, `inducedRel_swap`; non-vacuity on `Fin 3`. | `FAITHFUL` |
| Definition 2: Stub (`main.tex:320-322`) | `IsStub`, `IsStubOn` (`Defs.lean`) | Source: partial orders `P` on `S`, `P'` on `S'`. Lean: arbitrary `S, S' : Set α` (`IsStub`) and same-carrier specialization `IsStubOn`. | Source: `S ⊆ S'` and `a ≤_P b → a ≤_{P'} b`. Lean matches 1:1. | Canonical Mathlib `PartialOrder` and `Set`. | Same-universe polymorphism, zero junk values; used directly on `Fin n` TOPs and linear orders. | `FAITHFUL` |
| Definition 3: Relational and multi-relational networks (`main.tex:328-340`) | `PotProblem`, `RelNet`, `MultiRelNet`, `IsRelNetFor`, `IsMultiRelNetFor`, `IsConsistentRelNet`, `IsConsistentMultiRelNet` (`Defs.lean`) | Source: POT instance `I = (V, C)`. Lean: universe-polymorphic `PotProblem V` with binary constraints `PotConstraint V`. | Exact 1:1 definition of relational networks, multi-relational networks, consistency, and satisfiability equivalence (`isConsistentMultiRelNet_iff_satisfiable`). | `Finset PotRel` for multi-relational networks; genuine `PartialOrder` existence for consistency. | Joint non-vacuity via `figure1Instance_mem_potLang`; `isSatisfiable_iff_bounded` handles infinite-domain equivalence cleanly. | `FAITHFUL` |
| Definition 4: Network order and maximal generality (`main.tex:345-354`) | `leMrn`, `ltMrn`, `IsMaxGeneral` (`Defs.lean`) | Source: multi-relational networks `f, f'` over `V`, property `Q`. Lean: identical pointwise `Finset` inclusion `f x y ⊆ f' x y` and strict inequality. | Exact 1:1 match for `f ⪯ f'`, `f ≺ f'`, and `Q`-maximal generality. | `MultiRelNet V` (`V → V → Finset PotRel`). | Reflexivity, transitivity, antisymmetry proved; zero unused binders. | `FAITHFUL` |
| Definition 5: Local consistency (`main.tex:362-364`) | `IsLocallyConsistent`, `localConsistentUpdate`, `IsThreeConsistent`, `IsFourConsistent` (`Defs.lean`, `BasicLemmas.lean`) | Source: multi-relational network `f` and subset `s ⊆ V`. Lean: arbitrary `s : Set V`, plus 3- and 4-element specializations. | Exact 1:1 local consistency (`f x y` consists of all `r` extending to a consistent `RelNet` on `s`). | Subtype `s : Set V` with `RelNet s` and `IsConsistentRelNet`. | Verified `localConsistentUpdate_{le,spec,isMaxGeneral}` and `IsFourConsistent.isThreeConsistent`. | `FAITHFUL` |
| Definition 6 (`def:FunderP`, `main.tex:368-379`) | `composePO` (`Defs.lean`) | Source: partial order `P` and multi-relational network `f` over `V`. Lean: identical arguments `P : PartialOrder V`, `f : MultiRelNet V`. | Exact 1:1 pruning of `>` when `x <_P y`, `<` when `y <_P x`, and keeping `{=}` on diagonal. | `inducedRel P` and `Finset.filter` on `f x y`. | Verified `composePO_{le,idem,mono}` and exact entry equations `composePO_{lt,gt,self,par}_eq`. | `FAITHFUL` |
| Lemma 7 (`lem:PfyesIyes`, `main.tex:383-385`) | `isSatisfiable_of_composePO`, `isConsistentMultiRelNet_of_composePO` (`BasicLemmas.lean`) | Source: POT instance `I` with `f` and partial order `P` with `P ∘ f` consistent. Lean: exact same hypotheses. | Exact 1:1 conclusion: `I` is satisfiable (and `f` is consistent). | `composePO`, `PotProblem.IsSatisfiable`, `IsConsistentMultiRelNet`. | Direct monotonicity proof; zero extra assumptions. | `FAITHFUL` |
| Definition 8: TOP (`main.tex:394-397`) | `IsTOP` (`Defs.lean`) | Source: partial order `P` on `V`. Lean: `∀ x y z, y ≠ x → z ≠ x → x ∥_P y → x ∥_P z → y = z`. | Exact 1:1 definition of total ordering of pairs. | `PartialOrder V`, `inducedRel P`. | Verified `IsTOP.lt_or_gt_of_par` and `isTOP_orientPair`; inhabited on `ex1P` and `p23`. | `FAITHFUL` |
| Definition 9: Link (`main.tex:405-414`) | `IsLink`, `LinksOverlap`, `LinksOverlapOpposite` (`Defs.lean`) | Source: TOP `P` and multi-relational network `f`. Lean: identical inputs plus list of ordered pairs `L : List (V × V)`. | Exact 1:1 encoding of strict pair-ordering, `{<, >} ⊆ f(a_i, b_i)`, `∥ ∉ f(a_i, b_i)`, and `>, ∥ ∉ f(a_i, b_{i+1})`. | `inducedRel P`, `List (V × V)`, `Finset PotRel`. | Verified non-vacuity and exact membership on Example 11 (`example1_links_and_chains`). | `FAITHFUL` |
| Definition 10: Chain (`main.tex:419-436`) | `IsChain`, `IsBrokenChain` (`Defs.lean`) | Source: TOP `P`, multi-relational network `f`, list of links. Lean: identical inputs plus explicit endpoints `(x, y)` for `IsChain`. | Exact 1:1 encoding of link-alternation, head/tail conditions, and broken chains (`IsBrokenChain`). | `IsLink`, `inducedRel P`, `List (List (V × V))`. | Verified on Example 11 (`example1_links_and_chains`) and 23-variable counterexample `p23`. | `FAITHFUL` |
| Example 11 (`ex:ChainsAndLinks`, `main.tex:440-502`) | `ex1P`, `ex1F`, `example1_links_and_chains` (`Counterexamples.lean`) | Source: 10-variable TOP `(a_1, b_1) < ⋯ < (a_5, b_5)` with specified link relations. Lean: exact `Fin 10` representation. | Verifies the exact links and chains described in Example 11 on `ex1P` and `ex1F`. | `poOfLayer`, `IsLink`, `IsChain`. | Concrete `Fin 10` witness compiled under standard Lean axioms. | `FAITHFUL` |
| Definition 12 (`def:\|\|larger`, `main.tex:506-517`) | `IsParLarger`, `IsParLargerEq`, `IsParMaximal` (`Defs.lean`) | Source: relational networks `f, g` over `V` and property `Q`. Lean: identical pointwise partial order on `∥` occurrences. | Exact 1:1 match for `∥`-larger and `∥`-maximal relational networks. | `RelNet V`, `PotRel.par`. | Used directly in `greedyMaxPar_consistent` to construct the unique `∥`-maximal solution. | `FAITHFUL` |
| Lemma 13 (`lem:todotfpoly`, `main.tex:556-559`) | `isConsistent_composePO_total_iff`, `pot_total_order_in_P` (`BasicLemmas.lean`, `PolyTimeBase.lean`) | Source: POT instance `I` with `f` and total order `T`. Lean: both mathematical 3-consistency characterization (`LinearOrder V`) and concrete `PotTotalOrderLang ∈ Cslib.Complexity.P`. | Exact 1:1 mathematical equivalence via unique `∥`-maximal solution (`greedyMaxPar_consistent`), plus full multi-tape TM membership in `Cslib.Complexity.P`. | `LinearOrder`, `threeConsClosureMat`, `Cslib.Complexity.P`, `encPotTotalOrderInstance`. | Verified `isConsistent_composePO_total_iff_threeConsClosureMat` and `pot_total_order_in_P` with zero `sorry`. | `FAITHFUL` |
| Lemma 14 (`lem:IyesTyes`, `main.tex:588-590`) | `exists_totalOrder_composePO_consistent`, `exists_totalOrder_of_satisfiable` (`BasicLemmas.lean`) | Source: satisfiable POT instance `I` with `f`. Lean: identical assumption on arbitrary `V : Type u`. | Exact 1:1 existence of a `LinearOrder V` such that `T ∘ f` is consistent. | `LinearOrder V`, `composePO`, `IsConsistentMultiRelNet`. | Proved via Zorn / `exists_linearExtension` on the satisfying partial order. | `FAITHFUL` |
| Lemma 15 (`lemma:local`, `main.tex:602-604`) | `localConsistentUpdate_{le,spec,isMaxGeneral}`, `local_consistent_update_polyTime_fixed_k`, `local_consistent_update_fpt` (`BasicLemmas.lean`, `PolyTimeLocal.lean`) | Source: multi-relational network `f`, integer `k > 0`, subset `s ⊆ V` with `\lvert s \rvert = k`. Lean: fixed-`k` polytime (`ComputableInPolyTime`) and parameterized FPT (`ComputableInFPTTime` with parameter `s.length`, matching $O(4^{k^2} \cdot \mathrm{poly}(\Vert I \Vert))$). | Exact semantic specification (`matToMrn_localConsistentUpdateMat`) plus both fixed-`k` polynomial-time and FPT complexity bounds. | `localConsistentUpdateMat`, `ComputableInPolyTime`, `ComputableInFPTTime`. | Base-4 enumeration of all `k × k` relation matrices; verified zero junk values on duplicate/out-of-range indices via `subsetNorm`. | `GENERALIZES` |
| Definition 16 (`def:R_partial`, `main.tex:648-662`) | `orientPair`, `fourConsistentClosure`, `IsPathChainPair`, `rPartial_literal_rule2_unsound`, `rPartial_literal_rule3_inert`, `rPartial_rule3_equality_unsound` (`Defs.lean`, `Reduction.lean`, `Counterexamples.lean`) | Source: TOP `P` and multi-relational network `f`. Lean: repairs Rule 2 sign (`>` not `<`), Rule 3 standalone overlap vacuity, and equality-chain unsoundness via `IsPathChainPair`. | Literal Rules 2 and 3 disproved by compiling counterexamples; sharp repair preserves all sound orientation rules and feeds `rTotal`. | `orientPair`, `fourConsistentClosure`, `IsPathChainPair`. | All three disproofs proved under standard Lean axioms on genuine `IsTOP`/`IsPTOP` carriers. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Definition 17 (`def:R_total`, `main.tex:666-675`) | `rTotal`, `rTotalMat`, `rTotal_isTotal`, `poOfLayer_rTotalMat_eq` (`Reduction.lean`, `PolyTimeReduction.lean`) | Source: TOP `P` and multi-relational network `f`. Lean: deterministic priority order using repaired Rule 2, asymmetric `IsPathChainPair` (`U`), symmetric `IsPathChainPair` (`S`), and fallback parallel pair (`P`), with 4-consistency at each step. | Always outputs a total order extending `P` (`rTotal_isTotal`), and `rTotalMat` matches `rTotal` identically (`poOfLayer_rTotalMat_eq`). | `pickNextPair`, `orientPair`, `fourConsistentClosure`, `rTotalMat`. | Deterministic tie-breaking by `(poRank P x, x.val, y.val)` ensures exact agreement between abstract and bit-matrix implementations. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Definition 18 (`def:R_correct`, `main.tex:685-695`) | `rCorrect`, `rCorrect_consistent` (`Reduction.lean`) | Source: TOP `P` and multi-relational network `f`. Lean: identical oracle reduction using the repaired `rPartial` rules and consistency-checking fallback orientations. | Preserves consistency whenever `P ∘ f` is consistent (`rCorrect_consistent`). | `rCorrectAux`, `IsConsistentMultiRelNet`, `orientPair`. | Verified preservation of `IsTOP` and consistency across all `n` steps. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 19 (`lem:Rpoly`, `main.tex:701-703`) | `literal_chain_pair_npHard`, `computableInPolyTime_fourConsClosureMat`, `computableInPolyTime_pathChainPairMat`, `computableInPolyTime_rTotalMat` (`LiteralChainNPHard.lean`, `PolyTimeFourCons.lean`, `PolyTimePathChain.lean`, `PolyTimeReduction.lean`) | Source: arbitrary POT instance with `f` and TOP `P`. Lean: disproves polytime literal `IsChain` membership via `SATLang` reduction and proves polytime computability of the repaired `rTotalMat`. | Literal chain test is NP-hard even on 4-consistent, globally consistent strict TOPs; repaired `rTotalMat` runs in polynomial time (`ComputableInPolyTime`). | `PolyTimeReducible`, `SATLang`, `LiteralChainPairLang`, `fourConsClosureMat`, `pathChainPairMat`, `rTotalMat`. | Full multi-tape TM polytime proofs verified with zero `sorry`; reduction soundness and completeness proved in `LiteralChain4Cons` and `LiteralChainNPHard`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Lemma 20 (`lem:RRoracleDiff`, `main.tex:716-720`) | `no_forced_pair_of_no_pathChain` (`ExactLemma11.lean`) | Source: TOP `P`, 4-consistent `P ∘ f = f`, `P ∘ f` consistent. Lean: exact same hypotheses plus path-chain-free condition (`¬ IsPathChainPair P f x y` for all incomparable `x, y`). | Proves every incomparable pair `(x, y)` can be consistently oriented in both directions (`x < y` and `y < x`), even when equality `=` is allowed. | `IsTOP`, `IsFourConsistent`, `IsPathChainPair`, `orientPair`. | Handles equality equivalence classes cleanly using `PairCovering` and `RankOrder`; resolves the equality gap noted at `main.tex:797-800`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Definition 21: PTOP (`main.tex:749-751`) | `IsPTOP`, `numPTOPs`, `numPTOPs_eq_factorial_div_pow`, `isPTOP_unrankPTOP`, `unrankPTOP_surjective` (`Defs.lean`, `PtopUnrank.lean`) | Source: TOP `P` where every element either has a unique incomparable partner or is strictly maximal. Lean: exact same predicate. | Exact 1:1 definition; exact count `numPTOPs n = n! / 2^(n / 2)` and polynomial-time surjective unranker `unrankPTOP` proved. | `IsTOP`, `inducedRel`, `unrankPTOP`, `numPTOPs`. | Verified `isPTOP_unrankPTOP` and `unrankPTOP_surjective` for all `n : ℕ`. | `FAITHFUL` |
| Definition 22: Reducible TOP (`main.tex:753-756`) | `rTotal`, `rCorrect`, `exists_reducible_ptop` (`Reduction.lean`) | Source: TOP `P` and multi-relational network `f` with `R_tot(P, f) = R_corr(P, f)`. Lean: exact equality `rTotal P hTOP f = rCorrect P hTOP f`. | Exact 1:1 reducibility criterion. | `rTotal`, `rCorrect`. | Used directly in `exists_reducible_ptop` and `isConsistentMultiRelNet_iff_exists_ptop_rTotal`. | `FAITHFUL` |
| Lemma 23 (`lem:binaryPartialOrderExistance`, `main.tex:760-762`) | `exists_reducible_ptop`, `isConsistentMultiRelNet_iff_exists_ptop_rTotal` (`Reduction.lean`) | Source: satisfiable POT instance `I` with `f` (on `Fin n`). Lean: consistent `f : MultiRelNet (Fin n)`. | Exact 1:1 existence of a PTOP `P` on `Fin n` such that `rTotal P hTOP f` produces a consistent total order (and `rTotal = rCorrect`). | `IsPTOP`, `rTotal`, `rCorrect`, `ptopScore`. | Terminating well-founded induction on binary-counter potential `ptopScore` via `z`-swap; handles equality classes soundly. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| Theorem 24 (`thm:potfinal`, `main.tex:804-806`) | `stirling_02601_counterexample`, `numPTOPs_le_02602`, `pot_decidable_in_ptop_time_and_poly_space`, `pot_decidable_in_02602_time`, `potLang_nontrivial` (`Algorithm.lean`) | Source: arbitrary POT instance `I = (V, C)` with `\lvert V \rvert = n`. Lean: `RawPotInstance` encoded via `encRawPotInstance`. | Exact `O*(n! / 2^(n / 2))` time and `poly(\Vert I \Vert)` space bound (`pot_decidable_in_ptop_time_and_poly_space`); refutes literal `0.2601` constant and proves repaired `O*((0.2602 n)^n)` bound (`pot_decidable_in_02602_time`). | `PotLang`, `DecidableInTimeAndSpace`, `DecidableInTimeO`, `numPTOPs`, `unrankPTOP`, `rTotalMat`, `threeConsClosureMat`. | Non-vacuity proved by `potLang_nontrivial` (`figure1Instance ∈ PotLang ∧ unsatPotInstance ∉ PotLang`); verified under standard Lean axioms. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |

## Modules

- `Papers.arxiv_2305_15917.Defs`: POT basic relations, relational and multi-relational networks, `composePO`, TOPs/PTOPs, links, chains, path-chains, and TM encodings (`encRawPotInstance`).
- `Papers.arxiv_2305_15917.BasicLemmas`: Lemma 7 (`lem:PfyesIyes`), Lemma 14 (`lem:IyesTyes`), abstract Lemma 15 (`lemma:local`), 3-consistency completeness (`greedyMaxPar_consistent`, `isConsistent_composePO_total_iff`), and 3-/4-consistency closures.
- `Papers.arxiv_2305_15917.PairCovering`: Finite pair-covering and 4-consistency parallel-preservation lemmas.
- `Papers.arxiv_2305_15917.RankOrder`: Partial-order rank invariants, canonical PTOPs (`ptopOfRank`), and linear extensions of TOPs.
- `Papers.arxiv_2305_15917.ExactLemma11`: Lemma 20 (`lem:RRoracleDiff`, `no_forced_pair_of_no_pathChain`) with full equality support.
- `Papers.arxiv_2305_15917.Reduction`: Repaired deterministic reduction `rTotal`, oracle `rCorrect`, Lemma 23 (`lem:binaryPartialOrderExistance`, `exists_reducible_ptop`), and `isConsistentMultiRelNet_iff_exists_ptop_rTotal`.
- `Papers.arxiv_2305_15917.Counterexamples`: Example 11 (`example1_links_and_chains`) and compiling Case-1 counterexamples for Definition 16 (`def:R_partial`) Rules 2 and 3.
- `Papers.arxiv_2305_15917.LiteralChainBase`, `LiteralChain4Cons`, `LiteralChainNPHard`: Polynomial-time reduction from `SATLang` establishing NP-hardness of literal chain membership (`literal_chain_pair_npHard`).
- `Papers.arxiv_2305_15917.PolyTimeBase`: Bit-matrix representation, 3-consistency closure `threeConsClosureMat`, and `pot_total_order_in_P` (Lemma 13, `lem:todotfpoly`).
- `Papers.arxiv_2305_15917.PtopUnrank`: Polynomial-time `numPTOPs` (`n! / 2^(n/2)`) and surjective PTOP unranker `unrankPTOP`.
- `Papers.arxiv_2305_15917.PolyTimeFourCons`: Polynomial-time 4-consistency closure `fourConsClosureMat`.
- `Papers.arxiv_2305_15917.PolyTimePathChain`: Polynomial-time path-chain DAG reachability `pathChainPairMat`.
- `Papers.arxiv_2305_15917.PolyTimeReduction`: Polynomial-time deterministic reduction `rTotalMat` (repaired Lemma 19, `lem:Rpoly`).
- `Papers.arxiv_2305_15917.PolyTimeLocal`: Fixed-`k` polynomial-time and parameterized FPT local-consistency updates (Lemma 15, `lemma:local`).
- `Papers.arxiv_2305_15917.Algorithm`: Counted polynomial-space search combinator, `0.2601` Stirling constant refutation, `0.2602` upper bound, and Theorem 24 (`pot_decidable_in_ptop_time_and_poly_space`, `pot_decidable_in_02602_time`).
