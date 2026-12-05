# Formalization of *Network Abstractions for Characterizing Communication Requirements in Asynchronous Distributed Systems* (`arXiv:2310.12615`)

Lean 4 (`v4.36.0`) formalization of Hugo Rincon Galeana and Ulrich Schmid, *"Network Abstractions for Characterizing Communication Requirements in Asynchronous Distributed Systems"* (`arXiv:2310.12615`; compiled TeX title *"An Asynchronous Graph Characterization of Byzantine Firing Rebels"*).

## Scope Summary

All compiled definitions, algorithms, remarks, soundness lemmas, graph-theoretic theorems, and valid impossibility results of `arXiv:2310.12615` are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

During formalization, five claimed necessity/biconditional results (`lem:frimp`, `thm:firingrebels`, `lem:coroot`, `thm:firingrebelsrelay`, and the Section 4 Corollary) were found to be mathematically false under all standing hypotheses of the paper. Rather than weakening definitions or introducing extra assumptions, we prove all valid parts of the paper (including Algorithm 1, Algorithm 2, `lem:source`, `lem:infinity`, `lem:infconnected`, and the temporal-epistemic framework), commit public zero-`sorry` disproofs of all five false claims on concrete non-vacuous counterexamples (detailed in `## Refuted Key Results`), and prove the true sharp biconditional characterization of Firing Rebels with Relay (`Papers.arxiv_2310_12615.firingRebelsWithRelay_solvable_iff`, requiring `3f + 1 ≤ |P|` and `(2f + 1)`-strong vertex connectivity of `G^ω`, with no co-root requirement).

## Source & Attribution

- **Title**: *Network Abstractions for Characterizing Communication Requirements in Asynchronous Distributed Systems*
- **Author(s)**: Hugo Rincon Galeana, Ulrich Schmid
- **Copyright**: Copyright © 2023 Hugo Rincon Galeana, Ulrich Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.12615 (`arXiv:2310.12615`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Each refuted claim below is disproved unconditionally under all standing and local hypotheses of `arXiv:2310.12615` on standard Lean axioms, accompanied by a non-vacuity witness confirming that the counterexample system satisfies all standing assumptions.

- **Lemma `lem:frimp` (`main.tex:446-448`, `arXiv:2310.12615`)** — Refuted by `Papers.arxiv_2310_12615.not_firingRebels_impossibility` (non-vacuity witness: `Papers.arxiv_2310_12615.counterexampleSystem5_nonvacuous`). On `Fin 5` with `f = 1`, `counterexampleSystem5` admits a message schedule whose non-delivered arcs prevent any static abstraction `G` from making `S = {0, 1, 2}` a `3`-strong root (`Papers.arxiv_2310_12615.not_exists_strongRoot_commAbs_counterexampleEnv5`), while Algorithm 1 (`algFR 1`) solves Firing Rebels (`Papers.arxiv_2310_12615.algFR_solvesFiringRebels_counterexampleSystem5`). Downstream results not formalized (depend on refuted `lem:frimp`): necessity half of Theorem `thm:firingrebels` (`main.tex:458-460`). (Lemma `lem:infconnected`, `main.tex:582-591`, originally cited `lem:frimp`, but its statement is true and is proved independently in `RelayImpossibility.lean`.)
- **Theorem `thm:firingrebels` (`main.tex:458-460`, `arXiv:2310.12615`)** — Refuted by `Papers.arxiv_2310_12615.not_firingRebels_solvability_iff` (non-vacuity witness: `Papers.arxiv_2310_12615.counterexampleSystem5_nonvacuous`). The sufficiency half is proved in `Papers.arxiv_2310_12615.algFR_solvesFiringRebels_of_strongRoot`; the claimed necessity direction fails on `counterexampleSystem5`. Downstream results not formalized (depend on refuted `thm:firingrebels`): none beyond the biconditional statement itself.
- **Lemma `lem:coroot` (`main.tex:593-595`, `arXiv:2310.12615`)** — Refuted by `Papers.arxiv_2310_12615.not_coroot_impossibility` (non-vacuity witness: `Papers.arxiv_2310_12615.counterexampleSystem8_nonvacuous`). On `Fin 8` with `f = 2` (`n = 8 ≥ 3f + 1`), `counterexampleDigraph8` is `5`-strongly vertex-connected (`Papers.arxiv_2310_12615.isStronglyVertexConnected_counterexampleDigraph8`) while every vertex in `{2, 3, 4, 5, 6, 7}` has in-degree `4 < 5`, so `periodicFragment counterexampleDigraph8` admits no dynamic network abstraction whose graphs have any nonempty `5`-co-root (strict or closed) with respect to `{0, 1}` (`Papers.arxiv_2310_12615.not_exists_coroot_dynAbs_counterexampleDigraph8`), yet `mengerFRR 2` solves Firing Rebels with Relay (`Papers.arxiv_2310_12615.mengerFRR_solvesFiringRebelsWithRelay_counterexampleSystem8`). Downstream results not formalized (depend on refuted `lem:coroot`): necessity half of Theorem `thm:firingrebelsrelay` (`main.tex:605-607`) and necessity of Formula (6) in the Section 4 Corollary (`main.tex:682-684`).
- **Theorem `thm:firingrebelsrelay` (`main.tex:605-607`, `arXiv:2310.12615`)** — Refuted by `Papers.arxiv_2310_12615.not_firingRebelsWithRelay_solvability_iff` (non-vacuity witness: `Papers.arxiv_2310_12615.counterexampleSystem8_nonvacuous`). The sufficiency half is proved in `Papers.arxiv_2310_12615.algFRR_solvesFiringRebelsWithRelay`; the claimed co-root necessity fails on `counterexampleSystem8`, and the true sharp biconditional characterization without co-roots is proved in `Papers.arxiv_2310_12615.firingRebelsWithRelay_solvable_iff`. Downstream results not formalized (depend on refuted `thm:firingrebelsrelay`): necessity of Formula (6) in the Section 4 Corollary (`main.tex:682-684`).
- **Section 4 Corollary (`main.tex:682-684`, `arXiv:2310.12615`)** — Necessity of Formula (6) refuted literally by `Papers.arxiv_2310_12615.not_epistemic_formula6_necessary_literal` (non-vacuity witness: `Papers.arxiv_2310_12615.completeSystem4_nonvacuous`) and in its repaired co-root graph counterpart by `Papers.arxiv_2310_12615.not_epistemic_coroot_necessary` (non-vacuity witness: `Papers.arxiv_2310_12615.counterexampleSystem8_nonvacuous`). Literally as written (`main.tex:661, 671, 677`), `S(B, a)` is empty whenever `|P| ≤ 3f + 1`, making `formula6 1` unsatisfiable on `Fin 4` even though Firing Rebels with Relay is solvable on `completeSystem4` (`K_4`, `f = 1`); even after repairing `S(B, a)` to `P \ {a}`, the co-root condition remains unnecessary by `counterexampleSystem8`. The sufficiency direction of the corresponding graph conditions is proved in `Papers.arxiv_2310_12615.epistemic_graph_conditions_sufficient`. Downstream results not formalized (depend on refuted Corollary `main.tex:682-684`): none.

## Formalization Notes

The following mathematical subtleties arose while formalizing `arXiv:2310.12615`; all counterexamples and repairs are proved in Lean under standard Lean axioms.

1. **Path concatenation in `def:finnetabs` and `def:dynnetabs` (`main.tex:267-283`)**:
   The literal wording restricts finite network abstractions to simple (duplicate-free) paths obtained by concatenating simple paths across `G₁, …, Gₖ`. Over any finite process set `P`, every simple path has length at most `|P|`, so a fragment whose messages all cease after tick `2|P|` still satisfies the literal infinite-sequence condition (`Papers.arxiv_2310_12615.exists_finiteLifetime_literalDynamicNetworkAbstraction`), breaking time-shiftability and relay liveness. Allowing piecewise-simple walks (`IsPiecewiseSimpleWalk`: concatenations of simple paths from each `Gᵢ` in sequence) repairs `IsFiniteNetworkAbstraction` and `IsDynamicNetworkAbstraction`, making Remark `rem:graphcompressor` (`isDynamicNetworkAbstraction_const_iSup_of_frequently`) and the suffix shift lemma (`isDynamicNetworkAbstraction_shift_after`) hold unconditionally.

2. **Edge-case cardinality guards in `thm:menger` (`main.tex:358-360`) and `thm:connroot` (`main.tex:380-382`)**:
   - In `thm:menger`, when `|V| = 1`, the pairwise internally-disjoint-paths condition holds vacuously for `k = 1`, whereas `1`-strong vertex connectivity requires `1 < |V|` (`not_menger_without_nontrivial`). Adding `[Nontrivial V]` restores the exact equivalence (`isStronglyVertexConnected_iff_forall_exists_internallyDisjoint`).
   - In `thm:connroot`, when `|V| ≤ k`, the universal quantification over `k`-element subsets `S` is vacuous (or leaves no `v ∉ S`), whereas `k`-strong vertex connectivity requires `k < |V|` (`not_connroot_without_card_bound`). Adding `k < Fintype.card V` restores the exact equivalence (`isStronglyVertexConnected_iff_forall_isStrongRoot`).

3. **Why `lem:frimp` and `thm:firingrebels` fail (`main.tex:446-460`)**:
   The informal proof attempts to force a single static graph `G` in `ST · G` by taking the graph of all causal links present in a fixed run. However, in `counterexampleEnv5` (`Fin 5, f = 1`), `S = {0, 1, 2}` has `3` internally-disjoint causal chains to `3` and `3` internally-disjoint causal chains to `4` realized at staggered send times, so `algFR 1` reliably fires everywhere (`Papers.arxiv_2310_12615.algFR_solvesFiringRebels_counterexampleSystem5`); yet `1 → 3` and `1 → 4` are never realized as compatible edges of a single static abstraction `G` where `S` is a `3`-strong root (`Papers.arxiv_2310_12615.not_exists_strongRoot_commAbs_counterexampleEnv5`), refuting `lem:frimp` (`Papers.arxiv_2310_12615.not_firingRebels_impossibility`) and `thm:firingrebels` (`Papers.arxiv_2310_12615.not_firingRebels_solvability_iff`, witness `Papers.arxiv_2310_12615.counterexampleSystem5_nonvacuous`).

4. **Why `lem:coroot` and `thm:firingrebelsrelay` fail (`main.tex:593-607`), and the sharp characterization**:
   The informal argument for `lem:coroot` claims that an `f`-set `B` can trap `|P| - f` correct processes unless `f + 1` of them have `2f + 1` direct in-neighbors. In `counterexampleDigraph8` (`Fin 8, f = 2`), every vertex in `{2, 3, 4, 5, 6, 7}` has only `4 < 5` direct in-neighbors (so no `5`-co-root exists w.r.t. `{0, 1}`, `Papers.arxiv_2310_12615.not_exists_coroot_dynAbs_counterexampleDigraph8`), yet the digraph is `5`-strongly vertex-connected (`Papers.arxiv_2310_12615.isStronglyVertexConnected_counterexampleDigraph8`). Using Menger's theorem (`source_lemma`), the protocol `mengerFRR` accumulates `f + 1` disjoint relay chains per witness origin rather than relying on direct 1-hop neighborhoods, solving Firing Rebels with Relay whenever `3f + 1 ≤ |P|` and `G^ω` is `(2f + 1)`-strongly vertex-connected (`Papers.arxiv_2310_12615.mengerFRR_solvesFiringRebelsWithRelay_counterexampleSystem8`). This refutes `lem:coroot` (`Papers.arxiv_2310_12615.not_coroot_impossibility`) and `thm:firingrebelsrelay` (`Papers.arxiv_2310_12615.not_firingRebelsWithRelay_solvability_iff`, witness `Papers.arxiv_2310_12615.counterexampleSystem8_nonvacuous`). Pairing `mengerFRR` with the classical `n ≤ 3f` impossibility (`not_solvesFiringRebelsWithRelay_of_card_le_three_mul`) and the direct vertex-cut proof of `lem:infconnected` (`exists_run_not_relay_of_not_infConnected`) yields the exact biconditional `Papers.arxiv_2310_12615.firingRebelsWithRelay_solvable_iff`.

5. **Repaired proof of `lem:infinity` (`main.tex:561-578`)**:
   The informal proof of `lem:infinity` constructs a single auxiliary run, but isolating a correct process after the finite communication window requires an additional indistinguishability hop to ensure that the isolated group `C` does not fire prematurely during the initial burst. Our proof uses four coupled runs (`r₀`, `r₀_byz`, `r₂`, `r'`) to prove `exists_run_not_relay_of_finite_commAbstraction` cleanly for all `1 ≤ f` and `2f + 1 ≤ |P|`.

6. **Section 4 Formula (6) (`main.tex:661-684`)**:
   In `main.tex:661`, `S(B, a)` is defined as the subsets of size `2f + 1` disjoint from `B ∪ {a}`, which forces `|P| ≥ 3f + 2` for `S(B, a)` to be nonempty and makes `formula6 f` unsatisfiable for all `|P| ≤ 3f + 1` (`not_satisfies_formula6_of_card_le`), refuting literal Formula (6) necessity even on `completeSystem4` (`Papers.arxiv_2310_12615.not_epistemic_formula6_necessary_literal`, witness `Papers.arxiv_2310_12615.completeSystem4_nonvacuous`). Even when `S(B, a)` is broadened to `P \ {a}` (`formula6Repaired`), the co-root condition remains stronger than necessary for Firing Rebels with Relay (`Papers.arxiv_2310_12615.not_epistemic_coroot_necessary`, while sufficiency of the graph conditions holds via `Papers.arxiv_2310_12615.epistemic_graph_conditions_sufficient`).

## Module & Declaration Map

| Paper item (`main.tex`) | Status | Lean module | Primary declaration(s) |
| --- | --- | --- | --- |
| Def. `def:schedule` (L200) | Formalized | `NetworkAbstractions.lean` | `MessageSchedule` |
| Def. `def:eventsched` (L208) | Formalized | `NetworkAbstractions.lean` | `EventSchedule`, `EventSchedule.participating` |
| Def. `def:discfragment` (L216) | Formalized | `NetworkAbstractions.lean` | `DiscreteFragment`, `DiscreteFragment.IsZenoFree` |
| Def. `def:runfrag` (L224) | Formalized | `NetworkAbstractions.lean` | `RunFragment`, `RunFragment.toDiscreteFragment` |
| Def. `def:pathclosedsch` (L247) | Formalized | `NetworkAbstractions.lean` | `HasCausalChain`, `IsPathClosed` |
| Def. `def:staticnet` (L257) | Formalized | `NetworkAbstractions.lean` | `IsStaticNetworkAbstraction` |
| Def. `def:finnetabs` (L269) | Case-1 repair + witness | `NetworkAbstractions.lean` | `IsFiniteNetworkAbstraction`, `IsLiteralFiniteNetworkAbstraction` |
| Def. `def:dynnetabs` (L281) | Case-1 repair + witness | `NetworkAbstractions.lean` | `IsDynamicNetworkAbstraction`, `exists_finiteLifetime_literalDynamicNetworkAbstraction` |
| Rem. `rem:graphcompressor` (L285) | Formalized | `NetworkAbstractions.lean` | `isDynamicNetworkAbstraction_const_iSup_of_frequently` |
| Def. `def:eventgraph` (L291) | Formalized | `NetworkAbstractions.lean` | `eventGraph` |
| Def. `def:commabs` (L295) | Formalized | `NetworkAbstractions.lean` | `IsFiniteCommAbstraction`, `IsCommWalk` |
| Def. `def:dyncomm` (L306) | Formalized | `NetworkAbstractions.lean` | `IsDynamicCommAbstraction` |
| Def. `def:firing` (L342) | Formalized | `SystemModel.lean` | `SatisfiesCorrectness`, `SatisfiesUnforgeability`, `SatisfiesRelay`, `SolvesFiringRebels`, `SolvesFiringRebelsWithRelay` |
| Def. `def:vertexconn` (L354) | Formalized | `Connectivity.lean` | `IsStronglyVertexConnected` |
| Thm. `thm:menger` (L358) | Case-1 guard + witness | `Connectivity.lean` | `isStronglyVertexConnected_iff_forall_exists_internallyDisjoint`, `not_menger_without_nontrivial` |
| Lem. `lem:source` (L363) | Formalized | `Connectivity.lean` | `source_lemma`, `source_lemma_of_le` |
| Def. `def:strroot` (L376) | Formalized | `Connectivity.lean` | `IsStrongRoot` |
| Thm. `thm:connroot` (L380) | Case-1 guard + witness | `Connectivity.lean` | `isStronglyVertexConnected_iff_forall_isStrongRoot`, `not_connroot_without_card_bound` |
| Alg. `alg:FR` (L389) | Formalized | `FiringRebels.lean` | `algFR`, `AlgFRState` |
| Lem. `lem:alg1corr` (L426) | Formalized | `FiringRebels.lean` | `algFR_correctness` |
| Lem. `lem:alg1unfor` (L438) | Formalized | `FiringRebels.lean` | `algFR_unforgeability` |
| Lem. `lem:frimp` (L446) | **Case-2 refuted** | `FiringRebels.lean` | `not_firingRebels_impossibility`, `counterexampleSystem5_nonvacuous` |
| Thm. `thm:firingrebels` (L458) | Sufficiency + **Case-2 refuted** | `FiringRebels.lean` | `algFR_solvesFiringRebels_of_strongRoot`, `not_firingRebels_solvability_iff` |
| Def. Co-root (L473) | Formalized | `Connectivity.lean` | `IsCoRoot`, `IsClosedCoRoot`, `isCoRoot_iff_inDegree` |
| Alg. `alg:FRR` (L482) | Formalized | `AlgFRRCore.lean` | `algFRR`, `AlgFRRState`, `AlgFRRMsg` |
| Lem. `lem:alg2unforg` (L526) | Formalized | `AlgFRRCore.lean` | `algFRR_unforgeability` |
| Lem. `lem:alg2corr` (L534) | Formalized | `FiringRebelsWithRelay.lean` | `algFRR_correctness` |
| Lem. `lem:alg2rel` (L546) | Formalized | `FiringRebelsWithRelay.lean` | `algFRR_relay` |
| Lem. `lem:infinity` (L561) | Formalized (repaired proof) | `RelayImpossibility.lean` | `exists_run_not_relay_of_finite_commAbstraction` |
| Lem. `lem:infconnected` (L582) | Formalized (independent proof) | `RelayImpossibility.lean` | `exists_run_not_relay_of_not_infConnected` |
| Lem. `lem:coroot` (L593) | **Case-2 refuted** | `MengerRelayProtocol.lean` | `not_coroot_impossibility`, `counterexampleSystem8_nonvacuous` |
| Thm. `thm:firingrebelsrelay` (L605) | Sufficiency + **Case-2 refuted** + sharp iff | `FiringRebelsWithRelay.lean`, `MengerRelayProtocol.lean`, `RelayImpossibility.lean` | `algFRR_solvesFiringRebelsWithRelay`, `not_firingRebelsWithRelay_solvability_iff`, `firingRebelsWithRelay_solvable_iff` |
| §4 Modal logic & Formulas (1)–(6) (L613–680) | Formalized | `EpistemicLogic.lean` | `ByzantineInterpretedSystem`, `believes_of_disjoint_hopeChains`, `formula1`–`formula6`, `floodProto`, `floodSystem`, `floodSystem_eventually_believes_start_of_connected` |
| Cor. (L682) | Sufficiency + **Case-2 refuted** | `EpistemicLogic.lean` | `epistemic_graph_conditions_sufficient`, `not_epistemic_formula6_necessary_literal`, `not_epistemic_coroot_necessary` |

## Upstream Reuse

- **`Mathlib`**: `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `WithTop`, `Finset`, `Fintype`, `List.Nodup`, `List.IsChain`, `Set.ncard`.
- **`TauCeti`**: `TauCeti.IsVertexStrong`, `TauCeti.isVertexStrong_iff_exists_paths`, `TauCeti.ArrowWalk`, `TauCeti.ReachableAvoiding` (`TauCeti.Combinatorics.Network.Connectivity.Basic`).
- **`Cslib`**: `Cslib.Logic.Modal.Proposition`, `Cslib.Logic.Modal.Model`, `Cslib.Logic.Modal.Satisfies`, `Cslib.Frame.ofRelations`, `PFunctor.linear` (`Cslib.Logics.Modal.{Basic,Semantics,Unary.Basic}`, `Cslib.Foundations.Semantics.Frame.Basic`).
- **`CslibFrontier`**: `Digraph.IsDipath`, `Digraph.InternallyDisjoint` (`CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity`).
