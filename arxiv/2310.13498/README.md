# Checking History-Determinism is NP-hard for Parity Automata (`arXiv:2310.13498`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Keya Prakash, *"Checking History-Determinism is
NP-hard for Parity Automata"* (`arXiv:2310.13498`), proved unconditionally under standard Lean
axioms with zero `sorry`s and zero custom or literature axioms.

## Source & Attribution

- **Title**: *Checking History-Determinism is NP-hard for Parity Automata*
- **Author(s)**: Keya Prakash
- **Copyright**: Copyright © 2023 Keya Prakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.13498 (`arXiv:2310.13498`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every claim of `arXiv:2310.13498` (`main.tex`) is formalized and
proved. Four minor edge-case slips in the source preprint were discovered and verified with
compiling witnesses under standard Lean axioms, and each was paired with its sharp repair and full
proofs of all downstream results:

1. **Zielonka tree leaf count in `lem:Appendix2` (`main.tex:521–523, 583–631`, `arXiv:2310.13498`)**:
   The preprint states that the Zielonka tree $Z_{d_2}$ of the Büchi-parity Muller condition
   $([1,2] \times [0, d_2], F)$ has $\lceil d_2 / 2 \rceil$ leaves and height $d_2$. Because the
   bottom even layer $[0, 0]$ contributes an additional leaf alongside the $\lceil d_2 / 2 \rceil$
   odd-layer leaves $\{1\} \times [0, 2k+1]$, the exact leaf count is $\lceil d_2 / 2 \rceil + 1$
   (with height $d_2$).
   - **Witness:** `Papers.arxiv_2310_13498.zielonka_buchiParity_counterexample` (proves
     `zielonkaLeaves (buchiParityAccept 1) = 2 ≠ (1 + 1) / 2` and
     `zielonkaLeaves (buchiParityAccept 2) = 2 ≠ (2 + 1) / 2`).
   - **Sharp repair:** `Papers.arxiv_2310_13498.zielonka_buchiParity_leaves_and_height` and
     `Papers.arxiv_2310_13498.buchiParityZielonkaStep_accepts_iff`.

2. **State and vertex bounds in `lem:lastlemma` (`main.tex:517, 526–528`, `arXiv:2310.13498`)**:
   The preprint writes the parity-to-Büchi state count as $n_1 \cdot d_1$ and the resulting parity
   game vertex count as $n_1 \cdot d_1 \cdot n_2 \cdot |\Sigma| \cdot \lceil d_2 / 2 \rceil$.
   Three small constant-factor adjustments are needed: (a) a 1-state $d_1 = 1$ co-Büchi automaton
   has no language-equivalent 1-state Büchi automaton, so the wait-and-guess construction uses
   $n_1 \cdot (\lfloor d_1 / 2 \rfloor + 2)$ states; (b) the bipartite simulation arena with
   rejecting sinks for incomplete automata has $(n_1' + 1) \cdot (n_2 + 1) \cdot (|\Sigma| + 1)$
   vertices; and (c) the Zielonka automaton has $\lceil d_2 / 2 \rceil + 1$ states. These changes
   preserve polynomial-time reducibility and the exact quasi-polynomial complexity bound of
   `thm:inclusion-theorem`.
   - **Witness:** `Papers.arxiv_2310_13498.coBuchi_not_oneState_buchi` (proves that the 1-state
     $d_1 = 1$ co-Büchi automaton `oneStateCoBuchi` for $(0+1)^* 1^\omega$ admits no
     language-equivalent 1-state Büchi automaton).
   - **Sharp repair:** `Papers.arxiv_2310_13498.parityToBuchi_wellFormed`,
     `Papers.arxiv_2310_13498.parityToBuchi_language_eq`,
     `Papers.arxiv_2310_13498.hdContainmentToParityGame_spec`, and
     `Papers.arxiv_2310_13498.hdContainment_decidableIn_qpoly_time_and_poly_space`.

3. **Out-degree $\ge 2$ at Eve vertices in `lem:hd-is-np-hard` and `lemma:token-games-are-hard` (`main.tex:470, 575`, `arXiv:2310.13498`)**:
   The proofs of `lem:hd-is-np-hard` and `lemma:token-games-are-hard` choose a distinct outgoing
   edge $f' \neq f$ from each Eve vertex $v \in V_\exists$ to enable a jump from the $H$-copy to
   the deterministic $D$-copy. When an Eve vertex has out-degree 1, no jump transition exists, so
   $L(H) = \emptyset \neq L(D)$ and $H$ becomes trivially history-deterministic even when Adam wins
   the good 2-D parity game $G$.
   - **Witness:** `Papers.arxiv_2310_13498.buildH_singleOutDeg_counterexample` (proves that on
     the well-formed good 2-D parity game `trivialLoseGoodGame`, Adam wins `G`, yet
     `IsHistoryDeterministic (buildH G)` and `LanguageSubset (buildD G) (buildH G)` fails).
   - **Sharp repair:** `Papers.arxiv_2310_13498.ensureOutDegTwo` (polynomial-time gadget adding
     an auxiliary losing dummy vertex so every Eve vertex has out-degree $\ge 2$, preserving
     well-formedness, goodness, and Eve-winning), proved in
     `Papers.arxiv_2310_13498.ensureOutDegTwo_spec`,
     `Papers.arxiv_2310_13498.buildH_five_way_equiv`, and
     `Papers.arxiv_2310_13498.hd_and_token_games_hardness`.

4. **CNF/DNF wording slip in `lem:special-parity-is-np-hard` (`main.tex:423`, `arXiv:2310.13498`)**:
   Line 423 informally writes "disjunction of conjunctions" when introducing the `SAT` formula
   $\varphi$, while the construction and proof (`main.tex:451–453`) treat $\varphi$ as a CNF
   formula (conjunction of disjunctive clauses). The formalization reduces from `CslibFrontier`'s
   canonical CNF `SAT` problem (`cnfToGoodTwoDimParityGame` in `GoodTwoDimHardness.lean`).

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.ωSequence`, `Cslib.ωSequence.infOcc`, `Cslib.PolynomiallyBounded`,
  `Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.DTIME`,
  `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.NPHard`, `Cslib.Complexity.NPComplete`,
  `Cslib.Complexity.SAT`, `Cslib.Complexity.CNF`.
- **`CslibFrontier`**: Multi-tape Turing machine complexity framework (`Turing.MultiTapeTM`),
  encodings (`encNat`, `encUnary`, `encBits`, `encBool`, `encPair`, `encList`, `encOption`),
  `ComputableInPolyTime` combinators, `ComputableInTimeAndSpace`, `DecidableInTimeAndSpace`,
  `exists_computableInTimeAndSpace_iterateWhile`, `ComputableInTimeAndSpace.comp_space`, and the
  Cook–Levin theorem (`Cslib.Complexity.sat_npComplete`).
- **`Mathlib`**: `Finset`, `Fintype`, `Filter.atTop`, `Nat.log`, `Equiv`, and order/list APIs.

## Mapping from `arXiv:2310.13498` to Lean 4

| Source item (`main.tex`) | Lean module | Lean declaration(s) |
| --- | --- | --- |
| §2.1–2.3 Arenas, parity conditions, parity games (`main.tex:136–151`) | `Defs.lean`, `VertexArena.lean` | `SatisfiesParity`, `ParityGame`, `ParityGame.EveWins`, `ParityGame.AdamWins`, `VertexArena` |
| §2.3 Parity games in quasi-polynomial time & poly-space, fixed index in `P` (`[JL17]`, `[CaludeJKLS22]`, `main.tex:151, 513, 529`) | `UniversalTree.lean`, `UniversalTreeEmbed.lean`, `ParityGameProgress.lean`, `ParityGameZielonka.lean`, `UniversalTreePolyTime.lean`, `ParityGameSolver.lean` | `parityGameWin_decidableIn_qpoly_time_and_poly_space`, `parityGameWin_mem_DTIME_qpoly`, `fixedPriorityParityGameWin_mem_P` |
| §2.4 Def. `def:Zielonkatree` (`main.tex:158–162`) | `ZielonkaTree.lean` | `MullerCondition`, `SatisfiesMuller`, `zielonkaTree`, `zielonkaLeaves`, `zielonkaHeight`, `IsZielonkaTree` |
| §2.4 Lemma `lem:zielonka-automata` (`[CCF21]`, `main.tex:163–168`) | `ZielonkaTree.lean` | `zielonkaStep`, `zielonkaPrio`, `zielonkaAutomaton_accepts_iff` |
| §2.4 Lemma `lem:Muller to Parity reduction` (`main.tex:169–173`) | `MullerGame.lean` | `MullerGame`, `productMullerParityGame`, `productMullerParityGame_equiv` |
| §2.5 2-D parity games, Rabin positional determinacy (`[Emerson85]`, `main.tex:174–184`) | `Defs.lean`, `RabinDeterminacy.lean`, `TwoDimParityDeterminacy.lean` | `TwoDimParityGame`, `RabinWin`, `rabin_positional_determinacy`, `TwoDimParityGame.eveWins_iff_exists_positional`, `TwoDimParityGame.determinacy` |
| §2.5 Theorem (`[CHP07]`, `main.tex:185–187`) | `TwoDimParityNP.lean`, `GoodTwoDimHardness.lean` | `twoDimParityGameWin_mem_NP`, `twoDimParityGameWin_npComplete` |
| §2.5 Remark (disjunctive 2-D parity games, `main.tex:189–191`) | `TwoDimParityNP.lean`, `GoodTwoDimHardness.lean` | `TwoDimParityGame.dualizeFirst`, `twoDimParityGameWin_polyTimeReducible_disj`, `disjTwoDimParityGameWin_polyTimeReducible`, `disjTwoDimParityGameWin_npComplete` |
| §2.6–2.8 Parity automata, `Sim(A, B)`, letter game, HD (`main.tex:193–237`) | `Defs.lean`, `SimulationGame.lean`, `SimulationNP.lean` | `ParityAutomaton`, `ParityAutomaton.language`, `Simulates`, `IsHistoryDeterministic`, `simToTwoDimParityGame_eveWins_iff`, `simulation_mem_NP` |
| §2.9 $k$-token games & Lemma (`[BK18]`, `main.tex:239–257`) | `Defs.lean`, `OneTokenGame.lean`, `OneTokenNP.lean`, `OutDegGadget.lean` | `EveWinsTokenGame`, `oneTokenGameWin_mem_NP`, `eveWins_twoToken_iff_forall_ge_two` |
| §3 Theorem `thm:Sim-is-NP-hard` (`main.tex:264–408`) | `SimulationGadget.lean`, `SimulationHardness.lean`, `SimulationNP.lean` | `buildD`, `buildH`, `simulates_buildH_buildD_iff_eveWins`, `simulation_npHard`, `simulation_mem_NP`, `simulation_npComplete` |
| §4.1 Good 2-D parity games & Lemma `lem:special-parity-is-np-hard` (`main.tex:412–454`) | `Defs.lean`, `GoodTwoDimHardness.lean` | `TwoDimParityGame.IsGood`, `cnfToGoodTwoDimParityGame`, `sat_polyTimeReducible_goodTwoDimParityGameWin`, `goodTwoDimParityGameWin_npHard`, `goodTwoDimParityGameWin_npComplete` |
| §4.2 Lemma `lem:hd-is-np-hard`, Theorem `thm:HD-is-NP-hard`, Appendix A Lemma `lemma:token-games-are-hard` (`main.tex:455–487, 553–579`) | `OutDegGadget.lean`, `HistoryDeterminismHardness.lean`, `OneTokenNP.lean` | `ensureOutDegTwo`, `language_buildH_eq_buildD`, `buildH_five_way_equiv`, `historyDeterministic_npHard`, `oneTokenGameWin_npHard`, `twoTokenGameWin_npHard`, `oneTokenGameWin_npComplete`, `hd_and_token_games_hardness` |
| §5 Lemma `lem:inclusion-to-sim` (`[Sch20, BHLST23]`, `main.tex:495–506`) | `ParityToBuchi.lean` | `languageSubset_of_simulates`, `simulates_iff_languageSubset_of_hd` |
| §5 Corollary `cor:fixed-parity-index-inc-in-polytime` (`main.tex:509–511`) | `LanguageContainment.lean` | `fixedIndexHDContainment_polyTimeReducible`, `fixedIndexHDContainment_mem_P` |
| §5 `HD-automaton containment` in `NP` (`[Sch20]`, `main.tex:513`) | `LanguageContainment.lean` | `hdContainment_mem_NP` |
| §5 & Appendix B Lemma `lem:Appendix2` (`main.tex:521–523, 580–633`) | `BuchiParityZielonka.lean` | `buchiParityMuller`, `zielonka_buchiParity_counterexample`, `zielonka_buchiParity_leaves_and_height`, `buchiParityZielonkaStep_accepts_iff` |
| §5 Lemma `lem:lastlemma` (`main.tex:517–528`) | `ParityToBuchi.lean`, `LanguageContainment.lean` | `compressAutomatonPriorities_spec`, `parityToBuchi_language_eq`, `coBuchi_not_oneState_buchi`, `hdContainmentToParityGame_spec`, `computableInPolyTime_hdContainmentToParityGame`, `hdContainment_polyTimeReducible_parityGameWin` |
| §5 Theorem `thm:inclusion-theorem` (`main.tex:531–533`) | `LanguageContainment.lean` | `hdContainment_decidableIn_qpoly_time_and_poly_space`, `hdContainment_mem_DTIME_qpoly` |
| Non-degenerate joint-hypothesis non-vacuity witnesses | `LanguageContainment.lean` | `nonvacuity_parityGameWin`, `nonvacuity_goodTwoDimParityGameWin`, `nonvacuity_hdContainment` |
