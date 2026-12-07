# Checking in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, claims, theorems, and examples in
Sebastian Maneth and Helmut Seidl, *"Checking in Polynomial Time whether or not a Regular Tree
Language is Deterministic Top-Down"* (`arXiv:2306.00573v1`), proved unconditionally under standard
Lean axioms.

## Source & Attribution

- **Title**: *Checking in Polynomial Time whether or not a Regular Tree Language is Deterministic Top-Down*
- **Author(s)**: Sebastian Maneth, Helmut Seidl
- **Copyright**: Copyright © 2023 Sebastian Maneth, Helmut Seidl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.00573 (`arXiv:2306.00573v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2306_00573.Defs` | Ranked alphabets, trees, contexts, DBAs (Def. 3), DTAs (Def. 4), reduction, completion, exchange property (Def. 5), conflicts (Def. 6), and the associated DTA `A'` |
| `Papers.arxiv_2306_00573.Characterization` | Lemma 7, Claim 1, Lemma 8, Claim 2, Lemma 10, and Theorem 11 (conflict-free characterization of deterministic top-down languages) |
| `Papers.arxiv_2306_00573.Examples` | Introduction example `{f(a, b), f(b, a)}` and Example 9 (Christof Löding's counterexample and associated DTA transitions) |
| `Papers.arxiv_2306_00573.ConflictReachability` | Sparse DBA representation (`SparseDBA`), bottom-up reachability fixpoint, one-position replacement table, and inductive conflict sets `T₀`, `T` |
| `Papers.arxiv_2306_00573.WordRAMProgram` | Flat Word-RAM input encoding (`wordEncode`), injective binary encoding (`encSparseDBA`), memory layout, and 36-register map (`WordRAMReg`) |
| `Papers.arxiv_2306_00573.WordRAMPhase0` | Word-RAM Phases 0A–0B code and verification (array allocation, transition offsets, reachability fixpoint, and active transition flags) |
| `Papers.arxiv_2306_00573.WordRAMPhase1` | Word-RAM Phase 1 code and verification (one-position state replacement table `replace[r, j, q']`) |
| `Papers.arxiv_2306_00573.WordRAMPhase2` | Word-RAM Phase 2 code (`enqueueCode`, `phase2Seed`), BFS queue invariant `QueueInv`, and verification (conflict seeds `T₀`) |
| `Papers.arxiv_2306_00573.WordRAMVerify` | Word-RAM Phases 3–4, assembled decider `dtdDecider`, Theorem 12 (`O(n³ m² a)` / `O(|A|⁵)` Word-RAM uniform polynomial time, `Cslib.Complexity.P` membership), and concrete witnesses |

## Correspondence with the Paper

All declarations live under `namespace Papers.arxiv_2306_00573`.

| Paper Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 3 (`main.tex:404-411`) | `DBA`, `DBA.eval`, `DBA.language`, `DBA.IsRun`, `DBA.Reachable`, `DBA.IsReduced`, `DBA.IsComplete`, `DBA.complete`, `DBA.reduce` |
| Definition 4 (`main.tex:428-437`) | `DTA`, `DTA.acceptsFrom`, `DTA.language`, `DTA.IsRun`, `IsDeterministicTopDown` |
| Definition 5 (`main.tex:448-453`) | `HasExchangeProperty`, `IsDeterministicTopDown.hasExchangeProperty` |
| Definition 6 (`main.tex:469-487`) | `DBA.IsConflict`, `DBA.HasConflict` |
| Lemma 7 (`main.tex:492-513`) | `DBA.not_isDeterministicTopDown_of_hasConflict`, `DBA.not_isDeterministicTopDown_of_isReduced_hasConflict`, `DBA.not_isDeterministicTopDown_complete_of_hasConflict` |
| Associated DTA `A'` (`main.tex:520-542`) | `DBA.associatedDTA` |
| Claim 1 (`main.tex:556-562`, in Lemma 8) | `DBA.associatedDTA_exists_run_of_run` |
| Lemma 8 (`main.tex:544-584`) | `DBA.language_subset_associatedDTA` |
| Introduction example `{f(a, b), f(b, a)}` (`main.tex:231-233`) | `pairDBA`, `pairDBA_language_eq`, `pairDBA_complete_hasConflict`, `pairDBA_not_isDeterministicTopDown` |
| Example 9 (`main.tex:586-646`) | `exDBA`, `exDBA_language_eq`, `exDBA_complete_not_hasConflict`, `exDBA_isDeterministicTopDown`, `exDBA_violates_leupold_maneth`, `exDBA_associatedDTA_g_transitions`, `exDBA_associatedDTA_f_transitions` |
| Claim 2 (`main.tex:665-672`, in Lemma 10) | `DBA.associatedDTA_acceptsFrom_subset` |
| Lemma 10 (`main.tex:655-718`) | `DBA.associatedDTA_language_eq`, `DBA.complete_associatedDTA_language_eq` |
| Theorem 11 (`main.tex:722-725`) | `DBA.isDeterministicTopDown_iff_not_hasConflict`, `DBA.complete_isDeterministicTopDown_iff_not_hasConflict`, `DBA.isDeterministicTopDown_iff_not_reduce_complete_hasConflict` |
| Theorem 12 (`main.tex:741-783`) | `SparseDBA.hasConflict_reduce_complete_iff_conflictClosure`, `SparseDBA.isDeterministicTopDown_iff_no_conflictClosure`, `dtdDecider_answers`, `dtdTimeBound_le_paper_bound`, `dtdTimeBound_le_paper_bound_pos`, `dtdTimeBound_le_poly`, `decidesInTime_isDeterministicTopDown`, `uniformPolynomialTime_isDeterministicTopDown`, `isDeterministicTopDown_mem_P` |

## Implementation Notes

- **Standing reducedness and completion (`main.tex:467`)**: Following the paper's standing assumption
  that input DBAs are reduced, completing an already-total reduced DBA adds an unreachable trap
  state `none` (`q_trap ∉ F`). Lemma 7, Lemma 10, and Theorem 11 are stated using
  `DBA.IsReducedUpToTrap` (every non-trap state is reachable), which holds unconditionally for
  `A.complete` whenever `A` is reduced (`DBA.IsReduced.complete_isReducedUpToTrap`), together with
  corollaries stated directly for reduced DBAs (`A.IsReduced`) and arbitrary DBAs
  (`A.reduce.complete`).
- **Algorithmic complexity model (Theorem 12)**: Theorem 12 is formalized on the verified unit-cost
  Word RAM (`Cslib.WordRAM`) via a 36-register structured program `dtdDecider` running in
  `O((n + 1)³ (m + 1) (a + 1) + (m + 1)² (a + 1))` instructions, which satisfies both the paper's
  `O(n³ m² a)` bound (for `n, m, a ≥ 1`) and an `O((|A| + |Σ| + 1)⁵)` polynomial bound in the
  encoded input size, and is transferred via the verified Word-RAM-to-multi-tape-TM simulation
  (`Cslib.WordRAM.Program.ComputesInTime.turingComputableInPolyTime`) to membership in
  `Cslib.Complexity.P SparseDBA.encSparseDBA`.
