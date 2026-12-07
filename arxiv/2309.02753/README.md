# Freezing 1-Tag Systems with States (`arXiv:2309.02753`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Freezing 1-Tag Systems with States"* by Szilárd Zsolt Fazekas and
Shinnosuke Seki. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), including an unconditional proof of Yu's (1989) pumping lemma
for deterministic context-free languages, Turing-machine complexity bounds in `DTIME(n²)` and
`DSPACE(n)`, Boolean closure properties, full PCP undecidability reductions for emptiness,
equivalence, and universality, minimization impossibility, and the no-auxiliary-symbol results.
Three minor boundary-case discrepancies in the source statements are documented with compiling
counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Freezing 1-Tag Systems with States*
- **Author(s)**: Szilárd Zsolt Fazekas, Shinnosuke Seki
- **Copyright**: Copyright © 2023 Szilárd Zsolt Fazekas, Shinnosuke Seki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.02753 (`arXiv:2309.02753v1`); DOI: https://doi.org/10.4204/EPTCS.386.8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

This formalization builds directly on canonical upstream carriers and theorems from `Mathlib`,
`Cslib`, and `CslibFrontier`:

- **Languages and automata**: `Language`, `DFA` (`Mathlib.Computability.Language`,
  `Mathlib.Computability.DFA`), `Cslib.Language.IsRegular` (`Cslib.Languages.RegularLanguage`),
  `Cslib.Automata.DPDA`, `Cslib.Language.IsDeterministicContextFree`
  (`Cslib.Automata.Pushdown.Deterministic`,
  `Cslib.Languages.DeterministicContextFreeLanguage`).
- **Complexity classes**: `Cslib.Complexity.DTIME`, `Cslib.Complexity.DSPACE`,
  `Cslib.Computability.SingleTapeTuringMachine` (`CslibFrontier.Computability.Complexity.*`).
- **Post's Correspondence Problem**: `Cslib.PostCorrespondence.Domino`,
  `Cslib.PostCorrespondence.tops`, `Cslib.PostCorrespondence.bottoms`,
  `Cslib.PostCorrespondence.Solvable`, `Cslib.PostCorrespondence.solvable_iff_exists_indices`,
  `Cslib.PostCorrespondence.not_computablePred_solvable_bool`
  (`CslibFrontier.Computability.PostCorrespondence.{Basic,Undecidable}`).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2309_02753.Defs` | `Fr1TASS`, `Fr1TASS.Config`, `step?`, `Step`, `Steps`, `run`, `NonErasing`, `NoAux`, `langAS`, `langET`, `IsFr1TASSLang`, `IsFr1TASSETLang` |
| `Papers.arxiv_2309_02753.NormalForms` | Lemma 1 (`toNonErasing`), Lemma 2 (`toET` + counterexample + sharp repairs), `toStickyAccept`, `toTotalNonErasing` |
| `Papers.arxiv_2309_02753.ETToAS` | Lemma 3 (`etToAS` + same-state-set counterexample + sharp repair) |
| `Papers.arxiv_2309_02753.Regular` | Regular languages are Fr1TASS languages (`Cslib.Language.IsRegular` and `DFA`) |
| `Papers.arxiv_2309_02753.Examples` | Example 1 (`{a^{2^n}}`, plus non-regularity) and Example 2 (`{#w#w}`) |
| `Papers.arxiv_2309_02753.ExampleMiddleA` | Example 3 (`{u a v \| \|u\| = \|v\|}` via center-marking) |
| `Papers.arxiv_2309_02753.DPDANorm` | DPDA run API and binary-push sentinel-bottom normal form on `Cslib.Automata.DPDA` |
| `Papers.arxiv_2309_02753.DPDAExcursion` | Excursion pumping machinery for normalized DPDAs |
| `Papers.arxiv_2309_02753.DCFLPumping` | Yu's (1989) DCFL pumping lemma and `¬ IsDeterministicContextFree langMiddleA` |
| `Papers.arxiv_2309_02753.SweepBounds` | `O(n)` sweep bound and `O(n²)` step bound for non-erasing Fr1TASSs |
| `Papers.arxiv_2309_02753.Complexity` | Single-tape TM simulation showing Fr1TASS `⊆ DTIME(n²)` and `⊆ DSPACE(n)` |
| `Papers.arxiv_2309_02753.Closure` | Closure of Fr1TASS languages under intersection, union, and complement |
| `Papers.arxiv_2309_02753.FinFr1TASS` | `FinFr1TASS` (`Primcodable`), `WellFormed`, `SameLang`, `emptyFinFr1TASS`, computable `finInter` |
| `Papers.arxiv_2309_02753.FinFr1TASSCompl` | Computable `finCompl`, `FinFr1TASS.StateIso`, and primitive-recursive `primrecRel_stateIso` |
| `Papers.arxiv_2309_02753.PCPCore` | PCP tape encoding, deterministic validation framework, and block-equality machine `mEq` |
| `Papers.arxiv_2309_02753.PCPReduction` | Computable PCP word-matching machine `mMatch` (top/bottom tracks) |
| `Papers.arxiv_2309_02753.Undecidability` | `pcpToFr1TASS`, undecidability of emptiness/equivalence/universality, minimization impossibility |
| `Papers.arxiv_2309_02753.NoAux` | No-auxiliary-symbol unary AS/ET lemma (+ counterexamples/repair), AS/ET incomparability, `L_{ab}`, and palindromes |

## Theorem Mapping

All declarations below live under `namespace Papers.arxiv_2309_02753`.

| Paper item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| §2 Fr1TASS model & AS/ET modes (`main.tex:94-110`) | `Fr1TASS`, `Fr1TASS.langAS`, `Fr1TASS.langET`, `IsFr1TASSLang`, `IsFr1TASSETLang` | Includes the empty-word flag (`acceptEmpty`, `main.tex:109`) |
| §2 Lemma 1 (`lem:non-erasing`, `main.tex:112-117`) | `Fr1TASS.lemma_non_erasing`, `Fr1TASS.toNonErasing_langAS` | Exact match with same state set, start state, and accepting states |
| §2 Lemma 2 (`lem:ETAS`, `main.tex:121-126`) | `Fr1TASS.lemma_et_simulates_as_counterexample`, `Fr1TASS.lemma_et_simulates_as`, `Fr1TASS.lemma_et_simulates_as_of_nil_mem` | Repaired for empty-word behavior; see [Formalization Notes](#formalization-notes) |
| §2 Lemma 3 (AS simulates ET, `main.tex:128-133`) | `Fr1TASS.lemma_as_simulates_et_same_states_counterexample`, `Fr1TASS.lemma_as_simulates_et`, `Fr1TASS.isFr1TASSLang_of_isFr1TASSETLang` | Repaired state-set quantifier; see [Formalization Notes](#formalization-notes) |
| §2.1 Example 1 (`{a^{2^n}}`, Fig. 1, `main.tex:154-245`) | `langPow2`, `pow2Fr1TASS`, `example1_pow2_isFr1TASSLang`, `not_isRegular_langPow2` | Also witnesses strict inclusion of regular languages (§3, `main.tex:387`) |
| §2.1 Example 2 (`{#w#w}`, Fig. 2, `main.tex:247-329`) | `langMarkedCopy`, `markedCopyFr1TASS`, `example2_markedCopy_isFr1TASSLang` | Exact 10-state construction from Fig. 2 |
| §2.1 Example 3 (center marking / `L_a`, `main.tex:331-358`) | `langMiddleA`, `middleAFr1TASS`, `example3_middleA_isFr1TASSLang` | Exact 6-step center-marking algorithm |
| §3 Sweep & step bounds, `DTIME(n²)` & `DSPACE(n)` (`main.tex:360-399`) | `fr1tass_sweep_bound`, `fr1tass_step_bound`, `theorem_fr1tass_subset_dtime_sq`, `theorem_fr1tass_subset_dspace_linear` | Against `Cslib.Complexity.DTIME` and `Cslib.Complexity.DSPACE` |
| §3 Regular language inclusion (`main.tex:391-396`) | `lemma_regular_subset_fr1tass`, `lemma_dfa_subset_fr1tass` | Covers both `Cslib.Language.IsRegular` and Mathlib `DFA` |
| §3 Lemma (`dcflpump`, Yu 1989, `main.tex:407-421`) | `lemma_dcfl_pumping` | Proved unconditionally on `Cslib.Language.IsDeterministicContextFree` |
| §3 Theorem (`L_a` is not DCFL, `main.tex:423-438`) | `theorem_middleA_not_dcfl` | Proves `¬ Cslib.Language.IsDeterministicContextFree langMiddleA` |
| §4 Theorem (union & intersection, `main.tex:446-456`) | `Fr1TASS.theorem_closure_inter`, `Fr1TASS.theorem_closure_union` | Product construction preserving freezing order |
| §4 Theorem (complement, `main.tex:458-468`) | `Fr1TASS.theorem_closure_compl` | Infinite-loop detection via `n + 1` state copies and marked start symbol |
| §5 PCP reduction (`main.tex:513-645`) | `pcpToFr1TASS`, `primrec_pcpToFr1TASS`, `pcpToFr1TASS_wf`, `solvable_iff_pcpToFr1TASS_ne_zero`, `pcpToFr1TASS_witness_solvable`, `pcpToFr1TASS_witness_unsolvable` | Intersection of top/bottom `mMatch` and equality `mEq` |
| §5 Emptiness, equivalence & universality undecidability (`main.tex:645`) | `theorem_emptiness_undecidable`, `theorem_emptiness_wf_undecidable`, `theorem_equivalence_undecidable`, `theorem_equivalence_wf_undecidable`, `theorem_universality_undecidable`, `theorem_universality_wf_undecidable` | Reduced from `Cslib.PostCorrespondence.not_computablePred_solvable_bool` |
| §5 Minimization impossibility (`main.tex:647-651`) | `theorem_minimization_impossibility_general`, `theorem_minimization_impossibility_states`, `theorem_minimization_impossibility_trans`, `theorem_minimization_impossibility_states_trans`, `exists_isMinStates`, `exists_isMinTrans`, `exists_isMinStatesAndTrans` | Uses primitive-recursive `primrecRel_stateIso` |
| §6 Unary no-aux AS & ET characterization (`main.tex:664-669`) | `lemma_unary_noAux_ET`, `lemma_unary_noAux_AS_counterexample_empty`, `lemma_unary_noAux_AS_counterexample_empty_flag`, `lemma_unary_noAux_AS`, `corollary_noAux_AS_ET_incomparable` | ET half holds literally; AS half repaired with two counterexamples; see [Formalization Notes](#formalization-notes) |
| §6 Fig. 4 & Lemma (`L_{ab}`, `main.tex:671-717`) | `langAB`, `abNoAuxETFr1TASS`, `abNoAuxETFr1TASS_langET`, `lemma_noAux_not_langAB`, `lemma_noAux_not_langAB_same_alphabet` | Uses computation flattening (`noAux_flatten_run`) |
| §6 Theorem (`L_{pal}`, `main.tex:722-730`) | `langPal`, `theorem_noAux_not_langPal`, `theorem_noAux_not_langPal_same_alphabet` | Under Section 6's standing no-auxiliary-symbol assumption (`Σ = Γ`, `NoAux`; `main.tex:661,722`) |

## Formalization Notes

Three source lemmas in `arXiv:2309.02753` have minor boundary-case gaps in their literal
statements. In each case we formalize a compiling counterexample to the literal wording (strictly
under standard Lean axioms) alongside the sharp repaired theorem that preserves all downstream
conclusions.

1. **Lemma 2 (`lem:ETAS`, `main.tex:121-126`, `arXiv:2309.02753`) — Empty-word acceptance in ET
   mode.**
   By the definition of empty-tape acceptance (`main.tex:108`), a word `w` is accepted in ET mode
   when `(q_0, w) →_M^* (q, λ)` for some `q ∈ Q`. Because `→_M^*` is reflexive, every Fr1TASS `B`
   satisfies `λ ∈ L(B)_{ET}` (`Fr1TASS.nil_mem_langET`). Consequently, when an AS-mode machine `A`
   does not accept `λ` (for instance, `L(A)_{AS} = ∅`), no Fr1TASS `B` satisfies
   `L(B)_{ET} = L(A)_{AS}` literally.
   - *Counterexample*: `Papers.arxiv_2309_02753.Fr1TASS.lemma_et_simulates_as_counterexample`.
   - *Sharp repairs*: `Papers.arxiv_2309_02753.Fr1TASS.lemma_et_simulates_as` proves that
     `L(B)_{ET} = L(A)_{AS} ∪ {λ}` (agreeing with `L(A)_{AS}` on all non-empty words), and
     `Papers.arxiv_2309_02753.Fr1TASS.lemma_et_simulates_as_of_nil_mem` gives exact equality
     `L(B)_{ET} = L(A)_{AS}` whenever `λ ∈ L(A)_{AS}`.

2. **Lemma 3 (AS simulates ET, `main.tex:128-133`, `arXiv:2309.02753`) — Reusing `(Q_1, q_1, F_1)`
   verbatim.**
   The statement of Lemma 3 (`main.tex:129`) asserts the existence of
   `B = (Σ, Γ_2, Q_1, q_1, F_1, δ_2)` with the exact same state set, start state, and accepting
   states as `A`, whereas the proof immediately below (`main.tex:132`) duplicates the state diagram
   of `A` and adds transitions to an accepting state. In fact, reusing `F_1` verbatim cannot work in
   general: an ET-mode machine `A` with `F_1 = ∅` can accept `Σ^*`, while any AS-mode machine `B`
   with `F_1 = ∅` rejects every non-empty word.
   - *Counterexample*:
     `Papers.arxiv_2309_02753.Fr1TASS.lemma_as_simulates_et_same_states_counterexample`.
   - *Sharp repair*: `Papers.arxiv_2309_02753.Fr1TASS.lemma_as_simulates_et` constructs a finite
     AS-mode Fr1TASS `B` over an enlarged finite state set `ETToASState Q_1` with exact equality
     `L(B)_{AS} = L(A)_{ET}`.

3. **Unary no-auxiliary-symbol Lemma (`main.tex:664-669`, `arXiv:2309.02753`) — Empty language and
   empty-word flag in AS mode.**
   The ET-mode half of the lemma holds literally (`Papers.arxiv_2309_02753.lemma_unary_noAux_ET`).
   However, the literal AS-mode claim that `L(A)_{AS}` is always of the form `{a^n | n ≥ k}` for
   some fixed `k` misses two boundary cases:
   - If no accepting state is reachable from `q_0` and `λ` is not accepted, then `L(A)_{AS} = ∅`
     (`Papers.arxiv_2309_02753.lemma_unary_noAux_AS_counterexample_empty`).
   - Under the paper's empty-word acceptance transition (`main.tex:109`, formalized via
     `acceptEmpty`), a unary no-auxiliary-symbol Fr1TASS can accept `{λ}` or
     `{λ} ∪ {a^n | n ≥ k}` for `k ≥ 2`
     (`Papers.arxiv_2309_02753.lemma_unary_noAux_AS_counterexample_empty_flag`).
   - *Sharp repair*: `Papers.arxiv_2309_02753.lemma_unary_noAux_AS` proves the exact four-way
     classification `L(A)_{AS} ∈ {∅, {λ}, {a^n | n ≥ k}, {λ} ∪ {a^n | n ≥ k}}`, which preserves the
     incomparability of AS and ET modes without auxiliary symbols
     (`Papers.arxiv_2309_02753.corollary_noAux_AS_ET_incomparable`).
