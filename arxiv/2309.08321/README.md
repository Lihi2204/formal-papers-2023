# Reset Thresholds of Transformation Monoids (`arXiv:2309.08321`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Igor Rystsov and Marek Szykuła,
*Reset thresholds of transformation monoids* (`arXiv:2309.08321`), proved
completely and unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Reset thresholds of transformation monoids*
- **Author(s)**: Igor Rystsov, Marek Szykuła
- **Copyright**: Copyright © 2023 Igor Rystsov, Marek Szykuła (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08321 (`arXiv:2309.08321`); DOI: https://doi.org/10.1007/s10559-024-00660-z
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper introduces monoidal semiautomata `A = (S, X)` and the reset threshold
`rt(M)` of a synchronizing transformation monoid `M ≤ End_n(S)` (maximizing
`rt(S, X)` over all generating sets `X` of `M`), formulating the Černý
conjecture independently of a fixed generating set. Its main results establish
complete reachability for weakly singular automata with strongly connected
singular relation `π_A`, a quadratic upper bound `rt(A) ≤ 2(n - 1)(n - 2) + 1`
for one-point automata with transitive permutation group and strongly connected
`π_A`, the same quadratic upper bound for transformation monoids containing a
primitive permutation group and a one-point singular of maximal singular rank
`sr(M)`, and the exact tight value `rt(I_{n-1}(U)) = n(n - 1) / 2` for the
symmetric inverse monoid on `n - 1` elements (`n > 1`).

All definitions, propositions, lemmas, theorems, corollaries, and the two
externally cited ingredients used in Theorem 17 (the Almeida–Steinberg
commuting-idempotents upper bound and Rystsov's lower bound on `R_n`) are proved
in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2309_08321.Defs` | Right-acting transformation monoid `Transform S := (Function.End S)ᵐᵒᵖ`, `rightActionHom` (Eq. (1)), image/coimage/rank/corank, singular classes, Definitions 1–3, generator length (Eq. (2)), reset thresholds (Eqs. (3)–(4)), Conjectures 1–2, augment threshold (Eq. (5)). |
| `Papers.arxiv_2309_08321.Directable` | Proposition 1, Lemma 2, Lemma 3. |
| `Papers.arxiv_2309_08321.Singular` | Duplicate state `d_f`, fiber cardinalities (Eq. (6)), unique cycle state `c_f`, Lemma 4, permutation inverses, orbitals, `Digraph S`, strong connectivity, cyclic relations. |
| `Papers.arxiv_2309_08321.OnePoint` | Definition 4, relations `π_m` and `π_A` (Eqs. (7)–(8)), Lemma 5, Corollary 6, Theorem 7, `msc(A)` and Eq. (9), Lemma 8, Theorem 9, Corollary 10. |
| `Papers.arxiv_2309_08321.Primitive` | Group congruences, `IsPrimitivePermGroup`, equivalence with Mathlib `MulAction.IsPreprimitive`, Theorem 11 (Higman–Sims), Proposition 12, Theorem 13, Corollary 14, `sr(M)`, Lemma 15, Theorem 16, and the full transformation monoid bound. |
| `Papers.arxiv_2309_08321.SymmetricInverse` | Symmetric inverse monoid `PartialBij U` (`MonoidWithZero`, `symm`, commuting idempotents), Almeida–Steinberg upper bound, Rystsov's automaton `R_n`, isomorphism Eq. (12), and Theorem 17. |
| `Papers.arxiv_2309_08321.Witnesses` | Non-degenerate joint-hypothesis witnesses on `Fin 3` and `Fin 4` and sharpness of `|S| > 2` in Proposition 12. |

## Main Results

All declarations live in `namespace Papers.arxiv_2309_08321`.

| Paper item | Lean declaration |
| :--- | :--- |
| Definition 1 & Eq. (1) | `Transform`, `rightActionHom` |
| Definition 2 | `IsTransitive`, `IsSynchronizing` |
| Proposition 1 | `isSynchronizing_iff_forall_pair_merge` |
| Definition 3 & Eqs. (2)–(4) | `MonoidalAutomaton`, `wordLength_mul_le`, `resetThreshold_anti`, `monoidResetThreshold` |
| Conjectures 1–2 & equivalence | `CernyConjectureAutomata`, `CernyConjectureMonoids`, `cernyConjectureAutomata_iff_monoids` |
| Lemma 2 | `isDirectable_iff_isSynchronizing_and_isTransitive` |
| Lemma 3 & Eq. (5) | `augmentThreshold`, `resetThreshold_le_augmentThreshold_mul` |
| Eq. (6) & cycle state `c_f` | `corank_add_one_eq_ncard_preimage_duplicateState`, `existsUnique_cycleState_of_isOnePointSingular` |
| Lemma 4 | `augments_of_isOnePointSingular` |
| Definition 4 & Eqs. (7)–(8) | `IsOnePointAutomaton`, `IsWeaklySingularAutomaton`, `singularRelStep`, `singularRelStep_succ_iff`, `singularRel` |
| Lemma 5 | `exists_augments_of_isStronglyConnected_singularRelStep` |
| Corollary 6 | `exists_augments_of_isStronglyConnected_singularRel` |
| Theorem 7 | `isCompletelyReachable_of_isWeaklySingular` |
| Eq. (9) | `augmentThreshold_le_msc_add_one` |
| Lemma 8 | `exists_cyclicPair_in_singularRelStep` |
| Theorem 9 | `msc_le_two_mul_card_sub_three` |
| Corollary 10 | `resetThreshold_le_of_isOnePoint_transitive_stronglyConnected` |
| Theorem 11 (Higman–Sims) | `isPrimitivePermGroup_iff_orbital_stronglyConnected` |
| Proposition 12 | `isTransitive_of_isPrimitivePermGroup` |
| Theorem 13 | `onePoint_primitive_stronglyConnected_and_resetThreshold_le` |
| Corollary 14 | `weaklySingular_primitive_completelyReachable_and_resetThreshold_le` |
| Lemma 15 | `exists_onePointSingular_mem_of_closure_eq` |
| Theorem 16 | `monoidResetThreshold_le_of_onePoint_and_primitive` |
| Full monoid bound (Section 7) | `monoidResetThreshold_top_le` |
| Almeida–Steinberg bound (Section 7) | `resetThreshold_le_of_commuting_idempotents` |
| Isomorphism Eq. (12) & `rt(R_n)` | `rystsovMonoidEquivPartialBij`, `resetThreshold_rystsovAutomaton` |
| Theorem 17 | `zeroResetThreshold_partialBij`, `monoidResetThreshold_rystsovMonoid` |

## Formalization Notes

- **Standing cardinality assumption (`n > 2`)**: Section 3 sets the standing assumption
  `|S| = n > 2`. Foundational results that do not require `n > 2` (Proposition 1, Lemmas 2–5,
  Theorem 7, Lemma 8, Theorem 9, Corollary 10, Theorem 11, Lemma 15) are formalized under the
  weaker `[Finite S]` / `[Nonempty S]` assumptions. Proposition 12, Theorem 13, Corollary 14,
  Theorem 16, and `monoidResetThreshold_top_le` explicitly retain `2 < Nat.card S`; for
  congruence-based primitivity (`IsPrimitivePermGroup`), `sharpness_prop12_card_two` verifies
  that on `Fin 2` the trivial permutation group `⊥` has only trivial congruences yet is not
  transitive. When `2 < Nat.card S`, `isPrimitivePermGroup_iff_mulAction_isPreprimitive`
  establishes full equivalence with Mathlib's `MulAction.IsPreprimitive`.
- **Self-contained proofs of cited ingredients in Theorem 17**: The proof of Theorem 17 in
  Section 7 cites Rystsov (1997) for `rt(R_n) = n(n - 1) / 2` and Almeida–Steinberg (2009)
  for the commuting-idempotents upper bound `rt(A) ≤ n(n - 1) / 2`. Both results are proved
  directly under standard Lean axioms (`resetThreshold_rystsovAutomaton` and
  `resetThreshold_le_of_commuting_idempotents`).
- **Minor source clarifications**:
  - In `arXiv:2309.08321`, the displayed formulas for Eq. (4) and Eq. (5) omit `\max`, while the
    preceding prose defines `rt(M)` and `at(A)` as maxima; both are formalized as suprema over
    finite sets (`monoidResetThreshold`, `augmentThreshold`).
  - The prose introducing Corollary 10 cites "Theorem 7" where Theorem 9 is used to obtain
    `at(A) ≤ 2n - 2`; `resetThreshold_le_of_isOnePoint_transitive_stronglyConnected` follows
    Theorem 9, Eq. (9), and Lemma 3.
  - In the proof of Theorem 16, for an arbitrary generating set `X` of `M`, the subset
    `Y = { g ∈ X | IsPermutation g }` generates the full group of units `M ∩ Aut_n(S) ≥ G`,
    which inherits primitivity from `G ≤ M` (`isPrimitivePermGroup_of_le`).
- **Open conjectures**: Conjectures 1 and 2 (`CernyConjectureAutomata`,
  `CernyConjectureMonoids`) are formalized strictly as `Prop` definitions, never as axioms,
  together with a proof of their equivalence (`cernyConjectureAutomata_iff_monoids`).
