module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03439.CommutatorTableEngine

/-!
# Type-$F_4$ All-Positive Special-Case Commutator Formulas (§2.2)

This module formalizes all 272 commutator formulas in §2.2 of Kolesnikov–Polovinkina
(`arXiv:2312.03439v1`), where all twenty extraspecial signs are specialized to `+1`
(`ExtraspecialSigns.allOnes`): 64 exact positive, 62 exact negative, and 96 exact mixed-sign
formulas (`222` exact formulas) over arbitrary commutative rings `R`, complex Chevalley-group
disproofs for all 49 root-valued errata (`4` positive, `5` negative, `40` mixed-sign) together
with the non-root vector/tuple counterexample and single-factor inequality for negative `(20)`,
sharp repaired formulas over arbitrary commutative rings `R` for all `50` errata, complete
272-pair coverage, and equivalence with specializing the symbolic §1.4 formulas at
`ExtraspecialSigns.allOnes`, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».section22PosExactSpecs`, `section22PosPrintedErrataSpecs`,
  `section22PosRepairedSpecs` (lengths `64`, `4`, `4`; `section22PosExactSpecs_length`,
  `section22PosPrintedErrataSpecs_length`, `section22PosRepairedSpecs_length`): §2.2 positive-root
  formula tables.
* `Papers.«arxiv-2312.03439».section22NegExactSpecs`, `section22NegPrintedErrataSpecs`,
  `section22NegRepairedSpecs` (lengths `62`, `5`, `6`; `section22NegExactSpecs_length`,
  `section22NegPrintedErrataSpecs_length`, `section22NegRepairedSpecs_length`): §2.2 negative-root
  formula tables.
* `Papers.«arxiv-2312.03439».section22MixedExactSpecs`, `section22MixedPrintedErrataSpecs`,
  `section22MixedRepairedSpecs` (lengths `96`, `40`, `40`; `section22MixedExactSpecs_length`,
  `section22MixedPrintedErrataSpecs_length`, `section22MixedRepairedSpecs_length`): §2.2 mixed-sign
  formula tables.
* `Papers.«arxiv-2312.03439».section22AllRepairedTableSpecs`,
  `section22AllRepairedTableSpecs_length`: combined 272-entry repaired table of §2.2.
* `Papers.«arxiv-2312.03439».section22_pos_exact_forall`, `section22_pos_repaired_forall`,
  `section22_neg_exact_forall`, `section22_neg_repaired_forall`, `section22_mixed_exact_forall`,
  `section22_mixed_repaired_forall`: exact commutator identities over every `[CommRing R]`.
* `Papers.«arxiv-2312.03439».section22_pos_printed_disproof_forall`,
  `section22_neg_printed_disproof_forall`, `section22_mixed_printed_disproof_forall`: complex
  Chevalley-group counterexamples in `F4.chevalleyGroup valid_F4 ℂ` for the 49 root-valued errata.
* `Papers.«arxiv-2312.03439».section22_neg20_printedVector_notMem_f4EuclideanRoots`,
  `section22_neg20_printedTuple_notMem_f4SimpleCoeff`, `section22_neg20_repaired`,
  `section22_neg20_oneFactor_ne`: non-root counterexample for $b - 2c - 2d$, sharp two-factor
  identity, and single-factor refutation for negative `(20)`.
* `Papers.«arxiv-2312.03439».section22_pair_completeness`: coverage of all `68` positive, `68`
  negative, and `136` mixed-sign pairs `(sIdx < rIdx)` whose sum is a root (`272` pairs total).
* `Papers.«arxiv-2312.03439».section22_spec_matches_section14_allOnes`: specialization agreement of
  all `272` repaired §2.2 entries with `expectedF4CommFactors true` evaluated at
  `ExtraspecialSigns.allOnes`.

## Source correspondence

* §2.2, List of Formulas (lines 4345–5564 of `arXiv:2312.03439v1`), specializing Theorem 2 / §1.4
  to positive extraspecial signs (`ExtraspecialSigns.allOnes`): positive formulas `(01)–(68)`
  (lines 4348–4655), negative formulas `(01)–(68)` (lines 4658–4965), and mixed-sign formulas
  `(001)–(136)` (lines 4968–5561).

## Formalization Notes

All 50 typographical errata in §2.2 of `arXiv:2312.03439v1` are refuted and repaired:

* **Positive-root errata (4)**: `(31)` (line 4482), `(48)` (line 4556), and `(59)` (line 4604)
  omit the second factor $x_{2a+3b+4c+2d}(-t^2 u)$; `(39)` (line 4516) prints $x_{a+b}(-2tu)$ in
  place of $x_{a+3b+4c+2d}(-2tu)$.
* **Negative-root errata (6)**: `(03)` (line 4674) repeats $x_{-b-2c-d}(-tu)$ in place of the
  second factor $x_{-b-2c-2d}(-t u^2)$; `(20)` (line 4746) prints the non-root label
  $x_{b-2c-2d}(-t u^2)$ (`‖b - 2c - 2d‖^2 = 10`, tuple `(0, 1, -2, -2)`) in place of
  $x_{-b-2c-2d}(-t u^2)$; `(31)` (line 4792), `(48)` (line 4866), and `(59)` (line 4914) omit the
  second factor $x_{-2a-3b-4c-2d}(-t^2 u)$; `(42)` (line 4840) prints $x_{-a-2b-2c-2d}(tu)$ in
  place of $x_{-a-2b-2c-d}(tu)$.
* **Mixed-sign errata (40)**: all 37 errata inherited from §1.4 — namely the 36 single-factor
  truncations `(030)`, `(032)`, `(034)`, `(038)`, `(049)`, `(054)`, `(057)`, `(062)`, `(069)`,
  `(073)`, `(074)`, `(076)`, `(079)`, `(080)`, `(082)`, `(086)`, `(088)`, `(094)`, `(096)`,
  `(100)`, `(102)`, `(105)`, `(110)`, `(112)`, `(115)`, `(116)`, `(119)`, `(122)`, `(123)`,
  `(124)`, `(128)`, `(129)`, `(130)`, `(131)`, `(132)`, `(133)` (with `(100)` at line 5398 and
  `(129)` at line 5526 also negating the first-factor coefficient from $tu$ to $-tu$) and the
  wrong-root typo `(097)` (line 5384, printing $-b-2c-d$ instead of $-b-2c$) — together with three
  additional §2.2 typos: `(046)` (line 5166, printing $x_{-d}(-2tu)$ in place of $x_{-a}(-2tu)$),
  `(099)` (line 5392, printing $x_{-b-2c-2d}(-tu)$ in place of $x_{-b-2c-d}(-tu)$), and `(101)`
  (line 5402, printing $x_{-b}(-tu)$ in place of $x_{-b}(tu)$).
-/

public section

namespace Papers.arxiv_2312_03439

open scoped RealInnerProductSpace

/-! ### 1. Positive-Root Formulas `(01)–(68)` of §2.2 -/

/-- Exact positive-root commutator formulas of §2.2 (`64` entries). -/
@[expose] def section22PosExactSpecs : List CommFormulaSpec := [
  ⟨1, 0, 1, [⟨2, .tu, 1, []⟩]⟩, ⟨2, 0, 4, [⟨5, .tu, 1, []⟩]⟩,
  ⟨3, 0, 6, [⟨7, .tu, 1, []⟩, ⟨8, .tu2, -1, []⟩]⟩,
  ⟨4, 0, 7, [⟨8, .tu, 2, []⟩]⟩, ⟨5, 0, 11, [⟨12, .tu, 1, []⟩]⟩,
  ⟨6, 0, 13, [⟨14, .tu, 1, []⟩, ⟨15, .tu2, -1, []⟩]⟩,
  ⟨7, 0, 14, [⟨15, .tu, 2, []⟩]⟩,
  ⟨8, 0, 16, [⟨17, .tu, 1, []⟩, ⟨18, .tu2, -1, []⟩]⟩,
  ⟨9, 0, 17, [⟨18, .tu, 2, []⟩]⟩, ⟨10, 0, 19, [⟨20, .tu, 1, []⟩]⟩,
  ⟨11, 1, 3, [⟨4, .tu, 1, []⟩, ⟨6, .tu2, -1, []⟩]⟩,
  ⟨12, 1, 4, [⟨6, .tu, 2, []⟩]⟩, ⟨13, 1, 5, [⟨7, .tu, 1, []⟩]⟩,
  ⟨14, 1, 10, [⟨11, .tu, 1, []⟩, ⟨13, .tu2, -1, []⟩]⟩,
  ⟨15, 1, 11, [⟨13, .tu, 2, []⟩]⟩, ⟨16, 1, 12, [⟨14, .tu, 1, []⟩]⟩,
  ⟨17, 1, 17, [⟨19, .tu, 1, []⟩]⟩,
  ⟨18, 1, 18, [⟨20, .tu, 1, []⟩, ⟨21, .tu2, -1, []⟩]⟩,
  ⟨19, 1, 20, [⟨21, .tu, 2, []⟩]⟩,
  ⟨20, 2, 3, [⟨5, .tu, 1, []⟩, ⟨8, .tu2, -1, []⟩]⟩,
  ⟨21, 2, 5, [⟨8, .tu, 2, []⟩]⟩, ⟨22, 2, 4, [⟨7, .tu, 1, []⟩]⟩,
  ⟨23, 2, 10, [⟨12, .tu, 1, []⟩, ⟨15, .tu2, -1, []⟩]⟩,
  ⟨24, 2, 12, [⟨15, .tu, 2, []⟩]⟩, ⟨25, 2, 11, [⟨14, .tu, 1, []⟩]⟩,
  ⟨26, 2, 16, [⟨19, .tu, -1, []⟩, ⟨21, .tu2, -1, []⟩]⟩,
  ⟨27, 2, 19, [⟨21, .tu, -2, []⟩]⟩, ⟨28, 2, 17, [⟨20, .tu, -1, []⟩]⟩,
  ⟨29, 3, 9, [⟨10, .tu, 1, []⟩]⟩, ⟨30, 3, 13, [⟨16, .tu, 1, []⟩]⟩,
  ⟨32, 3, 15, [⟨18, .tu, 1, []⟩]⟩, ⟨33, 3, 21, [⟨22, .tu, 1, []⟩]⟩,
  ⟨34, 4, 9, [⟨11, .tu, 1, []⟩, ⟨16, .tu2, 1, []⟩]⟩,
  ⟨35, 4, 11, [⟨16, .tu, -2, []⟩]⟩, ⟨36, 4, 12, [⟨17, .tu, -1, []⟩]⟩,
  ⟨37, 4, 14, [⟨19, .tu, 1, []⟩]⟩,
  ⟨38, 4, 15, [⟨20, .tu, 1, []⟩, ⟨22, .tu2, 1, []⟩]⟩,
  ⟨40, 5, 9, [⟨12, .tu, 1, []⟩, ⟨18, .tu2, 1, []⟩]⟩,
  ⟨41, 5, 12, [⟨18, .tu, -2, []⟩]⟩, ⟨42, 5, 11, [⟨17, .tu, -1, []⟩]⟩,
  ⟨43, 5, 13, [⟨19, .tu, -1, []⟩, ⟨22, .tu2, 1, []⟩]⟩,
  ⟨44, 5, 19, [⟨22, .tu, 2, []⟩]⟩, ⟨45, 5, 14, [⟨20, .tu, -1, []⟩]⟩,
  ⟨46, 6, 9, [⟨13, .tu, 1, []⟩]⟩, ⟨47, 6, 10, [⟨16, .tu, 1, []⟩]⟩,
  ⟨49, 6, 15, [⟨21, .tu, 1, []⟩]⟩, ⟨50, 6, 18, [⟨22, .tu, 1, []⟩]⟩,
  ⟨51, 7, 9, [⟨14, .tu, 1, []⟩, ⟨21, .tu2, 1, []⟩]⟩,
  ⟨52, 7, 14, [⟨21, .tu, -2, []⟩]⟩,
  ⟨53, 7, 10, [⟨17, .tu, 1, []⟩, ⟨22, .tu2, 1, []⟩]⟩,
  ⟨54, 7, 17, [⟨22, .tu, -2, []⟩]⟩, ⟨55, 7, 11, [⟨19, .tu, 1, []⟩]⟩,
  ⟨56, 7, 12, [⟨20, .tu, -1, []⟩]⟩, ⟨57, 8, 9, [⟨15, .tu, 1, []⟩]⟩,
  ⟨58, 8, 10, [⟨18, .tu, 1, []⟩]⟩, ⟨60, 8, 13, [⟨21, .tu, 1, []⟩]⟩,
  ⟨61, 8, 16, [⟨22, .tu, 1, []⟩]⟩, ⟨62, 9, 22, [⟨23, .tu, 1, []⟩]⟩,
  ⟨63, 10, 21, [⟨23, .tu, -1, []⟩]⟩, ⟨64, 11, 20, [⟨23, .tu, 2, []⟩]⟩,
  ⟨65, 12, 19, [⟨23, .tu, -2, []⟩]⟩, ⟨66, 13, 18, [⟨23, .tu, -1, []⟩]⟩,
  ⟨67, 14, 17, [⟨23, .tu, 2, []⟩]⟩, ⟨68, 15, 16, [⟨23, .tu, -1, []⟩]⟩
]

/-- Printed positive-root errata of §2.2: `(31)`, `(39)`, `(48)`, `(59)` (`4` entries). -/
@[expose] def section22PosPrintedErrataSpecs : List CommFormulaSpec := [
  ⟨31, 3, 14, [⟨17, .tu, 1, []⟩]⟩, ⟨39, 4, 20, [⟨10, .tu, -2, []⟩]⟩,
  ⟨48, 6, 12, [⟨19, .tu, -1, []⟩]⟩, ⟨59, 8, 11, [⟨20, .tu, 1, []⟩]⟩
]

/-- Sharp repaired positive-root formulas of §2.2: `(31)`, `(39)`, `(48)`, `(59)` (`4` entries). -/
@[expose] def section22PosRepairedSpecs : List CommFormulaSpec := [
  ⟨31, 3, 14, [⟨17, .tu, 1, []⟩, ⟨23, .t2u, -1, []⟩]⟩,
  ⟨39, 4, 20, [⟨22, .tu, -2, []⟩]⟩,
  ⟨48, 6, 12, [⟨19, .tu, -1, []⟩, ⟨23, .t2u, -1, []⟩]⟩,
  ⟨59, 8, 11, [⟨20, .tu, 1, []⟩, ⟨23, .t2u, -1, []⟩]⟩
]

/-! ### 2. Negative-Root Formulas `(01)–(68)` of §2.2 -/

/-- Exact negative-root commutator formulas of §2.2 (`62` entries). -/
@[expose] def section22NegExactSpecs : List CommFormulaSpec := [
  ⟨1, 24, 25, [⟨26, .tu, -1, []⟩]⟩, ⟨2, 24, 28, [⟨29, .tu, -1, []⟩]⟩,
  ⟨4, 24, 31, [⟨32, .tu, -2, []⟩]⟩, ⟨5, 24, 35, [⟨36, .tu, -1, []⟩]⟩,
  ⟨6, 24, 37, [⟨38, .tu, -1, []⟩, ⟨39, .tu2, -1, []⟩]⟩,
  ⟨7, 24, 38, [⟨39, .tu, -2, []⟩]⟩,
  ⟨8, 24, 40, [⟨41, .tu, -1, []⟩, ⟨42, .tu2, -1, []⟩]⟩,
  ⟨9, 24, 41, [⟨42, .tu, -2, []⟩]⟩, ⟨10, 24, 43, [⟨44, .tu, -1, []⟩]⟩,
  ⟨11, 25, 27, [⟨28, .tu, -1, []⟩, ⟨30, .tu2, -1, []⟩]⟩,
  ⟨12, 25, 28, [⟨30, .tu, -2, []⟩]⟩, ⟨13, 25, 29, [⟨31, .tu, -1, []⟩]⟩,
  ⟨14, 25, 34, [⟨35, .tu, -1, []⟩, ⟨37, .tu2, -1, []⟩]⟩,
  ⟨15, 25, 35, [⟨37, .tu, -2, []⟩]⟩, ⟨16, 25, 36, [⟨38, .tu, -1, []⟩]⟩,
  ⟨17, 25, 41, [⟨43, .tu, -1, []⟩]⟩,
  ⟨18, 25, 42, [⟨44, .tu, -1, []⟩, ⟨45, .tu2, -1, []⟩]⟩,
  ⟨19, 25, 44, [⟨45, .tu, -2, []⟩]⟩, ⟨21, 26, 29, [⟨32, .tu, -2, []⟩]⟩,
  ⟨22, 26, 28, [⟨31, .tu, -1, []⟩]⟩,
  ⟨23, 26, 34, [⟨36, .tu, -1, []⟩, ⟨39, .tu2, -1, []⟩]⟩,
  ⟨24, 26, 36, [⟨39, .tu, -2, []⟩]⟩, ⟨25, 26, 35, [⟨38, .tu, -1, []⟩]⟩,
  ⟨26, 26, 40, [⟨43, .tu, 1, []⟩, ⟨45, .tu2, -1, []⟩]⟩,
  ⟨27, 26, 43, [⟨45, .tu, 2, []⟩]⟩, ⟨28, 26, 41, [⟨44, .tu, 1, []⟩]⟩,
  ⟨29, 27, 33, [⟨34, .tu, -1, []⟩]⟩, ⟨30, 27, 37, [⟨40, .tu, -1, []⟩]⟩,
  ⟨32, 27, 39, [⟨42, .tu, -1, []⟩]⟩, ⟨33, 27, 45, [⟨46, .tu, -1, []⟩]⟩,
  ⟨34, 28, 33, [⟨35, .tu, -1, []⟩, ⟨40, .tu2, 1, []⟩]⟩,
  ⟨35, 28, 35, [⟨40, .tu, 2, []⟩]⟩, ⟨36, 28, 36, [⟨41, .tu, 1, []⟩]⟩,
  ⟨37, 28, 38, [⟨43, .tu, -1, []⟩]⟩,
  ⟨38, 28, 39, [⟨44, .tu, -1, []⟩, ⟨46, .tu2, 1, []⟩]⟩,
  ⟨39, 28, 44, [⟨46, .tu, 2, []⟩]⟩,
  ⟨40, 29, 33, [⟨36, .tu, -1, []⟩, ⟨42, .tu2, 1, []⟩]⟩,
  ⟨41, 29, 36, [⟨42, .tu, 2, []⟩]⟩,
  ⟨43, 29, 37, [⟨43, .tu, 1, []⟩, ⟨46, .tu2, 1, []⟩]⟩,
  ⟨44, 29, 43, [⟨46, .tu, -2, []⟩]⟩, ⟨45, 29, 38, [⟨44, .tu, 1, []⟩]⟩,
  ⟨46, 30, 33, [⟨37, .tu, -1, []⟩]⟩, ⟨47, 30, 34, [⟨40, .tu, -1, []⟩]⟩,
  ⟨49, 30, 39, [⟨45, .tu, -1, []⟩]⟩, ⟨50, 30, 42, [⟨46, .tu, -1, []⟩]⟩,
  ⟨51, 31, 33, [⟨38, .tu, -1, []⟩, ⟨45, .tu2, 1, []⟩]⟩,
  ⟨52, 31, 38, [⟨45, .tu, 2, []⟩]⟩,
  ⟨53, 31, 34, [⟨41, .tu, -1, []⟩, ⟨46, .tu2, 1, []⟩]⟩,
  ⟨54, 31, 41, [⟨46, .tu, 2, []⟩]⟩, ⟨55, 31, 35, [⟨43, .tu, -1, []⟩]⟩,
  ⟨56, 31, 36, [⟨44, .tu, 1, []⟩]⟩, ⟨57, 32, 33, [⟨39, .tu, -1, []⟩]⟩,
  ⟨58, 32, 34, [⟨42, .tu, -1, []⟩]⟩, ⟨60, 32, 37, [⟨45, .tu, -1, []⟩]⟩,
  ⟨61, 32, 40, [⟨46, .tu, -1, []⟩]⟩, ⟨62, 33, 46, [⟨47, .tu, -1, []⟩]⟩,
  ⟨63, 34, 45, [⟨47, .tu, 1, []⟩]⟩, ⟨64, 35, 44, [⟨47, .tu, -2, []⟩]⟩,
  ⟨65, 36, 43, [⟨47, .tu, 2, []⟩]⟩, ⟨66, 37, 42, [⟨47, .tu, 1, []⟩]⟩,
  ⟨67, 38, 41, [⟨47, .tu, -2, []⟩]⟩, ⟨68, 39, 40, [⟨47, .tu, 1, []⟩]⟩
]

/-- Root-valued negative-root errata of §2.2: `(03)`, `(31)`, `(42)`, `(48)`, `(59)` (`5` entries;
the non-root erratum `(20)` is proved separately). -/
@[expose] def section22NegPrintedErrataSpecs : List CommFormulaSpec := [
  ⟨3, 24, 30, [⟨31, .tu, -1, []⟩, ⟨31, .tu, -1, []⟩]⟩,
  ⟨31, 27, 38, [⟨41, .tu, -1, []⟩]⟩, ⟨42, 29, 35, [⟨42, .tu, 1, []⟩]⟩,
  ⟨48, 30, 36, [⟨43, .tu, 1, []⟩]⟩, ⟨59, 32, 35, [⟨44, .tu, -1, []⟩]⟩
]

/-- Sharp repaired negative-root formulas of §2.2: `(03)`, `(20)`, `(31)`, `(42)`, `(48)`, `(59)`
(`6` entries). -/
@[expose] def section22NegRepairedSpecs : List CommFormulaSpec := [
  ⟨3, 24, 30, [⟨31, .tu, -1, []⟩, ⟨32, .tu2, -1, []⟩]⟩,
  ⟨20, 26, 27, [⟨29, .tu, -1, []⟩, ⟨32, .tu2, -1, []⟩]⟩,
  ⟨31, 27, 38, [⟨41, .tu, -1, []⟩, ⟨47, .t2u, -1, []⟩]⟩,
  ⟨42, 29, 35, [⟨41, .tu, 1, []⟩]⟩,
  ⟨48, 30, 36, [⟨43, .tu, 1, []⟩, ⟨47, .t2u, -1, []⟩]⟩,
  ⟨59, 32, 35, [⟨44, .tu, -1, []⟩, ⟨47, .t2u, -1, []⟩]⟩
]

/-! ### 3. Mixed-Sign Formulas `(001)–(136)` of §2.2 -/

/-- Exact mixed-sign commutator formulas of §2.2 (`96` entries). -/
@[expose] def section22MixedExactSpecs : List CommFormulaSpec := [
  ⟨1, 0, 26, [⟨25, .tu, -1, []⟩]⟩, ⟨2, 0, 29, [⟨28, .tu, -1, []⟩]⟩,
  ⟨3, 0, 31, [⟨30, .tu, -2, []⟩]⟩,
  ⟨4, 0, 32, [⟨31, .tu, -1, []⟩, ⟨30, .tu2, -1, []⟩]⟩,
  ⟨5, 0, 36, [⟨35, .tu, -1, []⟩]⟩, ⟨6, 0, 38, [⟨37, .tu, -2, []⟩]⟩,
  ⟨7, 0, 39, [⟨38, .tu, -1, []⟩, ⟨37, .tu2, -1, []⟩]⟩,
  ⟨8, 0, 41, [⟨40, .tu, -2, []⟩]⟩,
  ⟨9, 0, 42, [⟨41, .tu, -1, []⟩, ⟨40, .tu2, -1, []⟩]⟩,
  ⟨10, 0, 44, [⟨43, .tu, -1, []⟩]⟩, ⟨11, 1, 26, [⟨24, .tu, 1, []⟩]⟩,
  ⟨12, 1, 28, [⟨27, .tu, -2, []⟩]⟩,
  ⟨13, 1, 30, [⟨28, .tu, -1, []⟩, ⟨27, .tu2, -1, []⟩]⟩,
  ⟨14, 1, 31, [⟨29, .tu, -1, []⟩]⟩, ⟨15, 1, 35, [⟨34, .tu, -2, []⟩]⟩,
  ⟨16, 1, 37, [⟨35, .tu, -1, []⟩, ⟨34, .tu2, -1, []⟩]⟩,
  ⟨17, 1, 38, [⟨36, .tu, -1, []⟩]⟩, ⟨18, 1, 43, [⟨41, .tu, -1, []⟩]⟩,
  ⟨19, 1, 44, [⟨42, .tu, -2, []⟩]⟩,
  ⟨20, 1, 45, [⟨44, .tu, -1, []⟩, ⟨42, .tu2, -1, []⟩]⟩,
  ⟨21, 2, 29, [⟨27, .tu, -2, []⟩]⟩,
  ⟨22, 2, 32, [⟨29, .tu, -1, []⟩, ⟨27, .tu2, -1, []⟩]⟩,
  ⟨23, 2, 31, [⟨28, .tu, -1, []⟩]⟩, ⟨24, 2, 36, [⟨34, .tu, -2, []⟩]⟩,
  ⟨25, 2, 39, [⟨36, .tu, -1, []⟩, ⟨34, .tu2, -1, []⟩]⟩,
  ⟨26, 2, 38, [⟨35, .tu, -1, []⟩]⟩, ⟨27, 2, 43, [⟨40, .tu, 2, []⟩]⟩,
  ⟨28, 2, 45, [⟨43, .tu, 1, []⟩, ⟨40, .tu2, -1, []⟩]⟩,
  ⟨29, 2, 44, [⟨41, .tu, 1, []⟩]⟩, ⟨31, 3, 34, [⟨33, .tu, -1, []⟩]⟩,
  ⟨33, 3, 40, [⟨37, .tu, -1, []⟩]⟩, ⟨35, 3, 42, [⟨39, .tu, -1, []⟩]⟩,
  ⟨36, 3, 46, [⟨45, .tu, -1, []⟩]⟩, ⟨37, 4, 29, [⟨24, .tu, 1, []⟩]⟩,
  ⟨39, 4, 35, [⟨33, .tu, -2, []⟩]⟩,
  ⟨40, 4, 40, [⟨35, .tu, 1, []⟩, ⟨33, .tu2, 1, []⟩]⟩,
  ⟨41, 4, 31, [⟨26, .tu, 1, []⟩]⟩, ⟨42, 4, 41, [⟨36, .tu, 1, []⟩]⟩,
  ⟨43, 4, 43, [⟨38, .tu, -1, []⟩]⟩, ⟨44, 4, 44, [⟨39, .tu, -2, []⟩]⟩,
  ⟨45, 4, 46, [⟨44, .tu, 1, []⟩, ⟨39, .tu2, 1, []⟩]⟩,
  ⟨47, 5, 42, [⟨36, .tu, 1, []⟩, ⟨33, .tu2, 1, []⟩]⟩,
  ⟨48, 5, 31, [⟨25, .tu, 1, []⟩]⟩, ⟨50, 5, 41, [⟨35, .tu, 1, []⟩]⟩,
  ⟨51, 5, 43, [⟨37, .tu, 2, []⟩]⟩,
  ⟨52, 5, 46, [⟨43, .tu, -1, []⟩, ⟨37, .tu2, 1, []⟩]⟩,
  ⟨53, 5, 44, [⟨38, .tu, 1, []⟩]⟩, ⟨55, 6, 37, [⟨33, .tu, -1, []⟩]⟩,
  ⟨56, 6, 40, [⟨34, .tu, -1, []⟩]⟩, ⟨58, 6, 45, [⟨39, .tu, -1, []⟩]⟩,
  ⟨59, 6, 46, [⟨42, .tu, -1, []⟩]⟩, ⟨60, 7, 38, [⟨33, .tu, -2, []⟩]⟩,
  ⟨61, 7, 45, [⟨38, .tu, 1, []⟩, ⟨33, .tu2, 1, []⟩]⟩,
  ⟨63, 7, 41, [⟨34, .tu, -2, []⟩]⟩,
  ⟨64, 7, 46, [⟨41, .tu, 1, []⟩, ⟨34, .tu2, 1, []⟩]⟩,
  ⟨65, 7, 43, [⟨35, .tu, -1, []⟩]⟩, ⟨66, 7, 44, [⟨36, .tu, 1, []⟩]⟩,
  ⟨67, 8, 39, [⟨33, .tu, -1, []⟩]⟩, ⟨68, 8, 42, [⟨34, .tu, -1, []⟩]⟩,
  ⟨70, 8, 45, [⟨37, .tu, -1, []⟩]⟩, ⟨71, 8, 46, [⟨40, .tu, -1, []⟩]⟩,
  ⟨72, 9, 34, [⟨27, .tu, 1, []⟩]⟩, ⟨75, 9, 37, [⟨30, .tu, 1, []⟩]⟩,
  ⟨77, 9, 39, [⟨32, .tu, 1, []⟩]⟩, ⟨78, 9, 47, [⟨46, .tu, -1, []⟩]⟩,
  ⟨81, 10, 40, [⟨30, .tu, 1, []⟩]⟩, ⟨83, 10, 42, [⟨32, .tu, 1, []⟩]⟩,
  ⟨84, 10, 47, [⟨45, .tu, 1, []⟩]⟩, ⟨85, 11, 36, [⟨24, .tu, 1, []⟩]⟩,
  ⟨87, 11, 38, [⟨26, .tu, 1, []⟩]⟩, ⟨89, 11, 41, [⟨29, .tu, -1, []⟩]⟩,
  ⟨90, 11, 43, [⟨31, .tu, 1, []⟩]⟩, ⟨91, 11, 44, [⟨32, .tu, 2, []⟩]⟩,
  ⟨92, 11, 47, [⟨44, .tu, -1, []⟩, ⟨32, .tu2, 1, []⟩]⟩,
  ⟨93, 12, 38, [⟨25, .tu, 1, []⟩]⟩, ⟨95, 12, 41, [⟨28, .tu, -1, []⟩]⟩,
  ⟨98, 12, 47, [⟨43, .tu, 1, []⟩, ⟨30, .tu2, 1, []⟩]⟩,
  ⟨103, 13, 45, [⟨32, .tu, 1, []⟩]⟩, ⟨104, 13, 47, [⟨42, .tu, 1, []⟩]⟩,
  ⟨106, 14, 41, [⟨27, .tu, 2, []⟩]⟩,
  ⟨107, 14, 47, [⟨41, .tu, -1, []⟩, ⟨27, .tu2, 1, []⟩]⟩,
  ⟨108, 14, 43, [⟨28, .tu, 1, []⟩]⟩, ⟨109, 14, 44, [⟨29, .tu, -1, []⟩]⟩,
  ⟨111, 15, 42, [⟨27, .tu, 1, []⟩]⟩, ⟨113, 15, 45, [⟨30, .tu, 1, []⟩]⟩,
  ⟨114, 15, 47, [⟨40, .tu, 1, []⟩]⟩, ⟨117, 16, 46, [⟨32, .tu, 1, []⟩]⟩,
  ⟨118, 16, 47, [⟨39, .tu, -1, []⟩]⟩, ⟨120, 17, 43, [⟨25, .tu, 1, []⟩]⟩,
  ⟨121, 17, 44, [⟨26, .tu, -1, []⟩]⟩, ⟨125, 18, 46, [⟨30, .tu, 1, []⟩]⟩,
  ⟨126, 18, 47, [⟨37, .tu, -1, []⟩]⟩, ⟨127, 19, 44, [⟨24, .tu, 1, []⟩]⟩,
  ⟨134, 21, 46, [⟨27, .tu, 1, []⟩]⟩, ⟨135, 21, 47, [⟨34, .tu, -1, []⟩]⟩,
  ⟨136, 22, 47, [⟨33, .tu, 1, []⟩]⟩
]

/-- Printed mixed-sign errata of §2.2 (`40` entries: the 37 errata from §1.4 plus `(046)`,
`(099)`, and `(101)`). -/
@[expose] def section22MixedPrintedErrataSpecs : List CommFormulaSpec := [
  ⟨30, 3, 28, [⟨25, .tu, 1, []⟩]⟩, ⟨32, 3, 29, [⟨26, .tu, 1, []⟩]⟩,
  ⟨34, 3, 41, [⟨38, .tu, -1, []⟩]⟩, ⟨38, 4, 30, [⟨25, .tu, 1, []⟩]⟩,
  ⟨46, 5, 36, [⟨24, .tu, -2, []⟩]⟩, ⟨49, 5, 32, [⟨26, .tu, 1, []⟩]⟩,
  ⟨54, 6, 31, [⟨24, .tu, 1, []⟩]⟩, ⟨57, 6, 43, [⟨36, .tu, 1, []⟩]⟩,
  ⟨62, 7, 32, [⟨24, .tu, 1, []⟩]⟩, ⟨69, 8, 44, [⟨35, .tu, -1, []⟩]⟩,
  ⟨73, 9, 35, [⟨28, .tu, 1, []⟩]⟩, ⟨74, 9, 36, [⟨29, .tu, 1, []⟩]⟩,
  ⟨76, 9, 38, [⟨31, .tu, 1, []⟩]⟩, ⟨79, 10, 35, [⟨25, .tu, 1, []⟩]⟩,
  ⟨80, 10, 36, [⟨26, .tu, 1, []⟩]⟩, ⟨82, 10, 41, [⟨31, .tu, 1, []⟩]⟩,
  ⟨86, 11, 37, [⟨25, .tu, 1, []⟩]⟩, ⟨88, 11, 40, [⟨28, .tu, -1, []⟩]⟩,
  ⟨94, 12, 39, [⟨26, .tu, 1, []⟩]⟩, ⟨96, 12, 42, [⟨29, .tu, -1, []⟩]⟩,
  ⟨97, 12, 43, [⟨31, .tu, -2, []⟩]⟩, ⟨99, 12, 44, [⟨32, .tu, -1, []⟩]⟩,
  ⟨100, 13, 38, [⟨24, .tu, -1, []⟩]⟩, ⟨101, 13, 40, [⟨27, .tu, -1, []⟩]⟩,
  ⟨102, 13, 43, [⟨29, .tu, -1, []⟩]⟩, ⟨105, 14, 39, [⟨24, .tu, 1, []⟩]⟩,
  ⟨110, 14, 45, [⟨31, .tu, -1, []⟩]⟩, ⟨112, 15, 44, [⟨28, .tu, 1, []⟩]⟩,
  ⟨115, 16, 41, [⟨24, .tu, 1, []⟩]⟩, ⟨116, 16, 43, [⟨26, .tu, -1, []⟩]⟩,
  ⟨119, 17, 42, [⟨24, .tu, 1, []⟩]⟩, ⟨122, 17, 46, [⟨31, .tu, -1, []⟩]⟩,
  ⟨123, 17, 47, [⟨38, .tu, 1, []⟩]⟩, ⟨124, 18, 44, [⟨25, .tu, 1, []⟩]⟩,
  ⟨128, 19, 45, [⟨26, .tu, -1, []⟩]⟩, ⟨129, 19, 46, [⟨29, .tu, -1, []⟩]⟩,
  ⟨130, 19, 47, [⟨36, .tu, -1, []⟩]⟩, ⟨131, 20, 45, [⟨25, .tu, 1, []⟩]⟩,
  ⟨132, 20, 46, [⟨28, .tu, -1, []⟩]⟩, ⟨133, 20, 47, [⟨35, .tu, 1, []⟩]⟩
]

/-- Sharp repaired mixed-sign formulas of §2.2 (`40` entries). -/
@[expose] def section22MixedRepairedSpecs : List CommFormulaSpec := [
  ⟨30, 3, 28, [⟨25, .tu, 1, []⟩, ⟨30, .t2u, -1, []⟩]⟩,
  ⟨32, 3, 29, [⟨26, .tu, 1, []⟩, ⟨32, .t2u, -1, []⟩]⟩,
  ⟨34, 3, 41, [⟨38, .tu, -1, []⟩, ⟨47, .t2u, 1, []⟩]⟩,
  ⟨38, 4, 30, [⟨25, .tu, 1, []⟩, ⟨3, .tu2, 1, []⟩]⟩,
  ⟨46, 5, 36, [⟨33, .tu, -2, []⟩]⟩,
  ⟨49, 5, 32, [⟨26, .tu, 1, []⟩, ⟨3, .tu2, 1, []⟩]⟩,
  ⟨54, 6, 31, [⟨24, .tu, 1, []⟩, ⟨32, .t2u, -1, []⟩]⟩,
  ⟨57, 6, 43, [⟨36, .tu, 1, []⟩, ⟨47, .t2u, 1, []⟩]⟩,
  ⟨62, 7, 32, [⟨24, .tu, 1, []⟩, ⟨6, .tu2, 1, []⟩]⟩,
  ⟨69, 8, 44, [⟨35, .tu, -1, []⟩, ⟨47, .t2u, 1, []⟩]⟩,
  ⟨73, 9, 35, [⟨28, .tu, 1, []⟩, ⟨40, .t2u, 1, []⟩]⟩,
  ⟨74, 9, 36, [⟨29, .tu, 1, []⟩, ⟨42, .t2u, 1, []⟩]⟩,
  ⟨76, 9, 38, [⟨31, .tu, 1, []⟩, ⟨45, .t2u, 1, []⟩]⟩,
  ⟨79, 10, 35, [⟨25, .tu, 1, []⟩, ⟨37, .t2u, -1, []⟩]⟩,
  ⟨80, 10, 36, [⟨26, .tu, 1, []⟩, ⟨39, .t2u, -1, []⟩]⟩,
  ⟨82, 10, 41, [⟨31, .tu, 1, []⟩, ⟨46, .t2u, 1, []⟩]⟩,
  ⟨86, 11, 37, [⟨25, .tu, 1, []⟩, ⟨10, .tu2, 1, []⟩]⟩,
  ⟨88, 11, 40, [⟨28, .tu, -1, []⟩, ⟨9, .tu2, -1, []⟩]⟩,
  ⟨94, 12, 39, [⟨26, .tu, 1, []⟩, ⟨10, .tu2, 1, []⟩]⟩,
  ⟨96, 12, 42, [⟨29, .tu, -1, []⟩, ⟨9, .tu2, -1, []⟩]⟩,
  ⟨97, 12, 43, [⟨30, .tu, -2, []⟩]⟩,
  ⟨99, 12, 44, [⟨31, .tu, -1, []⟩]⟩,
  ⟨100, 13, 38, [⟨24, .tu, 1, []⟩, ⟨39, .t2u, -1, []⟩]⟩,
  ⟨101, 13, 40, [⟨27, .tu, 1, []⟩]⟩,
  ⟨102, 13, 43, [⟨29, .tu, -1, []⟩, ⟨46, .t2u, 1, []⟩]⟩,
  ⟨105, 14, 39, [⟨24, .tu, 1, []⟩, ⟨13, .tu2, 1, []⟩]⟩,
  ⟨110, 14, 45, [⟨31, .tu, -1, []⟩, ⟨9, .tu2, -1, []⟩]⟩,
  ⟨112, 15, 44, [⟨28, .tu, 1, []⟩, ⟨46, .t2u, 1, []⟩]⟩,
  ⟨115, 16, 41, [⟨24, .tu, 1, []⟩, ⟨42, .t2u, -1, []⟩]⟩,
  ⟨116, 16, 43, [⟨26, .tu, -1, []⟩, ⟨45, .t2u, -1, []⟩]⟩,
  ⟨119, 17, 42, [⟨24, .tu, 1, []⟩, ⟨16, .tu2, 1, []⟩]⟩,
  ⟨122, 17, 46, [⟨31, .tu, -1, []⟩, ⟨10, .tu2, -1, []⟩]⟩,
  ⟨123, 17, 47, [⟨38, .tu, 1, []⟩, ⟨3, .tu2, -1, []⟩]⟩,
  ⟨124, 18, 44, [⟨25, .tu, 1, []⟩, ⟨45, .t2u, -1, []⟩]⟩,
  ⟨128, 19, 45, [⟨26, .tu, -1, []⟩, ⟨16, .tu2, 1, []⟩]⟩,
  ⟨129, 19, 46, [⟨29, .tu, 1, []⟩, ⟨13, .tu2, -1, []⟩]⟩,
  ⟨130, 19, 47, [⟨36, .tu, -1, []⟩, ⟨6, .tu2, -1, []⟩]⟩,
  ⟨131, 20, 45, [⟨25, .tu, 1, []⟩, ⟨18, .tu2, 1, []⟩]⟩,
  ⟨132, 20, 46, [⟨28, .tu, -1, []⟩, ⟨15, .tu2, -1, []⟩]⟩,
  ⟨133, 20, 47, [⟨35, .tu, 1, []⟩, ⟨8, .tu2, -1, []⟩]⟩
]

/-- Combined 272-entry repaired commutator table of §2.2 across positive, negative, and mixed-sign
root pairs. -/
@[expose] def section22AllRepairedTableSpecs : List CommFormulaSpec :=
  section22PosExactSpecs ++ section22PosRepairedSpecs ++
    section22NegExactSpecs ++ section22NegRepairedSpecs ++
    section22MixedExactSpecs ++ section22MixedRepairedSpecs

/-! ### 4. Table Lengths -/

/-- `section22PosExactSpecs` contains 64 entries. -/
theorem section22PosExactSpecs_length : section22PosExactSpecs.length = 64 := by rfl

/-- `section22PosPrintedErrataSpecs` contains 4 entries. -/
theorem section22PosPrintedErrataSpecs_length :
    section22PosPrintedErrataSpecs.length = 4 := by rfl

/-- `section22PosRepairedSpecs` contains 4 entries. -/
theorem section22PosRepairedSpecs_length : section22PosRepairedSpecs.length = 4 := by rfl

/-- `section22NegExactSpecs` contains 62 entries. -/
theorem section22NegExactSpecs_length : section22NegExactSpecs.length = 62 := by rfl

/-- `section22NegPrintedErrataSpecs` contains 5 entries. -/
theorem section22NegPrintedErrataSpecs_length :
    section22NegPrintedErrataSpecs.length = 5 := by rfl

/-- `section22NegRepairedSpecs` contains 6 entries. -/
theorem section22NegRepairedSpecs_length : section22NegRepairedSpecs.length = 6 := by rfl

/-- `section22MixedExactSpecs` contains 96 entries. -/
theorem section22MixedExactSpecs_length : section22MixedExactSpecs.length = 96 := by rfl

/-- `section22MixedPrintedErrataSpecs` contains 40 entries. -/
theorem section22MixedPrintedErrataSpecs_length :
    section22MixedPrintedErrataSpecs.length = 40 := by rfl

/-- `section22MixedRepairedSpecs` contains 40 entries. -/
theorem section22MixedRepairedSpecs_length : section22MixedRepairedSpecs.length = 40 := by rfl

/-- `section22AllRepairedTableSpecs` contains all 272 entries. -/
theorem section22AllRepairedTableSpecs_length :
    section22AllRepairedTableSpecs.length = 272 := by
  simp only [section22AllRepairedTableSpecs, List.length_append,
    section22PosExactSpecs_length, section22PosRepairedSpecs_length,
    section22NegExactSpecs_length, section22NegRepairedSpecs_length,
    section22MixedExactSpecs_length, section22MixedRepairedSpecs_length]

/-! ### 5. Exactness and Disproof Verification Across §2.2 -/

private def commFactorBeq (a b : CommFactorSpec) : Bool :=
  a.root == b.root && a.monomial == b.monomial && a.coeff == b.coeff && a.signs == b.signs

private theorem commFactorBeq_eq_beq (a b : CommFactorSpec) : commFactorBeq a b = (a == b) := by
  rcases a with ⟨r1, m1, c1, s1⟩
  rcases b with ⟨r2, m2, c2, s2⟩
  rw [Bool.eq_iff_iff]
  simp [commFactorBeq, and_assoc]

private def commFactorListBeq : List CommFactorSpec → List CommFactorSpec → Bool
  | [], [] => true
  | a :: as, b :: bs => commFactorBeq a b && commFactorListBeq as bs
  | _, _ => false

private theorem commFactorListBeq_eq_beq (xs ys : List CommFactorSpec) :
    commFactorListBeq xs ys = (xs == ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      change (commFactorBeq a b && commFactorListBeq as bs) = (a == b && as == bs)
      rw [commFactorBeq_eq_beq, ih]

private def exactSpecBool (spec : CommFormulaSpec) : Bool :=
  (f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome &&
    commFactorListBeq spec.factors (expectedF4CommFactors false spec.sIdx spec.rIdx)

private theorem exactSpecBool_eq : exactSpecBool = isExactF4CommFormulaSpec false := by
  funext spec
  change exactSpecBool spec =
    ((f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome &&
      (spec.factors == expectedF4CommFactors false spec.sIdx spec.rIdx))
  rw [exactSpecBool, commFactorListBeq_eq_beq]

private def disprovableSpecBool (spec : CommFormulaSpec) : Bool :=
  if (f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome then
    match expectedF4CommFactors false spec.sIdx spec.rIdx, spec.factors with
    | [e1, _], [p1] => p1.root == e1.root
    | [e1, e2], [p1, p2] =>
      (commFactorBeq p1 e1 && p2.root != e2.root) ||
      (commFactorBeq p1 e1 && p2.root == e2.root && p2.signs == e2.signs &&
        (e2.coeff * (match e2.monomial with | .tu => 2 | .t2u => 2 | .tu2 => 4) !=
         p2.coeff * (match p2.monomial with | .tu => 2 | .t2u => 2 | .tu2 => 4)))
    | [e1], [p1] =>
      (p1.root != e1.root) ||
      (p1.root == e1.root && p1.monomial == e1.monomial && p1.signs == e1.signs &&
        p1.coeff != e1.coeff)
    | _, _ => false
  else false

private theorem disprovableSpecBool_eq : disprovableSpecBool = isDisprovableF4CommSpec false := by
  funext spec
  change disprovableSpecBool spec =
    (if (f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome then
      match expectedF4CommFactors false spec.sIdx spec.rIdx, spec.factors with
      | [e1, _], [p1] => p1.root == e1.root
      | [e1, e2], [p1, p2] =>
        (p1 == e1 && p2.root != e2.root) ||
        (p1 == e1 && p2.root == e2.root && p2.signs == e2.signs &&
          (e2.coeff * (match e2.monomial with | .tu => 2 | .t2u => 2 | .tu2 => 4) !=
           p2.coeff * (match p2.monomial with | .tu => 2 | .t2u => 2 | .tu2 => 4)))
      | [e1], [p1] =>
        (p1.root != e1.root) ||
        (p1.root == e1.root && p1.monomial == e1.monomial && p1.signs == e1.signs &&
          p1.coeff != e1.coeff)
      | _, _ => false
    else false)
  dsimp only [disprovableSpecBool]
  split_ifs
  · cases expectedF4CommFactors false spec.sIdx spec.rIdx with
    | nil => rfl
    | cons e1 rest =>
      cases rest with
      | nil => cases spec.factors with | nil => rfl | cons p1 rp => cases rp <;> rfl
      | cons e2 rest2 =>
        cases rest2 with
        | cons _ _ => rfl
        | nil =>
          cases spec.factors with
          | nil => rfl
          | cons p1 rp =>
            cases rp with
            | nil => rfl
            | cons p2 rp2 =>
              cases rp2 with
              | cons _ _ => rfl
              | nil =>
                rcases e2 with ⟨_, m2, _, _⟩
                rcases p2 with ⟨_, m4, _, _⟩
                cases m2 <;> cases m4 <;> simp [commFactorBeq_eq_beq]
  · rfl

private theorem section22PosExactSpecs_exact :
    section22PosExactSpecs.all (isExactF4CommFormulaSpec false) = true := by
  rw [← exactSpecBool_eq]; decide

private theorem section22PosRepairedSpecs_exact :
    section22PosRepairedSpecs.all (isExactF4CommFormulaSpec false) = true := by
  rw [← exactSpecBool_eq]; decide

private theorem section22NegExactSpecs_exact :
    section22NegExactSpecs.all (isExactF4CommFormulaSpec false) = true := by
  rw [← exactSpecBool_eq]; decide

private theorem section22NegRepairedSpecs_exact :
    section22NegRepairedSpecs.all (isExactF4CommFormulaSpec false) = true := by
  rw [← exactSpecBool_eq]; decide

private theorem section22MixedExactSpecs_exact :
    section22MixedExactSpecs.all (isExactF4CommFormulaSpec false) = true := by
  rw [← exactSpecBool_eq]; decide

private theorem section22MixedRepairedSpecs_exact :
    section22MixedRepairedSpecs.all (isExactF4CommFormulaSpec false) = true := by
  rw [← exactSpecBool_eq]; decide

private theorem section22PosPrintedErrataSpecs_disprovable :
    section22PosPrintedErrataSpecs.all (isDisprovableF4CommSpec false) = true := by
  rw [← disprovableSpecBool_eq]; decide

private theorem section22NegPrintedErrataSpecs_disprovable :
    section22NegPrintedErrataSpecs.all (isDisprovableF4CommSpec false) = true := by
  rw [← disprovableSpecBool_eq]; decide

private theorem section22MixedPrintedErrataSpecs_disprovable :
    section22MixedPrintedErrataSpecs.all (isDisprovableF4CommSpec false) = true := by
  rw [← disprovableSpecBool_eq]; decide

/-- All 64 exact positive-root formulas of §2.2 hold in `F4.chevalleyGroup valid_F4 R` over every
commutative ring `R`. -/
theorem section22_pos_exact_forall :
    ∀ spec ∈ section22PosExactSpecs,
      ∀ {R : Type*} [CommRing R] (u t : R),
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 =
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec _ _ u t ↦
    f4_commutator_allOnes_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section22PosExactSpecs_exact spec hspec) u t

/-- All 4 repaired positive-root formulas of §2.2 hold in `F4.chevalleyGroup valid_F4 R` over every
commutative ring `R`. -/
theorem section22_pos_repaired_forall :
    ∀ spec ∈ section22PosRepairedSpecs,
      ∀ {R : Type*} [CommRing R] (u t : R),
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 =
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec _ _ u t ↦
    f4_commutator_allOnes_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section22PosRepairedSpecs_exact spec hspec) u t

/-- All 4 printed positive-root errata of §2.2 fail in `F4.chevalleyGroup valid_F4 ℂ`. -/
theorem section22_pos_printed_disproof_forall :
    ∀ spec ∈ section22PosPrintedErrataSpecs,
      ∃ u t : ℂ,
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 ≠
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec ↦
    exists_complex_ne_evalCommRHS_of_isDisprovable false spec
      (List.all_eq_true.mp section22PosPrintedErrataSpecs_disprovable spec hspec)
      ExtraspecialSigns.allOnes (Or.inr rfl)

/-- All 62 exact negative-root formulas of §2.2 hold in `F4.chevalleyGroup valid_F4 R` over every
commutative ring `R`. -/
theorem section22_neg_exact_forall :
    ∀ spec ∈ section22NegExactSpecs,
      ∀ {R : Type*} [CommRing R] (u t : R),
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 =
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec _ _ u t ↦
    f4_commutator_allOnes_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section22NegExactSpecs_exact spec hspec) u t

/-- All 6 repaired negative-root formulas of §2.2 hold in `F4.chevalleyGroup valid_F4 R` over every
commutative ring `R`. -/
theorem section22_neg_repaired_forall :
    ∀ spec ∈ section22NegRepairedSpecs,
      ∀ {R : Type*} [CommRing R] (u t : R),
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 =
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec _ _ u t ↦
    f4_commutator_allOnes_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section22NegRepairedSpecs_exact spec hspec) u t

/-- All 5 root-valued printed negative-root errata of §2.2 fail in
`F4.chevalleyGroup valid_F4 ℂ`. -/
theorem section22_neg_printed_disproof_forall :
    ∀ spec ∈ section22NegPrintedErrataSpecs,
      ∃ u t : ℂ,
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 ≠
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec ↦
    exists_complex_ne_evalCommRHS_of_isDisprovable false spec
      (List.all_eq_true.mp section22NegPrintedErrataSpecs_disprovable spec hspec)
      ExtraspecialSigns.allOnes (Or.inr rfl)

/-- All 96 exact mixed-sign formulas of §2.2 hold in `F4.chevalleyGroup valid_F4 R` over every
commutative ring `R`. -/
theorem section22_mixed_exact_forall :
    ∀ spec ∈ section22MixedExactSpecs,
      ∀ {R : Type*} [CommRing R] (u t : R),
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 =
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec _ _ u t ↦
    f4_commutator_allOnes_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section22MixedExactSpecs_exact spec hspec) u t

/-- All 40 repaired mixed-sign formulas of §2.2 hold in `F4.chevalleyGroup valid_F4 R` over every
commutative ring `R`. -/
theorem section22_mixed_repaired_forall :
    ∀ spec ∈ section22MixedRepairedSpecs,
      ∀ {R : Type*} [CommRing R] (u t : R),
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 =
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec _ _ u t ↦
    f4_commutator_allOnes_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section22MixedRepairedSpecs_exact spec hspec) u t

/-- All 40 printed mixed-sign errata of §2.2 fail in `F4.chevalleyGroup valid_F4 ℂ`. -/
theorem section22_mixed_printed_disproof_forall :
    ∀ spec ∈ section22MixedPrintedErrataSpecs,
      ∃ u t : ℂ,
        iteratedCommutator
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv spec.rIdx) t) 1 ≠
          evalCommRHS ExtraspecialSigns.allOnes spec.factors u t :=
  fun spec hspec ↦
    exists_complex_ne_evalCommRHS_of_isDisprovable false spec
      (List.all_eq_true.mp section22MixedPrintedErrataSpecs_disprovable spec hspec)
      ExtraspecialSigns.allOnes (Or.inr rfl)

/-! ### 6. Negative `(20)` Non-Root Counterexample and Repaired Identity -/

/-- Counterexample for negative `(20)` of §2.2 (line 4746): the printed second-factor subscript
$b - 2c - 2d$ has squared Euclidean norm `10` and hence does not belong to `f4EuclideanRoots`. -/
theorem section22_neg20_printedVector_notMem_f4EuclideanRoots :
    f4FundB - (2 : ℝ) • f4FundC - (2 : ℝ) • f4FundD ∉ f4EuclideanRoots := by
  set v : EuclideanSpace ℝ (Fin 4) := f4FundB - (2 : ℝ) • f4FundC - (2 : ℝ) • f4FundD
  have hnorm : ⟪v, v⟫ = 10 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v, f4FundB_def, f4FundC_def, f4FundD_def]
    norm_num
  intro hv
  rcases inner_self_eq_one_or_two_of_mem_f4EuclideanRoots hv with h1 | h2 <;> linarith

/-- Integer-coordinate form of the negative `(20)` non-root counterexample: no root of
`f4SimplyConnectedRootDatum` has simple-root quadruple `![0, 1, -2, -2]`. -/
theorem section22_neg20_printedTuple_notMem_f4SimpleCoeff :
    ∀ α : Fin 48, f4SimpleCoeff α ≠ ![0, 1, -2, -2] := by
  intro α h
  have hmem : f4TauCetiEuclideanRoot α ∈ f4EuclideanRoots := by
    rw [← range_f4TauCetiEuclideanRoot_eq_f4EuclideanRoots]
    exact Set.mem_range_self α
  have heq : f4TauCetiEuclideanRoot α = f4FundB - (2 : ℝ) • f4FundC - (2 : ℝ) • f4FundD := by
    rw [f4TauCetiEuclideanRoot_def, Fin.sum_univ_four, h]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      f4FundBasis_apply, f4FundVec_zero, f4FundVec_one, f4FundVec_two, f4FundVec_three,
      Int.cast_zero, zero_smul, zero_add, Int.cast_one, one_smul, Int.cast_neg, Int.cast_ofNat]
    module
  exact section22_neg20_printedVector_notMem_f4EuclideanRoots (heq ▸ hmem)

/-- Sharp repaired negative `(20)` formula of §2.2 over any commutative ring `R`:
$[x_{-c-d}(u), x_{-b}(t)] = x_{-b-c-d}(-tu)\, x_{-b-2c-2d}(-tu^2)$. -/
theorem section22_neg20_repaired {R : Type*} [CommRing R] (u t : R) :
    iteratedCommutator
        (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv 26) u)
        (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv 27) t) 1 =
      evalCommRHS ExtraspecialSigns.allOnes
        [⟨29, .tu, -1, []⟩, ⟨32, .tu2, -1, []⟩] u t :=
  section22_neg_repaired_forall ⟨20, 26, 27, [⟨29, .tu, -1, []⟩, ⟨32, .tu2, -1, []⟩]⟩
    (List.Mem.tail _ (List.Mem.head _)) u t

/-- Refutation of the truncated one-factor RHS $x_{-b-c-d}(-tu)$ for negative `(20)` in
`F4.chevalleyGroup valid_F4 ℂ`. -/
theorem section22_neg20_oneFactor_ne :
    ∃ u t : ℂ,
      iteratedCommutator
        (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv 26) u)
        (f4SignedRootSubgroup ExtraspecialSigns.allOnes (f4LexEquiv 27) t) 1 ≠
        evalCommRHS ExtraspecialSigns.allOnes [⟨29, .tu, -1, []⟩] u t :=
  exists_complex_ne_evalCommRHS_of_isDisprovable false
    ⟨20, 26, 27, [⟨29, .tu, -1, []⟩]⟩ (by decide) ExtraspecialSigns.allOnes (Or.inr rfl)

/-! ### 7. Pair Completeness and Specialization Agreement with §1.4 -/

private theorem section22_pos_pair_covered :
    ∀ sIdx rIdx : Fin 24, sIdx < rIdx →
      (f4AddRoot (f4LexEquiv (Fin.castAdd 24 sIdx))
        (f4LexEquiv (Fin.castAdd 24 rIdx))).isSome = true →
      (section22PosExactSpecs ++ section22PosRepairedSpecs).any
        (fun spec ↦ spec.sIdx == Fin.castAdd 24 sIdx && spec.rIdx == Fin.castAdd 24 rIdx) =
        true := by
  decide

private theorem section22_neg_pair_covered :
    ∀ sIdx rIdx : Fin 24, sIdx < rIdx →
      (f4AddRoot (f4LexEquiv (Fin.addNat sIdx 24))
        (f4LexEquiv (Fin.addNat rIdx 24))).isSome = true →
      (section22NegExactSpecs ++ section22NegRepairedSpecs).any
        (fun spec ↦ spec.sIdx == Fin.addNat sIdx 24 && spec.rIdx == Fin.addNat rIdx 24) =
        true := by
  decide

private theorem section22_mixed_pair_covered :
    ∀ sIdx rIdx : Fin 24, sIdx < rIdx →
      (f4AddRoot (f4LexEquiv (Fin.castAdd 24 sIdx))
        (f4LexEquiv (Fin.addNat rIdx 24))).isSome = true →
      (section22MixedExactSpecs ++ section22MixedRepairedSpecs).any
        (fun spec ↦ spec.sIdx == Fin.castAdd 24 sIdx && spec.rIdx == Fin.addNat rIdx 24) =
        true := by
  decide

/-- Pair completeness of the repaired §2.2 tables: every positive (`68`), negative (`68`), and
mixed-sign (`136`) pair `(sIdx < rIdx)` whose sum is a root of $F_4$ appears in the corresponding
table (`272` pairs total). -/
theorem section22_pair_completeness :
    (∀ sIdx rIdx : Fin 24, sIdx < rIdx →
      (f4AddRoot (f4LexEquiv (Fin.castAdd 24 sIdx))
        (f4LexEquiv (Fin.castAdd 24 rIdx))).isSome = true →
      ∃ spec ∈ section22PosExactSpecs ++ section22PosRepairedSpecs,
        spec.sIdx = Fin.castAdd 24 sIdx ∧ spec.rIdx = Fin.castAdd 24 rIdx) ∧
    (∀ sIdx rIdx : Fin 24, sIdx < rIdx →
      (f4AddRoot (f4LexEquiv (Fin.addNat sIdx 24))
        (f4LexEquiv (Fin.addNat rIdx 24))).isSome = true →
      ∃ spec ∈ section22NegExactSpecs ++ section22NegRepairedSpecs,
        spec.sIdx = Fin.addNat sIdx 24 ∧ spec.rIdx = Fin.addNat rIdx 24) ∧
    (∀ sIdx rIdx : Fin 24, sIdx < rIdx →
      (f4AddRoot (f4LexEquiv (Fin.castAdd 24 sIdx))
        (f4LexEquiv (Fin.addNat rIdx 24))).isSome = true →
      ∃ spec ∈ section22MixedExactSpecs ++ section22MixedRepairedSpecs,
        spec.sIdx = Fin.castAdd 24 sIdx ∧ spec.rIdx = Fin.addNat rIdx 24) := by
  refine ⟨fun sIdx rIdx hlt hsum ↦ ?_, fun sIdx rIdx hlt hsum ↦ ?_,
    fun sIdx rIdx hlt hsum ↦ ?_⟩
  · simpa [Bool.and_eq_true, beq_iff_eq] using
      List.any_eq_true.mp (section22_pos_pair_covered sIdx rIdx hlt hsum)
  · simpa [Bool.and_eq_true, beq_iff_eq] using
      List.any_eq_true.mp (section22_neg_pair_covered sIdx rIdx hlt hsum)
  · simpa [Bool.and_eq_true, beq_iff_eq] using
      List.any_eq_true.mp (section22_mixed_pair_covered sIdx rIdx hlt hsum)

private theorem section22AllRepairedTableSpecs_exact :
    section22AllRepairedTableSpecs.all (isExactF4CommFormulaSpec false) = true := by
  simp only [section22AllRepairedTableSpecs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨section22PosExactSpecs_exact, section22PosRepairedSpecs_exact⟩,
    section22NegExactSpecs_exact⟩, section22NegRepairedSpecs_exact⟩,
    section22MixedExactSpecs_exact⟩, section22MixedRepairedSpecs_exact⟩

/-- Specialization theorem: every entry in the 272-entry repaired §2.2 table evaluates identically
to the corresponding symbolic §1.4 canonical factor list `expectedF4CommFactors true spec.sIdx
spec.rIdx` specialized at `ExtraspecialSigns.allOnes` over every commutative ring `R`. -/
theorem section22_spec_matches_section14_allOnes :
    ∀ spec ∈ section22AllRepairedTableSpecs,
      ∀ {R : Type*} [CommRing R] (u t : R),
        evalCommRHS ExtraspecialSigns.allOnes spec.factors u t =
          evalCommRHS ExtraspecialSigns.allOnes
            (expectedF4CommFactors true spec.sIdx spec.rIdx) u t := by
  intro spec hspec R _ u t
  have hex := List.all_eq_true.mp section22AllRepairedTableSpecs_exact spec hspec
  rw [← exactSpecBool_eq] at hex
  simp only [exactSpecBool, Bool.and_eq_true, commFactorListBeq_eq_beq, beq_iff_eq] at hex
  rw [hex.2, expectedF4CommFactors_false_eq_map, evalCommRHS_allOnes_map_nil]

end Papers.arxiv_2312_03439
