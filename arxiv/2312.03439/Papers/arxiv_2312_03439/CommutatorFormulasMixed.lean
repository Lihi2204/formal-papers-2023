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
# Type-$F_4$ Mixed-Sign Commutator Formulas (§1.4)

This module formalizes all 136 mixed-sign Chevalley commutator formulas (`(001)–(136)`) in §1.4 of
Kolesnikov–Polovinkina (`arXiv:2312.03439v1`): universal verification over arbitrary commutative
rings `R` and arbitrary extraspecial sign choices `s : ExtraspecialSigns` for the 99 verbatim-exact
formulas, complex Chevalley-group counterexamples in `F4.chevalleyGroup valid_F4 ℂ` for all 37
printed errata, sharp repaired commutator identities for all 37 errata, and completeness across all
136 mixed-sign pairs `(s, -r)` with `0 ≺ s ≺ r` and `s - r ∈ Φ`, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».section14MixedExactSpecs`: specification list of the 99 verbatim-exact
  mixed-sign commutator formulas in §1.4 (`(001)–(136)`).
* `Papers.«arxiv-2312.03439».section14MixedPrintedErrataSpecs`: specification list of the 37 printed
  mixed-sign errata in §1.4.
* `Papers.«arxiv-2312.03439».section14MixedRepairedSpecs`: specification list of the 37 sharp
  repaired mixed-sign commutator formulas for those errata.
* `Papers.«arxiv-2312.03439».section14MixedExactSpecs_length`,
  `Papers.«arxiv-2312.03439».section14MixedPrintedErrataSpecs_length`,
  `Papers.«arxiv-2312.03439».section14MixedRepairedSpecs_length`: exact list-length identities
  (`99`, `37`, and `37`).
* `Papers.«arxiv-2312.03439».section14_mixed_exact_forall`,
  `Papers.«arxiv-2312.03439».section14_mixed_repaired_forall`: universal Chevalley commutator
  identities over arbitrary `s : ExtraspecialSigns` and arbitrary `[CommRing R]` for all 99 exact
  and all 37 repaired mixed-sign formulas.
* `Papers.«arxiv-2312.03439».section14_mixed_printed_disproof_forall`: existence of complex
  Chevalley-group counterexamples in `F4.chevalleyGroup valid_F4 ℂ` for all 37 printed errata.
* `Papers.«arxiv-2312.03439».section14_mixed_pair_completeness`: coverage of all 136 mixed-sign
  root pairs `(s, -r)` with `0 ≺ s ≺ r` and `s - r ∈ Φ`.

## Source correspondence

* §1.4, "Positive and negative roots" (`main.tex` lines 3309–4262 of `arXiv:2312.03439v1`),
  formulas `(001)–(136)` for $[x_s(u), x_{-r}(t)]$ with $0 \prec s \prec r$ and $s - r \in \Phi$.

## Formalization Notes

* Thirty-six mixed-sign formulas in §1.4 (`(030)`, `(032)`, `(034)`, `(038)`, `(049)`, `(054)`,
  `(057)`, `(062)`, `(069)`, `(073)`, `(074)`, `(076)`, `(079)`, `(080)`, `(082)`, `(086)`, `(088)`,
  `(094)`, `(096)`, `(100)`, `(102)`, `(105)`, `(110)`, `(112)`, `(115)`, `(116)`, `(119)`, `(122)`,
  `(123)`, `(124)`, `(128)`, `(129)`, `(130)`, `(131)`, `(132)`, `(133)`) print only the leading
  $t u$ factor and omit the required second ($t^2 u$ or $t u^2$) commutator factor (for instance,
  `(030)` omits $x_{-b-2c}(-\delta_{12} t^2 u)$, `(038)` omits $x_b(\delta_{12} t u^2)$, and
  `(133)` omits $x_{b+2c+2d}(-\epsilon_{3480}\delta_{123456}\gamma_{123}\alpha_1 t u^2)$).
* Formula `(097)` (`main.tex` lines 3966–3970) prints the root index $-b-2c-d$ (Table 1 negative
  index `31`) instead of $-b-2c$ (index `30`) in the factor $x_{-b-2c}(-2\epsilon_{58}\delta_{1245}
  \gamma_2 t u)$ for $[x_{a+b+c+d}(u), x_{-a-2b-3c-d}(t)]$.
* All 37 printed formulas are refuted over `F4.chevalleyGroup valid_F4 ℂ` in
  `section14_mixed_printed_disproof_forall` and repaired over arbitrary commutative rings in
  `section14_mixed_repaired_forall`.
-/

public section

namespace Papers.arxiv_2312_03439

/-- Specification list of the `99` verbatim-exact mixed-sign commutator formulas (`(001)–(136)`)
in §1.4 of `arXiv:2312.03439v1`. -/
@[expose] def section14MixedExactSpecs : List CommFormulaSpec := [
  ⟨1, 0, 26, [⟨25, .tu, -1, [0]⟩]⟩,
  ⟨2, 0, 29, [⟨28, .tu, -1, [1]⟩]⟩,
  ⟨3, 0, 31, [⟨30, .tu, -2, [2]⟩]⟩,
  ⟨4, 0, 32, [⟨31, .tu, -1, [3]⟩, ⟨30, .tu2, -1, [2, 3]⟩]⟩,
  ⟨5, 0, 36, [⟨35, .tu, -1, [4]⟩]⟩,
  ⟨6, 0, 38, [⟨37, .tu, -2, [5]⟩]⟩,
  ⟨7, 0, 39, [⟨38, .tu, -1, [6]⟩, ⟨37, .tu2, -1, [5, 6]⟩]⟩,
  ⟨8, 0, 41, [⟨40, .tu, -2, [7]⟩]⟩,
  ⟨9, 0, 42, [⟨41, .tu, -1, [8]⟩, ⟨40, .tu2, -1, [7, 8]⟩]⟩,
  ⟨10, 0, 44, [⟨43, .tu, -1, [9]⟩]⟩,
  ⟨11, 1, 26, [⟨24, .tu, 1, [0]⟩]⟩,
  ⟨12, 1, 28, [⟨27, .tu, -2, [10]⟩]⟩,
  ⟨13, 1, 30, [⟨28, .tu, -1, [11]⟩, ⟨27, .tu2, -1, [10, 11]⟩]⟩,
  ⟨14, 1, 31, [⟨29, .tu, -1, [1, 2, 11]⟩]⟩,
  ⟨15, 1, 35, [⟨34, .tu, -2, [12]⟩]⟩,
  ⟨16, 1, 37, [⟨35, .tu, -1, [13]⟩, ⟨34, .tu2, -1, [12, 13]⟩]⟩,
  ⟨17, 1, 38, [⟨36, .tu, -1, [4, 5, 13]⟩]⟩,
  ⟨18, 1, 43, [⟨41, .tu, -1, [14]⟩]⟩,
  ⟨19, 1, 44, [⟨42, .tu, -2, [8, 9, 14]⟩]⟩,
  ⟨20, 1, 45, [⟨44, .tu, -1, [15]⟩, ⟨42, .tu2, -1, [8, 9, 14, 15]⟩]⟩,
  ⟨21, 2, 29, [⟨27, .tu, -2, [0, 1, 10]⟩]⟩,
  ⟨22, 2, 32, [⟨29, .tu, -1, [0, 1, 2, 3, 11]⟩, ⟨27, .tu2, -1, [2, 3, 10, 11]⟩]⟩,
  ⟨23, 2, 31, [⟨28, .tu, -1, [0, 2, 11]⟩]⟩,
  ⟨24, 2, 36, [⟨34, .tu, -2, [0, 4, 12]⟩]⟩,
  ⟨25, 2, 39, [⟨36, .tu, -1, [0, 4, 5, 6, 13]⟩, ⟨34, .tu2, -1, [5, 6, 12, 13]⟩]⟩,
  ⟨26, 2, 38, [⟨35, .tu, -1, [0, 5, 13]⟩]⟩,
  ⟨27, 2, 43, [⟨40, .tu, 2, [0, 7, 14]⟩]⟩,
  ⟨28, 2, 45, [⟨43, .tu, 1, [0, 9, 15]⟩, ⟨40, .tu2, -1, [7, 9, 14, 15]⟩]⟩,
  ⟨29, 2, 44, [⟨41, .tu, 1, [0, 9, 14]⟩]⟩,
  ⟨31, 3, 34, [⟨33, .tu, -1, [16]⟩]⟩,
  ⟨33, 3, 40, [⟨37, .tu, -1, [17]⟩]⟩,
  ⟨35, 3, 42, [⟨39, .tu, -1, [5, 6, 7, 8, 17]⟩]⟩,
  ⟨36, 3, 46, [⟨45, .tu, -1, [18]⟩]⟩,
  ⟨37, 4, 29, [⟨24, .tu, 1, [1]⟩]⟩,
  ⟨39, 4, 35, [⟨33, .tu, -2, [10, 12, 16]⟩]⟩,
  ⟨40, 4, 40, [⟨35, .tu, 1, [10, 13, 17]⟩, ⟨33, .tu2, 1, [12, 13, 16, 17]⟩]⟩,
  ⟨41, 4, 31, [⟨26, .tu, 1, [0, 2, 11]⟩]⟩,
  ⟨42, 4, 41, [⟨36, .tu, 1, [4, 7, 10, 13, 17]⟩]⟩,
  ⟨43, 4, 43, [⟨38, .tu, -1, [5, 7, 10, 14, 17]⟩]⟩,
  ⟨44, 4, 44, [⟨39, .tu, -2, [5, 6, 7, 9, 10, 14, 17]⟩]⟩,
  ⟨45, 4, 46, [⟨44, .tu, 1, [10, 15, 18]⟩, ⟨39, .tu2, 1, [5, 6, 7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨46, 5, 36, [⟨33, .tu, -2, [1, 4, 10, 12, 16]⟩]⟩,
  ⟨47, 5, 42, [⟨36, .tu, 1, [1, 4, 7, 8, 10, 13, 17]⟩, ⟨33, .tu2, 1, [7, 8, 12, 13, 16, 17]⟩]⟩,
  ⟨48, 5, 31, [⟨25, .tu, 1, [1, 2, 11]⟩]⟩,
  ⟨50, 5, 41, [⟨35, .tu, 1, [1, 7, 10, 13, 17]⟩]⟩,
  ⟨51, 5, 43, [⟨37, .tu, 2, [1, 7, 10, 14, 17]⟩]⟩,
  ⟨52, 5, 46, [⟨43, .tu, -1, [1, 9, 10, 15, 18]⟩, ⟨37, .tu2, 1, [7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨53, 5, 44, [⟨38, .tu, 1, [1, 5, 7, 9, 10, 14, 17]⟩]⟩,
  ⟨55, 6, 37, [⟨33, .tu, -1, [10, 11, 12, 13, 16]⟩]⟩,
  ⟨56, 6, 40, [⟨34, .tu, -1, [10, 11, 12, 13, 17]⟩]⟩,
  ⟨58, 6, 45, [⟨39, .tu, -1, [5, 6, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨59, 6, 46, [⟨42, .tu, -1, [8, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨60, 7, 38, [⟨33, .tu, -2, [2, 5, 10, 11, 12, 13, 16]⟩]⟩,
  ⟨61, 7, 45, [
    ⟨38, .tu, 1, [2, 5, 7, 9, 10, 11, 14, 15, 17]⟩,
    ⟨33, .tu2, 1, [7, 9, 12, 13, 14, 15, 16, 17]⟩]⟩,
  ⟨63, 7, 41, [⟨34, .tu, -2, [2, 7, 10, 11, 12, 13, 17]⟩]⟩,
  ⟨64, 7, 46, [
    ⟨41, .tu, 1, [2, 9, 10, 11, 14, 15, 18]⟩,
    ⟨34, .tu2, 1, [7, 9, 12, 13, 14, 15, 17, 18]⟩]⟩,
  ⟨65, 7, 43, [⟨35, .tu, -1, [2, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨66, 7, 44, [⟨36, .tu, 1, [2, 4, 7, 9, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨67, 8, 39, [⟨33, .tu, -1, [2, 3, 5, 6, 10, 11, 12, 13, 16]⟩]⟩,
  ⟨68, 8, 42, [⟨34, .tu, -1, [2, 3, 7, 8, 10, 11, 12, 13, 17]⟩]⟩,
  ⟨70, 8, 45, [⟨37, .tu, -1, [2, 3, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨71, 8, 46, [⟨40, .tu, -1, [2, 3, 7, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨72, 9, 34, [⟨27, .tu, 1, [16]⟩]⟩,
  ⟨75, 9, 37, [⟨30, .tu, 1, [10, 11, 12, 13, 16]⟩]⟩,
  ⟨77, 9, 39, [⟨32, .tu, 1, [2, 3, 5, 6, 10, 11, 12, 13, 16]⟩]⟩,
  ⟨78, 9, 47, [⟨46, .tu, -1, [19]⟩]⟩,
  ⟨81, 10, 40, [⟨30, .tu, 1, [10, 11, 12, 13, 17]⟩]⟩,
  ⟨83, 10, 42, [⟨32, .tu, 1, [2, 3, 7, 8, 10, 11, 12, 13, 17]⟩]⟩,
  ⟨84, 10, 47, [⟨45, .tu, 1, [16, 18, 19]⟩]⟩,
  ⟨85, 11, 36, [⟨24, .tu, 1, [4]⟩]⟩,
  ⟨87, 11, 38, [⟨26, .tu, 1, [0, 5, 13]⟩]⟩,
  ⟨89, 11, 41, [⟨29, .tu, -1, [1, 7, 10, 13, 17]⟩]⟩,
  ⟨90, 11, 43, [⟨31, .tu, 1, [2, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨91, 11, 44, [⟨32, .tu, 2, [2, 3, 7, 9, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨92, 11, 47, [
    ⟨44, .tu, -1, [12, 15, 16, 18, 19]⟩,
    ⟨32, .tu2, 1, [2, 3, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨93, 12, 38, [⟨25, .tu, 1, [4, 5, 13]⟩]⟩,
  ⟨95, 12, 41, [⟨28, .tu, -1, [4, 7, 10, 13, 17]⟩]⟩,
  ⟨98, 12, 47, [
    ⟨43, .tu, 1, [4, 9, 12, 15, 16, 18, 19]⟩,
    ⟨30, .tu2, 1, [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨99, 12, 44, [⟨31, .tu, -1, [2, 4, 7, 9, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨101, 13, 40, [⟨27, .tu, 1, [17]⟩]⟩,
  ⟨103, 13, 45, [⟨32, .tu, 1, [2, 3, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨104, 13, 47, [⟨42, .tu, 1, [8, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨106, 14, 41, [⟨27, .tu, 2, [5, 7, 17]⟩]⟩,
  ⟨107, 14, 47, [
    ⟨41, .tu, -1, [5, 9, 12, 13, 14, 15, 16, 18, 19]⟩,
    ⟨27, .tu2, 1, [7, 9, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨108, 14, 43, [⟨28, .tu, 1, [5, 7, 10, 14, 17]⟩]⟩,
  ⟨109, 14, 44, [⟨29, .tu, -1, [1, 5, 7, 9, 10, 14, 17]⟩]⟩,
  ⟨111, 15, 42, [⟨27, .tu, 1, [5, 6, 7, 8, 17]⟩]⟩,
  ⟨113, 15, 45, [⟨30, .tu, 1, [5, 6, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨114, 15, 47, [⟨40, .tu, 1, [5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨117, 16, 46, [⟨32, .tu, 1, [2, 3, 7, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨118, 16, 47, [⟨39, .tu, -1, [5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨120, 17, 43, [⟨25, .tu, 1, [14]⟩]⟩,
  ⟨121, 17, 44, [⟨26, .tu, -1, [0, 9, 14]⟩]⟩,
  ⟨125, 18, 46, [⟨30, .tu, 1, [8, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨126, 18, 47, [⟨37, .tu, -1, [8, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨127, 19, 44, [⟨24, .tu, 1, [9]⟩]⟩,
  ⟨134, 21, 46, [⟨27, .tu, 1, [18]⟩]⟩,
  ⟨135, 21, 47, [⟨34, .tu, -1, [16, 18, 19]⟩]⟩,
  ⟨136, 22, 47, [⟨33, .tu, 1, [19]⟩]⟩
]

/-- Specification list of the `37` printed mixed-sign errata in §1.4 of `arXiv:2312.03439v1`. -/
@[expose] def section14MixedPrintedErrataSpecs : List CommFormulaSpec := [
  ⟨30, 3, 28, [⟨25, .tu, 1, [10]⟩]⟩,
  ⟨32, 3, 29, [⟨26, .tu, 1, [0, 1, 10]⟩]⟩,
  ⟨34, 3, 41, [⟨38, .tu, -1, [5, 7, 17]⟩]⟩,
  ⟨38, 4, 30, [⟨25, .tu, 1, [11]⟩]⟩,
  ⟨49, 5, 32, [⟨26, .tu, 1, [0, 1, 2, 3, 11]⟩]⟩,
  ⟨54, 6, 31, [⟨24, .tu, 1, [2]⟩]⟩,
  ⟨57, 6, 43, [⟨36, .tu, 1, [4, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨62, 7, 32, [⟨24, .tu, 1, [3]⟩]⟩,
  ⟨69, 8, 44, [⟨35, .tu, -1, [2, 3, 7, 9, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨73, 9, 35, [⟨28, .tu, 1, [10, 12, 16]⟩]⟩,
  ⟨74, 9, 36, [⟨29, .tu, 1, [1, 4, 10, 12, 16]⟩]⟩,
  ⟨76, 9, 38, [⟨31, .tu, 1, [2, 5, 10, 11, 12, 13, 16]⟩]⟩,
  ⟨79, 10, 35, [⟨25, .tu, 1, [12]⟩]⟩,
  ⟨80, 10, 36, [⟨26, .tu, 1, [0, 4, 12]⟩]⟩,
  ⟨82, 10, 41, [⟨31, .tu, 1, [2, 7, 10, 11, 12, 13, 17]⟩]⟩,
  ⟨86, 11, 37, [⟨25, .tu, 1, [13]⟩]⟩,
  ⟨88, 11, 40, [⟨28, .tu, -1, [10, 13, 17]⟩]⟩,
  ⟨94, 12, 39, [⟨26, .tu, 1, [0, 4, 5, 6, 13]⟩]⟩,
  ⟨96, 12, 42, [⟨29, .tu, -1, [1, 4, 7, 8, 10, 13, 17]⟩]⟩,
  ⟨97, 12, 43, [⟨31, .tu, -2, [4, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨100, 13, 38, [⟨24, .tu, 1, [5]⟩]⟩,
  ⟨102, 13, 43, [⟨29, .tu, -1, [1, 7, 10, 14, 17]⟩]⟩,
  ⟨105, 14, 39, [⟨24, .tu, 1, [6]⟩]⟩,
  ⟨110, 14, 45, [⟨31, .tu, -1, [2, 5, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨112, 15, 44, [⟨28, .tu, 1, [5, 6, 7, 9, 10, 14, 17]⟩]⟩,
  ⟨115, 16, 41, [⟨24, .tu, 1, [7]⟩]⟩,
  ⟨116, 16, 43, [⟨26, .tu, -1, [0, 7, 14]⟩]⟩,
  ⟨119, 17, 42, [⟨24, .tu, 1, [8]⟩]⟩,
  ⟨122, 17, 46, [⟨31, .tu, -1, [2, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨123, 17, 47, [⟨38, .tu, 1, [5, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨124, 18, 44, [⟨25, .tu, 1, [8, 9, 14]⟩]⟩,
  ⟨128, 19, 45, [⟨26, .tu, -1, [0, 9, 15]⟩]⟩,
  ⟨129, 19, 46, [⟨29, .tu, 1, [1, 9, 10, 15, 18]⟩]⟩,
  ⟨130, 19, 47, [⟨36, .tu, -1, [4, 9, 12, 15, 16, 18, 19]⟩]⟩,
  ⟨131, 20, 45, [⟨25, .tu, 1, [15]⟩]⟩,
  ⟨132, 20, 46, [⟨28, .tu, -1, [10, 15, 18]⟩]⟩,
  ⟨133, 20, 47, [⟨35, .tu, 1, [12, 15, 16, 18, 19]⟩]⟩
]

/-- Specification list of the `37` sharp repaired mixed-sign commutator formulas for the errata in
§1.4 of `arXiv:2312.03439v1`. -/
@[expose] def section14MixedRepairedSpecs : List CommFormulaSpec := [
  ⟨30, 3, 28, [⟨25, .tu, 1, [10]⟩, ⟨30, .t2u, -1, [10, 11]⟩]⟩,
  ⟨32, 3, 29, [⟨26, .tu, 1, [0, 1, 10]⟩, ⟨32, .t2u, -1, [2, 3, 10, 11]⟩]⟩,
  ⟨34, 3, 41, [
    ⟨38, .tu, -1, [5, 7, 17]⟩,
    ⟨47, .t2u, 1, [7, 9, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨38, 4, 30, [⟨25, .tu, 1, [11]⟩, ⟨3, .tu2, 1, [10, 11]⟩]⟩,
  ⟨49, 5, 32, [⟨26, .tu, 1, [0, 1, 2, 3, 11]⟩, ⟨3, .tu2, 1, [2, 3, 10, 11]⟩]⟩,
  ⟨54, 6, 31, [⟨24, .tu, 1, [2]⟩, ⟨32, .t2u, -1, [2, 3]⟩]⟩,
  ⟨57, 6, 43, [
    ⟨36, .tu, 1, [4, 7, 10, 11, 13, 14, 17]⟩,
    ⟨47, .t2u, 1, [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨62, 7, 32, [⟨24, .tu, 1, [3]⟩, ⟨6, .tu2, 1, [2, 3]⟩]⟩,
  ⟨69, 8, 44, [
    ⟨35, .tu, -1, [2, 3, 7, 9, 10, 11, 13, 14, 17]⟩,
    ⟨47, .t2u, 1, [2, 3, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨73, 9, 35, [⟨28, .tu, 1, [10, 12, 16]⟩, ⟨40, .t2u, 1, [12, 13, 16, 17]⟩]⟩,
  ⟨74, 9, 36, [⟨29, .tu, 1, [1, 4, 10, 12, 16]⟩, ⟨42, .t2u, 1, [7, 8, 12, 13, 16, 17]⟩]⟩,
  ⟨76, 9, 38, [
    ⟨31, .tu, 1, [2, 5, 10, 11, 12, 13, 16]⟩,
    ⟨45, .t2u, 1, [7, 9, 12, 13, 14, 15, 16, 17]⟩]⟩,
  ⟨79, 10, 35, [⟨25, .tu, 1, [12]⟩, ⟨37, .t2u, -1, [12, 13]⟩]⟩,
  ⟨80, 10, 36, [⟨26, .tu, 1, [0, 4, 12]⟩, ⟨39, .t2u, -1, [5, 6, 12, 13]⟩]⟩,
  ⟨82, 10, 41, [
    ⟨31, .tu, 1, [2, 7, 10, 11, 12, 13, 17]⟩,
    ⟨46, .t2u, 1, [7, 9, 12, 13, 14, 15, 17, 18]⟩]⟩,
  ⟨86, 11, 37, [⟨25, .tu, 1, [13]⟩, ⟨10, .tu2, 1, [12, 13]⟩]⟩,
  ⟨88, 11, 40, [⟨28, .tu, -1, [10, 13, 17]⟩, ⟨9, .tu2, -1, [12, 13, 16, 17]⟩]⟩,
  ⟨94, 12, 39, [⟨26, .tu, 1, [0, 4, 5, 6, 13]⟩, ⟨10, .tu2, 1, [5, 6, 12, 13]⟩]⟩,
  ⟨96, 12, 42, [
    ⟨29, .tu, -1, [1, 4, 7, 8, 10, 13, 17]⟩,
    ⟨9, .tu2, -1, [7, 8, 12, 13, 16, 17]⟩]⟩,
  ⟨97, 12, 43, [⟨30, .tu, -2, [4, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨100, 13, 38, [⟨24, .tu, 1, [5]⟩, ⟨39, .t2u, -1, [5, 6]⟩]⟩,
  ⟨102, 13, 43, [⟨29, .tu, -1, [1, 7, 10, 14, 17]⟩, ⟨46, .t2u, 1, [7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨105, 14, 39, [⟨24, .tu, 1, [6]⟩, ⟨13, .tu2, 1, [5, 6]⟩]⟩,
  ⟨110, 14, 45, [
    ⟨31, .tu, -1, [2, 5, 7, 9, 10, 11, 14, 15, 17]⟩,
    ⟨9, .tu2, -1, [7, 9, 12, 13, 14, 15, 16, 17]⟩]⟩,
  ⟨112, 15, 44, [
    ⟨28, .tu, 1, [5, 6, 7, 9, 10, 14, 17]⟩,
    ⟨46, .t2u, 1, [5, 6, 7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨115, 16, 41, [⟨24, .tu, 1, [7]⟩, ⟨42, .t2u, -1, [7, 8]⟩]⟩,
  ⟨116, 16, 43, [⟨26, .tu, -1, [0, 7, 14]⟩, ⟨45, .t2u, -1, [7, 9, 14, 15]⟩]⟩,
  ⟨119, 17, 42, [⟨24, .tu, 1, [8]⟩, ⟨16, .tu2, 1, [7, 8]⟩]⟩,
  ⟨122, 17, 46, [
    ⟨31, .tu, -1, [2, 9, 10, 11, 14, 15, 18]⟩,
    ⟨10, .tu2, -1, [7, 9, 12, 13, 14, 15, 17, 18]⟩]⟩,
  ⟨123, 17, 47, [
    ⟨38, .tu, 1, [5, 9, 12, 13, 14, 15, 16, 18, 19]⟩,
    ⟨3, .tu2, -1, [7, 9, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨124, 18, 44, [⟨25, .tu, 1, [8, 9, 14]⟩, ⟨45, .t2u, -1, [8, 9, 14, 15]⟩]⟩,
  ⟨128, 19, 45, [⟨26, .tu, -1, [0, 9, 15]⟩, ⟨16, .tu2, 1, [7, 9, 14, 15]⟩]⟩,
  ⟨129, 19, 46, [⟨29, .tu, 1, [1, 9, 10, 15, 18]⟩, ⟨13, .tu2, -1, [7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨130, 19, 47, [
    ⟨36, .tu, -1, [4, 9, 12, 15, 16, 18, 19]⟩,
    ⟨6, .tu2, -1, [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨131, 20, 45, [⟨25, .tu, 1, [15]⟩, ⟨18, .tu2, 1, [8, 9, 14, 15]⟩]⟩,
  ⟨132, 20, 46, [⟨28, .tu, -1, [10, 15, 18]⟩, ⟨15, .tu2, -1, [5, 6, 7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨133, 20, 47, [
    ⟨35, .tu, 1, [12, 15, 16, 18, 19]⟩,
    ⟨8, .tu2, -1, [2, 3, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩
]

/-- Exact count (`99`) of verbatim-exact mixed-sign commutator formulas in §1.4. -/
theorem section14MixedExactSpecs_length : section14MixedExactSpecs.length = 99 := by rfl

/-- Exact count (`37`) of printed mixed-sign commutator errata in §1.4. -/
theorem section14MixedPrintedErrataSpecs_length :
    section14MixedPrintedErrataSpecs.length = 37 := by rfl

/-- Exact count (`37`) of repaired mixed-sign commutator formulas in §1.4. -/
theorem section14MixedRepairedSpecs_length :
    section14MixedRepairedSpecs.length = 37 := by rfl

private def commMonomialBeq : CommMonomial → CommMonomial → Bool
  | .tu, .tu => true
  | .t2u, .t2u => true
  | .tu2, .tu2 => true
  | _, _ => false

private theorem commMonomialBeq_eq_true_iff (a b : CommMonomial) :
    commMonomialBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [commMonomialBeq]

private def commFactorBeq (a b : CommFactorSpec) : Bool :=
  a.root == b.root && commMonomialBeq a.monomial b.monomial &&
    a.coeff == b.coeff && a.signs == b.signs

private theorem commFactorBeq_eq_true_iff (a b : CommFactorSpec) :
    commFactorBeq a b = true ↔ a = b := by
  rcases a with ⟨r₁, m₁, c₁, s₁⟩
  rcases b with ⟨r₂, m₂, c₂, s₂⟩
  simp [commFactorBeq, commMonomialBeq_eq_true_iff, CommFactorSpec.mk.injEq, and_assoc]

private theorem list_isEqv_commFactorBeq_eq_true_iff (l₁ l₂ : List CommFactorSpec) :
    List.isEqv l₁ l₂ commFactorBeq = true ↔ l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp
  | cons x xs ih =>
    cases l₂ with
    | nil => simp
    | cons y ys =>
      simp only [List.isEqv, Bool.and_eq_true, commFactorBeq_eq_true_iff, ih, List.cons.injEq]

private def checkExactMixedSpec (spec : CommFormulaSpec) : Bool :=
  (f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome &&
    List.isEqv spec.factors (expectedF4CommFactors true spec.sIdx spec.rIdx) commFactorBeq

private theorem f4_commutator_eq_evalCommRHS_of_checkExact {spec : CommFormulaSpec}
    (h : checkExactMixedSpec spec = true) (s : ExtraspecialSigns)
    {R : Type*} [CommRing R] (u t : R) :
    iteratedCommutator
      (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
      (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 =
      evalCommRHS s spec.factors u t := by
  simp only [checkExactMixedSpec, Bool.and_eq_true, list_isEqv_commFactorBeq_eq_true_iff] at h
  rw [h.2]
  exact f4_commutator_eq_evalCommRHS_expected true spec.sIdx spec.rIdx h.1 s (Or.inl rfl) u t

private theorem section14MixedExactSpecs_all_exact :
    section14MixedExactSpecs.all checkExactMixedSpec = true := by
  decide

private theorem section14MixedRepairedSpecs_all_exact :
    section14MixedRepairedSpecs.all checkExactMixedSpec = true := by
  decide

private theorem section14MixedPrintedErrataSpecs_all_disprovable :
    section14MixedPrintedErrataSpecs.all (isDisprovableF4CommSpec true) = true := by
  decide

/-- Universal verification of all `99` verbatim-exact mixed-sign commutator formulas of §1.4 over
every extraspecial sign choice `s : ExtraspecialSigns` and every commutative ring `R`. -/
theorem section14_mixed_exact_forall :
    ∀ spec ∈ section14MixedExactSpecs,
      ∀ (s : ExtraspecialSigns) {R : Type*} [CommRing R] (u t : R),
        iteratedCommutator
          (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 =
          evalCommRHS s spec.factors u t :=
  fun _ hmem s {R} [CommRing R] u t ↦
    f4_commutator_eq_evalCommRHS_of_checkExact
      (List.all_eq_true.mp section14MixedExactSpecs_all_exact _ hmem) s u t

/-- Universal verification of all `37` repaired mixed-sign commutator formulas of §1.4 over every
extraspecial sign choice `s : ExtraspecialSigns` and every commutative ring `R`. -/
theorem section14_mixed_repaired_forall :
    ∀ spec ∈ section14MixedRepairedSpecs,
      ∀ (s : ExtraspecialSigns) {R : Type*} [CommRing R] (u t : R),
        iteratedCommutator
          (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 =
          evalCommRHS s spec.factors u t :=
  fun _ hmem s {R} [CommRing R] u t ↦
    f4_commutator_eq_evalCommRHS_of_checkExact
      (List.all_eq_true.mp section14MixedRepairedSpecs_all_exact _ hmem) s u t

/-- Complex Chevalley-group disproofs in `F4.chevalleyGroup valid_F4 ℂ` for all `37` printed
mixed-sign errata of §1.4, uniform over every extraspecial sign choice `s : ExtraspecialSigns`. -/
theorem section14_mixed_printed_disproof_forall :
    ∀ spec ∈ section14MixedPrintedErrataSpecs, ∀ s : ExtraspecialSigns,
      ∃ u t : ℂ,
        iteratedCommutator
          (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 ≠
          evalCommRHS s spec.factors u t :=
  fun spec hmem s ↦
    exists_complex_ne_evalCommRHS_of_isDisprovable true spec
      (List.all_eq_true.mp section14MixedPrintedErrataSpecs_all_disprovable spec hmem)
      s (Or.inl rfl)

/-- Completeness of §1.4 mixed-sign commutator formulas: every pair `(s, -r)` with `0 ≺ s ≺ r` and
`s - r ∈ Φ` (`136` pairs) is covered by
`section14MixedExactSpecs ++ section14MixedRepairedSpecs`. -/
theorem section14_mixed_pair_completeness (sIdx rIdx : Fin 24) (hlt : sIdx < rIdx)
    (hsum : (f4AddRoot (f4LexEquiv (Fin.castAdd 24 sIdx))
      (f4LexEquiv (Fin.addNat rIdx 24))).isSome = true) :
    ∃ spec ∈ section14MixedExactSpecs ++ section14MixedRepairedSpecs,
      spec.sIdx = Fin.castAdd 24 sIdx ∧ spec.rIdx = Fin.addNat rIdx 24 := by
  have hdec : ∀ a b : Fin 24,
      (!decide (a < b) ||
        !(f4AddRoot (f4LexEquiv (Fin.castAdd 24 a)) (f4LexEquiv (Fin.addNat b 24))).isSome ||
        (section14MixedExactSpecs ++ section14MixedRepairedSpecs).any
          (fun spec ↦ spec.sIdx == Fin.castAdd 24 a && spec.rIdx == Fin.addNat b 24)) =
        true := by
    decide
  have h := hdec sIdx rIdx
  simp only [hlt, decide_true, Bool.not_true, hsum, Bool.false_or,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

end Papers.arxiv_2312_03439
