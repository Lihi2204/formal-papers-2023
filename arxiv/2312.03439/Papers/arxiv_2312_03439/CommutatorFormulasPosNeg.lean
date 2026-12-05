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
# Positive- and Negative-Root Commutator Formulas (§1.4) for Type $F_4$

This module formalizes all 68 positive-root commutator formulas (`(01)`–`(68)`) and all 68
negative-root commutator formulas (`(01)`–`(68)`) of §1.4 of Kolesnikov–Polovinkina
(`arXiv:2312.03439v1`), verifying the 64 exact positive and 63 exact negative formulas plus all 9
repaired formulas over every commutative ring `R` and extraspecial sign choice `s`, refuting the 8
root-valued printed errata in `F4.chevalleyGroup valid_F4 ℂ`, analyzing the non-root label in
negative `(20)`, and establishing completeness over all positive and negative $F_4$ root pairs, all
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».section14PosExactSpecs`, `section14PosPrintedErrataSpecs`,
  `section14PosRepairedSpecs`, `section14NegExactSpecs`, `section14NegPrintedErrataSpecs`,
  `section14NegRepairedSpecs`: computable descriptor lists for all positive and negative §1.4
  commutator formulas (with respective lengths verified by `section14PosExactSpecs_length`,
  `section14PosPrintedErrataSpecs_length`, `section14PosRepairedSpecs_length`,
  `section14NegExactSpecs_length`, `section14NegPrintedErrataSpecs_length`,
  `section14NegRepairedSpecs_length`).
* `Papers.«arxiv-2312.03439».section14_pos_exact_forall`, `section14_pos_repaired_forall`,
  `section14_neg_exact_forall`, `section14_neg_repaired_forall`: uniform commutator identities
  across every `[CommRing R]` and `s : ExtraspecialSigns` for all 68 positive and 68 negative
  repaired formulas.
* `Papers.«arxiv-2312.03439».section14_pos_printed_disproof_forall` and
  `section14_neg_printed_disproof_forall`: complex Chevalley-group refutations in
  `F4.chevalleyGroup valid_F4 ℂ` for the 4 positive (`31, 39, 48, 59`) and 4 root-valued negative
  (`03, 31, 48, 59`) printed errata.
* `Papers.«arxiv-2312.03439».section14_neg20_printedVector_notMem_f4EuclideanRoots`,
  `section14_neg20_printedTuple_notMem_f4SimpleCoeff`, `section14_neg20_repaired`,
  `section14_neg20_oneFactor_ne`: non-root counterexample for the printed label $b - 2c - 2d$ in
  negative `(20)`, repaired two-factor identity for $[x_{-c-d}(u), x_{-b}(t)]$, and complex
  inequality against the truncated one-factor product.
* `Papers.«arxiv-2312.03439».section14_pos_pair_completeness` and
  `section14_neg_pair_completeness`: coverage of every $0 \prec s \prec r$ (`68` positive) and
  $(-s, -r)$ (`68` negative) root pair with $r + s \in F_4$.

## Source correspondence

* §1.4, List of Formulas (`main.tex` lines 2319–3305 of `arXiv:2312.03439v1`): positive-root
  formulas `(01)`–`(68)` (lines 2319–2792) and negative-root formulas `(01)`–`(68)`
  (lines 2795–3305).

## Formalization Notes

* Positive `(51)` (`main.tex:2656`, formula for $[x_{b+2c+d}(u), x_a(t)]$) misprints the equation
  tag `\eqno{(43)}` in place of `\eqno{(51)}`; the mathematical formula is exact (`id = 51` in
  `section14PosExactSpecs`).
* Positive `(31)` (`main.tex:2521`), `(48)` (`main.tex:2632`), and `(59)` (`main.tex:2714`) omit
  the second $t^2 u$-factor
  $x_{2a+3b+4c+2d}(-\epsilon_{80}\delta_{3456}\gamma_{123}\alpha_1 t^2 u)$,
  $x_{2a+3b+4c+2d}(-\epsilon_{80}\delta_{123456}\gamma_{123}\alpha_1 t^2 u)$, and
  $x_{2a+3b+4c+2d}(-\epsilon_{3480}\delta_{123456}\gamma_{123}\alpha_1 t^2 u)$, respectively.
* Positive `(39)` (`main.tex:2570`) misprints the second equality's root subscript as $x_{a+b}$
  instead of $x_{a+3b+4c+2d}$.
* Negative `(03)` (`main.tex:2813`) misprints the second factor's monomial as $t u$ instead of
  $t u^2$ in $x_{-b-2c-2d}(-\epsilon_{34} t u^2)$.
* Negative `(20)` (`main.tex:2931`) misprints the second factor's root subscript as the non-root
  vector $b - 2c - 2d$ (squared Euclidean norm $10$) instead of $-b - 2c - 2d$.
* Negative `(31)` (`main.tex:3010`), `(48)` (`main.tex:3136`), and `(59)` (`main.tex:3227`) omit
  the second $t^2 u$-factor $x_{-2a-3b-4c-2d}(\cdots)$ with the same sign products as their
  positive counterparts.
-/

public section

namespace Papers.arxiv_2312_03439

open scoped RealInnerProductSpace

/-! ### 1. Descriptor Tables for §1.4 Positive- and Negative-Root Formulas -/

/-- Exact positive-root commutator formulas (`64` entries) of §1.4 (`main.tex` lines 2319–2792,
excluding the `4` errata `(31)`, `(39)`, `(48)`, `(59)`). -/
@[expose] def section14PosExactSpecs : List CommFormulaSpec := [
  ⟨1, 0, 1, [⟨2, .tu, 1, [0]⟩]⟩,
  ⟨2, 0, 4, [⟨5, .tu, 1, [1]⟩]⟩,
  ⟨3, 0, 6, [⟨7, .tu, 1, [2]⟩, ⟨8, .tu2, -1, [2, 3]⟩]⟩,
  ⟨4, 0, 7, [⟨8, .tu, 2, [3]⟩]⟩,
  ⟨5, 0, 11, [⟨12, .tu, 1, [4]⟩]⟩,
  ⟨6, 0, 13, [⟨14, .tu, 1, [5]⟩, ⟨15, .tu2, -1, [5, 6]⟩]⟩,
  ⟨7, 0, 14, [⟨15, .tu, 2, [6]⟩]⟩,
  ⟨8, 0, 16, [⟨17, .tu, 1, [7]⟩, ⟨18, .tu2, -1, [7, 8]⟩]⟩,
  ⟨9, 0, 17, [⟨18, .tu, 2, [8]⟩]⟩,
  ⟨10, 0, 19, [⟨20, .tu, 1, [9]⟩]⟩,
  ⟨11, 1, 3, [⟨4, .tu, 1, [10]⟩, ⟨6, .tu2, -1, [10, 11]⟩]⟩,
  ⟨12, 1, 4, [⟨6, .tu, 2, [11]⟩]⟩,
  ⟨13, 1, 5, [⟨7, .tu, 1, [1, 2, 11]⟩]⟩,
  ⟨14, 1, 10, [⟨11, .tu, 1, [12]⟩, ⟨13, .tu2, -1, [12, 13]⟩]⟩,
  ⟨15, 1, 11, [⟨13, .tu, 2, [13]⟩]⟩,
  ⟨16, 1, 12, [⟨14, .tu, 1, [4, 5, 13]⟩]⟩,
  ⟨17, 1, 17, [⟨19, .tu, 1, [14]⟩]⟩,
  ⟨18, 1, 18, [⟨20, .tu, 1, [8, 9, 14]⟩, ⟨21, .tu2, -1, [8, 9, 14, 15]⟩]⟩,
  ⟨19, 1, 20, [⟨21, .tu, 2, [15]⟩]⟩,
  ⟨20, 2, 3, [⟨5, .tu, 1, [0, 1, 10]⟩, ⟨8, .tu2, -1, [2, 3, 10, 11]⟩]⟩,
  ⟨21, 2, 5, [⟨8, .tu, 2, [0, 1, 2, 3, 11]⟩]⟩,
  ⟨22, 2, 4, [⟨7, .tu, 1, [0, 2, 11]⟩]⟩,
  ⟨23, 2, 10, [⟨12, .tu, 1, [0, 4, 12]⟩, ⟨15, .tu2, -1, [5, 6, 12, 13]⟩]⟩,
  ⟨24, 2, 12, [⟨15, .tu, 2, [0, 4, 5, 6, 13]⟩]⟩,
  ⟨25, 2, 11, [⟨14, .tu, 1, [0, 5, 13]⟩]⟩,
  ⟨26, 2, 16, [⟨19, .tu, -1, [0, 7, 14]⟩, ⟨21, .tu2, -1, [7, 9, 14, 15]⟩]⟩,
  ⟨27, 2, 19, [⟨21, .tu, -2, [0, 9, 15]⟩]⟩,
  ⟨28, 2, 17, [⟨20, .tu, -1, [0, 9, 14]⟩]⟩,
  ⟨29, 3, 9, [⟨10, .tu, 1, [16]⟩]⟩,
  ⟨30, 3, 13, [⟨16, .tu, 1, [17]⟩]⟩,
  ⟨32, 3, 15, [⟨18, .tu, 1, [5, 6, 7, 8, 17]⟩]⟩,
  ⟨33, 3, 21, [⟨22, .tu, 1, [18]⟩]⟩,
  ⟨34, 4, 9, [⟨11, .tu, 1, [10, 12, 16]⟩, ⟨16, .tu2, 1, [12, 13, 16, 17]⟩]⟩,
  ⟨35, 4, 11, [⟨16, .tu, -2, [10, 13, 17]⟩]⟩,
  ⟨36, 4, 12, [⟨17, .tu, -1, [4, 7, 10, 13, 17]⟩]⟩,
  ⟨37, 4, 14, [⟨19, .tu, 1, [5, 7, 10, 14, 17]⟩]⟩,
  ⟨38, 4, 15, [
    ⟨20, .tu, 1, [5, 6, 7, 9, 10, 14, 17]⟩,
    ⟨22, .tu2, 1, [5, 6, 7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨40, 5, 9, [⟨12, .tu, 1, [1, 4, 10, 12, 16]⟩, ⟨18, .tu2, 1, [7, 8, 12, 13, 16, 17]⟩]⟩,
  ⟨41, 5, 12, [⟨18, .tu, -2, [1, 4, 7, 8, 10, 13, 17]⟩]⟩,
  ⟨42, 5, 11, [⟨17, .tu, -1, [1, 7, 10, 13, 17]⟩]⟩,
  ⟨43, 5, 13, [⟨19, .tu, -1, [1, 7, 10, 14, 17]⟩, ⟨22, .tu2, 1, [7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨44, 5, 19, [⟨22, .tu, 2, [1, 9, 10, 15, 18]⟩]⟩,
  ⟨45, 5, 14, [⟨20, .tu, -1, [1, 5, 7, 9, 10, 14, 17]⟩]⟩,
  ⟨46, 6, 9, [⟨13, .tu, 1, [10, 11, 12, 13, 16]⟩]⟩,
  ⟨47, 6, 10, [⟨16, .tu, 1, [10, 11, 12, 13, 17]⟩]⟩,
  ⟨49, 6, 15, [⟨21, .tu, 1, [5, 6, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨50, 6, 18, [⟨22, .tu, 1, [8, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨51, 7, 9, [
    ⟨14, .tu, 1, [2, 5, 10, 11, 12, 13, 16]⟩,
    ⟨21, .tu2, 1, [7, 9, 12, 13, 14, 15, 16, 17]⟩]⟩,
  ⟨52, 7, 14, [⟨21, .tu, -2, [2, 5, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨53, 7, 10, [
    ⟨17, .tu, 1, [2, 7, 10, 11, 12, 13, 17]⟩,
    ⟨22, .tu2, 1, [7, 9, 12, 13, 14, 15, 17, 18]⟩]⟩,
  ⟨54, 7, 17, [⟨22, .tu, -2, [2, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨55, 7, 11, [⟨19, .tu, 1, [2, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨56, 7, 12, [⟨20, .tu, -1, [2, 4, 7, 9, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨57, 8, 9, [⟨15, .tu, 1, [2, 3, 5, 6, 10, 11, 12, 13, 16]⟩]⟩,
  ⟨58, 8, 10, [⟨18, .tu, 1, [2, 3, 7, 8, 10, 11, 12, 13, 17]⟩]⟩,
  ⟨60, 8, 13, [⟨21, .tu, 1, [2, 3, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨61, 8, 16, [⟨22, .tu, 1, [2, 3, 7, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨62, 9, 22, [⟨23, .tu, 1, [19]⟩]⟩,
  ⟨63, 10, 21, [⟨23, .tu, -1, [16, 18, 19]⟩]⟩,
  ⟨64, 11, 20, [⟨23, .tu, 2, [12, 15, 16, 18, 19]⟩]⟩,
  ⟨65, 12, 19, [⟨23, .tu, -2, [4, 9, 12, 15, 16, 18, 19]⟩]⟩,
  ⟨66, 13, 18, [⟨23, .tu, -1, [8, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨67, 14, 17, [⟨23, .tu, 2, [5, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨68, 15, 16, [⟨23, .tu, -1, [5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩
]

/-- Printed positive-root errata (`4` entries: `(31)`, `(39)`, `(48)`, `(59)`) in §1.4. -/
@[expose] def section14PosPrintedErrataSpecs : List CommFormulaSpec := [
  ⟨31, 3, 14, [⟨17, .tu, 1, [5, 7, 17]⟩]⟩,
  ⟨39, 4, 20, [⟨10, .tu, -2, [10, 15, 18]⟩]⟩,
  ⟨48, 6, 12, [⟨19, .tu, -1, [4, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨59, 8, 11, [⟨20, .tu, 1, [2, 3, 7, 9, 10, 11, 13, 14, 17]⟩]⟩
]

/-- Repaired positive-root formulas (`4` entries: `(31)`, `(39)`, `(48)`, `(59)`) of §1.4. -/
@[expose] def section14PosRepairedSpecs : List CommFormulaSpec := [
  ⟨31, 3, 14, [
    ⟨17, .tu, 1, [5, 7, 17]⟩,
    ⟨23, .t2u, -1, [7, 9, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨39, 4, 20, [⟨22, .tu, -2, [10, 15, 18]⟩]⟩,
  ⟨48, 6, 12, [
    ⟨19, .tu, -1, [4, 7, 10, 11, 13, 14, 17]⟩,
    ⟨23, .t2u, -1, [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨59, 8, 11, [
    ⟨20, .tu, 1, [2, 3, 7, 9, 10, 11, 13, 14, 17]⟩,
    ⟨23, .t2u, -1, [2, 3, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩
]

/-- Exact negative-root commutator formulas (`63` entries) of §1.4 (`main.tex` lines 2795–3305,
excluding the `5` errata `(03)`, `(20)`, `(31)`, `(48)`, `(59)`). -/
@[expose] def section14NegExactSpecs : List CommFormulaSpec := [
  ⟨1, 24, 25, [⟨26, .tu, -1, [0]⟩]⟩,
  ⟨2, 24, 28, [⟨29, .tu, -1, [1]⟩]⟩,
  ⟨4, 24, 31, [⟨32, .tu, -2, [3]⟩]⟩,
  ⟨5, 24, 35, [⟨36, .tu, -1, [4]⟩]⟩,
  ⟨6, 24, 37, [⟨38, .tu, -1, [5]⟩, ⟨39, .tu2, -1, [5, 6]⟩]⟩,
  ⟨7, 24, 38, [⟨39, .tu, -2, [6]⟩]⟩,
  ⟨8, 24, 40, [⟨41, .tu, -1, [7]⟩, ⟨42, .tu2, -1, [7, 8]⟩]⟩,
  ⟨9, 24, 41, [⟨42, .tu, -2, [8]⟩]⟩,
  ⟨10, 24, 43, [⟨44, .tu, -1, [9]⟩]⟩,
  ⟨11, 25, 27, [⟨28, .tu, -1, [10]⟩, ⟨30, .tu2, -1, [10, 11]⟩]⟩,
  ⟨12, 25, 28, [⟨30, .tu, -2, [11]⟩]⟩,
  ⟨13, 25, 29, [⟨31, .tu, -1, [1, 2, 11]⟩]⟩,
  ⟨14, 25, 34, [⟨35, .tu, -1, [12]⟩, ⟨37, .tu2, -1, [12, 13]⟩]⟩,
  ⟨15, 25, 35, [⟨37, .tu, -2, [13]⟩]⟩,
  ⟨16, 25, 36, [⟨38, .tu, -1, [4, 5, 13]⟩]⟩,
  ⟨17, 25, 41, [⟨43, .tu, -1, [14]⟩]⟩,
  ⟨18, 25, 42, [⟨44, .tu, -1, [8, 9, 14]⟩, ⟨45, .tu2, -1, [8, 9, 14, 15]⟩]⟩,
  ⟨19, 25, 44, [⟨45, .tu, -2, [15]⟩]⟩,
  ⟨21, 26, 29, [⟨32, .tu, -2, [0, 1, 2, 3, 11]⟩]⟩,
  ⟨22, 26, 28, [⟨31, .tu, -1, [0, 2, 11]⟩]⟩,
  ⟨23, 26, 34, [⟨36, .tu, -1, [0, 4, 12]⟩, ⟨39, .tu2, -1, [5, 6, 12, 13]⟩]⟩,
  ⟨24, 26, 36, [⟨39, .tu, -2, [0, 4, 5, 6, 13]⟩]⟩,
  ⟨25, 26, 35, [⟨38, .tu, -1, [0, 5, 13]⟩]⟩,
  ⟨26, 26, 40, [⟨43, .tu, 1, [0, 7, 14]⟩, ⟨45, .tu2, -1, [7, 9, 14, 15]⟩]⟩,
  ⟨27, 26, 43, [⟨45, .tu, 2, [0, 9, 15]⟩]⟩,
  ⟨28, 26, 41, [⟨44, .tu, 1, [0, 9, 14]⟩]⟩,
  ⟨29, 27, 33, [⟨34, .tu, -1, [16]⟩]⟩,
  ⟨30, 27, 37, [⟨40, .tu, -1, [17]⟩]⟩,
  ⟨32, 27, 39, [⟨42, .tu, -1, [5, 6, 7, 8, 17]⟩]⟩,
  ⟨33, 27, 45, [⟨46, .tu, -1, [18]⟩]⟩,
  ⟨34, 28, 33, [⟨35, .tu, -1, [10, 12, 16]⟩, ⟨40, .tu2, 1, [12, 13, 16, 17]⟩]⟩,
  ⟨35, 28, 35, [⟨40, .tu, 2, [10, 13, 17]⟩]⟩,
  ⟨36, 28, 36, [⟨41, .tu, 1, [4, 7, 10, 13, 17]⟩]⟩,
  ⟨37, 28, 38, [⟨43, .tu, -1, [5, 7, 10, 14, 17]⟩]⟩,
  ⟨38, 28, 39, [
    ⟨44, .tu, -1, [5, 6, 7, 9, 10, 14, 17]⟩,
    ⟨46, .tu2, 1, [5, 6, 7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨39, 28, 44, [⟨46, .tu, 2, [10, 15, 18]⟩]⟩,
  ⟨40, 29, 33, [⟨36, .tu, -1, [1, 4, 10, 12, 16]⟩, ⟨42, .tu2, 1, [7, 8, 12, 13, 16, 17]⟩]⟩,
  ⟨41, 29, 36, [⟨42, .tu, 2, [1, 4, 7, 8, 10, 13, 17]⟩]⟩,
  ⟨42, 29, 35, [⟨41, .tu, 1, [1, 7, 10, 13, 17]⟩]⟩,
  ⟨43, 29, 37, [⟨43, .tu, 1, [1, 7, 10, 14, 17]⟩, ⟨46, .tu2, 1, [7, 9, 14, 15, 17, 18]⟩]⟩,
  ⟨44, 29, 43, [⟨46, .tu, -2, [1, 9, 10, 15, 18]⟩]⟩,
  ⟨45, 29, 38, [⟨44, .tu, 1, [1, 5, 7, 9, 10, 14, 17]⟩]⟩,
  ⟨46, 30, 33, [⟨37, .tu, -1, [10, 11, 12, 13, 16]⟩]⟩,
  ⟨47, 30, 34, [⟨40, .tu, -1, [10, 11, 12, 13, 17]⟩]⟩,
  ⟨49, 30, 39, [⟨45, .tu, -1, [5, 6, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨50, 30, 42, [⟨46, .tu, -1, [8, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨51, 31, 33, [
    ⟨38, .tu, -1, [2, 5, 10, 11, 12, 13, 16]⟩,
    ⟨45, .tu2, 1, [7, 9, 12, 13, 14, 15, 16, 17]⟩]⟩,
  ⟨52, 31, 38, [⟨45, .tu, 2, [2, 5, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨53, 31, 34, [
    ⟨41, .tu, -1, [2, 7, 10, 11, 12, 13, 17]⟩,
    ⟨46, .tu2, 1, [7, 9, 12, 13, 14, 15, 17, 18]⟩]⟩,
  ⟨54, 31, 41, [⟨46, .tu, 2, [2, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨55, 31, 35, [⟨43, .tu, -1, [2, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨56, 31, 36, [⟨44, .tu, 1, [2, 4, 7, 9, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨57, 32, 33, [⟨39, .tu, -1, [2, 3, 5, 6, 10, 11, 12, 13, 16]⟩]⟩,
  ⟨58, 32, 34, [⟨42, .tu, -1, [2, 3, 7, 8, 10, 11, 12, 13, 17]⟩]⟩,
  ⟨60, 32, 37, [⟨45, .tu, -1, [2, 3, 7, 9, 10, 11, 14, 15, 17]⟩]⟩,
  ⟨61, 32, 40, [⟨46, .tu, -1, [2, 3, 7, 9, 10, 11, 14, 15, 18]⟩]⟩,
  ⟨62, 33, 46, [⟨47, .tu, -1, [19]⟩]⟩,
  ⟨63, 34, 45, [⟨47, .tu, 1, [16, 18, 19]⟩]⟩,
  ⟨64, 35, 44, [⟨47, .tu, -2, [12, 15, 16, 18, 19]⟩]⟩,
  ⟨65, 36, 43, [⟨47, .tu, 2, [4, 9, 12, 15, 16, 18, 19]⟩]⟩,
  ⟨66, 37, 42, [⟨47, .tu, 1, [8, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨67, 38, 41, [⟨47, .tu, -2, [5, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩,
  ⟨68, 39, 40, [⟨47, .tu, 1, [5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19]⟩]⟩
]

/-- Printed root-valued negative-root errata (`4` entries: `(03)`, `(31)`, `(48)`, `(59)`) in
§1.4 (excluding `(20)`, whose second factor prints a non-root label). -/
@[expose] def section14NegPrintedErrataSpecs : List CommFormulaSpec := [
  ⟨3, 24, 30, [⟨31, .tu, -1, [2]⟩, ⟨32, .tu, -1, [2, 3]⟩]⟩,
  ⟨31, 27, 38, [⟨41, .tu, -1, [5, 7, 17]⟩]⟩,
  ⟨48, 30, 36, [⟨43, .tu, 1, [4, 7, 10, 11, 13, 14, 17]⟩]⟩,
  ⟨59, 32, 35, [⟨44, .tu, -1, [2, 3, 7, 9, 10, 11, 13, 14, 17]⟩]⟩
]

/-- Repaired negative-root formulas (`5` entries: `(03)`, `(20)`, `(31)`, `(48)`, `(59)`) of
§1.4. -/
@[expose] def section14NegRepairedSpecs : List CommFormulaSpec := [
  ⟨3, 24, 30, [⟨31, .tu, -1, [2]⟩, ⟨32, .tu2, -1, [2, 3]⟩]⟩,
  ⟨20, 26, 27, [⟨29, .tu, -1, [0, 1, 10]⟩, ⟨32, .tu2, -1, [2, 3, 10, 11]⟩]⟩,
  ⟨31, 27, 38, [
    ⟨41, .tu, -1, [5, 7, 17]⟩,
    ⟨47, .t2u, -1, [7, 9, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨48, 30, 36, [
    ⟨43, .tu, 1, [4, 7, 10, 11, 13, 14, 17]⟩,
    ⟨47, .t2u, -1, [7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩,
  ⟨59, 32, 35, [
    ⟨44, .tu, -1, [2, 3, 7, 9, 10, 11, 13, 14, 17]⟩,
    ⟨47, .t2u, -1, [2, 3, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩]⟩
]

/-- `section14PosExactSpecs` has `64` entries. -/
theorem section14PosExactSpecs_length : section14PosExactSpecs.length = 64 := by decide

/-- `section14PosPrintedErrataSpecs` has `4` entries. -/
theorem section14PosPrintedErrataSpecs_length :
    section14PosPrintedErrataSpecs.length = 4 := by decide

/-- `section14PosRepairedSpecs` has `4` entries. -/
theorem section14PosRepairedSpecs_length : section14PosRepairedSpecs.length = 4 := by decide

/-- `section14NegExactSpecs` has `63` entries. -/
theorem section14NegExactSpecs_length : section14NegExactSpecs.length = 63 := by decide

/-- `section14NegPrintedErrataSpecs` has `4` entries. -/
theorem section14NegPrintedErrataSpecs_length :
    section14NegPrintedErrataSpecs.length = 4 := by decide

/-- `section14NegRepairedSpecs` has `5` entries. -/
theorem section14NegRepairedSpecs_length : section14NegRepairedSpecs.length = 5 := by decide

/-! ### 2. Exact and Repaired Commutator Identities over Commutative Rings -/

private def eqCommMonomial (a b : CommMonomial) : Bool :=
  match a, b with
  | .tu, .tu => true
  | .t2u, .t2u => true
  | .tu2, .tu2 => true
  | _, _ => false

private theorem eqCommMonomial_eq_beq (a b : CommMonomial) :
    eqCommMonomial a b = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  cases a <;> cases b <;> simp [eqCommMonomial]

private def eqCommFactorSpec (a b : CommFactorSpec) : Bool :=
  a.root == b.root && eqCommMonomial a.monomial b.monomial &&
    a.coeff == b.coeff && a.signs == b.signs

private theorem eqCommFactorSpec_eq_beq (a b : CommFactorSpec) :
    eqCommFactorSpec a b = (a == b) := by
  cases a; cases b
  rw [Bool.eq_iff_iff, beq_iff_eq]
  simp only [eqCommFactorSpec, Bool.and_eq_true, beq_iff_eq, eqCommMonomial_eq_beq,
    CommFactorSpec.mk.injEq, and_assoc]

private def listEqCommFactorSpec : List CommFactorSpec → List CommFactorSpec → Bool
  | [], [] => true
  | x :: xs, y :: ys => eqCommFactorSpec x y && listEqCommFactorSpec xs ys
  | _, _ => false

private theorem listEqCommFactorSpec_eq_beq (l₁ l₂ : List CommFactorSpec) :
    listEqCommFactorSpec l₁ l₂ = (l₁ == l₂) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [listEqCommFactorSpec]
  | cons x xs ih =>
    cases l₂ with
    | nil => simp [listEqCommFactorSpec]
    | cons y ys =>
      simp [listEqCommFactorSpec, eqCommFactorSpec_eq_beq, ih]

private def isExactSpecBool (symbolic : Bool) (spec : CommFormulaSpec) : Bool :=
  (f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome &&
    listEqCommFactorSpec spec.factors (expectedF4CommFactors symbolic spec.sIdx spec.rIdx)

private theorem isExactSpecBool_eq (symbolic : Bool) (spec : CommFormulaSpec) :
    isExactSpecBool symbolic spec = isExactF4CommFormulaSpec symbolic spec :=
  congr_arg ((f4AddRoot (f4LexEquiv spec.sIdx) (f4LexEquiv spec.rIdx)).isSome && ·)
    (listEqCommFactorSpec_eq_beq spec.factors (expectedF4CommFactors symbolic spec.sIdx spec.rIdx))

private theorem section14PosExactSpecs_exact_bool :
    section14PosExactSpecs.all (isExactSpecBool true) = true := by decide

private theorem section14PosExactSpecs_exact :
    section14PosExactSpecs.all (isExactF4CommFormulaSpec true) = true := by
  simpa [isExactSpecBool_eq] using section14PosExactSpecs_exact_bool

private theorem section14PosRepairedSpecs_exact_bool :
    section14PosRepairedSpecs.all (isExactSpecBool true) = true := by decide

private theorem section14PosRepairedSpecs_exact :
    section14PosRepairedSpecs.all (isExactF4CommFormulaSpec true) = true := by
  simpa [isExactSpecBool_eq] using section14PosRepairedSpecs_exact_bool

private theorem section14NegExactSpecs_exact_bool :
    section14NegExactSpecs.all (isExactSpecBool true) = true := by decide

private theorem section14NegExactSpecs_exact :
    section14NegExactSpecs.all (isExactF4CommFormulaSpec true) = true := by
  simpa [isExactSpecBool_eq] using section14NegExactSpecs_exact_bool

private theorem section14NegRepairedSpecs_exact_bool :
    section14NegRepairedSpecs.all (isExactSpecBool true) = true := by decide

private theorem section14NegRepairedSpecs_exact :
    section14NegRepairedSpecs.all (isExactF4CommFormulaSpec true) = true := by
  simpa [isExactSpecBool_eq] using section14NegRepairedSpecs_exact_bool

/-- All `64` exact positive-root commutator formulas in §1.4 hold over every commutative ring `R`
and every extraspecial sign choice `s : ExtraspecialSigns`. -/
theorem section14_pos_exact_forall :
    ∀ spec ∈ section14PosExactSpecs, ∀ (s : ExtraspecialSigns) {R : Type*} [CommRing R] (u t : R),
      iteratedCommutator
        (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
        (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 =
        evalCommRHS s spec.factors u t :=
  fun spec hspec s _ _ u t ↦
    f4_commutator_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section14PosExactSpecs_exact spec hspec) s u t

/-- All `4` repaired positive-root commutator formulas (`(31)`, `(39)`, `(48)`, `(59)`) in §1.4
hold over every commutative ring `R` and every `s : ExtraspecialSigns`. -/
theorem section14_pos_repaired_forall :
    ∀ spec ∈ section14PosRepairedSpecs, ∀ (s : ExtraspecialSigns) {R : Type*} [CommRing R]
      (u t : R),
      iteratedCommutator
        (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
        (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 =
        evalCommRHS s spec.factors u t :=
  fun spec hspec s _ _ u t ↦
    f4_commutator_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section14PosRepairedSpecs_exact spec hspec) s u t

/-- All `63` exact negative-root commutator formulas in §1.4 hold over every commutative ring `R`
and every extraspecial sign choice `s : ExtraspecialSigns`. -/
theorem section14_neg_exact_forall :
    ∀ spec ∈ section14NegExactSpecs, ∀ (s : ExtraspecialSigns) {R : Type*} [CommRing R] (u t : R),
      iteratedCommutator
        (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
        (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 =
        evalCommRHS s spec.factors u t :=
  fun spec hspec s _ _ u t ↦
    f4_commutator_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section14NegExactSpecs_exact spec hspec) s u t

/-- All `5` repaired negative-root commutator formulas (`(03)`, `(20)`, `(31)`, `(48)`, `(59)`) in
§1.4 hold over every commutative ring `R` and every `s : ExtraspecialSigns`. -/
theorem section14_neg_repaired_forall :
    ∀ spec ∈ section14NegRepairedSpecs, ∀ (s : ExtraspecialSigns) {R : Type*} [CommRing R]
      (u t : R),
      iteratedCommutator
        (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
        (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 =
        evalCommRHS s spec.factors u t :=
  fun spec hspec s _ _ u t ↦
    f4_commutator_eq_evalCommRHS_of_isExact spec
      (List.all_eq_true.mp section14NegRepairedSpecs_exact spec hspec) s u t

/-! ### 3. Printed Errata Disproofs and Negative `(20)` Non-Root Analysis -/

private theorem section14PosPrintedErrataSpecs_disprovable :
    section14PosPrintedErrataSpecs.all (isDisprovableF4CommSpec true) = true := by decide

private theorem section14Neg03_disprovable :
    isDisprovableF4CommSpec true
      ⟨3, 24, 30, [⟨31, .tu, -1, [2]⟩, ⟨32, .tu, -1, [2, 3]⟩]⟩ = true := by
  have heq : ((⟨31, .tu, -1, [2]⟩ : CommFactorSpec) == ⟨31, .tu, -1, [2]⟩) = true :=
    beq_self_eq_true _
  exact (congrArg
    (fun b ↦ (b && ((32 : Fin 48) != 32)) ||
      (b && ((32 : Fin 48) == 32) && (([2, 3] : List (Fin 20)) == [2, 3]) &&
        ((-1 : ℤ) * 4 != (-1 : ℤ) * 2))) heq).trans (by decide)

private theorem section14NegPrintedErrataSpecs_disprovable :
    section14NegPrintedErrataSpecs.all (isDisprovableF4CommSpec true) = true := by
  rw [show section14NegPrintedErrataSpecs.all (isDisprovableF4CommSpec true) =
    (isDisprovableF4CommSpec true
      ⟨3, 24, 30, [⟨31, .tu, -1, [2]⟩, ⟨32, .tu, -1, [2, 3]⟩]⟩ &&
      [⟨31, 27, 38, [⟨41, .tu, -1, [5, 7, 17]⟩]⟩,
       ⟨48, 30, 36, [⟨43, .tu, 1, [4, 7, 10, 11, 13, 14, 17]⟩]⟩,
       ⟨59, 32, 35, [⟨44, .tu, -1, [2, 3, 7, 9, 10, 11, 13, 14, 17]⟩]⟩].all
        (isDisprovableF4CommSpec true)) from rfl,
    section14Neg03_disprovable]
  decide

/-- All `4` printed positive-root errata (`(31)`, `(39)`, `(48)`, `(59)`) fail in
`F4.chevalleyGroup valid_F4 ℂ` for every extraspecial sign choice `s : ExtraspecialSigns`. -/
theorem section14_pos_printed_disproof_forall :
    ∀ spec ∈ section14PosPrintedErrataSpecs, ∀ (s : ExtraspecialSigns),
      ∃ u t : ℂ,
        iteratedCommutator
          (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 ≠
          evalCommRHS s spec.factors u t :=
  fun spec hspec s ↦
    exists_complex_ne_evalCommRHS_of_isDisprovable true spec
      (List.all_eq_true.mp section14PosPrintedErrataSpecs_disprovable spec hspec) s (Or.inl rfl)

/-- All `4` root-valued printed negative-root errata (`(03)`, `(31)`, `(48)`, `(59)`) fail in
`F4.chevalleyGroup valid_F4 ℂ` for every extraspecial sign choice `s : ExtraspecialSigns`. -/
theorem section14_neg_printed_disproof_forall :
    ∀ spec ∈ section14NegPrintedErrataSpecs, ∀ (s : ExtraspecialSigns),
      ∃ u t : ℂ,
        iteratedCommutator
          (f4SignedRootSubgroup s (f4LexEquiv spec.sIdx) u)
          (f4SignedRootSubgroup s (f4LexEquiv spec.rIdx) t) 1 ≠
          evalCommRHS s spec.factors u t :=
  fun spec hspec s ↦
    exists_complex_ne_evalCommRHS_of_isDisprovable true spec
      (List.all_eq_true.mp section14NegPrintedErrataSpecs_disprovable spec hspec) s (Or.inl rfl)

/-- Counterexample for the printed second root label in negative `(20)` (`main.tex` line 2931):
the vector $b - 2c - 2d$ has squared Euclidean norm `10` and is not a root in
`f4EuclideanRoots`. -/
theorem section14_neg20_printedVector_notMem_f4EuclideanRoots :
    f4FundB - (2 : ℝ) • f4FundC - (2 : ℝ) • f4FundD ∉ f4EuclideanRoots := by
  set v : EuclideanSpace ℝ (Fin 4) := f4FundB - (2 : ℝ) • f4FundC - (2 : ℝ) • f4FundD
  have hnorm : ⟪v, v⟫ = 10 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v, f4FundB_def, f4FundC_def, f4FundD_def]
    norm_num
  intro hv
  rcases inner_self_eq_one_or_two_of_mem_f4EuclideanRoots hv with h1 | h2 <;> linarith

/-- No root index `α : Fin 48` of `f4SimplyConnectedRootDatum` has simple-root quadruple
`![0, 1, -2, -2]` ($b - 2c - 2d$). -/
theorem section14_neg20_printedTuple_notMem_f4SimpleCoeff :
    ∀ α : Fin 48, f4SimpleCoeff α ≠ ![0, 1, -2, -2] := by
  intro α h
  have hv : f4TauCetiEuclideanRoot α = f4FundB - (2 : ℝ) • f4FundC - (2 : ℝ) • f4FundD := by
    have hcoord (i : Fin 4) : f4Quadruple (f4FundVec i) = Pi.single i 1 := by
      rw [← f4FundBasis_apply i, f4Quadruple_def, f4FundBasis.repr_self]
      ext k; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    apply f4Quadruple_injective
    ext j
    rw [f4Quadruple_f4TauCetiEuclideanRoot, h, f4Quadruple_sub, f4Quadruple_sub,
      f4Quadruple_smul, f4Quadruple_smul, ← f4FundVec_one, ← f4FundVec_two, ← f4FundVec_three,
      hcoord 1, hcoord 2, hcoord 3]
    fin_cases j <;> simp
  exact section14_neg20_printedVector_notMem_f4EuclideanRoots
    (hv ▸ range_f4TauCetiEuclideanRoot_eq_f4EuclideanRoots ▸ Set.mem_range_self α)

/-- Repaired negative `(20)` commutator identity:
$[x_{-c-d}(u), x_{-b}(t)] = x_{-b-c-d}(-\epsilon_{12}\delta_1 t u)\,
x_{-b-2c-2d}(-\epsilon_{34}\delta_{12} t u^2)$ over every `[CommRing R]`. -/
theorem section14_neg20_repaired (s : ExtraspecialSigns) {R : Type*} [CommRing R] (u t : R) :
    iteratedCommutator
      (f4SignedRootSubgroup s (f4LexEquiv 26) u)
      (f4SignedRootSubgroup s (f4LexEquiv 27) t) 1 =
      evalCommRHS s [⟨29, .tu, -1, [0, 1, 10]⟩, ⟨32, .tu2, -1, [2, 3, 10, 11]⟩] u t :=
  section14_neg_repaired_forall
    ⟨20, 26, 27, [⟨29, .tu, -1, [0, 1, 10]⟩, ⟨32, .tu2, -1, [2, 3, 10, 11]⟩]⟩
    (by simp [section14NegRepairedSpecs]) s u t

/-- Even omitting the non-root second factor from printed negative `(20)`, the truncated one-factor
product $x_{-b-c-d}(-\epsilon_{12}\delta_1 t u)$ fails to equal $[x_{-c-d}(u), x_{-b}(t)]$ over
`ℂ` for every `s : ExtraspecialSigns`. -/
theorem section14_neg20_oneFactor_ne (s : ExtraspecialSigns) :
    ∃ u t : ℂ,
      iteratedCommutator
        (f4SignedRootSubgroup s (f4LexEquiv 26) u)
        (f4SignedRootSubgroup s (f4LexEquiv 27) t) 1 ≠
        evalCommRHS s [⟨29, .tu, -1, [0, 1, 10]⟩] u t :=
  exists_complex_ne_evalCommRHS_of_isDisprovable true
    ⟨20, 26, 27, [⟨29, .tu, -1, [0, 1, 10]⟩]⟩ (by decide) s (Or.inl rfl)

/-! ### 4. Completeness Over All Positive and Negative $F_4$ Root Pairs -/

private theorem section14Pos_pair_covered (sIdx rIdx : Fin 24) :
    sIdx < rIdx →
    (f4AddRoot (f4LexEquiv (Fin.castAdd 24 sIdx))
      (f4LexEquiv (Fin.castAdd 24 rIdx))).isSome = true →
    (section14PosExactSpecs ++ section14PosRepairedSpecs).any
      (fun spec ↦ spec.sIdx == Fin.castAdd 24 sIdx && spec.rIdx == Fin.castAdd 24 rIdx) =
      true := by
  revert sIdx rIdx
  decide

private theorem section14Neg_pair_covered (sIdx rIdx : Fin 24) :
    sIdx < rIdx →
    (f4AddRoot (f4LexEquiv (Fin.addNat sIdx 24))
      (f4LexEquiv (Fin.addNat rIdx 24))).isSome = true →
    (section14NegExactSpecs ++ section14NegRepairedSpecs).any
      (fun spec ↦ spec.sIdx == Fin.addNat sIdx 24 && spec.rIdx == Fin.addNat rIdx 24) =
      true := by
  revert sIdx rIdx
  decide

/-- Every positive root pair $0 \prec s \prec r$ with $r + s \in F_4$ (`68` pairs) is covered by
`section14PosExactSpecs ++ section14PosRepairedSpecs`. -/
theorem section14_pos_pair_completeness (sIdx rIdx : Fin 24) (hlt : sIdx < rIdx)
    (hsum : (f4AddRoot (f4LexEquiv (Fin.castAdd 24 sIdx))
      (f4LexEquiv (Fin.castAdd 24 rIdx))).isSome = true) :
    ∃ spec ∈ section14PosExactSpecs ++ section14PosRepairedSpecs,
      spec.sIdx = Fin.castAdd 24 sIdx ∧ spec.rIdx = Fin.castAdd 24 rIdx := by
  rcases List.any_eq_true.mp (section14Pos_pair_covered sIdx rIdx hlt hsum) with ⟨spec, hmem, heq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  exact ⟨spec, hmem, heq.1, heq.2⟩

/-- Every negative root pair $(-s, -r)$ with $0 \prec s \prec r$ and $r + s \in F_4$ (`68` pairs)
is covered by `section14NegExactSpecs ++ section14NegRepairedSpecs`. -/
theorem section14_neg_pair_completeness (sIdx rIdx : Fin 24) (hlt : sIdx < rIdx)
    (hsum : (f4AddRoot (f4LexEquiv (Fin.addNat sIdx 24))
      (f4LexEquiv (Fin.addNat rIdx 24))).isSome = true) :
    ∃ spec ∈ section14NegExactSpecs ++ section14NegRepairedSpecs,
      spec.sIdx = Fin.addNat sIdx 24 ∧ spec.rIdx = Fin.addNat rIdx 24 := by
  rcases List.any_eq_true.mp (section14Neg_pair_covered sIdx rIdx hlt hsum) with ⟨spec, hmem, heq⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  exact ⟨spec, hmem, heq.1, heq.2⟩

end Papers.arxiv_2312_03439
