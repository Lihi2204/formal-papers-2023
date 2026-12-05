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

public import Papers.arxiv_2312_03439.StructureTables

/-!
# Symbolic Structure-Constant Formulas (Tables 3 and 4) for Type $F_4$

This module formalizes Tables 3 and 4 of Kolesnikov–Polovinkina giving symbolic sign-parameterized
structure-constant formulas $N_{r,s}$ and $N_{r,-s}$ ($0 \prec r \prec s$) in terms of the twenty
extraspecial signs `ExtraspecialSigns`, verifies their exact agreement with `f4StructureConstant`,
and proves the non-root counterexample and repaired identity for formula `(047)` in Table 3, all
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».f4Table3Formula`, `f4Table3Formula_eq`: Table 3 symbolic formulas for
  non-extraspecial positive pairs $0 \prec r \prec s$ and agreement with `f4StructureConstant`.
* `Papers.«arxiv-2312.03439».f4Table4Formula`, `f4Table4Formula_eq`: Table 4 symbolic formulas for
  mixed-sign pairs $(r, -s)$ ($0 \prec r \prec s$) and agreement with `f4StructureConstant`.
* `Papers.«arxiv-2312.03439».table3_line254_printedVector_notMem_f4EuclideanRoots` and
  `f4StructureConstant_bAddC_table1Pos20`: non-root counterexample and repaired identity for
  formula `(047)` in Table 3.

## Source correspondence

* §1.2, Tables 3 and 4 (lines 239–375 of `arXiv:2312.03439v1`): non-zero structure constants
  $N_{r,s}$ (non-extraspecial $0 \prec r \prec s$) and $N_{r,-s}$ ($0 \prec r \prec s$).

## Formalization notes

* In §1.2, Table 3, line 254 of `arXiv:2312.03439v1` (under $N_{b+c, r}$, formula `(047)`), the
  first column prints $a + 2b + 3d + 2d$ instead of $a + 2b + 3c + 2d$ (`table1PosRoot 20`,
  quadruple `1232`). We prove that $a + 2b + 3d + 2d \notin F_4$
  (`table3_line254_printedVector_notMem_f4EuclideanRoots`) and verify
  $N_{b+c,\,a+2b+3c+2d} = -2 \delta_1 \delta_6 \gamma_3$ (`f4StructureConstant_bAddC_table1Pos20`).
-/

public section

namespace Papers.arxiv_2312_03439

open scoped RealInnerProductSpace
open TauCeti TauCeti.DynkinType

private def f4LexPosIndex (i : Fin 24) : Fin 48 := Fin.castAdd 24 (f4LexToPos i)
private def f4LexNegIndex (i : Fin 24) : Fin 48 := Fin.addNat (f4LexToPos i) 24

/-! ### 5. Tables 3 and 4: Symbolic Structure-Constant Formulas -/

/-- Table 3 of Kolesnikov–Polovinkina: structure constants $N_{r, s}$ for non-extraspecial
positive roots $0 \prec r \prec s$ in Table 1 lexicographic order. -/
def f4Table3Formula (s : ExtraspecialSigns) (i j : Fin 24) : ℤ :=
  match i.1 with
  | 1 => match j.1 with
    | 5 => (s.ε₂ : ℤ) * (s.ε₃ : ℤ) * (s.δ₂ : ℤ) | 12 => (s.ε₅ : ℤ) * (s.ε₆ : ℤ) * (s.δ₄ : ℤ)
    | 18 => (s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₅ : ℤ) | _ => 0
  | 2 => match j.1 with
    | 3 => (s.ε₁ : ℤ) * (s.ε₂ : ℤ) * (s.δ₁ : ℤ) | 4 => (s.ε₁ : ℤ) * (s.ε₃ : ℤ) * (s.δ₂ : ℤ)
    | 5 => 2 * ((s.ε₁ : ℤ) * (s.ε₂ : ℤ) * (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.δ₂ : ℤ))
    | 10 => (s.ε₁ : ℤ) * (s.ε₅ : ℤ) * (s.δ₃ : ℤ) | 11 => (s.ε₁ : ℤ) * (s.ε₆ : ℤ) * (s.δ₄ : ℤ)
    | 12 => 2 * ((s.ε₁ : ℤ) * (s.ε₅ : ℤ) * (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.δ₄ : ℤ))
    | 16 => -((s.ε₁ : ℤ) * (s.ε₈ : ℤ) * (s.δ₅ : ℤ)) | 17 => -((s.ε₁ : ℤ) * (s.ε₀ : ℤ) * (s.δ₅ : ℤ))
    | 19 => -2 * ((s.ε₁ : ℤ) * (s.ε₀ : ℤ) * (s.δ₆ : ℤ)) | _ => 0
  | 3 => match j.1 with
    | 14 => (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.γ₂ : ℤ)
    | 15 => (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.γ₂ : ℤ) | _ => 0
  | 4 => match j.1 with
    | 9 => (s.δ₁ : ℤ) * (s.δ₃ : ℤ) * (s.γ₁ : ℤ) | 11 => -2 * ((s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ))
    | 12 => -((s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ))
    | 14 => (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ)
    | 15 => (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ)
    | 20 => -2 * ((s.δ₁ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ)) | _ => 0
  | 5 => match j.1 with
    | 9 => (s.ε₂ : ℤ) * (s.ε₅ : ℤ) * (s.δ₁ : ℤ) * (s.δ₃ : ℤ) * (s.γ₁ : ℤ)
    | 11 => -((s.ε₂ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ))
    | 12 => -2 * ((s.ε₂ : ℤ) * (s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₂ : ℤ))
    | 13 => -((s.ε₂ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ))
    | 14 => -((s.ε₂ : ℤ) * (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ))
    | 19 => 2 * ((s.ε₂ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ)) | _ => 0
  | 6 => match j.1 with
    | 9 => (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₁ : ℤ)
    | 10 => (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ)
    | 12 => -((s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ))
    | 15 => (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ)
    | 18 => (s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₃ : ℤ) | _ => 0
  | 7 => match j.1 with
    | 9 => (s.ε₃ : ℤ) * (s.ε₆ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₁ : ℤ)
    | 10 => (s.ε₃ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₂ : ℤ)
    | 11 => (s.ε₃ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ)
    | 12 => -((s.ε₃ : ℤ) * (s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ))
    | 14 => -2 * ((s.ε₃ : ℤ) * (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ))
    | 17 => -2 * ((s.ε₃ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₃ : ℤ)) | _ => 0
  | 8 => match j.1 with
    | 9 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₁ : ℤ)
    | 10 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ)
    | 11 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ)
    | 13 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ)
    | 16 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ) | _ => 0
  | 10 => match j.1 with | 21 => -((s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 11 => match j.1 with
    | 20 => 2 * ((s.δ₃ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 12 => match j.1 with
    | 19 => -2 * ((s.ε₅ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) *
        (s.α₁ : ℤ)) | _ => 0
  | 13 => match j.1 with
    | 18 => -((s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 14 => match j.1 with
    | 17 => 2 * ((s.ε₆ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 15 => match j.1 with
    | 16 => -((s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | _ => 0

/-- Table 4 of Kolesnikov–Polovinkina: structure constants $N_{r, -s}$ for $0 \prec r \prec s$ in
Table 1 lexicographic order. -/
def f4Table4Formula (s : ExtraspecialSigns) (i j : Fin 24) : ℤ :=
  match i.1 with
  | 0 => match j.1 with
    | 2 => -(s.ε₁ : ℤ) | 5 => -(s.ε₂ : ℤ) | 7 => -2 * (s.ε₃ : ℤ) | 8 => -(s.ε₄ : ℤ)
    | 12 => -(s.ε₅ : ℤ) | 14 => -2 * (s.ε₆ : ℤ) | 15 => -(s.ε₇ : ℤ) | 17 => -2 * (s.ε₈ : ℤ)
    | 18 => -(s.ε₉ : ℤ) | 20 => -(s.ε₀ : ℤ) | _ => 0
  | 1 => match j.1 with
    | 2 => (s.ε₁ : ℤ) | 4 => -2 * (s.δ₁ : ℤ) | 6 => -(s.δ₂ : ℤ)
    | 7 => -((s.ε₂ : ℤ) * (s.ε₃ : ℤ) * (s.δ₂ : ℤ)) | 11 => -2 * (s.δ₃ : ℤ) | 13 => -(s.δ₄ : ℤ)
    | 14 => -((s.ε₅ : ℤ) * (s.ε₆ : ℤ) * (s.δ₄ : ℤ)) | 19 => -(s.δ₅ : ℤ)
    | 20 => -2 * ((s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₅ : ℤ)) | 21 => -(s.δ₆ : ℤ) | _ => 0
  | 2 => match j.1 with
    | 5 => -2 * ((s.ε₁ : ℤ) * (s.ε₂ : ℤ) * (s.δ₁ : ℤ))
    | 7 => -((s.ε₁ : ℤ) * (s.ε₃ : ℤ) * (s.δ₂ : ℤ))
    | 8 => -((s.ε₁ : ℤ) * (s.ε₂ : ℤ) * (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.δ₂ : ℤ))
    | 12 => -2 * ((s.ε₁ : ℤ) * (s.ε₅ : ℤ) * (s.δ₃ : ℤ))
    | 14 => -((s.ε₁ : ℤ) * (s.ε₆ : ℤ) * (s.δ₄ : ℤ))
    | 15 => -((s.ε₁ : ℤ) * (s.ε₅ : ℤ) * (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.δ₄ : ℤ))
    | 19 => 2 * ((s.ε₁ : ℤ) * (s.ε₈ : ℤ) * (s.δ₅ : ℤ))
    | 20 => (s.ε₁ : ℤ) * (s.ε₀ : ℤ) * (s.δ₅ : ℤ) | 21 => (s.ε₁ : ℤ) * (s.ε₀ : ℤ) * (s.δ₆ : ℤ)
    | _ => 0
  | 3 => match j.1 with
    | 4 => (s.δ₁ : ℤ) | 5 => (s.ε₁ : ℤ) * (s.ε₂ : ℤ) * (s.δ₁ : ℤ) | 10 => -(s.γ₁ : ℤ)
    | 16 => -(s.γ₂ : ℤ) | 17 => -((s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.γ₂ : ℤ))
    | 18 => -((s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.γ₂ : ℤ))
    | 22 => -(s.γ₃ : ℤ) | _ => 0
  | 4 => match j.1 with
    | 5 => (s.ε₂ : ℤ) | 6 => (s.δ₂ : ℤ) | 7 => (s.ε₁ : ℤ) * (s.ε₃ : ℤ) * (s.δ₂ : ℤ)
    | 11 => -2 * ((s.δ₁ : ℤ) * (s.δ₃ : ℤ) * (s.γ₁ : ℤ)) | 16 => (s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ)
    | 17 => (s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ)
    | 19 => -((s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ))
    | 20 => -2 * ((s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ))
    | 22 => (s.δ₁ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ) | _ => 0
  | 5 => match j.1 with
    | 7 => (s.ε₂ : ℤ) * (s.ε₃ : ℤ) * (s.δ₂ : ℤ)
    | 8 => (s.ε₁ : ℤ) * (s.ε₂ : ℤ) * (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.δ₂ : ℤ)
    | 12 => -2 * ((s.ε₂ : ℤ) * (s.ε₅ : ℤ) * (s.δ₁ : ℤ) * (s.δ₃ : ℤ) * (s.γ₁ : ℤ))
    | 17 => (s.ε₂ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ)
    | 18 => (s.ε₂ : ℤ) * (s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₂ : ℤ)
    | 19 => 2 * ((s.ε₂ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ))
    | 20 => (s.ε₂ : ℤ) * (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ)
    | 22 => -((s.ε₂ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ)) | _ => 0
  | 6 => match j.1 with
    | 7 => (s.ε₃ : ℤ) | 13 => -((s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₁ : ℤ))
    | 16 => -((s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ))
    | 19 => (s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ)
    | 21 => -((s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ))
    | 22 => -((s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₃ : ℤ)) | _ => 0
  | 7 => match j.1 with
    | 8 => (s.ε₄ : ℤ)
    | 14 => -2 * ((s.ε₃ : ℤ) * (s.ε₆ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₁ : ℤ))
    | 17 => -2 * ((s.ε₃ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₂ : ℤ))
    | 19 => -((s.ε₃ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ))
    | 20 => (s.ε₃ : ℤ) * (s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ)
    | 21 => (s.ε₃ : ℤ) * (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ)
    | 22 => (s.ε₃ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₃ : ℤ) | _ => 0
  | 8 => match j.1 with
    | 15 => -((s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₁ : ℤ))
    | 18 => -((s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ))
    | 20 => -((s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ))
    | 21 => -((s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ))
    | 22 => -((s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ)) | _ => 0
  | 9 => match j.1 with
    | 10 => (s.γ₁ : ℤ) | 11 => (s.δ₁ : ℤ) * (s.δ₃ : ℤ) * (s.γ₁ : ℤ)
    | 12 => (s.ε₂ : ℤ) * (s.ε₅ : ℤ) * (s.δ₁ : ℤ) * (s.δ₃ : ℤ) * (s.γ₁ : ℤ)
    | 13 => (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₁ : ℤ)
    | 14 => (s.ε₃ : ℤ) * (s.ε₆ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₁ : ℤ)
    | 15 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₁ : ℤ)
    | 23 => -(s.α₁ : ℤ) | _ => 0
  | 10 => match j.1 with
    | 11 => (s.δ₃ : ℤ) | 12 => (s.ε₁ : ℤ) * (s.ε₅ : ℤ) * (s.δ₃ : ℤ)
    | 16 => (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ)
    | 17 => (s.ε₃ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₂ : ℤ)
    | 18 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ)
    | 23 => (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ) | _ => 0
  | 11 => match j.1 with
    | 12 => (s.ε₅ : ℤ) | 13 => (s.δ₄ : ℤ) | 14 => (s.ε₁ : ℤ) * (s.ε₆ : ℤ) * (s.δ₄ : ℤ)
    | 16 => -((s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ))
    | 17 => -((s.ε₂ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ))
    | 19 => (s.ε₃ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ)
    | 20 => 2 * ((s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ))
    | 23 => -((s.δ₃ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 12 => match j.1 with
    | 14 => (s.ε₅ : ℤ) * (s.ε₆ : ℤ) * (s.δ₄ : ℤ)
    | 15 => (s.ε₁ : ℤ) * (s.ε₅ : ℤ) * (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.δ₄ : ℤ)
    | 17 => -((s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) * (s.γ₂ : ℤ))
    | 18 => -((s.ε₂ : ℤ) * (s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.δ₁ : ℤ) * (s.δ₄ : ℤ) *
        (s.γ₂ : ℤ))
    | 19 => -2 * ((s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ))
    | 20 => -((s.ε₃ : ℤ) * (s.ε₅ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ))
    | 23 => (s.ε₅ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) *
        (s.α₁ : ℤ) | _ => 0
  | 13 => match j.1 with
    | 14 => (s.ε₆ : ℤ) | 16 => (s.γ₂ : ℤ)
    | 19 => -((s.ε₂ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ))
    | 21 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ)
    | 23 => (s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ) | _ => 0
  | 14 => match j.1 with
    | 15 => (s.ε₇ : ℤ) | 17 => 2 * ((s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.γ₂ : ℤ))
    | 19 => (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) * (s.γ₂ : ℤ)
    | 20 => -((s.ε₂ : ℤ) * (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ))
    | 21 => -((s.ε₃ : ℤ) * (s.ε₆ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ))
    | 23 => -((s.ε₆ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 15 => match j.1 with
    | 18 => (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₉ : ℤ) * (s.γ₂ : ℤ)
    | 20 => (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₅ : ℤ) *
        (s.γ₂ : ℤ)
    | 21 => (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₂ : ℤ)
    | 23 => (s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ) | _ => 0
  | 16 => match j.1 with
    | 17 => (s.ε₈ : ℤ) | 19 => -((s.ε₁ : ℤ) * (s.ε₈ : ℤ) * (s.δ₅ : ℤ))
    | 22 => (s.ε₃ : ℤ) * (s.ε₄ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ)
    | 23 => -((s.ε₆ : ℤ) * (s.ε₇ : ℤ) * (s.ε₈ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) *
        (s.δ₅ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 17 => match j.1 with
    | 18 => (s.ε₉ : ℤ) | 19 => (s.δ₅ : ℤ) | 20 => -((s.ε₁ : ℤ) * (s.ε₀ : ℤ) * (s.δ₅ : ℤ))
    | 22 => -((s.ε₃ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₃ : ℤ))
    | 23 => (s.ε₆ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ) | _ => 0
  | 18 => match j.1 with
    | 20 => (s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₅ : ℤ)
    | 22 => (s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₂ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₃ : ℤ)
    | 23 => -((s.ε₉ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₄ : ℤ) * (s.δ₅ : ℤ) * (s.δ₆ : ℤ) *
        (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 19 => match j.1 with
    | 20 => (s.ε₀ : ℤ) | 21 => -((s.ε₁ : ℤ) * (s.ε₀ : ℤ) * (s.δ₆ : ℤ))
    | 22 => (s.ε₂ : ℤ) * (s.ε₀ : ℤ) * (s.δ₁ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ)
    | 23 => -((s.ε₅ : ℤ) * (s.ε₀ : ℤ) * (s.δ₃ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) *
        (s.α₁ : ℤ)) | _ => 0
  | 20 => match j.1 with
    | 21 => (s.δ₆ : ℤ) | 22 => -((s.δ₁ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ))
    | 23 => (s.δ₃ : ℤ) * (s.δ₆ : ℤ) * (s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ) | _ => 0
  | 21 => match j.1 with | 22 => (s.γ₃ : ℤ) | 23 => -((s.γ₁ : ℤ) * (s.γ₃ : ℤ) * (s.α₁ : ℤ)) | _ => 0
  | 22 => match j.1 with | 23 => (s.α₁ : ℤ) | _ => 0
  | _ => 0

private def f4Table3Spec (i j : Fin 24) : ℤ × List (Fin 20) :=
  match i.1 with
  | 1 => match j.1 with
    | 5 => (1, [1, 2, 11]) | 12 => (1, [4, 5, 13]) | 18 => (1, [8, 9, 14]) | _ => (0, [])
  | 2 => match j.1 with
    | 3 => (1, [0, 1, 10]) | 4 => (1, [0, 2, 11]) | 5 => (2, [0, 1, 2, 3, 11])
    | 10 => (1, [0, 4, 12]) | 11 => (1, [0, 5, 13]) | 12 => (2, [0, 4, 5, 6, 13])
    | 16 => (-1, [0, 7, 14]) | 17 => (-1, [0, 9, 14]) | 19 => (-2, [0, 9, 15]) | _ => (0, [])
  | 3 => match j.1 with | 14 => (1, [5, 7, 17]) | 15 => (1, [5, 6, 7, 8, 17]) | _ => (0, [])
  | 4 => match j.1 with
    | 9 => (1, [10, 12, 16]) | 11 => (-2, [10, 13, 17]) | 12 => (-1, [4, 7, 10, 13, 17])
    | 14 => (1, [5, 7, 10, 14, 17]) | 15 => (1, [5, 6, 7, 9, 10, 14, 17])
    | 20 => (-2, [10, 15, 18]) | _ => (0, [])
  | 5 => match j.1 with
    | 9 => (1, [1, 4, 10, 12, 16]) | 11 => (-1, [1, 7, 10, 13, 17])
    | 12 => (-2, [1, 4, 7, 8, 10, 13, 17]) | 13 => (-1, [1, 7, 10, 14, 17])
    | 14 => (-1, [1, 5, 7, 9, 10, 14, 17]) | 19 => (2, [1, 9, 10, 15, 18]) | _ => (0, [])
  | 6 => match j.1 with
    | 9 => (1, [10, 11, 12, 13, 16]) | 10 => (1, [10, 11, 12, 13, 17])
    | 12 => (-1, [4, 7, 10, 11, 13, 14, 17]) | 15 => (1, [5, 6, 7, 9, 10, 11, 14, 15, 17])
    | 18 => (1, [8, 9, 10, 11, 14, 15, 18]) | _ => (0, [])
  | 7 => match j.1 with
    | 9 => (1, [2, 5, 10, 11, 12, 13, 16]) | 10 => (1, [2, 7, 10, 11, 12, 13, 17])
    | 11 => (1, [2, 7, 10, 11, 13, 14, 17]) | 12 => (-1, [2, 4, 7, 9, 10, 11, 13, 14, 17])
    | 14 => (-2, [2, 5, 7, 9, 10, 11, 14, 15, 17]) | 17 => (-2, [2, 9, 10, 11, 14, 15, 18])
    | _ => (0, [])
  | 8 => match j.1 with
    | 9 => (1, [2, 3, 5, 6, 10, 11, 12, 13, 16]) | 10 => (1, [2, 3, 7, 8, 10, 11, 12, 13, 17])
    | 11 => (1, [2, 3, 7, 9, 10, 11, 13, 14, 17]) | 13 => (1, [2, 3, 7, 9, 10, 11, 14, 15, 17])
    | 16 => (1, [2, 3, 7, 9, 10, 11, 14, 15, 18]) | _ => (0, [])
  | 10 => match j.1 with | 21 => (-1, [16, 18, 19]) | _ => (0, [])
  | 11 => match j.1 with | 20 => (2, [12, 15, 16, 18, 19]) | _ => (0, [])
  | 12 => match j.1 with | 19 => (-2, [4, 9, 12, 15, 16, 18, 19]) | _ => (0, [])
  | 13 => match j.1 with | 18 => (-1, [8, 9, 12, 13, 14, 15, 16, 18, 19]) | _ => (0, [])
  | 14 => match j.1 with | 17 => (2, [5, 9, 12, 13, 14, 15, 16, 18, 19]) | _ => (0, [])
  | 15 => match j.1 with | 16 => (-1, [5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19]) | _ => (0, [])
  | _ => (0, [])

private def f4Table4Spec (i j : Fin 24) : ℤ × List (Fin 20) :=
  match i.1 with
  | 0 => match j.1 with
    | 2 => (-1, [0]) | 5 => (-1, [1]) | 7 => (-2, [2]) | 8 => (-1, [3]) | 12 => (-1, [4])
    | 14 => (-2, [5]) | 15 => (-1, [6]) | 17 => (-2, [7]) | 18 => (-1, [8]) | 20 => (-1, [9])
    | _ => (0, [])
  | 1 => match j.1 with
    | 2 => (1, [0]) | 4 => (-2, [10]) | 6 => (-1, [11]) | 7 => (-1, [1, 2, 11]) | 11 => (-2, [12])
    | 13 => (-1, [13]) | 14 => (-1, [4, 5, 13]) | 19 => (-1, [14]) | 20 => (-2, [8, 9, 14])
    | 21 => (-1, [15]) | _ => (0, [])
  | 2 => match j.1 with
    | 5 => (-2, [0, 1, 10]) | 7 => (-1, [0, 2, 11]) | 8 => (-1, [0, 1, 2, 3, 11])
    | 12 => (-2, [0, 4, 12]) | 14 => (-1, [0, 5, 13]) | 15 => (-1, [0, 4, 5, 6, 13])
    | 19 => (2, [0, 7, 14]) | 20 => (1, [0, 9, 14]) | 21 => (1, [0, 9, 15]) | _ => (0, [])
  | 3 => match j.1 with
    | 4 => (1, [10]) | 5 => (1, [0, 1, 10]) | 10 => (-1, [16]) | 16 => (-1, [17])
    | 17 => (-1, [5, 7, 17]) | 18 => (-1, [5, 6, 7, 8, 17]) | 22 => (-1, [18]) | _ => (0, [])
  | 4 => match j.1 with
    | 5 => (1, [1]) | 6 => (1, [11]) | 7 => (1, [0, 2, 11]) | 11 => (-2, [10, 12, 16])
    | 16 => (1, [10, 13, 17]) | 17 => (1, [4, 7, 10, 13, 17]) | 19 => (-1, [5, 7, 10, 14, 17])
    | 20 => (-2, [5, 6, 7, 9, 10, 14, 17]) | 22 => (1, [10, 15, 18]) | _ => (0, [])
  | 5 => match j.1 with
    | 7 => (1, [1, 2, 11]) | 8 => (1, [0, 1, 2, 3, 11]) | 12 => (-2, [1, 4, 10, 12, 16])
    | 17 => (1, [1, 7, 10, 13, 17]) | 18 => (1, [1, 4, 7, 8, 10, 13, 17])
    | 19 => (2, [1, 7, 10, 14, 17]) | 20 => (1, [1, 5, 7, 9, 10, 14, 17])
    | 22 => (-1, [1, 9, 10, 15, 18]) | _ => (0, [])
  | 6 => match j.1 with
    | 7 => (1, [2]) | 13 => (-1, [10, 11, 12, 13, 16]) | 16 => (-1, [10, 11, 12, 13, 17])
    | 19 => (1, [4, 7, 10, 11, 13, 14, 17]) | 21 => (-1, [5, 6, 7, 9, 10, 11, 14, 15, 17])
    | 22 => (-1, [8, 9, 10, 11, 14, 15, 18]) | _ => (0, [])
  | 7 => match j.1 with
    | 8 => (1, [3]) | 14 => (-2, [2, 5, 10, 11, 12, 13, 16])
    | 17 => (-2, [2, 7, 10, 11, 12, 13, 17]) | 19 => (-1, [2, 7, 10, 11, 13, 14, 17])
    | 20 => (1, [2, 4, 7, 9, 10, 11, 13, 14, 17]) | 21 => (1, [2, 5, 7, 9, 10, 11, 14, 15, 17])
    | 22 => (1, [2, 9, 10, 11, 14, 15, 18]) | _ => (0, [])
  | 8 => match j.1 with
    | 15 => (-1, [2, 3, 5, 6, 10, 11, 12, 13, 16]) | 18 => (-1, [2, 3, 7, 8, 10, 11, 12, 13, 17])
    | 20 => (-1, [2, 3, 7, 9, 10, 11, 13, 14, 17]) | 21 => (-1, [2, 3, 7, 9, 10, 11, 14, 15, 17])
    | 22 => (-1, [2, 3, 7, 9, 10, 11, 14, 15, 18]) | _ => (0, [])
  | 9 => match j.1 with
    | 10 => (1, [16]) | 11 => (1, [10, 12, 16]) | 12 => (1, [1, 4, 10, 12, 16])
    | 13 => (1, [10, 11, 12, 13, 16]) | 14 => (1, [2, 5, 10, 11, 12, 13, 16])
    | 15 => (1, [2, 3, 5, 6, 10, 11, 12, 13, 16]) | 23 => (-1, [19]) | _ => (0, [])
  | 10 => match j.1 with
    | 11 => (1, [12]) | 12 => (1, [0, 4, 12]) | 16 => (1, [10, 11, 12, 13, 17])
    | 17 => (1, [2, 7, 10, 11, 12, 13, 17]) | 18 => (1, [2, 3, 7, 8, 10, 11, 12, 13, 17])
    | 23 => (1, [16, 18, 19]) | _ => (0, [])
  | 11 => match j.1 with
    | 12 => (1, [4]) | 13 => (1, [13]) | 14 => (1, [0, 5, 13]) | 16 => (-1, [10, 13, 17])
    | 17 => (-1, [1, 7, 10, 13, 17]) | 19 => (1, [2, 7, 10, 11, 13, 14, 17])
    | 20 => (2, [2, 3, 7, 9, 10, 11, 13, 14, 17]) | 23 => (-1, [12, 15, 16, 18, 19]) | _ => (0, [])
  | 12 => match j.1 with
    | 14 => (1, [4, 5, 13]) | 15 => (1, [0, 4, 5, 6, 13]) | 17 => (-1, [4, 7, 10, 13, 17])
    | 18 => (-1, [1, 4, 7, 8, 10, 13, 17]) | 19 => (-2, [4, 7, 10, 11, 13, 14, 17])
    | 20 => (-1, [2, 4, 7, 9, 10, 11, 13, 14, 17]) | 23 => (1, [4, 9, 12, 15, 16, 18, 19])
    | _ => (0, [])
  | 13 => match j.1 with
    | 14 => (1, [5]) | 16 => (1, [17]) | 19 => (-1, [1, 7, 10, 14, 17])
    | 21 => (1, [2, 3, 7, 9, 10, 11, 14, 15, 17]) | 23 => (1, [8, 9, 12, 13, 14, 15, 16, 18, 19])
    | _ => (0, [])
  | 14 => match j.1 with
    | 15 => (1, [6]) | 17 => (2, [5, 7, 17]) | 19 => (1, [5, 7, 10, 14, 17])
    | 20 => (-1, [1, 5, 7, 9, 10, 14, 17]) | 21 => (-1, [2, 5, 7, 9, 10, 11, 14, 15, 17])
    | 23 => (-1, [5, 9, 12, 13, 14, 15, 16, 18, 19]) | _ => (0, [])
  | 15 => match j.1 with
    | 18 => (1, [5, 6, 7, 8, 17]) | 20 => (1, [5, 6, 7, 9, 10, 14, 17])
    | 21 => (1, [5, 6, 7, 9, 10, 11, 14, 15, 17])
    | 23 => (1, [5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19]) | _ => (0, [])
  | 16 => match j.1 with
    | 17 => (1, [7]) | 19 => (-1, [0, 7, 14]) | 22 => (1, [2, 3, 7, 9, 10, 11, 14, 15, 18])
    | 23 => (-1, [5, 6, 7, 9, 12, 13, 14, 15, 16, 18, 19]) | _ => (0, [])
  | 17 => match j.1 with
    | 18 => (1, [8]) | 19 => (1, [14]) | 20 => (-1, [0, 9, 14])
    | 22 => (-1, [2, 9, 10, 11, 14, 15, 18]) | 23 => (1, [5, 9, 12, 13, 14, 15, 16, 18, 19])
    | _ => (0, [])
  | 18 => match j.1 with
    | 20 => (1, [8, 9, 14]) | 22 => (1, [8, 9, 10, 11, 14, 15, 18])
    | 23 => (-1, [8, 9, 12, 13, 14, 15, 16, 18, 19]) | _ => (0, [])
  | 19 => match j.1 with
    | 20 => (1, [9]) | 21 => (-1, [0, 9, 15]) | 22 => (1, [1, 9, 10, 15, 18])
    | 23 => (-1, [4, 9, 12, 15, 16, 18, 19]) | _ => (0, [])
  | 20 => match j.1 with
    | 21 => (1, [15]) | 22 => (-1, [10, 15, 18]) | 23 => (1, [12, 15, 16, 18, 19]) | _ => (0, [])
  | 21 => match j.1 with | 22 => (1, [18]) | 23 => (-1, [16, 18, 19]) | _ => (0, [])
  | 22 => match j.1 with | 23 => (1, [19]) | _ => (0, [])
  | _ => (0, [])

private def evalFactorAux (s : ExtraspecialSigns) (acc : ℤ) : List (Fin 20) → ℤ
  | [] => acc
  | k :: ks => evalFactorAux s (acc * (s.get k : ℤ)) ks

private def evalFactorList (s : ExtraspecialSigns) : List (Fin 20) → ℤ
  | [] => 1
  | k :: ks => evalFactorAux s (s.get k : ℤ) ks

private def evalEntry (s : ExtraspecialSigns) (p : ℤ × List (Fin 20)) : ℤ :=
  match p.1, p.2 with
  | 0, _ => 0
  | 1, l => evalFactorList s l
  | -1, l => -evalFactorList s l
  | c, l => c * evalFactorList s l

private theorem evalFactorAux_eq (s : ExtraspecialSigns) (l : List (Fin 20)) (acc : ℤ) :
    evalFactorAux s acc l = acc * (s.evalList l : ℤ) := by
  induction l generalizing acc with
  | nil => simp [evalFactorAux]
  | cons k ks ih => simp only [evalFactorAux, ExtraspecialSigns.evalList_cons, Units.val_mul, ih,
      mul_assoc]

private theorem evalEntry_eq (s : ExtraspecialSigns) (p : ℤ × List (Fin 20)) :
    evalEntry s p = p.1 * (s.evalList p.2 : ℤ) := by
  have hfl (l : List (Fin 20)) : evalFactorList s l = (s.evalList l : ℤ) := by
    cases l with
    | nil => simp [evalFactorList]
    | cons k ks =>
      simp only [evalFactorList, ExtraspecialSigns.evalList_cons, Units.val_mul, evalFactorAux_eq]
  rcases p with ⟨c, l⟩
  dsimp only [evalEntry]
  split <;> simp [hfl]

private theorem f4Table3Spec_eq (i j : Fin 24) (hij : i < j)
    (hnot : (i, j) ∉ f4ExtraspecialLexPairs) :
    (f4Table3Spec i j).1 = f4PosStructureConstant (f4LexPosIndex i) (f4LexPosIndex j) ∧
      ((f4Table3Spec i j).1 ≠ 0 →
        (List.finRange 20).filter
          (fun k ↦ (coboundaryMask (f4LexPosIndex i) (f4LexPosIndex j)).getLsbD k.1) =
            (f4Table3Spec i j).2) := by
  fin_cases i <;> (revert j hij hnot; decide)

private theorem f4Table3Formula_eq_spec (s : ExtraspecialSigns) (i j : Fin 24) :
    f4Table3Formula s i j = (f4Table3Spec i j).1 * (s.evalList (f4Table3Spec i j).2 : ℤ) := by
  rw [← evalEntry_eq]
  fin_cases i <;> fin_cases j <;> rfl

/-- For non-extraspecial positive roots $0 \prec r_i \prec r_j$ in Table 1 order,
`f4Table3Formula s i j` equals `f4StructureConstant s` at $(r_i, r_j)$. -/
theorem f4Table3Formula_eq (s : ExtraspecialSigns) (i j : Fin 24) (hij : i < j)
    (hnot : (i, j) ∉ f4ExtraspecialLexPairs) :
    f4Table3Formula s i j =
      f4StructureConstant s (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) := by
  have hi : f4LexPosIndex i = f4LexEquiv (Fin.castAdd 24 i) := by
    rw [f4LexPosIndex, f4LexEquiv_castAdd, f4LexToPos_eq_table1ToTauCetiPos]
  have hj : f4LexPosIndex j = f4LexEquiv (Fin.castAdd 24 j) := by
    rw [f4LexPosIndex, f4LexEquiv_castAdd, f4LexToPos_eq_table1ToTauCetiPos]
  obtain ⟨hc, hm⟩ := f4Table3Spec_eq i j hij hnot
  rw [hi, hj] at hc hm
  rw [f4Table3Formula_eq_spec, f4StructureConstant_eq_evalMask,
    ExtraspecialSigns.evalMask_eq_evalList, ← hc]
  by_cases h0 : (f4Table3Spec i j).1 = 0
  · simp [h0]
  · rw [hm h0, mul_comm]

private theorem f4Table4Spec_eq (i j : Fin 24) (hij : i < j) :
    (f4Table4Spec i j).1 = f4PosStructureConstant (f4LexPosIndex i) (f4LexNegIndex j) ∧
      ((f4Table4Spec i j).1 ≠ 0 →
        (List.finRange 20).filter
          (fun k ↦ (coboundaryMask (f4LexPosIndex i) (f4LexNegIndex j)).getLsbD k.1) =
            (f4Table4Spec i j).2) := by
  fin_cases i <;> (revert j hij; decide)

private theorem f4Table4Formula_eq_spec (s : ExtraspecialSigns) (i j : Fin 24) :
    f4Table4Formula s i j = (f4Table4Spec i j).1 * (s.evalList (f4Table4Spec i j).2 : ℤ) := by
  rw [← evalEntry_eq]
  fin_cases i <;> fin_cases j <;> rfl

/-- For positive roots $0 \prec r_i \prec r_j$ in Table 1 order, `f4Table4Formula s i j` equals
`f4StructureConstant s` at $(r_i, -r_j)$. -/
theorem f4Table4Formula_eq (s : ExtraspecialSigns) (i j : Fin 24) (hij : i < j) :
    f4Table4Formula s i j =
      f4StructureConstant s (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) := by
  have hi : f4LexPosIndex i = f4LexEquiv (Fin.castAdd 24 i) := by
    rw [f4LexPosIndex, f4LexEquiv_castAdd, f4LexToPos_eq_table1ToTauCetiPos]
  have hj : f4LexNegIndex j = f4LexEquiv (Fin.addNat j 24) := by
    rw [f4LexNegIndex, f4LexEquiv_addNat, f4LexToPos_eq_table1ToTauCetiPos]
  obtain ⟨hc, hm⟩ := f4Table4Spec_eq i j hij
  rw [hi, hj] at hc hm
  rw [f4Table4Formula_eq_spec, f4StructureConstant_eq_evalMask,
    ExtraspecialSigns.evalMask_eq_evalList, ← hc]
  by_cases h0 : (f4Table4Spec i j).1 = 0
  · simp [h0]
  · rw [hm h0, mul_comm]

/-! ### 6. Source Erratum Counterexample and Repaired Formula `(047)` in Table 3 -/

/-- Counterexample for the typographical root label in Table 3 line 254 (formula `(047)`): the
printed vector $a + 2b + 3d + 2d$ has squared Euclidean norm $31$ and therefore does not belong to
`f4EuclideanRoots`. -/
theorem table3_line254_printedVector_notMem_f4EuclideanRoots :
    f4FundA + (2 : ℝ) • f4FundB + (3 : ℝ) • f4FundD + (2 : ℝ) • f4FundD ∉ f4EuclideanRoots := by
  set v : EuclideanSpace ℝ (Fin 4) :=
    f4FundA + (2 : ℝ) • f4FundB + (3 : ℝ) • f4FundD + (2 : ℝ) • f4FundD
  have hnorm : ⟪v, v⟫ = 31 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp [v, f4FundA_def, f4FundB_def, f4FundD_def]; norm_num
  intro hv
  rcases inner_self_eq_one_or_two_of_mem_f4EuclideanRoots hv with h1 | h2 <;> linarith

/-- Evaluation of `f4Table3Formula` at row `4` ($b + c$) and column `20` ($a + 2b + 3c + 2d$),
giving formula `(047)`. -/
@[simp] theorem f4Table3Formula_row4_col20 (s : ExtraspecialSigns) :
    f4Table3Formula s 4 20 = -2 * ((s.δ₁ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ)) := by rfl

/-- Repaired formula `(047)` in Table 3: `table1PosRoot 4` is $b + c$, `table1PosRoot 20` is the
intended positive root $a + 2b + 3c + 2d$ (quadruple `1232`), and their structure constant equals
$-2 \delta_1 \delta_6 \gamma_3$. -/
theorem f4StructureConstant_bAddC_table1Pos20 (s : ExtraspecialSigns) :
    table1PosRoot 4 = f4FundB + f4FundC ∧
    table1PosRoot 20 = f4FundA + (2 : ℝ) • f4FundB + (3 : ℝ) • f4FundC + (2 : ℝ) • f4FundD ∧
    f4StructureConstant s (f4LexEquiv (Fin.castAdd 24 4)) (f4LexEquiv (Fin.castAdd 24 20)) =
      -2 * ((s.δ₁ : ℤ) * (s.δ₆ : ℤ) * (s.γ₃ : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext j; fin_cases j <;>
      simp [table1TwiceEuclideanCoord_def, f4FundB_def, f4FundC_def]
  · ext j; fin_cases j <;>
      simp [table1TwiceEuclideanCoord_def, f4FundA_def, f4FundB_def, f4FundC_def, f4FundD_def] <;>
      norm_num
  · rw [← f4Table3Formula_eq s 4 20 (by decide) (by decide), f4Table3Formula_row4_col20]

end Papers.arxiv_2312_03439
