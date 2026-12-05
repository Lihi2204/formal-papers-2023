module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiuzhao Hua, "Canonical forms for pairs of
commuting nilpotent 4x4 matrices under simultaneous similarity", arXiv:2303.15862 (v1),
https://arxiv.org/abs/2303.15862v1. Original paper copyright (c) 2023 Jiuzhao Hua, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_15862/README.md.
-/

public import Papers.arxiv_2303_15862.Defs

/-!
# Canonical Forms and Affine Cell Parameterization for Commuting Nilpotent `4 × 4` Pairs

This module defines the five nilpotent Jordan form representatives, the nine canonical pairs of
commuting nilpotent `4 × 4` matrices, and the affine cell parameterization from Jiuzhao Hua,
*Canonical forms for pairs of commuting nilpotent $4 \times 4$ matrices under simultaneous
similarity* (`arXiv:2303.15862v1`).

## Main declarations

- **Nilpotent Jordan representatives (`4 × 4`)**:
  - `Papers.arxiv_2303_15862.jordanFourOne`,
    `Papers.arxiv_2303_15862.jordanFourTwo`,
    `Papers.arxiv_2303_15862.jordanFourThree`,
    `Papers.arxiv_2303_15862.jordanFourFour`,
    `Papers.arxiv_2303_15862.jordanFourFive` (and their `*_def` / `*_apply` lemmas).
- **Canonical companion matrices and pairs**:
  - `Papers.arxiv_2303_15862.canonicalB11`,
    `Papers.arxiv_2303_15862.canonicalB21`,
    `Papers.arxiv_2303_15862.canonicalB22`,
    `Papers.arxiv_2303_15862.canonicalB31`,
    `Papers.arxiv_2303_15862.canonicalB32`,
    `Papers.arxiv_2303_15862.canonicalB41`,
    `Papers.arxiv_2303_15862.canonicalB42`,
    `Papers.arxiv_2303_15862.canonicalB43`,
  - `Papers.arxiv_2303_15862.canonicalPair11`,
    `Papers.arxiv_2303_15862.canonicalPair21`,
    `Papers.arxiv_2303_15862.canonicalPair22`,
    `Papers.arxiv_2303_15862.canonicalPair31`,
    `Papers.arxiv_2303_15862.canonicalPair32`,
    `Papers.arxiv_2303_15862.canonicalPair41`,
    `Papers.arxiv_2303_15862.canonicalPair42`,
    `Papers.arxiv_2303_15862.canonicalPair43`,
    `Papers.arxiv_2303_15862.canonicalPair51`,
  - `Papers.arxiv_2303_15862.canonicalForms4`,
    `Papers.arxiv_2303_15862.canonicalForms4_def`,
    `Papers.arxiv_2303_15862.mem_canonicalForms4_iff`.
- **Affine cell parameterization and injectivity**:
  - `Papers.arxiv_2303_15862.CanonicalParam4`,
    `Papers.arxiv_2303_15862.toCanonicalPair4`,
    `Papers.arxiv_2303_15862.toCanonicalPair4_def`,
    `Papers.arxiv_2303_15862.range_toCanonicalPair4`,
    `Papers.arxiv_2303_15862.toCanonicalPair4_injective`,
    `Papers.arxiv_2303_15862.toCanonicalPair4_inj`,
    `Papers.arxiv_2303_15862.canonicalParam4EquivCells`.
-/

public section

namespace Papers.arxiv_2303_15862

open Matrix

section CanonicalForms

variable {R : Type*} [Semiring R]

/-- The single `4 × 4` nilpotent Jordan block with superdiagonal `(1, 1, 1)`. -/
def jordanFourOne : Matrix (Fin 4) (Fin 4) R := single 0 1 1 + single 1 2 1 + single 2 3 1

/-- The `4 × 4` nilpotent Jordan matrix of block sizes `(3, 1)` with superdiagonal `(1, 1, 0)`. -/
def jordanFourTwo : Matrix (Fin 4) (Fin 4) R := single 0 1 1 + single 1 2 1

/-- The `4 × 4` nilpotent Jordan matrix of block sizes `(2, 2)` with superdiagonal `(1, 0, 1)`. -/
def jordanFourThree : Matrix (Fin 4) (Fin 4) R := single 0 1 1 + single 2 3 1

/-- The `4 × 4` nilpotent Jordan matrix of block sizes `(2, 1, 1)` with superdiagonal
`(1, 0, 0)`. -/
def jordanFourFour : Matrix (Fin 4) (Fin 4) R := single 0 1 1

/-- The `4 × 4` zero matrix, representing the nilpotent Jordan form of block sizes
`(1, 1, 1, 1)`. -/
def jordanFourFive : Matrix (Fin 4) (Fin 4) R := 0

theorem jordanFourOne_def :
    jordanFourOne (R := R) = single 0 1 1 + single 1 2 1 + single 2 3 1 := by rfl
theorem jordanFourTwo_def : jordanFourTwo (R := R) = single 0 1 1 + single 1 2 1 := by rfl
theorem jordanFourThree_def : jordanFourThree (R := R) = single 0 1 1 + single 2 3 1 := by rfl
theorem jordanFourFour_def : jordanFourFour (R := R) = single 0 1 1 := by rfl
theorem jordanFourFive_def : jordanFourFive (R := R) = 0 := by rfl

@[simp, grind =] theorem jordanFourOne_apply (i j : Fin 4) :
    jordanFourOne (R := R) i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 3) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [jordanFourOne]

@[simp, grind =] theorem jordanFourTwo_apply (i j : Fin 4) :
    jordanFourTwo (R := R) i j = if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [jordanFourTwo]

@[simp, grind =] theorem jordanFourThree_apply (i j : Fin 4) :
    jordanFourThree (R := R) i j = if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 2 ∧ j.1 = 3) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [jordanFourThree]

@[simp, grind =] theorem jordanFourFour_apply (i j : Fin 4) :
    jordanFourFour (R := R) i j = if i.1 = 0 ∧ j.1 = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [jordanFourFour]

@[simp, grind =] theorem jordanFourFive_apply (i j : Fin 4) :
    jordanFourFive (R := R) i j = 0 := by rfl

/-- Companion matrix `l * J + m * J² + n * J³` for the single-block `4 × 4` Jordan matrix `J`. -/
def canonicalB11 (l m n : R) : Matrix (Fin 4) (Fin 4) R :=
  single 0 1 l + single 1 2 l + single 2 3 l + single 0 2 m + single 1 3 m + single 0 3 n

/-- Two-parameter companion matrix associated with `jordanFourTwo` having entry `1` at `(3, 2)`. -/
def canonicalB21 (l m : R) : Matrix (Fin 4) (Fin 4) R :=
  single 0 1 l + single 1 2 l + single 0 3 m + single 3 2 1

/-- One-parameter companion matrix associated with `jordanFourTwo` having entry `1` at `(0, 3)`. -/
def canonicalB22 (l : R) : Matrix (Fin 4) (Fin 4) R :=
  single 0 1 l + single 1 2 l + single 0 3 1

/-- Two-parameter companion matrix associated with `jordanFourThree` having entries `1` at
`(0, 2)` and `(1, 3)`. -/
def canonicalB31 (l m : R) : Matrix (Fin 4) (Fin 4) R :=
  single 0 2 1 + single 1 3 1 + single 2 1 l + single 2 3 m

/-- One-parameter companion matrix associated with `jordanFourThree` having entry `1` at
`(0, 3)`. -/
def canonicalB32 (l : R) : Matrix (Fin 4) (Fin 4) R :=
  single 0 1 l + single 0 3 1 + single 2 3 l

/-- One-parameter companion matrix associated with `jordanFourFour` having entries `1` at
`(2, 3)` and `(3, 1)`. -/
def canonicalB41 (l : R) : Matrix (Fin 4) (Fin 4) R :=
  single 0 2 l + single 2 3 1 + single 3 1 1

/-- Parameter-free companion matrix associated with `jordanFourFour` having entries `1` at
`(0, 2)` and `(2, 3)`. -/
def canonicalB42 : Matrix (Fin 4) (Fin 4) R := single 0 2 1 + single 2 3 1

/-- Parameter-free companion matrix associated with `jordanFourFour` having entries `1` at
`(0, 2)` and `(3, 1)`. -/
def canonicalB43 : Matrix (Fin 4) (Fin 4) R := single 0 2 1 + single 3 1 1

theorem canonicalB11_def (l m n : R) :
    canonicalB11 l m n =
      single 0 1 l + single 1 2 l + single 2 3 l + single 0 2 m + single 1 3 m + single 0 3 n := by
  rfl
theorem canonicalB21_def (l m : R) :
    canonicalB21 l m = single 0 1 l + single 1 2 l + single 0 3 m + single 3 2 1 := by rfl
theorem canonicalB22_def (l : R) :
    canonicalB22 l = single 0 1 l + single 1 2 l + single 0 3 1 := by rfl
theorem canonicalB31_def (l m : R) :
    canonicalB31 l m = single 0 2 1 + single 1 3 1 + single 2 1 l + single 2 3 m := by rfl
theorem canonicalB32_def (l : R) :
    canonicalB32 l = single 0 1 l + single 0 3 1 + single 2 3 l := by rfl
theorem canonicalB41_def (l : R) :
    canonicalB41 l = single 0 2 l + single 2 3 1 + single 3 1 1 := by rfl
theorem canonicalB42_def : canonicalB42 (R := R) = single 0 2 1 + single 2 3 1 := by rfl
theorem canonicalB43_def : canonicalB43 (R := R) = single 0 2 1 + single 3 1 1 := by rfl

@[simp, grind =] theorem canonicalB11_apply (l m n : R) (i j : Fin 4) :
    canonicalB11 l m n i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 3) then l
      else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) then m
      else if i.1 = 0 ∧ j.1 = 3 then n else 0 := by
  fin_cases i <;> fin_cases j <;> simp [canonicalB11]

@[simp, grind =] theorem canonicalB21_apply (l m : R) (i j : Fin 4) :
    canonicalB21 l m i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) then l
      else if i.1 = 0 ∧ j.1 = 3 then m
      else if i.1 = 3 ∧ j.1 = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [canonicalB21]

@[simp, grind =] theorem canonicalB22_apply (l : R) (i j : Fin 4) :
    canonicalB22 l i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) then l
      else if i.1 = 0 ∧ j.1 = 3 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [canonicalB22]

@[simp, grind =] theorem canonicalB31_apply (l m : R) (i j : Fin 4) :
    canonicalB31 l m i j =
      if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 1 ∧ j.1 = 3) then 1
      else if i.1 = 2 ∧ j.1 = 1 then l
      else if i.1 = 2 ∧ j.1 = 3 then m else 0 := by
  fin_cases i <;> fin_cases j <;> simp [canonicalB31]

@[simp, grind =] theorem canonicalB32_apply (l : R) (i j : Fin 4) :
    canonicalB32 l i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 2 ∧ j.1 = 3) then l
      else if i.1 = 0 ∧ j.1 = 3 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [canonicalB32]

@[simp, grind =] theorem canonicalB41_apply (l : R) (i j : Fin 4) :
    canonicalB41 l i j =
      if i.1 = 0 ∧ j.1 = 2 then l
      else if (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 1) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [canonicalB41]

@[simp, grind =] theorem canonicalB42_apply (i j : Fin 4) :
    canonicalB42 (R := R) i j = if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 3) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [canonicalB42]

@[simp, grind =] theorem canonicalB43_apply (i j : Fin 4) :
    canonicalB43 (R := R) i j = if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 3 ∧ j.1 = 1) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [canonicalB43]

/-- Three-parameter canonical pair `(jordanFourOne, canonicalB11 l m n)`. -/
def canonicalPair11 (l m n : R) : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourOne, canonicalB11 l m n)

/-- First canonical pair `(jordanFourTwo, canonicalB21 l m)` with first component
`jordanFourTwo`. -/
def canonicalPair21 (l m : R) : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourTwo, canonicalB21 l m)

/-- Second canonical pair `(jordanFourTwo, canonicalB22 l)` with first component
`jordanFourTwo`. -/
def canonicalPair22 (l : R) : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourTwo, canonicalB22 l)

/-- First canonical pair `(jordanFourThree, canonicalB31 l m)` with first component
`jordanFourThree`. -/
def canonicalPair31 (l m : R) : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourThree, canonicalB31 l m)

/-- Second canonical pair `(jordanFourThree, canonicalB32 l)` with first component
`jordanFourThree`. -/
def canonicalPair32 (l : R) : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourThree, canonicalB32 l)

/-- One-parameter canonical pair `(jordanFourFour, canonicalB41 l)` with first component
`jordanFourFour`. -/
def canonicalPair41 (l : R) : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourFour, canonicalB41 l)

/-- First parameter-free canonical pair `(jordanFourFour, canonicalB42)` with first component
`jordanFourFour`. -/
def canonicalPair42 : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourFour (R := R), canonicalB42)

/-- Second parameter-free canonical pair `(jordanFourFour, canonicalB43)` with first component
`jordanFourFour`. -/
def canonicalPair43 : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourFour (R := R), canonicalB43)

/-- Parameter-free canonical pair `(jordanFourFive, jordanFourOne)` with zero first component. -/
def canonicalPair51 : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R :=
  (jordanFourFive (R := R), jordanFourOne)

theorem canonicalPair11_def (l m n : R) :
    canonicalPair11 l m n = (jordanFourOne, canonicalB11 l m n) := by rfl
theorem canonicalPair21_def (l m : R) :
    canonicalPair21 l m = (jordanFourTwo, canonicalB21 l m) := by rfl
theorem canonicalPair22_def (l : R) :
    canonicalPair22 l = (jordanFourTwo, canonicalB22 l) := by rfl
theorem canonicalPair31_def (l m : R) :
    canonicalPair31 l m = (jordanFourThree, canonicalB31 l m) := by rfl
theorem canonicalPair32_def (l : R) :
    canonicalPair32 l = (jordanFourThree, canonicalB32 l) := by rfl
theorem canonicalPair41_def (l : R) :
    canonicalPair41 l = (jordanFourFour, canonicalB41 l) := by rfl
theorem canonicalPair42_def : canonicalPair42 (R := R) = (jordanFourFour, canonicalB42) := by rfl
theorem canonicalPair43_def : canonicalPair43 (R := R) = (jordanFourFour, canonicalB43) := by rfl
theorem canonicalPair51_def : canonicalPair51 (R := R) = (jordanFourFive, jordanFourOne) := by rfl

@[simp, grind =]
theorem canonicalPair11_fst (l m n : R) : (canonicalPair11 l m n).1 = jordanFourOne := by rfl
@[simp, grind =]
theorem canonicalPair11_snd (l m n : R) : (canonicalPair11 l m n).2 = canonicalB11 l m n := by rfl
@[simp, grind =]
theorem canonicalPair21_fst (l m : R) : (canonicalPair21 l m).1 = jordanFourTwo := by rfl
@[simp, grind =]
theorem canonicalPair21_snd (l m : R) : (canonicalPair21 l m).2 = canonicalB21 l m := by rfl
@[simp, grind =]
theorem canonicalPair22_fst (l : R) : (canonicalPair22 l).1 = jordanFourTwo := by rfl
@[simp, grind =]
theorem canonicalPair22_snd (l : R) : (canonicalPair22 l).2 = canonicalB22 l := by rfl
@[simp, grind =]
theorem canonicalPair31_fst (l m : R) : (canonicalPair31 l m).1 = jordanFourThree := by rfl
@[simp, grind =]
theorem canonicalPair31_snd (l m : R) : (canonicalPair31 l m).2 = canonicalB31 l m := by rfl
@[simp, grind =]
theorem canonicalPair32_fst (l : R) : (canonicalPair32 l).1 = jordanFourThree := by rfl
@[simp, grind =]
theorem canonicalPair32_snd (l : R) : (canonicalPair32 l).2 = canonicalB32 l := by rfl
@[simp, grind =]
theorem canonicalPair41_fst (l : R) : (canonicalPair41 l).1 = jordanFourFour := by rfl
@[simp, grind =]
theorem canonicalPair41_snd (l : R) : (canonicalPair41 l).2 = canonicalB41 l := by rfl
@[simp, grind =]
theorem canonicalPair42_fst : (canonicalPair42 (R := R)).1 = jordanFourFour := by rfl
@[simp, grind =]
theorem canonicalPair42_snd : (canonicalPair42 (R := R)).2 = canonicalB42 := by rfl
@[simp, grind =]
theorem canonicalPair43_fst : (canonicalPair43 (R := R)).1 = jordanFourFour := by rfl
@[simp, grind =]
theorem canonicalPair43_snd : (canonicalPair43 (R := R)).2 = canonicalB43 := by rfl
@[simp, grind =]
theorem canonicalPair51_fst : (canonicalPair51 (R := R)).1 = jordanFourFive := by rfl
@[simp, grind =]
theorem canonicalPair51_snd : (canonicalPair51 (R := R)).2 = jordanFourOne := by rfl

variable (R) in
/-- The set of all canonical pairs of commuting nilpotent `4 × 4` matrices over `R`. -/
def canonicalForms4 : Set (Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R) :=
  {P | (∃ l m n : R, P = canonicalPair11 l m n) ∨ (∃ l m : R, P = canonicalPair21 l m) ∨
       (∃ l : R, P = canonicalPair22 l) ∨ (∃ l m : R, P = canonicalPair31 l m) ∨
       (∃ l : R, P = canonicalPair32 l) ∨ (∃ l : R, P = canonicalPair41 l) ∨
       P = canonicalPair42 ∨ P = canonicalPair43 ∨ P = canonicalPair51}

theorem canonicalForms4_def (S : Type*) [Semiring S] :
    canonicalForms4 S =
      {P | (∃ l m n : S, P = canonicalPair11 l m n) ∨ (∃ l m : S, P = canonicalPair21 l m) ∨
           (∃ l : S, P = canonicalPair22 l) ∨ (∃ l m : S, P = canonicalPair31 l m) ∨
           (∃ l : S, P = canonicalPair32 l) ∨ (∃ l : S, P = canonicalPair41 l) ∨
           P = canonicalPair42 ∨ P = canonicalPair43 ∨ P = canonicalPair51} := by rfl

@[simp, grind =]
theorem mem_canonicalForms4_iff {P : Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R} :
    P ∈ canonicalForms4 R ↔
      (∃ l m n : R, P = canonicalPair11 l m n) ∨ (∃ l m : R, P = canonicalPair21 l m) ∨
      (∃ l : R, P = canonicalPair22 l) ∨ (∃ l m : R, P = canonicalPair31 l m) ∨
      (∃ l : R, P = canonicalPair32 l) ∨ (∃ l : R, P = canonicalPair41 l) ∨
      P = canonicalPair42 ∨ P = canonicalPair43 ∨ P = canonicalPair51 := by rfl

end CanonicalForms

/-- Parameter space indexing the nine affine cell families of canonical `4 × 4` commuting nilpotent
matrix pairs over `R`. -/
inductive CanonicalParam4 (R : Type*)
  /-- Three-parameter family associated with `jordanFourOne`. -/
  | form11 (l m n : R)
  /-- Two-parameter family associated with `jordanFourTwo`. -/
  | form21 (l m : R)
  /-- One-parameter family associated with `jordanFourTwo`. -/
  | form22 (l : R)
  /-- Two-parameter family associated with `jordanFourThree`. -/
  | form31 (l m : R)
  /-- One-parameter family associated with `jordanFourThree`. -/
  | form32 (l : R)
  /-- One-parameter family associated with `jordanFourFour`. -/
  | form41 (l : R)
  /-- First zero-parameter canonical pair associated with `jordanFourFour`. -/
  | form42
  /-- Second zero-parameter canonical pair associated with `jordanFourFour`. -/
  | form43
  /-- Zero-parameter canonical pair associated with `jordanFourFive`. -/
  | form51

private lemma pair_fst_entry {α : Type*} {P Q : Matrix (Fin 4) (Fin 4) α × Matrix (Fin 4) (Fin 4) α}
    (h : P = Q) (i j : Fin 4) : P.1 i j = Q.1 i j :=
  congr_fun (congr_fun (congr_arg Prod.fst h) i) j

private lemma pair_snd_entry {α : Type*} {P Q : Matrix (Fin 4) (Fin 4) α × Matrix (Fin 4) (Fin 4) α}
    (h : P = Q) (i j : Fin 4) : P.2 i j = Q.2 i j :=
  congr_fun (congr_fun (congr_arg Prod.snd h) i) j

section CanonicalParamAPI

variable {R : Type*} [Semiring R]

/-- Evaluation map sending each canonical parameter in `CanonicalParam4 R` to the corresponding
pair of `4 × 4` matrices over `R`. -/
def toCanonicalPair4 : CanonicalParam4 R → Matrix (Fin 4) (Fin 4) R × Matrix (Fin 4) (Fin 4) R
  | .form11 l m n => canonicalPair11 l m n
  | .form21 l m => canonicalPair21 l m
  | .form22 l => canonicalPair22 l
  | .form31 l m => canonicalPair31 l m
  | .form32 l => canonicalPair32 l
  | .form41 l => canonicalPair41 l
  | .form42 => canonicalPair42
  | .form43 => canonicalPair43
  | .form51 => canonicalPair51

/-- Definitional unfolding of `toCanonicalPair4`. -/
theorem toCanonicalPair4_def (p : CanonicalParam4 R) :
    toCanonicalPair4 p =
      match p with
      | .form11 l m n => canonicalPair11 l m n
      | .form21 l m => canonicalPair21 l m
      | .form22 l => canonicalPair22 l
      | .form31 l m => canonicalPair31 l m
      | .form32 l => canonicalPair32 l
      | .form41 l => canonicalPair41 l
      | .form42 => canonicalPair42
      | .form43 => canonicalPair43
      | .form51 => canonicalPair51 := by rfl

@[simp, grind =] theorem toCanonicalPair4_form11 (l m n : R) :
    toCanonicalPair4 (.form11 l m n) = canonicalPair11 l m n := by rfl
@[simp, grind =] theorem toCanonicalPair4_form21 (l m : R) :
    toCanonicalPair4 (.form21 l m) = canonicalPair21 l m := by rfl
@[simp, grind =] theorem toCanonicalPair4_form22 (l : R) :
    toCanonicalPair4 (.form22 l) = canonicalPair22 l := by rfl
@[simp, grind =] theorem toCanonicalPair4_form31 (l m : R) :
    toCanonicalPair4 (.form31 l m) = canonicalPair31 l m := by rfl
@[simp, grind =] theorem toCanonicalPair4_form32 (l : R) :
    toCanonicalPair4 (.form32 l) = canonicalPair32 l := by rfl
@[simp, grind =] theorem toCanonicalPair4_form41 (l : R) :
    toCanonicalPair4 (.form41 l) = canonicalPair41 l := by rfl
@[simp, grind =] theorem toCanonicalPair4_form42 :
    toCanonicalPair4 (.form42 : CanonicalParam4 R) = canonicalPair42 := by rfl
@[simp, grind =] theorem toCanonicalPair4_form43 :
    toCanonicalPair4 (.form43 : CanonicalParam4 R) = canonicalPair43 := by rfl
@[simp, grind =] theorem toCanonicalPair4_form51 :
    toCanonicalPair4 (.form51 : CanonicalParam4 R) = canonicalPair51 := by rfl

/-- The range of `toCanonicalPair4` equals the canonical form set `canonicalForms4 R`. -/
theorem range_toCanonicalPair4 : Set.range (toCanonicalPair4 (R := R)) = canonicalForms4 R := by
  ext P
  simp only [Set.mem_range, mem_canonicalForms4_iff]
  constructor
  · rintro ⟨p, rfl⟩
    cases p <;> simp
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, rfl⟩ | ⟨l, rfl⟩ | ⟨l, m, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ |
        rfl | rfl | rfl)
    · exact ⟨.form11 l m n, by rfl⟩
    · exact ⟨.form21 l m, by rfl⟩
    · exact ⟨.form22 l, by rfl⟩
    · exact ⟨.form31 l m, by rfl⟩
    · exact ⟨.form32 l, by rfl⟩
    · exact ⟨.form41 l, by rfl⟩
    · exact ⟨.form42, by rfl⟩
    · exact ⟨.form43, by rfl⟩
    · exact ⟨.form51, by rfl⟩

/-- Over any nontrivial semiring `R`, the canonical parameterization `toCanonicalPair4` is
injective: distinct canonical cells and distinct parameter tuples yield distinct matrix pairs. -/
theorem toCanonicalPair4_injective [Nontrivial R] :
    Function.Injective (toCanonicalPair4 (R := R)) := by
  intro p q h
  cases p <;> cases q <;>
    (have h1 := pair_fst_entry h 0 1; simp at h1) <;>
    (have h2 := pair_fst_entry h 1 2; simp at h2) <;>
    (have h3 := pair_fst_entry h 2 3; simp at h3) <;>
    (have h4 := pair_snd_entry h 3 2; simp at h4) <;>
    (have h5 := pair_snd_entry h 0 2; simp at h5) <;>
    (have h6 := pair_snd_entry h 3 1; simp at h6) <;>
    (have h7 := pair_snd_entry h 2 3; simp at h7) <;>
    try rfl
  · simp only [CanonicalParam4.form11.injEq]
    exact ⟨by simpa using pair_snd_entry h 0 1, by simpa using pair_snd_entry h 0 2,
      by simpa using pair_snd_entry h 0 3⟩
  · simp only [CanonicalParam4.form21.injEq]
    exact ⟨by simpa using pair_snd_entry h 0 1, by simpa using pair_snd_entry h 0 3⟩
  · simp only [CanonicalParam4.form22.injEq]; simpa using pair_snd_entry h 0 1
  · simp only [CanonicalParam4.form31.injEq]
    exact ⟨by simpa using pair_snd_entry h 2 1, by simpa using pair_snd_entry h 2 3⟩
  · simp only [CanonicalParam4.form32.injEq]; simpa using pair_snd_entry h 0 1
  · simp only [CanonicalParam4.form41.injEq]; simpa using pair_snd_entry h 0 2

@[simp, grind =]
theorem toCanonicalPair4_inj [Nontrivial R] {p q : CanonicalParam4 R} :
    toCanonicalPair4 p = toCanonicalPair4 q ↔ p = q :=
  toCanonicalPair4_injective.eq_iff

end CanonicalParamAPI

section CellDecomposition

/-- Equivalence identifying `CanonicalParam4 R` with the disjoint union of nine affine cells
`R³ ⊔ R² ⊔ R ⊔ R² ⊔ R ⊔ R ⊔ R⁰ ⊔ R⁰ ⊔ R⁰`. -/
def canonicalParam4EquivCells (R : Type*) :
    CanonicalParam4 R ≃
      (R × R × R) ⊕ (R × R) ⊕ R ⊕ (R × R) ⊕ R ⊕ R ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .form11 l m n => Sum.inl (l, m, n)
    | .form21 l m => Sum.inr (Sum.inl (l, m))
    | .form22 l => Sum.inr (Sum.inr (Sum.inl l))
    | .form31 l m => Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, m))))
    | .form32 l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))
    | .form41 l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))))
    | .form42 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
    | .form43 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
    | .form51 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))
  invFun
    | Sum.inl (l, m, n) => .form11 l m n
    | Sum.inr (Sum.inl (l, m)) => .form21 l m
    | Sum.inr (Sum.inr (Sum.inl l)) => .form22 l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, m)))) => .form31 l m
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) => .form32 l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))) => .form41 l
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) => .form42
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) => .form43
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) => .form51
  left_inv p := by cases p <;> rfl
  right_inv x := by
    rcases x with ⟨l, m, n⟩ | ⟨l, m⟩ | l | ⟨l, m⟩ | l | l | ⟨⟩ | ⟨⟩ | ⟨⟩ <;> rfl

@[simp, grind =] theorem canonicalParam4EquivCells_form11 {R : Type*} (l m n : R) :
    canonicalParam4EquivCells R (.form11 l m n) = Sum.inl (l, m, n) := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_form21 {R : Type*} (l m : R) :
    canonicalParam4EquivCells R (.form21 l m) = Sum.inr (Sum.inl (l, m)) := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_form22 {R : Type*} (l : R) :
    canonicalParam4EquivCells R (.form22 l) = Sum.inr (Sum.inr (Sum.inl l)) := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_form31 {R : Type*} (l m : R) :
    canonicalParam4EquivCells R (.form31 l m) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, m)))) := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_form32 {R : Type*} (l : R) :
    canonicalParam4EquivCells R (.form32 l) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_form41 {R : Type*} (l : R) :
    canonicalParam4EquivCells R (.form41 l) =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))) := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_form42 {R : Type*} :
    canonicalParam4EquivCells R .form42 =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_form43 {R : Type*} :
    canonicalParam4EquivCells R .form43 =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_form51 {R : Type*} :
    canonicalParam4EquivCells R .form51 =
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))) := by rfl

@[simp, grind =] theorem canonicalParam4EquivCells_symm_inl {R : Type*} (l m n : R) :
    (canonicalParam4EquivCells R).symm (Sum.inl (l, m, n)) = .form11 l m n := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_symm_inr_inl {R : Type*} (l m : R) :
    (canonicalParam4EquivCells R).symm (Sum.inr (Sum.inl (l, m))) = .form21 l m := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_symm_inr_inr_inl {R : Type*} (l : R) :
    (canonicalParam4EquivCells R).symm (Sum.inr (Sum.inr (Sum.inl l))) = .form22 l := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_symm_form31 {R : Type*} (l m : R) :
    (canonicalParam4EquivCells R).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, m))))) =
      .form31 l m := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_symm_form32 {R : Type*} (l : R) :
    (canonicalParam4EquivCells R).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l))))) =
      .form32 l := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_symm_form41 {R : Type*} (l : R) :
    (canonicalParam4EquivCells R).symm
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))))) = .form41 l := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_symm_form42 {R : Type*} :
    (canonicalParam4EquivCells R).symm
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))) = .form42 := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_symm_form43 {R : Type*} :
    (canonicalParam4EquivCells R).symm
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) =
        .form43 := by rfl
@[simp, grind =] theorem canonicalParam4EquivCells_symm_form51 {R : Type*} :
    (canonicalParam4EquivCells R).symm
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))) =
        .form51 := by rfl

end CellDecomposition

end Papers.arxiv_2303_15862
