module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danielle Bowerman, Nicholas Fleece, Matt
   Insall, "Introducing n-Magic Groups and Characterizing 3-Magic Finitely Generated Abelian
   Groups", arXiv:2308.01858 (v1), https://arxiv.org/abs/2308.01858v1
   (DOI: 10.32037/agta-2025-014). Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Magic Squares in Magmas, Monoids, and Groups

This module formalizes the foundational definitions and general structural theorems for `n × n`
magic squares over multiplicative structures (magmas, monoids, and groups) from Sections 1 and 2
of Danielle Bowerman, Nicholas Fleece, and Matt Insall, *Introducing `n`-Magic Groups and
Characterizing `3`-Magic Finitely Generated Abelian Groups* (`arXiv:2308.01858v1`).

To unify group-theoretic magic squares with cancellation magmas (`[Mul M] [IsCancelMul M]`),
row, column, diagonal, and anti-diagonal products are defined via a left-associated nonempty
product `finMulProd` over `[Mul G]`, and linked over `[Monoid G]` and `[CommMonoid G]` to list
and `Finset` products (`rowProd`, `colProd`, `diagProd`, `antiDiagProd`). We establish the
cardinality lower bound `n ^ 2 ≤ |G|`, subgroup and injective-homomorphism inheritance, and the
non-existence of `2`-magic cancellation magmas and groups.

## Main declarations

* `finMulProd`: left-associated product `f 0 * f 1 * ⋯ * f (n - 1)` of a nonempty `Fin n` tuple
  in `[Mul G]`, with `finMulProd_eq_list_prod` and `finMulProd_eq_finset_prod`.
* `IsMagicSquareWith`, `IsMagicSquare`, `IsMagic`: `n × n` magic squares with a prescribed or
  existential magic product, and the predicate that `G` is `n`-magic.
* `rowProd`, `colProd`, `diagProd`, `antiDiagProd`: total row, column, main-diagonal, and
  anti-diagonal products over `[Monoid G]`.
* `pow_two_le_enatCard_of_isMagic`, `pow_two_le_card_of_isMagic`: minimum group order bound
  `n ^ 2 ≤ |G|` for `n`-magic groups.
* `isMagic_of_subgroup`: inheritance of `IsMagic` from subgroups.
* `not_isMagic_two_of_isLeftCancelMul`, `not_isMagic_two_of_isCancelMul`, `not_isMagic_two`:
  impossibility of `2`-magic left-cancellative magmas, cancellative magmas, and groups.

## Source correspondence

* Definition 1.1: `finMulProd`, `IsMagicSquareWith`, `IsMagicSquare`,
  `rowProd`, `colProd`, `diagProd`, `antiDiagProd`, `IsMagic`.
* Proposition 2.1: `pow_two_le_enatCard_of_isMagic`,
  `pow_two_le_card_of_isMagic`.
* Proposition 2.2: `isMagic_of_subgroup`.
* Theorem 2.3: `not_isMagic_two`.
* Corollary 2.4: `not_isMagic_two_of_isLeftCancelMul`,
  `not_isMagic_two_of_isCancelMul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01858

/-! ### Nonempty left-associated `Fin n` products -/

/-- Left-associated product `f 0 * f 1 * ⋯ * f (n - 1)` of a nonempty `Fin n`-indexed family in
a type equipped with multiplication. -/
def finMulProd {G : Type*} [Mul G] : ∀ {n : ℕ}, 0 < n → (Fin n → G) → G
  | 0, hn, _ => absurd hn (Nat.not_lt_zero 0)
  | 1, _, f => f 0
  | n + 2, _, f =>
    finMulProd (Nat.succ_pos n) (fun i ↦ f i.castSucc) * f (Fin.last (n + 1))

@[simp, grind =]
theorem finMulProd_one {G : Type*} [Mul G] (hn : 0 < 1) (f : Fin 1 → G) :
    finMulProd hn f = f 0 := by
  rfl

/-- Step recurrence peeling off the last factor of `finMulProd` when `0 < n`. -/
theorem finMulProd_succ {G : Type*} [Mul G] {n : ℕ} (hn : 0 < n) (hn' : 0 < n + 1)
    (f : Fin (n + 1) → G) :
    finMulProd hn' f = finMulProd hn (fun i ↦ f i.castSucc) * f (Fin.last n) := by
  cases n with
  | zero => exact absurd hn (Nat.not_lt_zero 0)
  | succ k => rfl

@[simp, grind =]
theorem finMulProd_two {G : Type*} [Mul G] (hn : 0 < 2) (f : Fin 2 → G) :
    finMulProd hn f = f 0 * f 1 := by
  rfl

@[simp, grind =]
theorem finMulProd_three {G : Type*} [Mul G] (hn : 0 < 3) (f : Fin 3 → G) :
    finMulProd hn f = f 0 * f 1 * f 2 := by
  rfl

/-- Over a monoid, `finMulProd` agrees with the ordered list product over `List.finRange n`. -/
theorem finMulProd_eq_list_prod {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (hn : 0 < n) (f : Fin n → G),
      finMulProd hn f = ((List.finRange n).map f).prod
  | 0, hn, _ => absurd hn (Nat.not_lt_zero 0)
  | 1, _, f => by simp [List.finRange_succ]
  | n + 2, hn, f => by
    rw [finMulProd_succ (Nat.succ_pos n) hn, finMulProd_eq_list_prod (Nat.succ_pos n),
      List.finRange_succ_last (n := n + 1), List.map_append, List.map_map, List.map_singleton,
      List.prod_append, List.prod_singleton]
    rfl

/-- Over a commutative monoid, `finMulProd` agrees with `∏ i : Fin n, f i`. -/
theorem finMulProd_eq_finset_prod {G : Type*} [CommMonoid G] {n : ℕ} (hn : 0 < n)
    (f : Fin n → G) :
    finMulProd hn f = ∏ i : Fin n, f i := by
  rw [finMulProd_eq_list_prod hn, ← Fin.prod_univ_def]

/-- Multiplicative homomorphisms preserve `finMulProd`. -/
theorem map_finMulProd_mulHom {G H : Type*} [Mul G] [Mul H] (φ : G →ₙ* H) :
    ∀ {n : ℕ} (hn : 0 < n) (f : Fin n → G),
      φ (finMulProd hn f) = finMulProd hn (fun i ↦ φ (f i))
  | 0, hn, _ => absurd hn (Nat.not_lt_zero 0)
  | 1, _, _ => by rfl
  | n + 2, hn, f => by
    rw [finMulProd_succ (Nat.succ_pos n) hn, finMulProd_succ (Nat.succ_pos n) hn, map_mul,
      map_finMulProd_mulHom φ (Nat.succ_pos n)]

/-- Monoid homomorphisms preserve `finMulProd`. -/
theorem map_finMulProd_monoidHom {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) {n : ℕ}
    (hn : 0 < n) (f : Fin n → G) :
    φ (finMulProd hn f) = finMulProd hn (fun i ↦ φ (f i)) :=
  map_finMulProd_mulHom φ.toMulHom hn f

/-- Multiplicative equivalences preserve `finMulProd`. -/
theorem map_finMulProd_mulEquiv {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) {n : ℕ}
    (hn : 0 < n) (f : Fin n → G) :
    e (finMulProd hn f) = finMulProd hn (fun i ↦ e (f i)) :=
  map_finMulProd_mulHom e.toMulHom hn f

/-! ### Magic squares and `n`-magic structures -/

/-- An `n × n` matrix `M` over `[Mul G]` is a magic square with magic product `s` if `0 < n`,
all `n ^ 2` entries of `M` are pairwise distinct, and every row product (left-to-right), column
product (top-to-bottom), main-diagonal product, and anti-diagonal product
`M (n - 1) 0 * M (n - 2) 1 * ⋯ * M 0 (n - 1)` equals `s`. -/
def IsMagicSquareWith {G : Type*} [Mul G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) (s : G) : Prop :=
  ∃ hn : 0 < n,
    Function.Injective (Function.uncurry M) ∧
    (∀ i : Fin n, finMulProd hn (fun j ↦ M i j) = s) ∧
    (∀ j : Fin n, finMulProd hn (fun i ↦ M i j) = s) ∧
    finMulProd hn (fun i ↦ M i i) = s ∧
    finMulProd hn (fun j ↦ M j.rev j) = s

theorem isMagicSquareWith_def {G : Type*} [Mul G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G)
    (s : G) :
    IsMagicSquareWith M s ↔
      ∃ hn : 0 < n,
        Function.Injective (Function.uncurry M) ∧
        (∀ i : Fin n, finMulProd hn (fun j ↦ M i j) = s) ∧
        (∀ j : Fin n, finMulProd hn (fun i ↦ M i j) = s) ∧
        finMulProd hn (fun i ↦ M i i) = s ∧
        finMulProd hn (fun j ↦ M j.rev j) = s := by
  rfl

/-- An `n × n` matrix `M` over `[Mul G]` is a magic square if it admits a common magic product
across all rows, columns, and both diagonals with pairwise distinct entries. -/
def IsMagicSquare {G : Type*} [Mul G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) : Prop :=
  ∃ s : G, IsMagicSquareWith M s

theorem isMagicSquare_def {G : Type*} [Mul G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) :
    IsMagicSquare M ↔ ∃ s : G, IsMagicSquareWith M s := by
  rfl

/-- Every magic square with magic product `s` has positive side length `0 < n`. -/
theorem IsMagicSquareWith.pos {G : Type*} [Mul G] {n : ℕ} {M : Matrix (Fin n) (Fin n) G} {s : G}
    (hM : IsMagicSquareWith M s) : 0 < n :=
  hM.1

/-- Every magic square has positive side length `0 < n`. -/
theorem IsMagicSquare.pos {G : Type*} [Mul G] {n : ℕ} {M : Matrix (Fin n) (Fin n) G}
    (hM : IsMagicSquare M) : 0 < n := by
  obtain ⟨_, hs⟩ := hM
  exact hs.pos

/-- The entries `(i, j) ↦ M i j` of a magic square with magic product `s` are pairwise distinct. -/
theorem IsMagicSquareWith.injective_uncurry {G : Type*} [Mul G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} {s : G} (hM : IsMagicSquareWith M s) :
    Function.Injective (Function.uncurry M) :=
  hM.2.1

/-- The entries `(i, j) ↦ M i j` of a magic square are pairwise distinct. -/
theorem IsMagicSquare.injective_uncurry {G : Type*} [Mul G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} (hM : IsMagicSquare M) :
    Function.Injective (Function.uncurry M) := by
  obtain ⟨_, hs⟩ := hM
  exact hs.injective_uncurry

/-- Forgetting the explicit magic product yields `IsMagicSquare M`. -/
theorem IsMagicSquareWith.isMagicSquare {G : Type*} [Mul G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} {s : G} (hM : IsMagicSquareWith M s) :
    IsMagicSquare M :=
  ⟨s, hM⟩

/-- Mapping a magic square through an injective multiplicative homomorphism preserves the magic
square structure and maps the magic product accordingly. -/
theorem IsMagicSquareWith.map_of_injective {G H : Type*} [Mul G] [Mul H] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} {s : G} (hM : IsMagicSquareWith M s) {φ : G →ₙ* H}
    (hφ : Function.Injective φ) :
    IsMagicSquareWith (M.map φ) (φ s) := by
  obtain ⟨hn, hinj, hrow, hcol, hdiag, hanti⟩ := hM
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    apply hinj
    apply hφ
    simpa [Function.uncurry] using hpq
  · intro i
    simpa [← map_finMulProd_mulHom φ hn] using congrArg φ (hrow i)
  · intro j
    simpa [← map_finMulProd_mulHom φ hn] using congrArg φ (hcol j)
  · simpa [← map_finMulProd_mulHom φ hn] using congrArg φ hdiag
  · simpa [← map_finMulProd_mulHom φ hn] using congrArg φ hanti

/-- Mapping a magic square through an injective multiplicative homomorphism yields a magic
square. -/
theorem IsMagicSquare.map_of_injective {G H : Type*} [Mul G] [Mul H] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} (hM : IsMagicSquare M) {φ : G →ₙ* H}
    (hφ : Function.Injective φ) :
    IsMagicSquare (M.map φ) := by
  obtain ⟨s, hs⟩ := hM
  exact ⟨φ s, hs.map_of_injective hφ⟩

/-- Left-to-right ordered product of row `i` of an `n × n` matrix over a monoid. -/
def rowProd {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) (i : Fin n) : G :=
  ((List.finRange n).map (fun j ↦ M i j)).prod

theorem rowProd_def {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) (i : Fin n) :
    rowProd M i = ((List.finRange n).map (fun j ↦ M i j)).prod := by
  rfl

/-- Top-to-bottom ordered product of column `j` of an `n × n` matrix over a monoid. -/
def colProd {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) (j : Fin n) : G :=
  ((List.finRange n).map (fun i ↦ M i j)).prod

theorem colProd_def {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) (j : Fin n) :
    colProd M j = ((List.finRange n).map (fun i ↦ M i j)).prod := by
  rfl

/-- Main-diagonal ordered product `M 0 0 * M 1 1 * ⋯ * M (n - 1) (n - 1)` over a monoid. -/
def diagProd {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) : G :=
  ((List.finRange n).map (fun i ↦ M i i)).prod

theorem diagProd_def {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) :
    diagProd M = ((List.finRange n).map (fun i ↦ M i i)).prod := by
  rfl

/-- Anti-diagonal ordered product `M (n - 1) 0 * M (n - 2) 1 * ⋯ * M 0 (n - 1)` over a monoid. -/
def antiDiagProd {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) : G :=
  ((List.finRange n).map (fun j ↦ M j.rev j)).prod

theorem antiDiagProd_def {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) :
    antiDiagProd M = ((List.finRange n).map (fun j ↦ M j.rev j)).prod := by
  rfl

@[simp, grind =]
theorem rowProd_two {G : Type*} [Monoid G] (M : Matrix (Fin 2) (Fin 2) G) (i : Fin 2) :
    rowProd M i = M i 0 * M i 1 := by
  simp [rowProd, List.finRange_succ]

@[simp, grind =]
theorem colProd_two {G : Type*} [Monoid G] (M : Matrix (Fin 2) (Fin 2) G) (j : Fin 2) :
    colProd M j = M 0 j * M 1 j := by
  simp [colProd, List.finRange_succ]

@[simp, grind =]
theorem diagProd_two {G : Type*} [Monoid G] (M : Matrix (Fin 2) (Fin 2) G) :
    diagProd M = M 0 0 * M 1 1 := by
  simp [diagProd, List.finRange_succ]

@[simp, grind =]
theorem antiDiagProd_two {G : Type*} [Monoid G] (M : Matrix (Fin 2) (Fin 2) G) :
    antiDiagProd M = M 1 0 * M 0 1 := by
  simp [antiDiagProd, List.finRange_succ]

@[simp, grind =]
theorem rowProd_three {G : Type*} [Monoid G] (M : Matrix (Fin 3) (Fin 3) G) (i : Fin 3) :
    rowProd M i = M i 0 * M i 1 * M i 2 := by
  simp [rowProd, List.finRange_succ, mul_assoc]

@[simp, grind =]
theorem colProd_three {G : Type*} [Monoid G] (M : Matrix (Fin 3) (Fin 3) G) (j : Fin 3) :
    colProd M j = M 0 j * M 1 j * M 2 j := by
  simp [colProd, List.finRange_succ, mul_assoc]

@[simp, grind =]
theorem diagProd_three {G : Type*} [Monoid G] (M : Matrix (Fin 3) (Fin 3) G) :
    diagProd M = M 0 0 * M 1 1 * M 2 2 := by
  simp [diagProd, List.finRange_succ, mul_assoc]

@[simp, grind =]
theorem antiDiagProd_three {G : Type*} [Monoid G] (M : Matrix (Fin 3) (Fin 3) G) :
    antiDiagProd M = M 2 0 * M 1 1 * M 0 2 := by
  simp [antiDiagProd, List.finRange_succ, mul_assoc]

/-- Over a commutative monoid, `rowProd M i` equals `∏ j : Fin n, M i j`. -/
theorem rowProd_eq_prod {G : Type*} [CommMonoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G)
    (i : Fin n) :
    rowProd M i = ∏ j : Fin n, M i j :=
  (Fin.prod_univ_def _).symm

/-- Over a commutative monoid, `colProd M j` equals `∏ i : Fin n, M i j`. -/
theorem colProd_eq_prod {G : Type*} [CommMonoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G)
    (j : Fin n) :
    colProd M j = ∏ i : Fin n, M i j :=
  (Fin.prod_univ_def _).symm

/-- Over a commutative monoid, `diagProd M` equals `∏ i : Fin n, M i i`. -/
theorem diagProd_eq_prod {G : Type*} [CommMonoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) :
    diagProd M = ∏ i : Fin n, M i i :=
  (Fin.prod_univ_def _).symm

/-- Over a commutative monoid, `antiDiagProd M` equals `∏ j : Fin n, M j.rev j`. -/
theorem antiDiagProd_eq_prod {G : Type*} [CommMonoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) :
    antiDiagProd M = ∏ j : Fin n, M j.rev j :=
  (Fin.prod_univ_def _).symm

/-- Characterization of `IsMagicSquareWith M s` over `[Monoid G]` in terms of `rowProd`,
`colProd`, `diagProd`, and `antiDiagProd`. -/
theorem isMagicSquareWith_iff {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G)
    (s : G) :
    IsMagicSquareWith M s ↔
      0 < n ∧
      Function.Injective (Function.uncurry M) ∧
      (∀ i : Fin n, rowProd M i = s) ∧
      (∀ j : Fin n, colProd M j = s) ∧
      diagProd M = s ∧
      antiDiagProd M = s := by
  constructor
  · rintro ⟨hn, hinj, hrow, hcol, hdiag, hanti⟩
    refine ⟨hn, hinj, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [rowProd_def, ← finMulProd_eq_list_prod hn]
      exact hrow i
    · intro j
      rw [colProd_def, ← finMulProd_eq_list_prod hn]
      exact hcol j
    · rw [diagProd_def, ← finMulProd_eq_list_prod hn]
      exact hdiag
    · rw [antiDiagProd_def, ← finMulProd_eq_list_prod hn]
      exact hanti
  · rintro ⟨hn, hinj, hrow, hcol, hdiag, hanti⟩
    refine ⟨hn, hinj, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [finMulProd_eq_list_prod hn, ← rowProd_def]
      exact hrow i
    · intro j
      rw [finMulProd_eq_list_prod hn, ← colProd_def]
      exact hcol j
    · rw [finMulProd_eq_list_prod hn, ← diagProd_def]
      exact hdiag
    · rw [finMulProd_eq_list_prod hn, ← antiDiagProd_def]
      exact hanti

/-- Every row product of a magic square over a monoid equals its magic product. -/
theorem IsMagicSquareWith.rowProd_eq {G : Type*} [Monoid G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} {s : G} (hM : IsMagicSquareWith M s) (i : Fin n) :
    rowProd M i = s :=
  ((isMagicSquareWith_iff M s).mp hM).2.2.1 i

/-- Every column product of a magic square over a monoid equals its magic product. -/
theorem IsMagicSquareWith.colProd_eq {G : Type*} [Monoid G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} {s : G} (hM : IsMagicSquareWith M s) (j : Fin n) :
    colProd M j = s :=
  ((isMagicSquareWith_iff M s).mp hM).2.2.2.1 j

/-- The main-diagonal product of a magic square over a monoid equals its magic product, showing
uniqueness of the magic product `s = diagProd M`. -/
theorem IsMagicSquareWith.diagProd_eq {G : Type*} [Monoid G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} {s : G} (hM : IsMagicSquareWith M s) :
    diagProd M = s :=
  ((isMagicSquareWith_iff M s).mp hM).2.2.2.2.1

/-- The anti-diagonal product of a magic square over a monoid equals its magic product. -/
theorem IsMagicSquareWith.antiDiagProd_eq {G : Type*} [Monoid G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} {s : G} (hM : IsMagicSquareWith M s) :
    antiDiagProd M = s :=
  ((isMagicSquareWith_iff M s).mp hM).2.2.2.2.2

/-- Explicit entrywise characterization of `3 × 3` magic squares with magic product `s`. -/
theorem isMagicSquareWith_three_iff {G : Type*} [Mul G] (M : Matrix (Fin 3) (Fin 3) G) (s : G) :
    IsMagicSquareWith M s ↔
      Function.Injective (Function.uncurry M) ∧
      (∀ i : Fin 3, M i 0 * M i 1 * M i 2 = s) ∧
      (∀ j : Fin 3, M 0 j * M 1 j * M 2 j = s) ∧
      M 0 0 * M 1 1 * M 2 2 = s ∧
      M 2 0 * M 1 1 * M 0 2 = s := by
  constructor
  · rintro ⟨hn, hinj, hrow, hcol, hdiag, hanti⟩
    simp only [finMulProd_three] at hrow hcol hdiag hanti
    exact ⟨hinj, hrow, hcol, hdiag, hanti⟩
  · rintro ⟨hinj, hrow, hcol, hdiag, hanti⟩
    exact ⟨Nat.succ_pos 2, hinj, hrow, hcol, hdiag, hanti⟩

/-- Explicit entrywise characterization of `3 × 3` magic squares. -/
theorem isMagicSquare_three_iff {G : Type*} [Mul G] (M : Matrix (Fin 3) (Fin 3) G) :
    IsMagicSquare M ↔
      ∃ s : G,
        Function.Injective (Function.uncurry M) ∧
        (∀ i : Fin 3, M i 0 * M i 1 * M i 2 = s) ∧
        (∀ j : Fin 3, M 0 j * M 1 j * M 2 j = s) ∧
        M 0 0 * M 1 1 * M 2 2 = s ∧
        M 2 0 * M 1 1 * M 0 2 = s := by
  simp_rw [IsMagicSquare, isMagicSquareWith_three_iff]

/-- A multiplicative structure `G` is `n`-magic if it admits an `n × n` magic square. -/
def IsMagic (G : Type*) [Mul G] (n : ℕ) : Prop :=
  ∃ M : Matrix (Fin n) (Fin n) G, IsMagicSquare M

theorem isMagic_def (G : Type*) [Mul G] (n : ℕ) :
    IsMagic G n ↔ ∃ M : Matrix (Fin n) (Fin n) G, IsMagicSquare M := by
  rfl

@[simp]
theorem not_isMagic_zero (G : Type*) [Mul G] : ¬ IsMagic G 0 := by
  rintro ⟨_, _, hn, _⟩
  exact Nat.not_lt_zero 0 hn

/-- If `G` is `n`-magic, then `0 < n`. -/
theorem IsMagic.pos {G : Type*} [Mul G] {n : ℕ} (h : IsMagic G n) : 0 < n := by
  obtain ⟨_, hM⟩ := h
  exact hM.pos

/-- An injective multiplicative homomorphism `G →ₙ* H` transfers `IsMagic G n` to `IsMagic H n`. -/
theorem IsMagic.of_injective_mulHom {G H : Type*} [Mul G] [Mul H] {n : ℕ} (hG : IsMagic G n)
    (φ : G →ₙ* H) (hφ : Function.Injective φ) :
    IsMagic H n := by
  obtain ⟨M, hM⟩ := hG
  exact ⟨M.map φ, hM.map_of_injective hφ⟩

/-- An injective monoid homomorphism `G →* H` transfers `IsMagic G n` to `IsMagic H n`. -/
theorem IsMagic.of_injective_monoidHom {G H : Type*} [Monoid G] [Monoid H] {n : ℕ}
    (hG : IsMagic G n) (φ : G →* H) (hφ : Function.Injective φ) :
    IsMagic H n :=
  hG.of_injective_mulHom φ.toMulHom hφ

/-- A multiplicative equivalence `G ≃* H` transfers `IsMagic G n` to `IsMagic H n`. -/
theorem IsMagic.of_mulEquiv {G H : Type*} [Mul G] [Mul H] {n : ℕ} (hG : IsMagic G n)
    (e : G ≃* H) :
    IsMagic H n :=
  hG.of_injective_mulHom e.toMulHom e.injective

/-- Multiplicative equivalence preserves `IsMagic`. -/
theorem isMagic_iff_of_mulEquiv {G H : Type*} [Mul G] [Mul H] (e : G ≃* H) {n : ℕ} :
    IsMagic G n ↔ IsMagic H n :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- If `G` is `n`-magic, then `G × H` is `n`-magic via `g ↦ (g, 1)`. -/
theorem IsMagic.prod_left {G H : Type*} [Monoid G] [Monoid H] {n : ℕ} (hG : IsMagic G n) :
    IsMagic (G × H) n :=
  hG.of_injective_monoidHom (MonoidHom.inl G H) (fun _ _ h ↦ congrArg Prod.fst h)

/-- If `H` is `n`-magic, then `G × H` is `n`-magic via `h ↦ (1, h)`. -/
theorem IsMagic.prod_right {G H : Type*} [Monoid G] [Monoid H] {n : ℕ} (hH : IsMagic H n) :
    IsMagic (G × H) n :=
  hH.of_injective_monoidHom (MonoidHom.inr G H) (fun _ _ h ↦ congrArg Prod.snd h)

/-- If `Fin m → G` is `n`-magic and `m ≤ k`, then `Fin k → G` is `n`-magic by padding remaining
coordinates with `1`. -/
theorem IsMagic.pi_of_le {G : Type*} [Monoid G] {m k n : ℕ} (hmk : m ≤ k)
    (h : IsMagic (Fin m → G) n) :
    IsMagic (Fin k → G) n := by
  let φ : (Fin m → G) →* (Fin k → G) :=
    { toFun := fun f i ↦ if hi : (i : ℕ) < m then f ⟨i, hi⟩ else 1
      map_one' := by
        funext i
        split_ifs <;> rfl
      map_mul' := fun f₁ f₂ ↦ by
        funext i
        dsimp
        split_ifs <;> simp }
  refine h.of_injective_monoidHom φ (fun f₁ f₂ hf ↦ ?_)
  funext j
  have hj : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ : Fin k).val < m := j.isLt
  have hval := congrFun hf ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩
  simpa [φ, hj] using hval

/-! ### Order bound, subgroup inheritance, and impossibility of `2`-magic structures -/

/-- If a group `G` is `n`-magic, then its extended cardinality satisfies `n ^ 2 ≤ ENat.card G`. -/
theorem pow_two_le_enatCard_of_isMagic {G : Type*} [Group G] {n : ℕ} (h : IsMagic G n) :
    (n : ENat) ^ 2 ≤ ENat.card G := by
  obtain ⟨M, _, _, hinj, _⟩ := h
  simpa [sq] using ENat.card_le_card_of_injective hinj

/-- If a finite group `G` is `n`-magic, then `n ^ 2 ≤ Nat.card G`. -/
theorem pow_two_le_card_of_isMagic {G : Type*} [Group G] [Finite G] {n : ℕ}
    (h : IsMagic G n) :
    n ^ 2 ≤ Nat.card G := by
  obtain ⟨M, _, _, hinj, _⟩ := h
  simpa [sq] using Nat.card_le_card_of_injective (Function.uncurry M) hinj

/-- If a subgroup `H ≤ G` is `n`-magic, then `G` is `n`-magic. -/
theorem isMagic_of_subgroup {G : Type*} [Group G] (H : Subgroup G) {n : ℕ}
    (hH : IsMagic H n) :
    IsMagic G n :=
  hH.of_injective_monoidHom H.subtype H.subtype_injective

/-- No magma with left cancellation is `2`-magic. -/
theorem not_isMagic_two_of_isLeftCancelMul (M : Type*) [Mul M] [IsLeftCancelMul M] :
    ¬ IsMagic M 2 := by
  rintro ⟨A, s, hn, hinj, hrow, hcol, _, _⟩
  have hr0 : A 0 0 * A 0 1 = s := by simpa using hrow 0
  have hc0 : A 0 0 * A 1 0 = s := by simpa using hcol 0
  have heq : A 0 1 = A 1 0 := mul_left_cancel (hr0.trans hc0.symm)
  have hinj_eq : ((0 : Fin 2), (1 : Fin 2)) = (1, 0) := hinj heq
  exact absurd (congrArg Prod.fst hinj_eq) (by decide)

/-- No magma with two-sided cancellation is `2`-magic. -/
theorem not_isMagic_two_of_isCancelMul (M : Type*) [Mul M] [IsCancelMul M] :
    ¬ IsMagic M 2 :=
  not_isMagic_two_of_isLeftCancelMul M

/-- No group is `2`-magic. -/
theorem not_isMagic_two (G : Type*) [Group G] : ¬ IsMagic G 2 :=
  not_isMagic_two_of_isCancelMul G

end Papers.arxiv_2308_01858

end
