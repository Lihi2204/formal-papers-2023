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

public import Papers.arxiv_2308_01858.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Normalized Magic Squares and `3 × 3` Parameterizations in Abelian Groups

This module formalizes normalized magic squares and the two- and three-parameter classifications
of `3 × 3` magic squares in abelian groups from Section 2 of Danielle Bowerman, Nicholas Fleece,
and Matt Insall, *Introducing `n`-Magic Groups and Characterizing `3`-Magic Finitely Generated
Abelian Groups* (`arXiv:2308.01858v1`).

## Main declarations

* `IsNormalizedMagicSquare`, `IsCenteredNormalizedMagicSquare`: normalized and centered
  normalized magic squares over `[Monoid G]`.
* `isMagic_iff_forall_exists_entry_eq_one`, `isMagic_iff_exists_isNormalizedMagicSquare`:
  normalization of magic squares in abelian groups at any chosen position.
* `abelianThreeSquare`, `centeredAbelianSquare`: three-parameter and centered two-parameter
  `3 × 3` matrices over `[DivInvMonoid G]`.
* `magicProduct_eq_center_cube`, `eq_abelianThreeSquare_of_isMagicSquare`,
  `exists_three_generators_of_isMagicSquare`: cube identity `s = M 1 1 ^ 3`, exact
  three-parameter form, and three-generator subgroup bound for abelian `3 × 3` magic squares.
* `isCenteredNormalizedMagicSquare_centeredAbelianSquare_iff`,
  `isMagic_three_iff_exists_centeredAbelianSquare`,
  `exists_two_generators_of_isNormalizedMagicSquare`: centered two-parameter characterization of
  `3`-magic abelian groups and two-generator bound for normalized `3 × 3` abelian magic squares.

## Source correspondence

* Definition 2.9: `IsNormalizedMagicSquare`,
  `IsCenteredNormalizedMagicSquare`.
* Proposition 2.10: `isMagic_iff_forall_exists_entry_eq_one`,
  `isMagic_iff_exists_isNormalizedMagicSquare`.
* Theorem 2.11: `abelianThreeSquare`,
  `magicProduct_eq_center_cube`, `eq_abelianThreeSquare_of_isMagicSquare`,
  `exists_eq_abelianThreeSquare_of_isMagicSquare`, `exists_three_generators_of_isMagicSquare`.
* Corollary 2.12: `centeredAbelianSquare`,
  `isCenteredNormalizedMagicSquare_centeredAbelianSquare_iff`,
  `isMagic_three_iff_exists_centeredAbelianSquare`,
  `isMagic_three_iff_exists_injective_centeredAbelianSquare`.
* Corollary 2.13:
  `exists_two_generators_of_isNormalizedMagicSquare`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01858

/-! ### Normalized and centered normalized magic squares -/

/-- A normalized `n`-magic square over `[Monoid G]` is an `n × n` magic square in `G` containing
the identity element `1` in at least one entry. -/
def IsNormalizedMagicSquare {G : Type*} [Monoid G] {n : ℕ} (M : Matrix (Fin n) (Fin n) G) :
    Prop :=
  IsMagicSquare M ∧ ∃ i j : Fin n, M i j = 1

theorem isNormalizedMagicSquare_def {G : Type*} [Monoid G] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) G) :
    IsNormalizedMagicSquare M ↔ IsMagicSquare M ∧ ∃ i j : Fin n, M i j = 1 := by
  rfl

/-- Every normalized magic square is a magic square. -/
theorem IsNormalizedMagicSquare.isMagicSquare {G : Type*} [Monoid G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} (hM : IsNormalizedMagicSquare M) :
    IsMagicSquare M :=
  hM.1

/-- A centered normalized `n`-magic square over `[Monoid G]` is an odd-order `n × n` magic square
whose center entry `(n / 2, n / 2)` equals `1`. -/
def IsCenteredNormalizedMagicSquare {G : Type*} [Monoid G] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) G) : Prop :=
  IsMagicSquare M ∧ Odd n ∧ ∀ h : n / 2 < n, M ⟨n / 2, h⟩ ⟨n / 2, h⟩ = 1

theorem isCenteredNormalizedMagicSquare_def {G : Type*} [Monoid G] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) G) :
    IsCenteredNormalizedMagicSquare M ↔
      IsMagicSquare M ∧ Odd n ∧ ∀ h : n / 2 < n, M ⟨n / 2, h⟩ ⟨n / 2, h⟩ = 1 := by
  rfl

/-- Every centered normalized magic square is a magic square. -/
theorem IsCenteredNormalizedMagicSquare.isMagicSquare {G : Type*} [Monoid G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} (hM : IsCenteredNormalizedMagicSquare M) :
    IsMagicSquare M :=
  hM.1

/-- Every centered normalized magic square has odd order. -/
theorem IsCenteredNormalizedMagicSquare.odd {G : Type*} [Monoid G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} (hM : IsCenteredNormalizedMagicSquare M) :
    Odd n :=
  hM.2.1

/-- Every centered normalized magic square is a normalized magic square. -/
theorem IsCenteredNormalizedMagicSquare.isNormalizedMagicSquare {G : Type*} [Monoid G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} (hM : IsCenteredNormalizedMagicSquare M) :
    IsNormalizedMagicSquare M := by
  have hn : n / 2 < n := Nat.div_lt_self hM.1.pos (by decide)
  exact ⟨hM.1, ⟨n / 2, hn⟩, ⟨n / 2, hn⟩, hM.2.2 hn⟩

@[simp, grind =]
theorem isCenteredNormalizedMagicSquare_three_iff {G : Type*} [Monoid G]
    (M : Matrix (Fin 3) (Fin 3) G) :
    IsCenteredNormalizedMagicSquare M ↔ IsMagicSquare M ∧ M 1 1 = 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.2 (by decide)⟩, fun ⟨hM, h1⟩ ↦ ⟨hM, ⟨1, rfl⟩, fun _ ↦ h1⟩⟩

/-- Multiplying every entry of a magic square in an abelian group on the right by `c` yields a
magic square with magic product `s * c ^ n`. -/
theorem isMagicSquareWith_map_mul_right {G : Type*} [CommGroup G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} {s : G} (hM : IsMagicSquareWith M s) (c : G) :
    IsMagicSquareWith (M.map (· * c)) (s * c ^ n) := by
  rw [isMagicSquareWith_iff] at hM ⊢
  obtain ⟨hn, hinj, hrow, hcol, hdiag, hanti⟩ := hM
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    apply hinj
    exact mul_right_cancel hpq
  · intro i
    simp_rw [rowProd_eq_prod, Matrix.map_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← rowProd_eq_prod, hrow i]
  · intro j
    simp_rw [colProd_eq_prod, Matrix.map_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← colProd_eq_prod, hcol j]
  · simp_rw [diagProd_eq_prod, Matrix.map_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← diagProd_eq_prod, hdiag]
  · simp_rw [antiDiagProd_eq_prod, Matrix.map_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← antiDiagProd_eq_prod, hanti]

/-- Multiplying every entry of a magic square in an abelian group on the right by `c` preserves
`IsMagicSquare`. -/
theorem isMagicSquare_map_mul_right {G : Type*} [CommGroup G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} (hM : IsMagicSquare M) (c : G) :
    IsMagicSquare (M.map (· * c)) := by
  obtain ⟨s, hs⟩ := (isMagicSquare_def M).mp hM
  exact (isMagicSquare_def _).mpr ⟨s * c ^ n, isMagicSquareWith_map_mul_right hs c⟩

/-- Multiplying every entry of a magic square in an abelian group on the left by `c` preserves
`IsMagicSquare`. -/
theorem isMagicSquare_map_mul_left {G : Type*} [CommGroup G] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) G} (hM : IsMagicSquare M) (c : G) :
    IsMagicSquare (M.map (c * ·)) := by
  have heq : M.map (c * ·) = M.map (· * c) := by
    ext i j
    exact mul_comm c (M i j)
  rw [heq]
  exact isMagicSquare_map_mul_right hM c

/-- For `0 < n`, an abelian group `G` is `n`-magic if and only if for every position `(i, j)`
there is an `n × n` magic square in `G` with `1` at `(i, j)`. -/
theorem isMagic_iff_forall_exists_entry_eq_one {G : Type*} [CommGroup G] {n : ℕ}
    (hn : 0 < n) :
    IsMagic G n ↔ ∀ i j : Fin n, ∃ M : Matrix (Fin n) (Fin n) G, IsMagicSquare M ∧ M i j = 1 := by
  constructor
  · intro h i j
    obtain ⟨M, hM⟩ := (isMagic_def G n).mp h
    refine ⟨M.map (· * (M i j)⁻¹), isMagicSquare_map_mul_right hM (M i j)⁻¹, ?_⟩
    simp
  · intro h
    obtain ⟨M, hM, _⟩ := h ⟨0, hn⟩ ⟨0, hn⟩
    exact (isMagic_def G n).mpr ⟨M, hM⟩

/-- An abelian group `G` is `n`-magic if and only if it admits a normalized `n × n` magic
square. -/
theorem isMagic_iff_exists_isNormalizedMagicSquare {G : Type*} [CommGroup G] {n : ℕ} :
    IsMagic G n ↔ ∃ M : Matrix (Fin n) (Fin n) G, IsNormalizedMagicSquare M := by
  constructor
  · intro h
    have hn : 0 < n := h.pos
    obtain ⟨M, hM, h1⟩ :=
      (isMagic_iff_forall_exists_entry_eq_one hn).mp h ⟨0, hn⟩ ⟨0, hn⟩
    exact ⟨M, hM, ⟨0, hn⟩, ⟨0, hn⟩, h1⟩
  · rintro ⟨M, hM, _⟩
    exact (isMagic_def G n).mpr ⟨M, hM⟩

/-! ### Parameterizations of `3 × 3` magic squares in abelian groups -/

/-- Three-parameter `3 × 3` matrix over a `DivInvMonoid` with rows
`(a * c, a⁻¹ * b⁻¹ * c, b * c)`, `(a⁻¹ * b * c, c, a * b⁻¹ * c)`, and
`(b⁻¹ * c, a * b * c, a⁻¹ * c)`. -/
def abelianThreeSquare {G : Type*} [DivInvMonoid G] (a b c : G) : Matrix (Fin 3) (Fin 3) G :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => a * c
    | 0, 1 => a⁻¹ * b⁻¹ * c
    | 0, _ => b * c
    | 1, 0 => a⁻¹ * b * c
    | 1, 1 => c
    | 1, _ => a * b⁻¹ * c
    | _, 0 => b⁻¹ * c
    | _, 1 => a * b * c
    | _, _ => a⁻¹ * c

theorem abelianThreeSquare_def {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => a * c
        | 0, 1 => a⁻¹ * b⁻¹ * c
        | 0, _ => b * c
        | 1, 0 => a⁻¹ * b * c
        | 1, 1 => c
        | 1, _ => a * b⁻¹ * c
        | _, 0 => b⁻¹ * c
        | _, 1 => a * b * c
        | _, _ => a⁻¹ * c := by
  rfl

@[simp, grind =]
theorem abelianThreeSquare_zero_zero {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 0 0 = a * c := by rfl

@[simp, grind =]
theorem abelianThreeSquare_zero_one {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 0 1 = a⁻¹ * b⁻¹ * c := by rfl

@[simp, grind =]
theorem abelianThreeSquare_zero_two {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 0 2 = b * c := by rfl

@[simp, grind =]
theorem abelianThreeSquare_one_zero {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 1 0 = a⁻¹ * b * c := by rfl

@[simp, grind =]
theorem abelianThreeSquare_one_one {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 1 1 = c := by rfl

@[simp, grind =]
theorem abelianThreeSquare_one_two {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 1 2 = a * b⁻¹ * c := by rfl

@[simp, grind =]
theorem abelianThreeSquare_two_zero {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 2 0 = b⁻¹ * c := by rfl

@[simp, grind =]
theorem abelianThreeSquare_two_one {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 2 1 = a * b * c := by rfl

@[simp, grind =]
theorem abelianThreeSquare_two_two {G : Type*} [DivInvMonoid G] (a b c : G) :
    abelianThreeSquare a b c 2 2 = a⁻¹ * c := by rfl

/-- Centered two-parameter `3 × 3` matrix over a `DivInvMonoid` with rows
`(a, a⁻¹ * b⁻¹, b)`, `(a⁻¹ * b, 1, a * b⁻¹)`, and `(b⁻¹, a * b, a⁻¹)`. -/
def centeredAbelianSquare {G : Type*} [DivInvMonoid G] (a b : G) : Matrix (Fin 3) (Fin 3) G :=
  Matrix.of fun i j : Fin 3 ↦
    match i.val, j.val with
    | 0, 0 => a
    | 0, 1 => a⁻¹ * b⁻¹
    | 0, _ => b
    | 1, 0 => a⁻¹ * b
    | 1, 1 => 1
    | 1, _ => a * b⁻¹
    | _, 0 => b⁻¹
    | _, 1 => a * b
    | _, _ => a⁻¹

theorem centeredAbelianSquare_def {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 0 => a
        | 0, 1 => a⁻¹ * b⁻¹
        | 0, _ => b
        | 1, 0 => a⁻¹ * b
        | 1, 1 => 1
        | 1, _ => a * b⁻¹
        | _, 0 => b⁻¹
        | _, 1 => a * b
        | _, _ => a⁻¹ := by
  rfl

@[simp, grind =]
theorem centeredAbelianSquare_zero_zero {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 0 0 = a := by rfl

@[simp, grind =]
theorem centeredAbelianSquare_zero_one {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 0 1 = a⁻¹ * b⁻¹ := by rfl

@[simp, grind =]
theorem centeredAbelianSquare_zero_two {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 0 2 = b := by rfl

@[simp, grind =]
theorem centeredAbelianSquare_one_zero {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 1 0 = a⁻¹ * b := by rfl

@[simp, grind =]
theorem centeredAbelianSquare_one_one {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 1 1 = 1 := by rfl

@[simp, grind =]
theorem centeredAbelianSquare_one_two {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 1 2 = a * b⁻¹ := by rfl

@[simp, grind =]
theorem centeredAbelianSquare_two_zero {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 2 0 = b⁻¹ := by rfl

@[simp, grind =]
theorem centeredAbelianSquare_two_one {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 2 1 = a * b := by rfl

@[simp, grind =]
theorem centeredAbelianSquare_two_two {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b 2 2 = a⁻¹ := by rfl

/-- Specializing `abelianThreeSquare a b c` at `c = 1` recovers `centeredAbelianSquare a b`. -/
theorem centeredAbelianSquare_eq_abelianThreeSquare_one {G : Type*} [DivInvMonoid G] (a b : G) :
    centeredAbelianSquare a b = abelianThreeSquare a b 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every entry of `abelianThreeSquare a b c` is the corresponding entry of
`centeredAbelianSquare a b` multiplied on the right by `c`. -/
theorem centeredAbelianSquare_mul_eq_abelianThreeSquare {G : Type*} [DivInvMonoid G]
    (a b c : G) (i j : Fin 3) :
    centeredAbelianSquare a b i j * c = abelianThreeSquare a b c i j := by
  fin_cases i <;> fin_cases j <;> simp

private theorem comm_cancel_one {G : Type*} [CommGroup G] (x c : G) :
    x * (c * (c * (c * x⁻¹))) = c * (c * c) := by
  calc
    x * (c * (c * (c * x⁻¹))) = x * x⁻¹ * (c * (c * c)) := by
      simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c * (c * c) := by simp

private theorem comm_cancel_two {G : Type*} [CommGroup G] (x y c : G) :
    x * (y * (c * (c * (c * (x⁻¹ * y⁻¹))))) = c * (c * c) := by
  calc
    x * (y * (c * (c * (c * (x⁻¹ * y⁻¹))))) =
        (x * x⁻¹) * (y * y⁻¹) * (c * (c * c)) := by
      simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c * (c * c) := by simp

private theorem abelianThreeSquare_products {G : Type*} [CommGroup G] (a b c : G) :
    (∀ i : Fin 3,
      abelianThreeSquare a b c i 0 * abelianThreeSquare a b c i 1 *
        abelianThreeSquare a b c i 2 = c ^ 3) ∧
    (∀ j : Fin 3,
      abelianThreeSquare a b c 0 j * abelianThreeSquare a b c 1 j *
        abelianThreeSquare a b c 2 j = c ^ 3) ∧
    abelianThreeSquare a b c 0 0 * abelianThreeSquare a b c 1 1 *
      abelianThreeSquare a b c 2 2 = c ^ 3 ∧
    abelianThreeSquare a b c 2 0 * abelianThreeSquare a b c 1 1 *
      abelianThreeSquare a b c 0 2 = c ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp [pow_three, mul_assoc, mul_comm, mul_left_comm, comm_cancel_one, comm_cancel_two]
  · intro j
    fin_cases j <;>
      simp [pow_three, mul_assoc, mul_comm, mul_left_comm, comm_cancel_one, comm_cancel_two]
  · simp [pow_three, mul_assoc, mul_comm, mul_left_comm, comm_cancel_one]
  · simp [pow_three, mul_assoc, mul_comm, mul_left_comm]

/-- In an abelian group, the magic product of any `3 × 3` magic square equals the cube of its
center entry `M 1 1 ^ 3`. -/
theorem magicProduct_eq_center_cube {G : Type*} [CommGroup G]
    {M : Matrix (Fin 3) (Fin 3) G} {s : G} (hM : IsMagicSquareWith M s) :
    s = M 1 1 ^ 3 := by
  obtain ⟨_, hrow, hcol, hdiag, hanti⟩ := (isMagicSquareWith_three_iff M s).mp hM
  have hprod :
      (M 0 0 * M 1 1 * M 2 2) * (M 0 1 * M 1 1 * M 2 1) *
        (M 1 0 * M 1 1 * M 1 2) * (M 2 0 * M 1 1 * M 0 2) =
      (M 0 0 * M 0 1 * M 0 2) * (M 1 0 * M 1 1 * M 1 2) *
        (M 2 0 * M 2 1 * M 2 2) * M 1 1 ^ 3 := by
    simp only [pow_three, mul_assoc, mul_comm, mul_left_comm]
  rw [hdiag, hcol 1, hrow 1, hanti, hrow 0, hrow 2] at hprod
  exact mul_left_cancel hprod

/-- Every `3 × 3` magic square `M` in an abelian group equals
`abelianThreeSquare (M 0 0 * (M 1 1)⁻¹) (M 0 2 * (M 1 1)⁻¹) (M 1 1)`. -/
theorem eq_abelianThreeSquare_of_isMagicSquare {G : Type*} [CommGroup G]
    {M : Matrix (Fin 3) (Fin 3) G} (hM : IsMagicSquare M) :
    M = abelianThreeSquare (M 0 0 * (M 1 1)⁻¹) (M 0 2 * (M 1 1)⁻¹) (M 1 1) := by
  obtain ⟨s, hs⟩ := (isMagicSquare_def M).mp hM
  have hs_eq : s = M 1 1 ^ 3 := magicProduct_eq_center_cube hs
  subst hs_eq
  obtain ⟨_, hrow, hcol, hdiag, hanti⟩ := (isMagicSquareWith_three_iff M (M 1 1 ^ 3)).mp hs
  let a := M 0 0 * (M 1 1)⁻¹
  let b := M 0 2 * (M 1 1)⁻¹
  let c := M 1 1
  obtain ⟨hNrow, hNcol, hNdiag, hNanti⟩ := abelianThreeSquare_products a b c
  have h00 : M 0 0 = abelianThreeSquare a b c 0 0 := by simp [a, c]
  have h02 : M 0 2 = abelianThreeSquare a b c 0 2 := by simp [b, c]
  have h11 : M 1 1 = abelianThreeSquare a b c 1 1 := by simp [c]
  have h01 : M 0 1 = abelianThreeSquare a b c 0 1 := by
    have e := (hrow 0).trans (hNrow 0).symm
    rw [h00, h02] at e
    exact mul_left_cancel (mul_right_cancel e)
  have h22 : M 2 2 = abelianThreeSquare a b c 2 2 := by
    have e := hdiag.trans hNdiag.symm
    rw [h00, h11] at e
    exact mul_left_cancel e
  have h20 : M 2 0 = abelianThreeSquare a b c 2 0 := by
    have e := hanti.trans hNanti.symm
    rw [h11, h02] at e
    exact mul_right_cancel (mul_right_cancel e)
  have h10 : M 1 0 = abelianThreeSquare a b c 1 0 := by
    have e := (hcol 0).trans (hNcol 0).symm
    rw [h00, h20] at e
    exact mul_left_cancel (mul_right_cancel e)
  have h21 : M 2 1 = abelianThreeSquare a b c 2 1 := by
    have e := (hcol 1).trans (hNcol 1).symm
    rw [h01, h11] at e
    exact mul_left_cancel e
  have h12 : M 1 2 = abelianThreeSquare a b c 1 2 := by
    have e := (hcol 2).trans (hNcol 2).symm
    rw [h02, h22] at e
    exact mul_left_cancel (mul_right_cancel e)
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- Every `3 × 3` magic square in an abelian group has the form `abelianThreeSquare a b c`
for some `a b c : G`. -/
theorem exists_eq_abelianThreeSquare_of_isMagicSquare {G : Type*} [CommGroup G]
    {M : Matrix (Fin 3) (Fin 3) G} (hM : IsMagicSquare M) :
    ∃ a b c : G, M = abelianThreeSquare a b c :=
  ⟨M 0 0 * (M 1 1)⁻¹, M 0 2 * (M 1 1)⁻¹, M 1 1, eq_abelianThreeSquare_of_isMagicSquare hM⟩

/-- Over an abelian group, `abelianThreeSquare a b c` is a magic square with magic product `c ^ 3`
if and only if its nine entries are pairwise distinct. -/
theorem isMagicSquareWith_abelianThreeSquare_iff {G : Type*} [CommGroup G] (a b c : G) :
    IsMagicSquareWith (abelianThreeSquare a b c) (c ^ 3) ↔
      Function.Injective (Function.uncurry (abelianThreeSquare a b c)) := by
  rw [isMagicSquareWith_three_iff]
  obtain ⟨hrow, hcol, hdiag, hanti⟩ := abelianThreeSquare_products a b c
  exact ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, hrow, hcol, hdiag, hanti⟩⟩

/-- Over an abelian group, `abelianThreeSquare a b c` is a magic square if and only if its nine
entries are pairwise distinct. -/
theorem isMagicSquare_abelianThreeSquare_iff {G : Type*} [CommGroup G] (a b c : G) :
    IsMagicSquare (abelianThreeSquare a b c) ↔
      Function.Injective (Function.uncurry (abelianThreeSquare a b c)) :=
  ⟨IsMagicSquare.injective_uncurry,
    fun hinj ↦ (isMagicSquare_def _).mpr
      ⟨c ^ 3, (isMagicSquareWith_abelianThreeSquare_iff a b c).mpr hinj⟩⟩

private theorem centeredAbelianSquare_mem_closure {G : Type*} [CommGroup G] (a b : G)
    (i j : Fin 3) :
    centeredAbelianSquare a b i j ∈ Subgroup.closure ({a, b} : Set G) := by
  have ha : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      centeredAbelianSquare_zero_zero, centeredAbelianSquare_zero_one,
      centeredAbelianSquare_zero_two, centeredAbelianSquare_one_zero,
      centeredAbelianSquare_one_one, centeredAbelianSquare_one_two,
      centeredAbelianSquare_two_zero, centeredAbelianSquare_two_one,
      centeredAbelianSquare_two_two]
  · exact ha
  · exact mul_mem (inv_mem ha) (inv_mem hb)
  · exact hb
  · exact mul_mem (inv_mem ha) hb
  · exact one_mem _
  · exact mul_mem ha (inv_mem hb)
  · exact inv_mem hb
  · exact mul_mem ha hb
  · exact inv_mem ha

/-- All entries of any `3 × 3` magic square in an abelian group lie in a subgroup generated by
at most three elements. -/
theorem exists_three_generators_of_isMagicSquare {G : Type*} [CommGroup G]
    {M : Matrix (Fin 3) (Fin 3) G} (hM : IsMagicSquare M) :
    ∃ a b c : G, ∀ i j : Fin 3, M i j ∈ Subgroup.closure ({a, b, c} : Set G) := by
  obtain ⟨a, b, c, rfl⟩ := exists_eq_abelianThreeSquare_of_isMagicSquare hM
  refine ⟨a, b, c, fun i j ↦ ?_⟩
  rw [← centeredAbelianSquare_mul_eq_abelianThreeSquare]
  have hsub : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.closure ({a, b, c} : Set G) :=
    Subgroup.closure_mono (by intro x hx; simp at hx ⊢; tauto)
  have hc : c ∈ Subgroup.closure ({a, b, c} : Set G) := Subgroup.subset_closure (by simp)
  exact mul_mem (hsub (centeredAbelianSquare_mem_closure a b i j)) hc

/-- Over an abelian group, `centeredAbelianSquare a b` is a magic square with magic product `1`
if and only if its nine entries are pairwise distinct. -/
theorem isMagicSquareWith_centeredAbelianSquare_iff {G : Type*} [CommGroup G] (a b : G) :
    IsMagicSquareWith (centeredAbelianSquare a b) 1 ↔
      Function.Injective (Function.uncurry (centeredAbelianSquare a b)) := by
  rw [centeredAbelianSquare_eq_abelianThreeSquare_one]
  simpa using isMagicSquareWith_abelianThreeSquare_iff a b 1

/-- Over an abelian group, `centeredAbelianSquare a b` is a magic square if and only if its nine
entries are pairwise distinct. -/
theorem isMagicSquare_centeredAbelianSquare_iff {G : Type*} [CommGroup G] (a b : G) :
    IsMagicSquare (centeredAbelianSquare a b) ↔
      Function.Injective (Function.uncurry (centeredAbelianSquare a b)) := by
  rw [centeredAbelianSquare_eq_abelianThreeSquare_one]
  exact isMagicSquare_abelianThreeSquare_iff a b 1

/-- Over an abelian group, `centeredAbelianSquare a b` is a centered normalized magic square if
and only if its nine entries are pairwise distinct. -/
theorem isCenteredNormalizedMagicSquare_centeredAbelianSquare_iff {G : Type*} [CommGroup G]
    (a b : G) :
    IsCenteredNormalizedMagicSquare (centeredAbelianSquare a b) ↔
      Function.Injective (Function.uncurry (centeredAbelianSquare a b)) := by
  simp [isMagicSquare_centeredAbelianSquare_iff]

/-- An abelian group `G` is `3`-magic if and only if there exist `a, b ∈ G` for which
`centeredAbelianSquare a b` is a centered normalized `3 × 3` magic square. -/
theorem isMagic_three_iff_exists_centeredAbelianSquare {G : Type*} [CommGroup G] :
    IsMagic G 3 ↔ ∃ a b : G, IsCenteredNormalizedMagicSquare (centeredAbelianSquare a b) := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := (isMagic_def G 3).mp h
    obtain ⟨a, b, c, rfl⟩ := exists_eq_abelianThreeSquare_of_isMagicSquare hM
    have hmap :
        (abelianThreeSquare a b c).map (· * c⁻¹) = centeredAbelianSquare a b := by
      ext i j
      rw [Matrix.map_apply, ← centeredAbelianSquare_mul_eq_abelianThreeSquare, mul_inv_cancel_right]
    refine ⟨a, b, ?_⟩
    rw [isCenteredNormalizedMagicSquare_three_iff]
    refine ⟨?_, centeredAbelianSquare_one_one a b⟩
    rw [← hmap]
    exact isMagicSquare_map_mul_right hM c⁻¹
  · rintro ⟨a, b, hab⟩
    exact (isMagic_def G 3).mpr ⟨centeredAbelianSquare a b, hab.isMagicSquare⟩

/-- An abelian group `G` is `3`-magic if and only if there exist `a, b ∈ G` such that all nine
entries of `centeredAbelianSquare a b` are pairwise distinct. -/
theorem isMagic_three_iff_exists_injective_centeredAbelianSquare {G : Type*} [CommGroup G] :
    IsMagic G 3 ↔ ∃ a b : G, Function.Injective (Function.uncurry (centeredAbelianSquare a b)) := by
  simp_rw [isMagic_three_iff_exists_centeredAbelianSquare,
    isCenteredNormalizedMagicSquare_centeredAbelianSquare_iff]

/-- All entries of any normalized `3 × 3` magic square in an abelian group lie in a subgroup
generated by at most two elements. -/
theorem exists_two_generators_of_isNormalizedMagicSquare {G : Type*} [CommGroup G]
    {M : Matrix (Fin 3) (Fin 3) G} (hM : IsNormalizedMagicSquare M) :
    ∃ a b : G, ∀ i j : Fin 3, M i j ∈ Subgroup.closure ({a, b} : Set G) := by
  obtain ⟨hMagic, i₀, j₀, h1⟩ := hM
  obtain ⟨a, b, c, rfl⟩ := exists_eq_abelianThreeSquare_of_isMagicSquare hMagic
  refine ⟨a, b, fun i j ↦ ?_⟩
  rw [← centeredAbelianSquare_mul_eq_abelianThreeSquare] at h1 ⊢
  have hw₀ := centeredAbelianSquare_mem_closure a b i₀ j₀
  have hc_eq : c = (centeredAbelianSquare a b i₀ j₀)⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [hc_eq]
  exact mul_mem (centeredAbelianSquare_mem_closure a b i j) (inv_mem hw₀)

end Papers.arxiv_2308_01858

end
