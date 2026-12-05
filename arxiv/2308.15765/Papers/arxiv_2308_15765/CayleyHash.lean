/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski, "Cryptanalysis of a
   Cayley Hash Function Based on Affine Maps in one Variable over a Finite Field",
   arXiv:2308.15765 (v3), https://arxiv.org/abs/2308.15765. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Cayley Hash Functions and the Shpilrain–Sosnovski Affine Hash

This module formalizes Section 1, Section 2, and Section 3.1 of Bianca Sosnovski,
*Cryptanalysis of a Cayley Hash Function Based on Affine Maps in one Variable over a Finite Field*
(`arXiv:2308.15765v3`).

## Main definitions and results

* `IsPreimage`, `IsSecondPreimage`, `IsCollision`, `HasCollision`, `CollisionFree`:
  preimages, second preimages, and collisions for a hash function `h : α → β` (Definition 1).
* `cayleyHash`, `cayleyHashFreeMonoidHom`, `binaryCayleyHash`, `IsCayleyGeneratorMap`:
  Cayley hash evaluation `h(x₁ x₂ ⋯ xₖ) = π(x₁) π(x₂) ⋯ π(xₖ)` into a monoid or group `G`
  (Definition 2), its concatenation homomorphism law `h(x ++ y) = h(x) * h(y)`, and the
  binary example hashing `101011` to `B A B A B²`.
* `BalanceSolution`, `RepresentationSolution`, `FactorizationSolution`,
  `nonempty_balanceSolution_iff`, `nonempty_factorizationSolution_iff`:
  the balance, representation, and factorization problems in a group `G` with generating map `π`
  and length bound `L`, together with reductions to collisions, second preimages, and preimages.
* `zemorGenA`, `zemorGenB`, `tillichZemorMatrixA`, `tillichZemorMatrixB`, `tillichZemorGenA`,
  `tillichZemorGenB`:
  the classical Zémor and Tillich–Zémor generators in `SL(2, R)` from Section 1.
* `affineElem`, `affineLinear`, `affineTranslation`, `affineToMatrix`,
  `int_affine_semigroup_free`, `int_ssGenerators_free`:
  one-dimensional affine transformations `x ↦ a * x + b` in `TauCeti.AffineGroup R`, their
  injective monoid homomorphism into `2 × 2` upper-triangular matrices `![![a, b], ![0, 1]]`,
  and freeness of non-commuting integer affine semigroups with `a, c ≥ 2` (Section 3.1).
* `unitTwo`, `unitThree`, `ssGen0`, `ssGen1`, `ssGen`, `ssGenSubgroup`,
  `isCayleyGeneratorMap_ssGenSubgroup`, `ssGroupHash`, `ssPairHash`, `ssPairEncode_eq_smul`:
  the Shpilrain–Sosnovski generators `f₀(x) = 2x + 1` and `f₁(x) = 3x + 1` in
  `TauCeti.AffineGroup (ZMod p)` for prime `p > 3`, their non-commutativity, and the group and
  pair hashes `h(b₁ ⋯ bₖ) = f_{b₁} ⋯ f_{bₖ}` and `H(b₁ ⋯ bₖ) = (r + s, s)`.
-/

public section

namespace Papers.arxiv_2308_15765

open Matrix TauCeti

/-! ## Section 2: Cryptographic Hash Properties (Definition 1) -/

/-- `x` is a preimage of the hash digest `y` under `h` if `h x = y` (Definition 1). -/
def IsPreimage {α β : Type*} (h : α → β) (y : β) (x : α) : Prop :=
  h x = y

/-- `x₂` is a second preimage of `x₁` under `h` if `x₁ ≠ x₂` and `h x₁ = h x₂`
(Definition 1). -/
def IsSecondPreimage {α β : Type*} (h : α → β) (x₁ x₂ : α) : Prop :=
  x₁ ≠ x₂ ∧ h x₁ = h x₂

/-- A pair `(x₁, x₂)` is a collision for `h` if `x₁ ≠ x₂` and `h x₁ = h x₂`
(Definition 1). -/
def IsCollision {α β : Type*} (h : α → β) (x₁ x₂ : α) : Prop :=
  x₁ ≠ x₂ ∧ h x₁ = h x₂

/-- A hash function `h` admits a collision if there exist distinct inputs `x₁ ≠ x₂` with
`h x₁ = h x₂`. -/
def HasCollision {α β : Type*} (h : α → β) : Prop :=
  ∃ x₁ x₂ : α, IsCollision h x₁ x₂

/-- A hash function `h` is collision-free on its domain if no two distinct inputs have the
same hash value. -/
def CollisionFree {α β : Type*} (h : α → β) : Prop :=
  ¬ HasCollision h

@[simp]
theorem isPreimage_iff {α β : Type*} (h : α → β) (y : β) (x : α) :
    IsPreimage h y x ↔ h x = y :=
  Iff.rfl

@[simp]
theorem isSecondPreimage_iff {α β : Type*} (h : α → β) (x₁ x₂ : α) :
    IsSecondPreimage h x₁ x₂ ↔ x₁ ≠ x₂ ∧ h x₁ = h x₂ :=
  Iff.rfl

@[simp]
theorem isCollision_iff {α β : Type*} (h : α → β) (x₁ x₂ : α) :
    IsCollision h x₁ x₂ ↔ x₁ ≠ x₂ ∧ h x₁ = h x₂ :=
  Iff.rfl

@[simp]
theorem hasCollision_iff {α β : Type*} (h : α → β) :
    HasCollision h ↔ ∃ x₁ x₂ : α, IsCollision h x₁ x₂ :=
  Iff.rfl

@[simp]
theorem collisionFree_iff {α β : Type*} (h : α → β) :
    CollisionFree h ↔ ¬ HasCollision h :=
  Iff.rfl

/-- Symmetry of the collision relation `IsCollision h`. -/
theorem IsCollision.symm {α β : Type*} {h : α → β} {x₁ x₂ : α}
    (hc : IsCollision h x₁ x₂) : IsCollision h x₂ x₁ :=
  ⟨hc.1.symm, hc.2.symm⟩

/-- Every second preimage `x₂` for `x₁` directly constitutes a collision `(x₁, x₂)` for `h`
(Section 2, paragraph following Definition 1). -/
theorem IsSecondPreimage.isCollision {α β : Type*} {h : α → β} {x₁ x₂ : α}
    (hs : IsSecondPreimage h x₁ x₂) : IsCollision h x₁ x₂ :=
  hs

/-- Existence of a second preimage for any input `x₁` implies that `h` has a collision
(Section 2, line 133: collision resistance implies second-preimage resistance). -/
theorem hasCollision_of_isSecondPreimage {α β : Type*} {h : α → β} {x₁ x₂ : α}
    (hs : IsSecondPreimage h x₁ x₂) : HasCollision h :=
  ⟨x₁, x₂, hs⟩

/-- If `h` is collision-free, no input `x₁` admits a second preimage `x₂`. -/
theorem not_isSecondPreimage_of_collisionFree {α β : Type*} {h : α → β}
    (hcf : CollisionFree h) (x₁ x₂ : α) : ¬ IsSecondPreimage h x₁ x₂ :=
  fun hs ↦ hcf (hasCollision_of_isSecondPreimage hs)

/-- Any function from an infinite domain into a finite codomain admits a collision. -/
theorem hasCollision_of_infinite_of_finite {α β : Type*} [Infinite α] [Finite β]
    (h : α → β) : HasCollision h := by
  rcases Finite.exists_ne_map_eq_of_infinite h with ⟨x₁, x₂, hne, heq⟩
  exact ⟨x₁, x₂, hne, heq⟩

/-! ## Section 2: Cayley Hash Functions and Group Problems (Definition 2) -/

/-- The Cayley hash function associated to an alphabet map `π : α → G` into a monoid `G`,
mapping a word `x₁ x₂ ⋯ xₖ` to the product `π(x₁) π(x₂) ⋯ π(xₖ)` (Definition 2). -/
def cayleyHash {α G : Type*} [Monoid G] (π : α → G) (w : List α) : G :=
  (w.map π).prod

@[simp]
theorem cayleyHash_nil {α G : Type*} [Monoid G] (π : α → G) :
    cayleyHash π [] = 1 := by
  rfl

@[simp]
theorem cayleyHash_cons {α G : Type*} [Monoid G] (π : α → G) (a : α) (w : List α) :
    cayleyHash π (a :: w) = π a * cayleyHash π w := by
  simp [cayleyHash]

theorem cayleyHash_singleton {α G : Type*} [Monoid G] (π : α → G) (a : α) :
    cayleyHash π [a] = π a := by
  simp [cayleyHash]

/-- The concatenation property of a Cayley hash: `h(x ++ y) = h(x) * h(y)`
(Section 2, line 148). -/
@[simp]
theorem cayleyHash_append {α G : Type*} [Monoid G] (π : α → G) (x y : List α) :
    cayleyHash π (x ++ y) = cayleyHash π x * cayleyHash π y := by
  simp [cayleyHash, List.map_append, List.prod_append]

/-- Hashing a repeated letter `a` of length `n` evaluates to `π a ^ n`. -/
@[simp]
theorem cayleyHash_replicate {α G : Type*} [Monoid G] (π : α → G) (n : ℕ) (a : α) :
    cayleyHash π (List.replicate n a) = π a ^ n := by
  simp [cayleyHash]

/-- The Cayley hash packaged as a monoid homomorphism `FreeMonoid α →* G`. -/
def cayleyHashFreeMonoidHom {α G : Type*} [Monoid G] (π : α → G) :
    FreeMonoid α →* G :=
  FreeMonoid.lift π

/-- `cayleyHashFreeMonoidHom` agrees with `cayleyHash` on the underlying list. -/
theorem cayleyHashFreeMonoidHom_apply {α G : Type*} [Monoid G] (π : α → G)
    (w : FreeMonoid α) :
    cayleyHashFreeMonoidHom π w = cayleyHash π w.toList :=
  FreeMonoid.lift_apply π w

/-- The binary generator assignment `0 ↦ A` (`false ↦ A`) and `1 ↦ B` (`true ↦ B`)
(Section 2, lines 143–148). -/
def binaryGenMap {G : Type*} (A B : G) : Bool → G
  | false => A
  | true => B

@[simp]
theorem binaryGenMap_false {G : Type*} (A B : G) : binaryGenMap A B false = A := by
  rfl

@[simp]
theorem binaryGenMap_true {G : Type*} (A B : G) : binaryGenMap A B true = B := by
  rfl

/-- Binary Cayley hash on bit strings `List Bool` with generators `A` (for bit `0` / `false`)
and `B` (for bit `1` / `true`). -/
def binaryCayleyHash {G : Type*} [Monoid G] (A B : G) (w : List Bool) : G :=
  cayleyHash (binaryGenMap A B) w

theorem binaryCayleyHash_apply {G : Type*} [Monoid G] (A B : G) (w : List Bool) :
    binaryCayleyHash A B w = cayleyHash (binaryGenMap A B) w := by
  rfl

@[simp]
theorem binaryCayleyHash_nil {G : Type*} [Monoid G] (A B : G) :
    binaryCayleyHash A B [] = 1 := by
  rfl

@[simp]
theorem binaryCayleyHash_cons {G : Type*} [Monoid G] (A B : G) (b : Bool) (w : List Bool) :
    binaryCayleyHash A B (b :: w) = binaryGenMap A B b * binaryCayleyHash A B w := by
  simp [binaryCayleyHash]

theorem binaryCayleyHash_singleton {G : Type*} [Monoid G] (A B : G) (b : Bool) :
    binaryCayleyHash A B [b] = binaryGenMap A B b := by
  simp [binaryCayleyHash]

@[simp]
theorem binaryCayleyHash_append {G : Type*} [Monoid G] (A B : G) (x y : List Bool) :
    binaryCayleyHash A B (x ++ y) = binaryCayleyHash A B x * binaryCayleyHash A B y := by
  simp [binaryCayleyHash]

@[simp]
theorem binaryCayleyHash_replicate {G : Type*} [Monoid G] (A B : G) (n : ℕ) (b : Bool) :
    binaryCayleyHash A B (List.replicate n b) = binaryGenMap A B b ^ n := by
  simp [binaryCayleyHash]

/-- Explicit verification of the example in Section 2 (lines 143–144): under the bit
assignment `0 ↦ A` and `1 ↦ B`, the bit string `101011` hashes to `B A B A B²`. -/
theorem binaryCayleyHash_example_101011 {G : Type*} [Monoid G] (A B : G) :
    binaryCayleyHash A B [true, false, true, false, true, true] =
      B * A * B * A * B ^ 2 := by
  simp [binaryCayleyHash, cayleyHash, sq, mul_assoc]

/-- A solution to the `L`-bounded **balance problem** in `G` with respect to `π : α → G`:
two distinct words `m ≠ m'` of lengths `< L` whose products in `G` are equal
(Section 2, line 156). -/
structure BalanceSolution {α G : Type*} [Monoid G] (π : α → G) (L : ℕ) where
  /-- First input word. -/
  word₁ : List α
  /-- Second input word. -/
  word₂ : List α
  /-- First word has length strictly less than `L`. -/
  length_word₁_lt : word₁.length < L
  /-- Second word has length strictly less than `L`. -/
  length_word₂_lt : word₂.length < L
  /-- The two words are distinct. -/
  word₁_ne_word₂ : word₁ ≠ word₂
  /-- The two words evaluate to the same element in `G`. -/
  hash_eq : cayleyHash π word₁ = cayleyHash π word₂

/-- A solution to the `L`-bounded **representation problem** in `G` with respect to `π : α → G`:
a non-empty word `m` of length `< L` whose product in `G` equals `1`
(Section 2, line 157). -/
structure RepresentationSolution {α G : Type*} [Monoid G] (π : α → G) (L : ℕ) where
  /-- Word representing the identity element. -/
  word : List α
  /-- The word is non-empty, avoiding the trivial empty representation. -/
  word_ne_nil : word ≠ []
  /-- The word has length strictly less than `L`. -/
  length_word_lt : word.length < L
  /-- The product of generators along `word` is `1`. -/
  hash_eq_one : cayleyHash π word = 1

/-- A solution to the `L`-bounded **factorization problem** for `g ∈ G` with respect to
`π : α → G`: a word `m` of length `< L` whose product in `G` equals `g`
(Section 2, line 158). -/
structure FactorizationSolution {α G : Type*} [Monoid G] (π : α → G) (L : ℕ) (g : G) where
  /-- Factorizing word for `g`. -/
  word : List α
  /-- The word has length strictly less than `L`. -/
  length_word_lt : word.length < L
  /-- The product of generators along `word` equals `g`. -/
  hash_eq : cayleyHash π word = g

/-- Every solution to the balance problem yields a collision for the Cayley hash
(Section 2, line 161). -/
theorem BalanceSolution.isCollision {α G : Type*} [Monoid G] {π : α → G} {L : ℕ}
    (sol : BalanceSolution π L) :
    IsCollision (cayleyHash π) sol.word₁ sol.word₂ :=
  ⟨sol.word₁_ne_word₂, sol.hash_eq⟩

/-- Every solution to the representation problem yields a second preimage for any word `w`
by right concatenation `w ++ sol.word` (Section 2, line 161). -/
theorem RepresentationSolution.isSecondPreimage_append {α G : Type*} [Monoid G]
    {π : α → G} {L : ℕ} (sol : RepresentationSolution π L) (w : List α) :
    IsSecondPreimage (cayleyHash π) w (w ++ sol.word) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hnil : sol.word = [] := by
      simpa using congrArg (List.drop w.length) h.symm
    exact sol.word_ne_nil hnil
  · rw [cayleyHash_append, sol.hash_eq_one, mul_one]

/-- Every solution to the representation problem with bound `L` induces a solution to the
balance problem with bound `L` (comparing `sol.word` against the empty word `[]`). -/
def RepresentationSolution.toBalanceSolution {α G : Type*} [Monoid G]
    {π : α → G} {L : ℕ} (sol : RepresentationSolution π L) :
    BalanceSolution π L where
  word₁ := sol.word
  word₂ := []
  length_word₁_lt := sol.length_word_lt
  length_word₂_lt := by
    have hpos : 0 < sol.word.length := List.length_pos_iff.mpr sol.word_ne_nil
    exact lt_trans hpos sol.length_word_lt
  word₁_ne_word₂ := sol.word_ne_nil
  hash_eq := by simp [sol.hash_eq_one]

@[simp]
theorem word₁_toBalanceSolution {α G : Type*} [Monoid G] {π : α → G} {L : ℕ}
    (sol : RepresentationSolution π L) :
    sol.toBalanceSolution.word₁ = sol.word := by
  rfl

@[simp]
theorem word₂_toBalanceSolution {α G : Type*} [Monoid G] {π : α → G} {L : ℕ}
    (sol : RepresentationSolution π L) :
    sol.toBalanceSolution.word₂ = [] := by
  rfl

/-- Every solution to the factorization problem for `g` is a preimage of `g` under the
Cayley hash (Section 2, line 161). -/
theorem FactorizationSolution.isPreimage {α G : Type*} [Monoid G] {π : α → G}
    {L : ℕ} {g : G} (sol : FactorizationSolution π L g) :
    IsPreimage (cayleyHash π) g sol.word :=
  sol.hash_eq

/-- Definition 2 generator condition (`main.tex`, lines 137–141): `π : α → G` is injective
(one-to-one correspondence between the alphabet `α` and `S = Set.range π`) and its image
generates `G`. -/
def IsCayleyGeneratorMap {α G : Type*} [Group G] (π : α → G) : Prop :=
  Function.Injective π ∧ Subgroup.closure (Set.range π) = ⊤

@[simp]
theorem isCayleyGeneratorMap_iff {α G : Type*} [Group G] (π : α → G) :
    IsCayleyGeneratorMap π ↔ Function.Injective π ∧ Subgroup.closure (Set.range π) = ⊤ :=
  Iff.rfl

/-- An `L`-bounded balance solution exists if and only if `cayleyHash π` admits a collision
on words of length `< L` (Section 2, line 161). -/
theorem nonempty_balanceSolution_iff {α G : Type*} [Monoid G] (π : α → G) (L : ℕ) :
    Nonempty (BalanceSolution π L) ↔
      ∃ w₁ w₂ : List α, w₁.length < L ∧ w₂.length < L ∧ IsCollision (cayleyHash π) w₁ w₂ := by
  constructor
  · rintro ⟨sol⟩
    exact ⟨sol.word₁, sol.word₂, sol.length_word₁_lt, sol.length_word₂_lt, sol.isCollision⟩
  · rintro ⟨w₁, w₂, h₁, h₂, hne, heq⟩
    exact ⟨⟨w₁, w₂, h₁, h₂, hne, heq⟩⟩

/-- An `L`-bounded factorization solution for `g` exists if and only if `g` has a preimage of
length `< L` under `cayleyHash π` (Section 2, line 161). -/
theorem nonempty_factorizationSolution_iff {α G : Type*} [Monoid G] (π : α → G) (L : ℕ)
    (g : G) :
    Nonempty (FactorizationSolution π L g) ↔
      ∃ w : List α, w.length < L ∧ IsPreimage (cayleyHash π) g w := by
  constructor
  · rintro ⟨sol⟩
    exact ⟨sol.word, sol.length_word_lt, sol.isPreimage⟩
  · rintro ⟨w, hlt, heq⟩
    exact ⟨⟨w, hlt, heq⟩⟩

/-! ## Section 1: Classical `SL₂` Cayley Hash Generators (Zémor and Tillich–Zémor) -/

/-- Zémor's first generator `![![1, 1], ![0, 1]]` in `SL(2, R)` (Section 1, lines 82–87). -/
def zemorGenA (R : Type*) [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 1; 0, 1], by simp [det_fin_two]⟩

/-- Zémor's second generator `![![1, 0], ![1, 1]]` in `SL(2, R)` (Section 1, lines 89–94). -/
def zemorGenB (R : Type*) [CommRing R] : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩

@[simp]
theorem coe_zemorGenA (R : Type*) [CommRing R] :
    (zemorGenA R : Matrix (Fin 2) (Fin 2) R) = !![1, 1; 0, 1] := by
  rfl

@[simp]
theorem coe_zemorGenB (R : Type*) [CommRing R] :
    (zemorGenB R : Matrix (Fin 2) (Fin 2) R) = !![1, 0; 1, 1] := by
  rfl

/-- Tillich–Zémor's first generator matrix `![![α, 1], ![1, 0]]` over a ring `R`
(Section 1, lines 99–101). -/
def tillichZemorMatrixA {R : Type*} [CommRing R] (α : R) : Matrix (Fin 2) (Fin 2) R :=
  !![α, 1; 1, 0]

/-- Tillich–Zémor's second generator matrix `![![α, α + 1], ![1, 1]]` over a ring `R`
(Section 1, lines 99–101). -/
def tillichZemorMatrixB {R : Type*} [CommRing R] (α : R) : Matrix (Fin 2) (Fin 2) R :=
  !![α, α + 1; 1, 1]

@[simp]
theorem tillichZemorMatrixA_eq {R : Type*} [CommRing R] (α : R) :
    tillichZemorMatrixA α = !![α, 1; 1, 0] := by
  rfl

@[simp]
theorem tillichZemorMatrixB_eq {R : Type*} [CommRing R] (α : R) :
    tillichZemorMatrixB α = !![α, α + 1; 1, 1] := by
  rfl

/-- Over a characteristic-2 ring (where `(-1 : R) = 1`), both Tillich–Zémor generator matrices
have determinant `1` and thus belong to `SL(2, R)` (Section 1, lines 99–103). -/
theorem det_tillichZemorMatrixA {R : Type*} [CommRing R] (α : R) (hchar : (-1 : R) = 1) :
    (tillichZemorMatrixA α).det = 1 := by
  simp [tillichZemorMatrixA, det_fin_two, hchar]

/-- Over a characteristic-2 ring (where `(-1 : R) = 1`), the second Tillich–Zémor generator
matrix has determinant `1`. -/
theorem det_tillichZemorMatrixB {R : Type*} [CommRing R] (α : R) (hchar : (-1 : R) = 1) :
    (tillichZemorMatrixB α).det = 1 := by
  have hsub : α - (α + 1) = -1 := by ring
  simp [tillichZemorMatrixB, det_fin_two, hsub, hchar]

/-- Tillich–Zémor's first generator packaged in `SL(2, R)` over a ring with `-1 = 1`
(Section 1, lines 99–103). -/
def tillichZemorGenA {R : Type*} [CommRing R] (α : R) (hchar : (-1 : R) = 1) :
    SpecialLinearGroup (Fin 2) R :=
  ⟨tillichZemorMatrixA α, det_tillichZemorMatrixA α hchar⟩

/-- Tillich–Zémor's second generator packaged in `SL(2, R)` over a ring with `-1 = 1`
(Section 1, lines 99–103). -/
def tillichZemorGenB {R : Type*} [CommRing R] (α : R) (hchar : (-1 : R) = 1) :
    SpecialLinearGroup (Fin 2) R :=
  ⟨tillichZemorMatrixB α, det_tillichZemorMatrixB α hchar⟩

@[simp]
theorem coe_tillichZemorGenA {R : Type*} [CommRing R] (α : R) (hchar : (-1 : R) = 1) :
    (tillichZemorGenA α hchar : Matrix (Fin 2) (Fin 2) R) = !![α, 1; 1, 0] := by
  rfl

@[simp]
theorem coe_tillichZemorGenB {R : Type*} [CommRing R] (α : R) (hchar : (-1 : R) = 1) :
    (tillichZemorGenB α hchar : Matrix (Fin 2) (Fin 2) R) = !![α, α + 1; 1, 1] := by
  rfl

/-! ## Section 3.1: One-Dimensional Affine Maps and Upper-Triangular Matrices -/

/-- Construct the affine transformation `x ↦ a * x + b` in `TauCeti.AffineGroup R` from a
unit slope `a : Rˣ` and translation `b : R` (Section 3.1, line 183). -/
def affineElem {R : Type*} [Ring R] (a : Rˣ) (b : R) : TauCeti.AffineGroup R :=
  ⟨Multiplicative.ofAdd b, a⟩

/-- The linear coefficient (slope) `r ∈ R` of an affine transformation `g ∈ AffineGroup R`. -/
def affineLinear {R : Type*} [Ring R] (g : TauCeti.AffineGroup R) : R :=
  (g.right : R)

/-- The translation coefficient `s ∈ R` of an affine transformation `g ∈ AffineGroup R`. -/
def affineTranslation {R : Type*} [Ring R] (g : TauCeti.AffineGroup R) : R :=
  g.left.toAdd

theorem affineElem_def {R : Type*} [Ring R] (a : Rˣ) (b : R) :
    affineElem a b = ⟨Multiplicative.ofAdd b, a⟩ := by
  rfl

theorem affineLinear_def {R : Type*} [Ring R] (g : TauCeti.AffineGroup R) :
    affineLinear g = (g.right : R) := by
  rfl

theorem affineTranslation_def {R : Type*} [Ring R] (g : TauCeti.AffineGroup R) :
    affineTranslation g = g.left.toAdd := by
  rfl

@[simp]
theorem left_affineElem {R : Type*} [Ring R] (a : Rˣ) (b : R) :
    (affineElem a b).left = Multiplicative.ofAdd b := by
  rfl

@[simp]
theorem right_affineElem {R : Type*} [Ring R] (a : Rˣ) (b : R) :
    (affineElem a b).right = a := by
  rfl

@[simp]
theorem affineLinear_affineElem {R : Type*} [Ring R] (a : Rˣ) (b : R) :
    affineLinear (affineElem a b) = (a : R) := by
  rfl

@[simp]
theorem affineTranslation_affineElem {R : Type*} [Ring R] (a : Rˣ) (b : R) :
    affineTranslation (affineElem a b) = b := by
  rfl

@[simp]
theorem affineLinear_one {R : Type*} [Ring R] :
    affineLinear (1 : TauCeti.AffineGroup R) = 1 := by
  rfl

@[simp]
theorem affineTranslation_one {R : Type*} [Ring R] :
    affineTranslation (1 : TauCeti.AffineGroup R) = 0 := by
  rfl

/-- Composition of affine transformations `g₁(x) = r₁ x + s₁` and `g₂(x) = r₂ x + s₂` has
linear coefficient `r₁ * r₂` and translation coefficient `s₁ + r₁ * s₂`. -/
@[simp]
theorem affineLinear_mul {R : Type*} [Ring R] (g₁ g₂ : TauCeti.AffineGroup R) :
    affineLinear (g₁ * g₂) = affineLinear g₁ * affineLinear g₂ := by
  rfl

@[simp]
theorem affineTranslation_mul {R : Type*} [Ring R] (g₁ g₂ : TauCeti.AffineGroup R) :
    affineTranslation (g₁ * g₂) =
      affineTranslation g₁ + affineLinear g₁ * affineTranslation g₂ := by
  simp [affineTranslation, affineLinear, SemidirectProduct.mul_left]

/-- Over a ring `R`, `affineElem a b` acts on `x : R` by `a * x + b`
(Section 3.1, line 183). -/
theorem affineElem_smul {R : Type*} [Ring R] (a : Rˣ) (b x : R) :
    affineElem a b • x = (a : R) * x + b := by
  rw [TauCeti.AffineGroup.smul_def, add_comm]
  rfl

/-- Composition of `affineElem a b` (`x ↦ a x + b`) and `affineElem c d` (`x ↦ c x + d`)
equals `affineElem (a * c) (a * d + b)` (Section 3.1, lines 183–189). -/
theorem affineElem_mul {R : Type*} [Ring R] (a c : Rˣ) (b d : R) :
    affineElem a b * affineElem c d = affineElem (a * c) ((a : R) * d + b) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.ext
    simp [affineElem, SemidirectProduct.mul_left, add_comm]
  · rfl

/-- Two elements of `TauCeti.AffineGroup R` are equal if and only if their linear and
translation coefficients are equal. -/
theorem affineGroup_ext_iff {R : Type*} [Ring R] (g₁ g₂ : TauCeti.AffineGroup R) :
    g₁ = g₂ ↔ affineLinear g₁ = affineLinear g₂ ∧
      affineTranslation g₁ = affineTranslation g₂ := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hr, hs⟩
    exact SemidirectProduct.ext (Multiplicative.ext hs) (Units.ext hr)

/-- The canonical upper-triangular `2 × 2` matrix `![![a, b], ![0, 1]]` associated to an
affine map `x ↦ a x + b` (Section 3.1, lines 184–188). -/
def upperTriangularAffineMatrix {R : Type*} [Semiring R] (a b : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![a, b; 0, 1]

theorem upperTriangularAffineMatrix_eq {R : Type*} [Semiring R] (a b : R) :
    upperTriangularAffineMatrix a b = !![a, b; 0, 1] := by
  rfl

@[simp]
theorem upperTriangularAffineMatrix_zero_zero {R : Type*} [Semiring R] (a b : R) :
    upperTriangularAffineMatrix a b 0 0 = a := by
  rfl

@[simp]
theorem upperTriangularAffineMatrix_zero_one {R : Type*} [Semiring R] (a b : R) :
    upperTriangularAffineMatrix a b 0 1 = b := by
  rfl

@[simp]
theorem upperTriangularAffineMatrix_one_zero {R : Type*} [Semiring R] (a b : R) :
    upperTriangularAffineMatrix a b 1 0 = 0 := by
  rfl

@[simp]
theorem upperTriangularAffineMatrix_one_one {R : Type*} [Semiring R] (a b : R) :
    upperTriangularAffineMatrix a b 1 1 = 1 := by
  rfl

/-- Multiplication of upper-triangular affine matrices corresponds to composition of
1D affine maps: `![![a, b], ![0, 1]] * ![![c, d], ![0, 1]] = ![![a * c, a * d + b], ![0, 1]]`
(Section 3.1, lines 183–189). -/
@[simp]
theorem upperTriangularAffineMatrix_mul {R : Type*} [Semiring R] (a b c d : R) :
    upperTriangularAffineMatrix a b * upperTriangularAffineMatrix c d =
      upperTriangularAffineMatrix (a * c) (a * d + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperTriangularAffineMatrix, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The monoid homomorphism embedding `TauCeti.AffineGroup R` into `2 × 2` upper-triangular
matrices `g ↦ ![![r, s], ![0, 1]]` (Section 3.1, lines 183–189). -/
def affineToMatrix (R : Type*) [Ring R] :
    TauCeti.AffineGroup R →* Matrix (Fin 2) (Fin 2) R where
  toFun g := upperTriangularAffineMatrix (affineLinear g) (affineTranslation g)
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' g₁ g₂ := by
    rw [upperTriangularAffineMatrix_mul, affineLinear_mul, affineTranslation_mul, add_comm]

theorem affineToMatrix_apply (R : Type*) [Ring R] (g : TauCeti.AffineGroup R) :
    affineToMatrix R g = upperTriangularAffineMatrix (affineLinear g) (affineTranslation g) := by
  rfl

@[simp]
theorem affineToMatrix_affineElem {R : Type*} [Ring R] (a : Rˣ) (b : R) :
    affineToMatrix R (affineElem a b) = !![(a : R), b; 0, 1] := by
  rfl

/-- The matrix representation `affineToMatrix R` is injective, realizing the isomorphism between
1D affine transformations under composition and `2 × 2` upper-triangular matrices of the form
`![![a, b], ![0, 1]]` under matrix multiplication (Section 3.1, lines 183–189). -/
theorem affineToMatrix_injective (R : Type*) [Ring R] :
    Function.Injective (affineToMatrix R) := by
  intro g₁ g₂ h
  rw [affineGroup_ext_iff]
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  exact ⟨h00, h01⟩

/-- Two upper-triangular affine matrices `![![a, b], ![0, 1]]` and `![![c, d], ![0, 1]]`
commute if and only if `(a - 1) * d = (c - 1) * b` (Section 3.1, line 189). -/
theorem upperTriangularAffineMatrix_comm_iff {R : Type*} [CommRing R] (a b c d : R) :
    upperTriangularAffineMatrix a b * upperTriangularAffineMatrix c d =
      upperTriangularAffineMatrix c d * upperTriangularAffineMatrix a b ↔
      (a - 1) * d = (c - 1) * b := by
  rw [upperTriangularAffineMatrix_mul, upperTriangularAffineMatrix_mul]
  constructor
  · intro h
    have h01 : a * d + b = c * b + d := congrFun (congrFun h 0) 1
    linear_combination h01
  · intro h
    have h01 : a * d + b = c * b + d := by linear_combination h
    rw [mul_comm a c, h01]

/-- Over `ℤ`, the linear maps `f₀(x) = 2x + 1` and `f₁(x) = 3x + 1` satisfy `2 ≥ 2`, `3 ≥ 2`,
and do not commute (the Cassaigne–Harju–Karhumäki freeness hypotheses cited in Section 3.1,
line 189). -/
theorem int_ssGenerators_not_comm :
    upperTriangularAffineMatrix (2 : ℤ) 1 * upperTriangularAffineMatrix (3 : ℤ) 1 ≠
      upperTriangularAffineMatrix (3 : ℤ) 1 * upperTriangularAffineMatrix (2 : ℤ) 1 := by
  rw [ne_eq, upperTriangularAffineMatrix_comm_iff]
  decide

private def evalAffWord (a b c d : ℚ) : List Bool → ℚ → ℚ
  | [], x => x
  | false :: w, x => a * evalAffWord a b c d w x + b
  | true :: w, x => c * evalAffWord a b c d w x + d

private def invAffWord (a b c d : ℚ) : List Bool → ℚ → ℚ
  | [], y => y
  | false :: w, y => invAffWord a b c d w ((y - b) / a)
  | true :: w, y => invAffWord a b c d w ((y - d) / c)

private theorem invAffWord_append (a b c d : ℚ) (w₁ w₂ : List Bool) (y : ℚ) :
    invAffWord a b c d (w₁ ++ w₂) y = invAffWord a b c d w₂ (invAffWord a b c d w₁ y) := by
  induction w₁ generalizing y with
  | nil => rfl
  | cons bit rest ih => cases bit <;> exact ih _

private theorem invAffWord_evalAffWord {a b c d : ℚ} (ha : a ≠ 0) (hc : c ≠ 0)
    (w : List Bool) (x : ℚ) :
    invAffWord a b c d w (evalAffWord a b c d w x) = x := by
  induction w with
  | nil => rfl
  | cons bit rest ih =>
    cases bit
    · simp only [evalAffWord, invAffWord, add_sub_cancel_right, mul_div_cancel_left₀ _ ha, ih]
    · simp only [evalAffWord, invAffWord, add_sub_cancel_right, mul_div_cancel_left₀ _ hc, ih]

private theorem evalAffWord_invAffWord {a b c d : ℚ} (ha : a ≠ 0) (hc : c ≠ 0)
    (w : List Bool) (y : ℚ) :
    evalAffWord a b c d w (invAffWord a b c d w y) = y := by
  induction w generalizing y with
  | nil => rfl
  | cons bit rest ih =>
    cases bit
    · simp only [evalAffWord, invAffWord, ih, mul_div_cancel₀ _ ha, sub_add_cancel]
    · simp only [evalAffWord, invAffWord, ih, mul_div_cancel₀ _ hc, sub_add_cancel]

private theorem evalAffWord_eq_matrix_apply (a b c d : ℤ) (w : List Bool) (x : ℚ) :
    let M := binaryCayleyHash (upperTriangularAffineMatrix a b)
      (upperTriangularAffineMatrix c d) w
    evalAffWord (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) w x = (M 0 0 : ℚ) * x + (M 0 1 : ℚ) := by
  induction w with
  | nil =>
    simp [binaryCayleyHash, evalAffWord]
  | cons bit rest ih =>
    have hbot : ∀ u : List Bool,
        binaryCayleyHash (upperTriangularAffineMatrix a b) (upperTriangularAffineMatrix c d) u =
          upperTriangularAffineMatrix
            (binaryCayleyHash (upperTriangularAffineMatrix a b)
              (upperTriangularAffineMatrix c d) u 0 0)
            (binaryCayleyHash (upperTriangularAffineMatrix a b)
              (upperTriangularAffineMatrix c d) u 0 1) := by
      intro u
      induction u with
      | nil =>
        ext i j
        fin_cases i <;> fin_cases j <;> simp [binaryCayleyHash, upperTriangularAffineMatrix]
      | cons b' r' ihr' =>
        cases b'
        · have h1 : binaryCayleyHash (upperTriangularAffineMatrix a b)
              (upperTriangularAffineMatrix c d) (false :: r') =
              upperTriangularAffineMatrix a b *
                binaryCayleyHash (upperTriangularAffineMatrix a b)
                  (upperTriangularAffineMatrix c d) r' := by
            simp [binaryCayleyHash]
          rw [h1]
          conv_lhs => rw [ihr', upperTriangularAffineMatrix_mul]
          conv_rhs => rw [ihr', upperTriangularAffineMatrix_mul]
          simp [upperTriangularAffineMatrix]
        · have h1 : binaryCayleyHash (upperTriangularAffineMatrix a b)
              (upperTriangularAffineMatrix c d) (true :: r') =
              upperTriangularAffineMatrix c d *
                binaryCayleyHash (upperTriangularAffineMatrix a b)
                  (upperTriangularAffineMatrix c d) r' := by
            simp [binaryCayleyHash]
          rw [h1]
          conv_lhs => rw [ihr', upperTriangularAffineMatrix_mul]
          conv_rhs => rw [ihr', upperTriangularAffineMatrix_mul]
          simp [upperTriangularAffineMatrix]
    have hr := hbot rest
    cases bit
    · have hm : binaryCayleyHash (upperTriangularAffineMatrix a b)
          (upperTriangularAffineMatrix c d) (false :: rest) =
          upperTriangularAffineMatrix a b *
            upperTriangularAffineMatrix
              (binaryCayleyHash (upperTriangularAffineMatrix a b)
                (upperTriangularAffineMatrix c d) rest 0 0)
              (binaryCayleyHash (upperTriangularAffineMatrix a b)
                (upperTriangularAffineMatrix c d) rest 0 1) := by
        simpa [binaryCayleyHash] using congrArg (upperTriangularAffineMatrix a b * ·) hr
      simp only [evalAffWord, ih]
      rw [hm, upperTriangularAffineMatrix_mul]
      simp only [upperTriangularAffineMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_add]
      ring
    · have hm : binaryCayleyHash (upperTriangularAffineMatrix a b)
          (upperTriangularAffineMatrix c d) (true :: rest) =
          upperTriangularAffineMatrix c d *
            upperTriangularAffineMatrix
              (binaryCayleyHash (upperTriangularAffineMatrix a b)
                (upperTriangularAffineMatrix c d) rest 0 0)
              (binaryCayleyHash (upperTriangularAffineMatrix a b)
                (upperTriangularAffineMatrix c d) rest 0 1) := by
        simpa [binaryCayleyHash] using congrArg (upperTriangularAffineMatrix c d * ·) hr
      simp only [evalAffWord, ih]
      rw [hm, upperTriangularAffineMatrix_mul]
      simp only [upperTriangularAffineMatrix, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_mul, Int.cast_add]
      ring

private theorem invAffWord_injective_of_lt {a b c d : ℚ} (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hfp : -b / (a - 1) < -d / (c - 1)) :
    Function.Injective (invAffWord a b c d) := by
  let pf : ℚ := -b / (a - 1)
  let pg : ℚ := -d / (c - 1)
  let mid : ℚ := (pf + pg) / 2
  have hfp' : pf < pg := hfp
  have hmid_eq : 2 * mid = pf + pg := by dsimp [mid]; ring
  have ha0 : (0 : ℚ) < a := by linarith
  have hc0 : (0 : ℚ) < c := by linarith
  have ha1 : (0 : ℚ) < a - 1 := by linarith
  have hc1 : (0 : ℚ) < c - 1 := by linarith
  have hpf_eq : (a - 1) * pf = -b := mul_div_cancel₀ (-b) (ne_of_gt ha1)
  have hpg_eq : (c - 1) * pg = -d := mul_div_cancel₀ (-d) (ne_of_gt hc1)
  have hstep0 : ∀ y, pf < y → y < pg → pf < (y - b) / a ∧ (y - b) / a < mid := by
    intro y h1 h2
    have hlow : pf * a < y - b := by nlinarith
    have hhi : y - b < mid * a := by
      have : (pg - pf) * 2 ≤ (pg - pf) * a := by nlinarith
      nlinarith
    exact ⟨(lt_div_iff₀ ha0).mpr hlow, (div_lt_iff₀ ha0).mpr hhi⟩
  have hstep1 : ∀ y, pf < y → y < pg → mid < (y - d) / c ∧ (y - d) / c < pg := by
    intro y h1 h2
    have hlow : mid * c < y - d := by
      have : (pg - pf) * 2 ≤ (pg - pf) * c := by nlinarith
      nlinarith
    have hhi : y - d < pg * c := by nlinarith
    exact ⟨(lt_div_iff₀ hc0).mpr hlow, (div_lt_iff₀ hc0).mpr hhi⟩
  have hmem : ∀ w y, pf < y → y < pg →
      pf < invAffWord a b c d w y ∧ invAffWord a b c d w y < pg := by
    intro w
    induction w with
    | nil => intro y h1 h2; exact ⟨h1, h2⟩
    | cons bit rest ih =>
      intro y h1 h2
      cases bit
      · obtain ⟨h1', h2'⟩ := hstep0 y h1 h2
        exact ih _ h1' (by linarith)
      · obtain ⟨h1', h2'⟩ := hstep1 y h1 h2
        exact ih _ (by linarith) h2'
  have hmid_mem : pf < mid ∧ mid < pg := ⟨by linarith, by linarith⟩
  have hlast0 : ∀ u, invAffWord a b c d (u ++ [false]) mid < mid := by
    intro u
    rw [invAffWord_append]
    obtain ⟨h1, h2⟩ := hmem u mid hmid_mem.1 hmid_mem.2
    exact (hstep0 _ h1 h2).2
  have hlast1 : ∀ u, mid < invAffWord a b c d (u ++ [true]) mid := by
    intro u
    rw [invAffWord_append]
    obtain ⟨h1, h2⟩ := hmem u mid hmid_mem.1 hmid_mem.2
    exact (hstep1 _ h1 h2).1
  suffices ∀ n (w₁ w₂ : List Bool), w₁.length ≤ n →
      invAffWord a b c d w₁ = invAffWord a b c d w₂ → w₁ = w₂ by
    intro w₁ w₂ heq
    exact this w₁.length w₁ w₂ (le_refl _) heq
  intro n
  induction n with
  | zero =>
    intro w₁ w₂ hw₁ heq
    have h1 : w₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1
    rcases List.eq_nil_or_concat w₂ with rfl | ⟨u, bit, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at heq
      have hmid := congrFun heq mid
      simp only [invAffWord] at hmid
      cases bit
      · linarith [hlast0 u]
      · linarith [hlast1 u]
  | succ n ih =>
    intro w₁ w₂ hw₁ heq
    rcases List.eq_nil_or_concat w₁ with rfl | ⟨u₁, b₁, rfl⟩
    · rcases List.eq_nil_or_concat w₂ with rfl | ⟨u₂, b₂, rfl⟩
      · rfl
      · rw [List.concat_eq_append] at heq
        have hmid := congrFun heq mid
        simp only [invAffWord] at hmid
        cases b₂
        · linarith [hlast0 u₂]
        · linarith [hlast1 u₂]
    · rw [List.concat_eq_append] at hw₁ heq ⊢
      rcases List.eq_nil_or_concat w₂ with rfl | ⟨u₂, b₂, rfl⟩
      · have hmid := congrFun heq mid
        simp only [invAffWord] at hmid
        cases b₁
        · linarith [hlast0 u₁]
        · linarith [hlast1 u₁]
      · rw [List.concat_eq_append] at heq ⊢
        have hmid := congrFun heq mid
        have hb : b₁ = b₂ := by
          cases b₁ <;> cases b₂
          · rfl
          · linarith [hlast0 u₁, hlast1 u₂]
          · linarith [hlast1 u₁, hlast0 u₂]
          · rfl
        subst hb
        have hu : invAffWord a b c d u₁ = invAffWord a b c d u₂ := by
          funext y
          have hy := congrFun heq y
          rw [invAffWord_append, invAffWord_append] at hy
          cases b₁
          · simp only [invAffWord] at hy
            have hmul := congrArg (· * a) hy
            simp only [div_mul_cancel₀ _ (ne_of_gt ha0)] at hmul
            linarith
          · simp only [invAffWord] at hy
            have hmul := congrArg (· * c) hy
            simp only [div_mul_cancel₀ _ (ne_of_gt hc0)] at hmul
            linarith
        have hlen : u₁.length ≤ n := by
          simp only [List.length_append, List.length_singleton] at hw₁
          omega
        rw [ih u₁ u₂ hlen hu]

/-- **Freeness of non-commuting integer affine semigroups** (Section 3.1, line 189, citing
Cassaigne–Harju–Karhumäki and Shpilrain–Sosnovski): if `a, c ≥ 2` are integers such that
`f(x) = a x + b` and `g(x) = c x + d` do not commute (equivalently `(a - 1) * d ≠ (c - 1) * b`),
then the binary Cayley hash into `2 × 2` upper-triangular integer matrices is injective (the
generated semigroup is free). -/
theorem int_affine_semigroup_free {a b c d : ℤ} (ha : 2 ≤ a) (hc : 2 ≤ c)
    (hnc : (a - 1) * d ≠ (c - 1) * b) :
    Function.Injective
      (binaryCayleyHash (upperTriangularAffineMatrix a b) (upperTriangularAffineMatrix c d)) := by
  intro w₁ w₂ heq
  have haq : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hcq : (2 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
  have ha0 : (a : ℚ) ≠ 0 := by linarith
  have hc0 : (c : ℚ) ≠ 0 := by linarith
  have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by linarith
  have hc1 : (0 : ℚ) < (c : ℚ) - 1 := by linarith
  have heval : evalAffWord (a : ℚ) b c d w₁ = evalAffWord (a : ℚ) b c d w₂ := by
    funext x
    rw [evalAffWord_eq_matrix_apply, evalAffWord_eq_matrix_apply, heq]
  have hinv : invAffWord (a : ℚ) b c d w₁ = invAffWord (a : ℚ) b c d w₂ := by
    funext y
    calc
      invAffWord (a : ℚ) b c d w₁ y =
          invAffWord (a : ℚ) b c d w₂
            (evalAffWord (a : ℚ) b c d w₂ (invAffWord (a : ℚ) b c d w₁ y)) :=
        (invAffWord_evalAffWord ha0 hc0 w₂ _).symm
      _ = invAffWord (a : ℚ) b c d w₂
            (evalAffWord (a : ℚ) b c d w₁ (invAffWord (a : ℚ) b c d w₁ y)) := by
        rw [heval]
      _ = invAffWord (a : ℚ) b c d w₂ y := by
        rw [evalAffWord_invAffWord ha0 hc0 w₁ y]
  have hfp_ne : -(b : ℚ) / ((a : ℚ) - 1) ≠ -(d : ℚ) / ((c : ℚ) - 1) := by
    intro hfp
    have hcross : -(b : ℚ) * ((c : ℚ) - 1) = -(d : ℚ) * ((a : ℚ) - 1) := by
      rw [div_eq_div_iff (ne_of_gt ha1) (ne_of_gt hc1)] at hfp
      exact hfp
    have hq : ((a : ℚ) - 1) * (d : ℚ) = ((c : ℚ) - 1) * (b : ℚ) := by linarith
    have hint : (a - 1) * d = (c - 1) * b := by exact_mod_cast hq
    exact hnc hint
  rcases lt_or_gt_of_ne hfp_ne with hlt | hgt
  · exact invAffWord_injective_of_lt haq hcq hlt hinv
  · have hswap : ∀ w y,
        invAffWord (c : ℚ) d a b (w.map Bool.not) y = invAffWord (a : ℚ) b c d w y := by
      intro w
      induction w with
      | nil => intro y; rfl
      | cons bit rest ih =>
        intro y
        cases bit <;> exact ih _
    have hinv' : invAffWord (c : ℚ) d a b (w₁.map Bool.not) =
        invAffWord (c : ℚ) d a b (w₂.map Bool.not) := by
      funext y
      rw [hswap, hswap, hinv]
    have hmap := invAffWord_injective_of_lt hcq haq hgt hinv'
    have hnot : Function.Injective Bool.not := fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp_all
    exact List.map_injective_iff.mpr hnot hmap

/-- In particular, the integer Shpilrain–Sosnovski generators `f₀(x) = 2x + 1` and
`f₁(x) = 3x + 1` generate a free semigroup over `ℤ` (Section 3.1, lines 189–191). -/
theorem int_ssGenerators_free :
    Function.Injective
      (binaryCayleyHash (upperTriangularAffineMatrix (2 : ℤ) 1)
        (upperTriangularAffineMatrix (3 : ℤ) 1)) :=
  int_affine_semigroup_free (by decide) (by decide) (by decide)

/-! ## Section 3.1: The Shpilrain–Sosnovski Hash Function over `ZMod p` -/

/-- For a prime `p > 3`, `2` is nonzero in `ZMod p`. -/
theorem two_ne_zero_zmod {p : ℕ} (hp : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- For a prime `p > 3`, `3` is nonzero in `ZMod p`. -/
theorem three_ne_zero_zmod {p : ℕ} (hp : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- The unit `2 ∈ (ZMod p)ˣ` for a prime `p > 3`. -/
def unitTwo (p : ℕ) [Fact p.Prime] (hp : 3 < p) : (ZMod p)ˣ :=
  Units.mk0 (2 : ZMod p) (two_ne_zero_zmod hp)

/-- The unit `3 ∈ (ZMod p)ˣ` for a prime `p > 3`. -/
def unitThree (p : ℕ) [Fact p.Prime] (hp : 3 < p) : (ZMod p)ˣ :=
  Units.mk0 (3 : ZMod p) (three_ne_zero_zmod hp)

@[simp]
theorem coe_unitTwo (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ((unitTwo p hp : (ZMod p)ˣ) : ZMod p) = 2 := by
  rfl

@[simp]
theorem coe_unitThree (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ((unitThree p hp : (ZMod p)ˣ) : ZMod p) = 3 := by
  rfl

/-- The first Shpilrain–Sosnovski generator `f₀(x) = 2x + 1 mod p` in
`TauCeti.AffineGroup (ZMod p)` (Section 3.1, line 191). -/
def ssGen0 (p : ℕ) [Fact p.Prime] (hp : 3 < p) : TauCeti.AffineGroup (ZMod p) :=
  affineElem (unitTwo p hp) 1

theorem ssGen0_def (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ssGen0 p hp = affineElem (unitTwo p hp) 1 := by
  rfl

/-- The second Shpilrain–Sosnovski generator `f₁(x) = 3x + 1 mod p` in
`TauCeti.AffineGroup (ZMod p)` (Section 3.1, line 191). -/
def ssGen1 (p : ℕ) [Fact p.Prime] (hp : 3 < p) : TauCeti.AffineGroup (ZMod p) :=
  affineElem (unitThree p hp) 1

theorem ssGen1_def (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ssGen1 p hp = affineElem (unitThree p hp) 1 := by
  rfl

/-- The Shpilrain–Sosnovski binary generator map `0 ↦ f₀` (`false ↦ ssGen0`) and
`1 ↦ f₁` (`true ↦ ssGen1`) (Section 3.1, line 191). -/
def ssGen (p : ℕ) [Fact p.Prime] (hp : 3 < p) : Bool → TauCeti.AffineGroup (ZMod p) :=
  binaryGenMap (ssGen0 p hp) (ssGen1 p hp)

@[simp]
theorem ssGen_false (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ssGen p hp false = ssGen0 p hp := by
  rfl

@[simp]
theorem ssGen_true (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ssGen p hp true = ssGen1 p hp := by
  rfl

@[simp]
theorem affineLinear_ssGen0 (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    affineLinear (ssGen0 p hp) = 2 := by
  rfl

@[simp]
theorem affineTranslation_ssGen0 (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    affineTranslation (ssGen0 p hp) = 1 := by
  rfl

@[simp]
theorem affineLinear_ssGen1 (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    affineLinear (ssGen1 p hp) = 3 := by
  rfl

@[simp]
theorem affineTranslation_ssGen1 (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    affineTranslation (ssGen1 p hp) = 1 := by
  rfl

/-- `f₀(x) = 2x + 1 mod p` acts on `x : ZMod p` by `2 * x + 1` (Section 3.1, line 191). -/
theorem ssGen0_smul {p : ℕ} [Fact p.Prime] (hp : 3 < p) (x : ZMod p) :
    ssGen0 p hp • x = 2 * x + 1 := by
  simpa [ssGen0] using affineElem_smul (unitTwo p hp) 1 x

/-- `f₁(x) = 3x + 1 mod p` acts on `x : ZMod p` by `3 * x + 1` (Section 3.1, line 191). -/
theorem ssGen1_smul {p : ℕ} [Fact p.Prime] (hp : 3 < p) (x : ZMod p) :
    ssGen1 p hp • x = 3 * x + 1 := by
  simpa [ssGen1] using affineElem_smul (unitThree p hp) 1 x

/-- The generator `f₀` is not the identity element of `AffineGroup (ZMod p)`. -/
theorem ssGen0_ne_one {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ssGen0 p hp ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have h1 : (1 : ZMod p) = 0 := by
    simpa using congrArg affineTranslation h
  exact one_ne_zero h1

/-- The generator `f₁` is not the identity element of `AffineGroup (ZMod p)`. -/
theorem ssGen1_ne_one {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ssGen1 p hp ≠ 1 := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have h1 : (1 : ZMod p) = 0 := by
    simpa using congrArg affineTranslation h
  exact one_ne_zero h1

/-- The generators `f₀` and `f₁` are distinct for every prime `p > 3`. -/
theorem ssGen0_ne_ssGen1 {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ssGen0 p hp ≠ ssGen1 p hp := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have h23 : (2 : ZMod p) = 3 := by
    simpa using congrArg affineLinear h
  have h10 : (1 : ZMod p) = 0 := by linear_combination -h23
  exact one_ne_zero h10

/-- The Shpilrain–Sosnovski generators `f₀` and `f₁` do not commute in
`TauCeti.AffineGroup (ZMod p)` for any prime `p > 3`. -/
theorem ssGen0_mul_ssGen1_ne_ssGen1_mul_ssGen0 {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    ssGen0 p hp * ssGen1 p hp ≠ ssGen1 p hp * ssGen0 p hp := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have ht := congrArg affineTranslation h
  simp only [affineTranslation_mul, affineTranslation_ssGen0, affineLinear_ssGen0,
    affineTranslation_ssGen1, affineLinear_ssGen1] at ht
  have h10 : (1 : ZMod p) = 0 := by linear_combination -ht
  exact one_ne_zero h10

/-- The subgroup `G = ⟨f₀, f₁⟩ ≤ TauCeti.AffineGroup (ZMod p)` generated by `f₀` and `f₁`
(Section 3.2, line 210). -/
def ssSubgroup (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    Subgroup (TauCeti.AffineGroup (ZMod p)) :=
  Subgroup.closure {ssGen0 p hp, ssGen1 p hp}

theorem ssSubgroup_def (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ssSubgroup p hp = Subgroup.closure {ssGen0 p hp, ssGen1 p hp} := by
  rfl

theorem ssGen0_mem_ssSubgroup (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ssGen0 p hp ∈ ssSubgroup p hp :=
  Subgroup.subset_closure (by simp)

theorem ssGen1_mem_ssSubgroup (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ssGen1 p hp ∈ ssSubgroup p hp :=
  Subgroup.subset_closure (by simp)

/-- The Shpilrain–Sosnovski group hash `h(b₁ b₂ ⋯ bₖ) = f_{b₁} f_{b₂} ⋯ f_{bₖ} mod p`
evaluating a bit string to an element of `TauCeti.AffineGroup (ZMod p)`
(Section 3.1, line 191, and Section 3.2, line 207). -/
def ssGroupHash (p : ℕ) [Fact p.Prime] (hp : 3 < p) (m : List Bool) :
    TauCeti.AffineGroup (ZMod p) :=
  cayleyHash (ssGen p hp) m

theorem ssGroupHash_apply (p : ℕ) [Fact p.Prime] (hp : 3 < p) (m : List Bool) :
    ssGroupHash p hp m = cayleyHash (ssGen p hp) m := by
  rfl

@[simp]
theorem ssGroupHash_nil (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ssGroupHash p hp [] = 1 := by
  rfl

@[simp]
theorem ssGroupHash_cons (p : ℕ) [Fact p.Prime] (hp : 3 < p) (b : Bool) (m : List Bool) :
    ssGroupHash p hp (b :: m) = ssGen p hp b * ssGroupHash p hp m := by
  simp [ssGroupHash]

theorem ssGroupHash_singleton (p : ℕ) [Fact p.Prime] (hp : 3 < p) (b : Bool) :
    ssGroupHash p hp [b] = ssGen p hp b := by
  simp [ssGroupHash]

/-- Concatenation law for the Shpilrain–Sosnovski group hash:
`H(m₁ ++ m₂) = H(m₁) * H(m₂)`. -/
@[simp]
theorem ssGroupHash_append (p : ℕ) [Fact p.Prime] (hp : 3 < p) (m₁ m₂ : List Bool) :
    ssGroupHash p hp (m₁ ++ m₂) = ssGroupHash p hp m₁ * ssGroupHash p hp m₂ :=
  cayleyHash_append (ssGen p hp) m₁ m₂

/-- Every value `ssGroupHash p hp m` lies in the subgroup `ssSubgroup p hp = ⟨f₀, f₁⟩`. -/
theorem ssGroupHash_mem_ssSubgroup (p : ℕ) [Fact p.Prime] (hp : 3 < p) (m : List Bool) :
    ssGroupHash p hp m ∈ ssSubgroup p hp := by
  induction m with
  | nil =>
    rw [ssGroupHash_nil]
    exact Subgroup.one_mem _
  | cons b tl ih =>
    rw [ssGroupHash_cons]
    refine Subgroup.mul_mem _ (Subgroup.subset_closure ?_) ih
    cases b <;> simp [ssGen]

/-- The output pair map `(r, s) ↦ (r + s, s)` sending an affine transformation
`ℓ(x) = r x + s` to `(r + s, s) = (ℓ • 1, ℓ • 0) ∈ (ZMod p)²`
(Section 3.1, line 191). -/
def ssPairEncode {p : ℕ} (g : TauCeti.AffineGroup (ZMod p)) : ZMod p × ZMod p :=
  (affineLinear g + affineTranslation g, affineTranslation g)

theorem ssPairEncode_apply {p : ℕ} (g : TauCeti.AffineGroup (ZMod p)) :
    ssPairEncode g = (affineLinear g + affineTranslation g, affineTranslation g) := by
  rfl

/-- The inverse map `(x, y) ↦ (x - y, y)` recovering `(r, s)` from a hash digest
`(x, y) = (r + s, s)` (Section 4, line 227). -/
def ssPairDecode {p : ℕ} (xy : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (xy.1 - xy.2, xy.2)

theorem ssPairDecode_apply {p : ℕ} (xy : ZMod p × ZMod p) :
    ssPairDecode xy = (xy.1 - xy.2, xy.2) := by
  rfl

@[simp]
theorem ssPairDecode_ssPairEncode {p : ℕ} (g : TauCeti.AffineGroup (ZMod p)) :
    ssPairDecode (ssPairEncode g) = (affineLinear g, affineTranslation g) := by
  simp [ssPairDecode, ssPairEncode]

/-- `ssPairEncode` is injective on `TauCeti.AffineGroup (ZMod p)`. -/
theorem ssPairEncode_injective (p : ℕ) :
    Function.Injective (ssPairEncode (p := p)) := by
  intro g₁ g₂ h
  have hdec := congrArg ssPairDecode h
  rw [ssPairDecode_ssPairEncode, ssPairDecode_ssPairEncode, Prod.mk.injEq] at hdec
  exact (affineGroup_ext_iff g₁ g₂).mpr hdec

/-- The Shpilrain–Sosnovski pair hash `H(b₁ b₂ ⋯ bₖ) = (r + s, s) ∈ (ZMod p)²`, where
`ℓ(x) = r x + s` is the product `f_{b₁} f_{b₂} ⋯ f_{bₖ} mod p`
(Section 3.1, line 191). -/
def ssPairHash (p : ℕ) [Fact p.Prime] (hp : 3 < p) (m : List Bool) :
    ZMod p × ZMod p :=
  ssPairEncode (ssGroupHash p hp m)

theorem ssPairHash_apply (p : ℕ) [Fact p.Prime] (hp : 3 < p) (m : List Bool) :
    ssPairHash p hp m = ssPairEncode (ssGroupHash p hp m) := by
  rfl

/-- The Shpilrain–Sosnovski generator map valued in the finite subgroup `ssSubgroup p hp`
(Definition 2 and Section 3.1, line 191). -/
def ssGenSubgroup (p : ℕ) [Fact p.Prime] (hp : 3 < p) : Bool → ssSubgroup p hp
  | false => ⟨ssGen0 p hp, ssGen0_mem_ssSubgroup p hp⟩
  | true => ⟨ssGen1 p hp, ssGen1_mem_ssSubgroup p hp⟩

@[simp]
theorem coe_ssGenSubgroup (p : ℕ) [Fact p.Prime] (hp : 3 < p) (b : Bool) :
    (ssGenSubgroup p hp b : TauCeti.AffineGroup (ZMod p)) = ssGen p hp b := by
  cases b <;> rfl

theorem coe_ssGenSubgroup_false (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (ssGenSubgroup p hp false : TauCeti.AffineGroup (ZMod p)) = ssGen0 p hp := by
  rfl

theorem coe_ssGenSubgroup_true (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    (ssGenSubgroup p hp true : TauCeti.AffineGroup (ZMod p)) = ssGen1 p hp := by
  rfl

/-- The Shpilrain–Sosnovski generator map `ssGenSubgroup p hp : Bool → ssSubgroup p hp`
satisfies the Definition 2 Cayley-hash bijection and generation hypotheses (`main.tex`,
lines 137–141 and 191). -/
theorem isCayleyGeneratorMap_ssGenSubgroup (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    IsCayleyGeneratorMap (ssGenSubgroup p hp) := by
  rw [isCayleyGeneratorMap_iff]
  refine ⟨?_, ?_⟩
  · intro b₁ b₂ h
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd (congrArg Subtype.val h) (ssGen0_ne_ssGen1 hp)
    · exact absurd (congrArg Subtype.val h).symm (ssGen0_ne_ssGen1 hp)
    · rfl
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact Subgroup.subset_closure ⟨false, rfl⟩
      · exact Subgroup.subset_closure ⟨true, rfl⟩
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => exact Subgroup.mul_mem _ ih₁ ih₂
    | inv _ _ ih => exact Subgroup.inv_mem _ ih

/-- The pair encoding `(r + s, s)` equals `(g • 1, g • 0)` under the affine action of
`TauCeti.AffineGroup (ZMod p)` on `ZMod p` (Section 3.1, line 191). -/
theorem ssPairEncode_eq_smul {p : ℕ} (g : TauCeti.AffineGroup (ZMod p)) :
    ssPairEncode g = (g • (1 : ZMod p), g • (0 : ZMod p)) := by
  simp [ssPairEncode, affineLinear, affineTranslation, TauCeti.AffineGroup.smul_def, add_comm]

/-- Two bit strings collide under the pair hash `ssPairHash` if and only if they collide
under the group hash `ssGroupHash`. -/
@[simp]
theorem ssPairHash_eq_iff (p : ℕ) [Fact p.Prime] (hp : 3 < p) (m₁ m₂ : List Bool) :
    ssPairHash p hp m₁ = ssPairHash p hp m₂ ↔
      ssGroupHash p hp m₁ = ssGroupHash p hp m₂ :=
  (ssPairEncode_injective p).eq_iff

end Papers.arxiv_2308_15765
