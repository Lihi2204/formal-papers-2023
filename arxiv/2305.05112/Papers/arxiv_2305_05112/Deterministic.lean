module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Kwan, Lele Wang, "Constructions
   for Nonadaptive Tropical Group Testing", arXiv:2305.05112 (v1),
   https://arxiv.org/abs/2305.05112v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05112.Defs
public import Papers.arxiv_2305_05112.Theorem1
import Mathlib.Tactic

/-!
# Deterministic Vertex-Doubling Construction and Fano Plane Analysis (Section III)

This module formalizes Section III of "Constructions for Nonadaptive Tropical Group Testing" by
Nicholas Kwan and Lele Wang (`arXiv:2305.05112v1`) under standard Lean axioms (importing Section II,
Theorem 1 from `Papers.arxiv_2305_05112.Theorem1`):

1. **Theorem 2**: the deterministic vertex-doubling
   construction mapping a $d$-disjunct block design on $t$ vertices to a $d$-doubly disjunct block
   design on $2t$ vertices (and more generally an $m$-fold $d$-disjunct block design to a $2m$-fold
   $d$-disjunct block design).
2. **Section III Remark**: the general $k$-fold vertex replication extension mapping a $d$-disjunct
   block design on $t$ vertices to a $k$-fold $d$-disjunct block design on $kt$ vertices, together
   with the $2$-disjunct maximality of the $7$-vertex Fano plane and the $8$-block $2$-doubly
   disjunct extension of the doubled Fano plane on $14$ vertices.

## Main declarations

* `Papers.arxiv_2305_05112.doubleVertexEven`, `Papers.arxiv_2305_05112.doubleVertexOdd`,
  `Papers.arxiv_2305_05112.doubleBlock`, `Papers.arxiv_2305_05112.doubleDesign`,
  `Papers.arxiv_2305_05112.doubleBlocks`, `Papers.arxiv_2305_05112.doubleIncidenceMatrix`,
  `Papers.arxiv_2305_05112.doubleNatBlock`:
  The vertex-doubling map $B \mapsto \{2x : x \in B\} \cup \{2x - 1 : x \in B\}$ on `Finset (Fin t)`
  (and its $1$-indexed `Finset ℕ` counterpart), induced design map, column-block map, and binary
  incidence matrix map.
* `Papers.arxiv_2305_05112.IsFoldDisjunctDesign.doubleDesign`,
  `Papers.arxiv_2305_05112.IsExactFoldDisjunctDesign.doubleDesign`,
  `Papers.arxiv_2305_05112.IsDisjunctDesign.isDoublyDisjunctDesign_doubleDesign`,
  `Papers.arxiv_2305_05112.IsExactDisjunctDesign.isExactDoublyDisjunctDesign_doubleDesign`,
  `Papers.arxiv_2305_05112.IsDisjunctBlocks.isDoublyDisjunctBlocks_doubleBlocks`,
  `Papers.arxiv_2305_05112.IsDisjunctMatrix.isDoublyDisjunctMatrix_doubleIncidenceMatrix`:
  Doubling the vertices of a $d$-disjunct block design produces a $d$-doubly disjunct block design
  on $2t$ vertices.
* `Papers.arxiv_2305_05112.replicateVertex`, `Papers.arxiv_2305_05112.replicateBlock`,
  `Papers.arxiv_2305_05112.replicateDesign`,
  `Papers.arxiv_2305_05112.IsFoldDisjunctDesign.replicateDesign`,
  `Papers.arxiv_2305_05112.IsDisjunctDesign.isFoldDisjunctDesign_replicateDesign`:
  General $k$-fold vertex replication producing $k$-fold $d$-disjunct block designs on $kt$
  vertices.
* `Papers.arxiv_2305_05112.not_isDisjunctDesign_insert_fanoPlane`,
  `Papers.arxiv_2305_05112.evenBlock14`, `Papers.arxiv_2305_05112.oddIndexBlock14`,
  `Papers.arxiv_2305_05112.isDoublyDisjunctDesign_insert_evenBlock14_doubleDesign_fanoPlane`,
  `Papers.arxiv_2305_05112.isDoublyDisjunctDesign_insert_oddIndexBlock14_doubleDesign_fanoPlane`:
  Maximality of the $7$-vertex Fano plane as a $2$-disjunct block design and extensibility of its
  $14$-vertex doubled design by the block of all $7$ even $1$-indexed vertices
  $\{2, 4, 6, 8, 10, 12, 14\}$ (`oddIndexBlock14`) as well as $\{1, 3, 5, 7, 9, 11, 13\}$
  (`evenBlock14`).

## Source correspondence

* Section III, Theorem 2 (`\label{thm:disjunct to doubly disjunct}`, lines 283–295):
  `doubleVertexEven`, `doubleVertexOdd`, `doubleBlock`, `doubleDesign`, `doubleBlocks`,
  `doubleIncidenceMatrix`, `doubleNatBlock`, `IsFoldDisjunctDesign.doubleDesign`,
  `IsExactFoldDisjunctDesign.doubleDesign`, `IsDisjunctDesign.isDoublyDisjunctDesign_doubleDesign`,
  `IsExactDisjunctDesign.isExactDoublyDisjunctDesign_doubleDesign`,
  `IsDisjunctBlocks.isDoublyDisjunctBlocks_doubleBlocks`,
  `IsDisjunctMatrix.isDoublyDisjunctMatrix_doubleIncidenceMatrix`,
  `IsExactDisjunctMatrix.isExactDoublyDisjunctMatrix_doubleIncidenceMatrix`,
  `isTropicalCode_expScheduleMatrix_doubleIncidenceMatrix`.
* Section III, Remark (lines 297–299):
  `replicateVertex`, `replicateBlock`, `replicateDesign`,
  `IsFoldDisjunctDesign.replicateDesign`, `IsExactFoldDisjunctDesign.replicateDesign`,
  `IsDisjunctDesign.isFoldDisjunctDesign_replicateDesign`,
  `not_isDisjunctDesign_insert_fanoPlane`, `not_isExactDisjunctDesign_insert_fanoPlane`,
  `evenBlock14`, `oddIndexBlock14`,
  `evenBlock14_notMem_doubleDesign_fanoPlane`,
  `oddIndexBlock14_notMem_doubleDesign_fanoPlane`,
  `card_insert_evenBlock14_doubleDesign_fanoPlane`,
  `card_insert_oddIndexBlock14_doubleDesign_fanoPlane`,
  `isDoublyDisjunctDesign_insert_evenBlock14_doubleDesign_fanoPlane`,
  `isExactDoublyDisjunctDesign_insert_evenBlock14_doubleDesign_fanoPlane`,
  `isDoublyDisjunctDesign_insert_oddIndexBlock14_doubleDesign_fanoPlane`,
  `isExactDoublyDisjunctDesign_insert_oddIndexBlock14_doubleDesign_fanoPlane`.
-/

@[expose] public section

namespace Papers.arxiv_2305_05112

open Finset Matrix

/-! ### Section III, Theorem 2: Deterministic Vertex-Doubling Construction -/

/-- The even vertex embedding $x \mapsto 2x$ from `Fin t` into `Fin (2 * t)`. -/
def doubleVertexEven {t : ℕ} (x : Fin t) : Fin (2 * t) :=
  ⟨2 * x.1, by omega⟩

/-- Unfolding lemma for `doubleVertexEven`. -/
theorem doubleVertexEven_def {t : ℕ} (x : Fin t) :
    doubleVertexEven x = ⟨2 * x.1, by omega⟩ :=
  rfl

/-- Underlying natural number value of `doubleVertexEven x`. -/
@[simp, grind =]
theorem val_doubleVertexEven {t : ℕ} (x : Fin t) :
    (doubleVertexEven x).1 = 2 * x.1 :=
  rfl

/-- The odd vertex embedding $x \mapsto 2x + 1$ from `Fin t` into `Fin (2 * t)` (the $0$-indexed
counterpart of $x \mapsto 2x - 1, 2x$ on $\{1, \dots, t\}$). -/
def doubleVertexOdd {t : ℕ} (x : Fin t) : Fin (2 * t) :=
  ⟨2 * x.1 + 1, by omega⟩

/-- Unfolding lemma for `doubleVertexOdd`. -/
theorem doubleVertexOdd_def {t : ℕ} (x : Fin t) :
    doubleVertexOdd x = ⟨2 * x.1 + 1, by omega⟩ :=
  rfl

/-- Underlying natural number value of `doubleVertexOdd x`. -/
@[simp, grind =]
theorem val_doubleVertexOdd {t : ℕ} (x : Fin t) :
    (doubleVertexOdd x).1 = 2 * x.1 + 1 :=
  rfl

/-- The even vertex embedding `doubleVertexEven` is injective. -/
theorem doubleVertexEven_injective {t : ℕ} :
    Function.Injective (doubleVertexEven (t := t)) := by
  intro x y h
  have hval : 2 * x.1 = 2 * y.1 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- The odd vertex embedding `doubleVertexOdd` is injective. -/
theorem doubleVertexOdd_injective {t : ℕ} :
    Function.Injective (doubleVertexOdd (t := t)) := by
  intro x y h
  have hval : 2 * x.1 + 1 = 2 * y.1 + 1 := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- The images of `doubleVertexEven` and `doubleVertexOdd` are disjoint. -/
theorem doubleVertexEven_ne_doubleVertexOdd {t : ℕ} (x y : Fin t) :
    doubleVertexEven x ≠ doubleVertexOdd y := by
  intro h
  have hval : 2 * x.1 = 2 * y.1 + 1 := congrArg Fin.val h
  omega

/-- The vertex-doubling block map sending $B \subseteq \mathrm{Fin}\ t$ to
$\{2x : x \in B\} \cup \{2x + 1 : x \in B\} \subseteq \mathrm{Fin}\ (2t)$. -/
def doubleBlock {t : ℕ} (B : Finset (Fin t)) : Finset (Fin (2 * t)) :=
  B.image doubleVertexEven ∪ B.image doubleVertexOdd

/-- Unfolding lemma for `doubleBlock`. -/
theorem doubleBlock_def {t : ℕ} (B : Finset (Fin t)) :
    doubleBlock B = B.image doubleVertexEven ∪ B.image doubleVertexOdd :=
  rfl

/-- A vertex $y \in \mathrm{Fin}\ (2t)$ belongs to `doubleBlock B` if and only if $y = 2x$ or
$y = 2x + 1$ for some $x \in B$. -/
theorem mem_doubleBlock_iff {t : ℕ} {B : Finset (Fin t)} {y : Fin (2 * t)} :
    y ∈ doubleBlock B ↔ ∃ x ∈ B, y = doubleVertexEven x ∨ y = doubleVertexOdd x := by
  simp only [doubleBlock, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr rfl⟩
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨x, hx, rfl⟩

/-- A vertex $y \in \mathrm{Fin}\ (2t)$ belongs to `doubleBlock B` if and only if
$\lfloor y / 2 \rfloor \in B$. -/
@[grind =]
theorem mem_doubleBlock_iff_div {t : ℕ} {B : Finset (Fin t)} {y : Fin (2 * t)} :
    y ∈ doubleBlock B ↔ (⟨y.1 / 2, by omega⟩ : Fin t) ∈ B := by
  rw [mem_doubleBlock_iff]
  constructor
  · rintro ⟨x, hx, rfl | rfl⟩
    · have hEq : (⟨(doubleVertexEven x).1 / 2, by omega⟩ : Fin t) = x := by
        apply Fin.ext
        change (2 * x.1) / 2 = x.1
        omega
      exact hEq.symm ▸ hx
    · have hEq : (⟨(doubleVertexOdd x).1 / 2, by omega⟩ : Fin t) = x := by
        apply Fin.ext
        change (2 * x.1 + 1) / 2 = x.1
        omega
      exact hEq.symm ▸ hx
  · intro hx
    refine ⟨⟨y.1 / 2, by omega⟩, hx, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one y.1 with h0 | h1
    · left
      apply Fin.ext
      change y.1 = 2 * (y.1 / 2)
      omega
    · right
      apply Fin.ext
      change y.1 = 2 * (y.1 / 2) + 1
      omega

/-- `doubleVertexEven x` belongs to `doubleBlock B` if and only if $x \in B$. -/
@[simp, grind =]
theorem doubleVertexEven_mem_doubleBlock_iff {t : ℕ} {B : Finset (Fin t)} {x : Fin t} :
    doubleVertexEven x ∈ doubleBlock B ↔ x ∈ B := by
  rw [mem_doubleBlock_iff_div]
  have hEq : (⟨(doubleVertexEven x).1 / 2, by omega⟩ : Fin t) = x := by
    apply Fin.ext
    change (2 * x.1) / 2 = x.1
    omega
  rw [hEq]

/-- `doubleVertexOdd x` belongs to `doubleBlock B` if and only if $x \in B$. -/
@[simp, grind =]
theorem doubleVertexOdd_mem_doubleBlock_iff {t : ℕ} {B : Finset (Fin t)} {x : Fin t} :
    doubleVertexOdd x ∈ doubleBlock B ↔ x ∈ B := by
  rw [mem_doubleBlock_iff_div]
  have hEq : (⟨(doubleVertexOdd x).1 / 2, by omega⟩ : Fin t) = x := by
    apply Fin.ext
    change (2 * x.1 + 1) / 2 = x.1
    omega
  rw [hEq]

/-- Doubling a block $B \subseteq \mathrm{Fin}\ t$ multiplies its cardinality by $2$. -/
@[simp, grind =]
theorem card_doubleBlock {t : ℕ} (B : Finset (Fin t)) :
    (doubleBlock B).card = 2 * B.card := by
  rw [doubleBlock, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective B doubleVertexEven_injective,
    Finset.card_image_of_injective B doubleVertexOdd_injective, two_mul]
  rw [Finset.disjoint_left]
  intro y hyEven hyOdd
  obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hyEven
  obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp hyOdd
  exact doubleVertexEven_ne_doubleVertexOdd x₁ x₂ heq.symm

/-- The block-doubling map `doubleBlock` is injective. -/
theorem doubleBlock_injective {t : ℕ} :
    Function.Injective (doubleBlock (t := t)) := by
  intro B₁ B₂ h
  ext x
  rw [← doubleVertexEven_mem_doubleBlock_iff, h, doubleVertexEven_mem_doubleBlock_iff]

/-- `doubleBlock` commutes with set difference:
`doubleBlock (A \ B) = doubleBlock A \ doubleBlock B`. -/
theorem doubleBlock_sdiff {t : ℕ} (A B : Finset (Fin t)) :
    doubleBlock (A \ B) = doubleBlock A \ doubleBlock B := by
  ext y
  simp [mem_doubleBlock_iff_div]

/-- `doubleBlock` commutes with indexed finite unions (`Finset.biUnion`). -/
theorem doubleBlock_biUnion {t : ℕ} {α : Type*}
    (s : Finset α) (f : α → Finset (Fin t)) :
    doubleBlock (s.biUnion f) = s.biUnion (fun a ↦ doubleBlock (f a)) := by
  ext y
  simp [mem_doubleBlock_iff_div]

/-- The doubled block design $\mathcal{G} = \{f(B) \mid B \in \mathcal{F}\} \subseteq 2^{[2t]}$
associated with a block design $\mathcal{F} \subseteq 2^{[t]}$ on $t$ vertices. -/
def doubleDesign {t : ℕ} (F : Finset (Finset (Fin t))) : Finset (Finset (Fin (2 * t))) :=
  F.image doubleBlock

/-- Unfolding lemma for `doubleDesign`. -/
theorem doubleDesign_def {t : ℕ} (F : Finset (Finset (Fin t))) :
    doubleDesign F = F.image doubleBlock :=
  rfl

/-- A block $B'$ belongs to `doubleDesign F` if and only if $B' = \mathrm{doubleBlock}\ B$ for some
$B \in F$. -/
@[simp, grind =]
theorem mem_doubleDesign_iff {t : ℕ} {F : Finset (Finset (Fin t))}
    {B' : Finset (Fin (2 * t))} :
    B' ∈ doubleDesign F ↔ ∃ B ∈ F, doubleBlock B = B' :=
  Finset.mem_image

/-- `doubleDesign F` has the same number of blocks as `F`. -/
@[simp, grind =]
theorem card_doubleDesign {t : ℕ} (F : Finset (Finset (Fin t))) :
    (doubleDesign F).card = F.card :=
  Finset.card_image_of_injective F doubleBlock_injective

/-- The column-indexed doubled block family `j ↦ doubleBlock (B j)` on $2t$ vertices. -/
def doubleBlocks {t n : ℕ} (B : Fin n → Finset (Fin t)) (j : Fin n) : Finset (Fin (2 * t)) :=
  doubleBlock (B j)

/-- Unfolding lemma for `doubleBlocks`. -/
theorem doubleBlocks_def {t n : ℕ} (B : Fin n → Finset (Fin t)) (j : Fin n) :
    doubleBlocks B j = doubleBlock (B j) :=
  rfl

/-- The $2t \times n$ binary incidence matrix obtained by doubling each vertex (row) of a
$t \times n$ binary incidence matrix $M$. -/
def doubleIncidenceMatrix {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    Matrix (Fin (2 * t)) (Fin n) (Fin 2) :=
  incidenceMatrix (doubleBlocks (matrixBlocks M))

/-- Unfolding lemma for `doubleIncidenceMatrix`. -/
theorem doubleIncidenceMatrix_def {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    doubleIncidenceMatrix M = incidenceMatrix (doubleBlocks (matrixBlocks M)) :=
  rfl

/-- The column blocks of `doubleIncidenceMatrix M` are `doubleBlocks (matrixBlocks M)`. -/
@[simp, grind =]
theorem matrixBlocks_doubleIncidenceMatrix {t n : ℕ} (M : Matrix (Fin t) (Fin n) (Fin 2)) :
    matrixBlocks (doubleIncidenceMatrix M) = doubleBlocks (matrixBlocks M) :=
  matrixBlocks_incidenceMatrix (doubleBlocks (matrixBlocks M))

/-- If $\mathcal{F} \subseteq 2^{[t]}$ is an $m$-fold $d$-disjunct block design on $t$ vertices (in
the at-most-$d$ sense), then `doubleDesign F` is a $2m$-fold $d$-disjunct block design on $2t$
vertices. -/
theorem IsFoldDisjunctDesign.doubleDesign {t d m : ℕ} {F : Finset (Finset (Fin t))}
    (hF : IsFoldDisjunctDesign F d m) :
    IsFoldDisjunctDesign (doubleDesign F) d (2 * m) := by
  intro Z' hZ' I' hI'F hZ'I' hI'card
  obtain ⟨Z, hZ, rfl⟩ := mem_doubleDesign_iff.mp hZ'
  let I : Finset (Finset (Fin t)) := F.filter fun B ↦ doubleBlock B ∈ I'
  have hIF : I ⊆ F := Finset.filter_subset _ F
  have hZI : Z ∉ I := by simp [I, hZ'I']
  have hI_image : I.image doubleBlock = I' := by
    ext B'
    simp only [I, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hB'⟩, hEq⟩ ↦ hEq ▸ hB', fun hB' ↦ ?_⟩
    obtain ⟨B, hBF, rfl⟩ := mem_doubleDesign_iff.mp (hI'F hB')
    exact ⟨B, ⟨hBF, hB'⟩, rfl⟩
  have hIcard_eq : I.card = I'.card := by
    rw [← hI_image, Finset.card_image_of_injective I doubleBlock_injective]
  have hbi : I'.biUnion id = doubleBlock (I.biUnion id) := by
    rw [← hI_image]
    ext y
    simp [mem_doubleBlock_iff_div]
  rw [hbi, ← doubleBlock_sdiff, card_doubleBlock]
  exact Nat.mul_le_mul_left 2 (hF Z hZ I hIF hZI (hIcard_eq ▸ hI'card))

/-- Exact-$d$ distinct-blocks version of `IsFoldDisjunctDesign.doubleDesign`: if $\mathcal{F}$ is
exact-$d$ $m$-fold disjunct on $t$ vertices, then `doubleDesign F` is exact-$d$ $2m$-fold disjunct
on $2t$ vertices. -/
theorem IsExactFoldDisjunctDesign.doubleDesign {t d m : ℕ} {F : Finset (Finset (Fin t))}
    (hF : IsExactFoldDisjunctDesign F d m) :
    IsExactFoldDisjunctDesign (doubleDesign F) d (2 * m) := by
  intro Z' hZ' I' hI'F hZ'I' hI'card
  obtain ⟨Z, hZ, rfl⟩ := mem_doubleDesign_iff.mp hZ'
  let I : Finset (Finset (Fin t)) := F.filter fun B ↦ doubleBlock B ∈ I'
  have hIF : I ⊆ F := Finset.filter_subset _ F
  have hZI : Z ∉ I := by simp [I, hZ'I']
  have hI_image : I.image doubleBlock = I' := by
    ext B'
    simp only [I, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hB'⟩, hEq⟩ ↦ hEq ▸ hB', fun hB' ↦ ?_⟩
    obtain ⟨B, hBF, rfl⟩ := mem_doubleDesign_iff.mp (hI'F hB')
    exact ⟨B, ⟨hBF, hB'⟩, rfl⟩
  have hIcard_eq : I.card = d := by
    rw [← hI'card, ← hI_image, Finset.card_image_of_injective I doubleBlock_injective]
  have hbi : I'.biUnion id = doubleBlock (I.biUnion id) := by
    rw [← hI_image]
    ext y
    simp [mem_doubleBlock_iff_div]
  rw [hbi, ← doubleBlock_sdiff, card_doubleBlock]
  exact Nat.mul_le_mul_left 2 (hF Z hZ I hIF hZI hIcard_eq)

/-- Deterministic construction of a $d$-doubly disjunct block design on $2t$ vertices from a
$d$-disjunct block design $\mathcal{F} \subseteq 2^{[t]}$ on $t$ vertices (at-most-$d$
formulation). -/
theorem IsDisjunctDesign.isDoublyDisjunctDesign_doubleDesign {t d : ℕ}
    {F : Finset (Finset (Fin t))} (hF : IsDisjunctDesign F d) :
    IsDoublyDisjunctDesign (doubleDesign F) d :=
  IsFoldDisjunctDesign.doubleDesign hF

/-- Deterministic construction of a $d$-doubly disjunct block design on $2t$ vertices from a
$d$-disjunct block design $\mathcal{F} \subseteq 2^{[t]}$ on $t$ vertices (exact-$d$ distinct-blocks
formulation). -/
theorem IsExactDisjunctDesign.isExactDoublyDisjunctDesign_doubleDesign {t d : ℕ}
    {F : Finset (Finset (Fin t))} (hF : IsExactDisjunctDesign F d) :
    IsExactDoublyDisjunctDesign (doubleDesign F) d :=
  IsExactFoldDisjunctDesign.doubleDesign hF

/-- Doubling the vertices of an $m$-fold $d$-disjunct column family produces a $2m$-fold
$d$-disjunct column family on $2t$ vertices. -/
theorem IsFoldDisjunctBlocks.doubleBlocks {t n d m : ℕ} {B : Fin n → Finset (Fin t)}
    (hB : IsFoldDisjunctBlocks B d m) :
    IsFoldDisjunctBlocks (doubleBlocks B) d (2 * m) := by
  intro j I hjI hI
  change 2 * m ≤ (doubleBlock (B j) \ I.biUnion (fun k ↦ doubleBlock (B k))).card
  rw [← doubleBlock_biUnion, ← doubleBlock_sdiff, card_doubleBlock]
  exact Nat.mul_le_mul_left 2 (hB j I hjI hI)

/-- Exact-$d$ column-family version of `IsFoldDisjunctBlocks.doubleBlocks`. -/
theorem IsExactFoldDisjunctBlocks.doubleBlocks {t n d m : ℕ} {B : Fin n → Finset (Fin t)}
    (hB : IsExactFoldDisjunctBlocks B d m) :
    IsExactFoldDisjunctBlocks (doubleBlocks B) d (2 * m) := by
  intro j I hjI hI
  change 2 * m ≤ (doubleBlock (B j) \ I.biUnion (fun k ↦ doubleBlock (B k))).card
  rw [← doubleBlock_biUnion, ← doubleBlock_sdiff, card_doubleBlock]
  exact Nat.mul_le_mul_left 2 (hB j I hjI hI)

/-- Doubling the vertices of a $d$-disjunct column family produces a $d$-doubly disjunct column
family on $2t$ vertices. -/
theorem IsDisjunctBlocks.isDoublyDisjunctBlocks_doubleBlocks {t n d : ℕ}
    {B : Fin n → Finset (Fin t)} (hB : IsDisjunctBlocks B d) :
    IsDoublyDisjunctBlocks (doubleBlocks B) d :=
  IsFoldDisjunctBlocks.doubleBlocks hB

/-- Doubling the vertices of an exact-$d$ disjunct column family produces an exact-$d$ doubly
disjunct column family on $2t$ vertices. -/
theorem IsExactDisjunctBlocks.isExactDoublyDisjunctBlocks_doubleBlocks {t n d : ℕ}
    {B : Fin n → Finset (Fin t)} (hB : IsExactDisjunctBlocks B d) :
    IsExactDoublyDisjunctBlocks (doubleBlocks B) d :=
  IsExactFoldDisjunctBlocks.doubleBlocks hB

/-- Doubling the rows of a $d$-disjunct $t \times n$ binary incidence matrix $M$ yields a
$d$-doubly disjunct $2t \times n$ binary incidence matrix `doubleIncidenceMatrix M`. -/
theorem IsDisjunctMatrix.isDoublyDisjunctMatrix_doubleIncidenceMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hM : IsDisjunctMatrix M d) :
    IsDoublyDisjunctMatrix (doubleIncidenceMatrix M) d := by
  change IsDoublyDisjunctBlocks (matrixBlocks (doubleIncidenceMatrix M)) d
  rw [matrixBlocks_doubleIncidenceMatrix]
  exact IsDisjunctBlocks.isDoublyDisjunctBlocks_doubleBlocks hM

/-- Doubling the rows of an exact-$d$ disjunct $t \times n$ binary incidence matrix $M$ yields an
exact-$d$ doubly disjunct $2t \times n$ binary incidence matrix `doubleIncidenceMatrix M`. -/
theorem IsExactDisjunctMatrix.isExactDoublyDisjunctMatrix_doubleIncidenceMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hM : IsExactDisjunctMatrix M d) :
    IsExactDoublyDisjunctMatrix (doubleIncidenceMatrix M) d := by
  change IsExactDoublyDisjunctBlocks (matrixBlocks (doubleIncidenceMatrix M)) d
  rw [matrixBlocks_doubleIncidenceMatrix]
  exact IsExactDisjunctBlocks.isExactDoublyDisjunctBlocks_doubleBlocks hM

/-- Combining the deterministic vertex-doubling construction with the exponential schedule matrix:
for any $(d - 1)$-disjunct $t \times n$ binary matrix $M$,
`expScheduleMatrix (doubleIncidenceMatrix M)` is a $(2t, n, d)$-tropical code. -/
theorem isTropicalCode_expScheduleMatrix_doubleIncidenceMatrix {t n d : ℕ}
    {M : Matrix (Fin t) (Fin n) (Fin 2)} (hM : IsDisjunctMatrix M (d - 1)) :
    IsTropicalCode (expScheduleMatrix (doubleIncidenceMatrix M)) d :=
  isTropicalCode_expScheduleMatrix
    (IsDisjunctMatrix.isDoublyDisjunctMatrix_doubleIncidenceMatrix hM)

/-- The $1$-indexed vertex-doubling map $B \mapsto \{2x : x \in B\} \cup \{2x - 1 : x \in B\}$ on
finite sets of natural numbers (`Finset ℕ`). -/
def doubleNatBlock (B : Finset ℕ) : Finset ℕ :=
  B.image (fun x ↦ 2 * x) ∪ B.image (fun x ↦ 2 * x - 1)

/-- Unfolding lemma for `doubleNatBlock`. -/
theorem doubleNatBlock_def (B : Finset ℕ) :
    doubleNatBlock B = B.image (fun x ↦ 2 * x) ∪ B.image (fun x ↦ 2 * x - 1) :=
  rfl

/-- For any $1$-indexed block $B \subseteq \{1, \dots, t\}$, its doubled image `doubleNatBlock B`
lies in $\{1, \dots, 2t\}$. -/
theorem doubleNatBlock_subset_Icc {t : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 t) :
    doubleNatBlock B ⊆ Finset.Icc 1 (2 * t) := by
  intro y hy
  simp only [doubleNatBlock, Finset.mem_union, Finset.mem_image] at hy
  rw [Finset.mem_Icc]
  rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have hxI := Finset.mem_Icc.mp (hB hx)
    omega
  · have hxI := Finset.mem_Icc.mp (hB hx)
    omega

/-- For any $1$-indexed block $B \subseteq \{1, \dots, t\}$, `doubleNatBlock B` has cardinality
$2 |B|$. -/
theorem card_doubleNatBlock {t : ℕ} {B : Finset ℕ} (hB : B ⊆ Finset.Icc 1 t) :
    (doubleNatBlock B).card = 2 * B.card := by
  have hinj_even : Set.InjOn (fun x ↦ 2 * x) B := by
    intro x₁ _ x₂ _ h
    dsimp only at h
    omega
  have hinj_odd : Set.InjOn (fun x ↦ 2 * x - 1) B := by
    intro x₁ hx₁ x₂ hx₂ h
    dsimp only at h
    have h1 := Finset.mem_Icc.mp (hB hx₁)
    have h2 := Finset.mem_Icc.mp (hB hx₂)
    omega
  have hdisj : Disjoint (B.image (fun x ↦ 2 * x)) (B.image (fun x ↦ 2 * x - 1)) := by
    rw [Finset.disjoint_left]
    intro y hyEven hyOdd
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hyEven
    obtain ⟨x₂, hx₂, heq⟩ := Finset.mem_image.mp hyOdd
    have h2 := Finset.mem_Icc.mp (hB hx₂)
    omega
  rw [doubleNatBlock, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj_even, Finset.card_image_of_injOn hinj_odd, two_mul]

/-! ### Section III, Remark: $k$-Fold Vertex Replication and Fano Plane Analysis -/

/-- The $(r, x)$-th replicated vertex $k x + r \in \mathrm{Fin}\ (k t)$ for $r \in \mathrm{Fin}\ k$
and $x \in \mathrm{Fin}\ t$. -/
def replicateVertex {k t : ℕ} (r : Fin k) (x : Fin t) : Fin (k * t) :=
  ⟨k * x.1 + r.1, by
    calc
      k * x.1 + r.1 < k * x.1 + k := Nat.add_lt_add_left r.2 (k * x.1)
      _ = k * (x.1 + 1) := by ring
      _ ≤ k * t := Nat.mul_le_mul_left k x.2⟩

/-- Unfolding lemma for `replicateVertex`. -/
theorem replicateVertex_def {k t : ℕ} (r : Fin k) (x : Fin t) :
    replicateVertex r x = ⟨k * x.1 + r.1, (replicateVertex r x).2⟩ :=
  rfl

/-- Underlying natural number value of `replicateVertex r x`. -/
@[simp, grind =]
theorem val_replicateVertex {k t : ℕ} (r : Fin k) (x : Fin t) :
    (replicateVertex r x).1 = k * x.1 + r.1 :=
  rfl

/-- The $k$-fold vertex replication map sending a block $B \subseteq \mathrm{Fin}\ t$ to
$\{k x + r \mid x \in B,\ r \in \mathrm{Fin}\ k\} \subseteq \mathrm{Fin}\ (k t)$. -/
def replicateBlock (k : ℕ) {t : ℕ} (B : Finset (Fin t)) : Finset (Fin (k * t)) :=
  B.biUnion fun x ↦ Finset.univ.image (fun r : Fin k ↦ replicateVertex r x)

/-- Unfolding lemma for `replicateBlock`. -/
theorem replicateBlock_def (k : ℕ) {t : ℕ} (B : Finset (Fin t)) :
    replicateBlock k B =
      B.biUnion fun x ↦ Finset.univ.image (fun r : Fin k ↦ replicateVertex r x) :=
  rfl

/-- A vertex $y \in \mathrm{Fin}\ (k t)$ belongs to `replicateBlock k B` if and only if
$\lfloor y / k \rfloor \in B$. -/
@[simp, grind =]
theorem mem_replicateBlock_iff_div {k t : ℕ} {B : Finset (Fin t)} {y : Fin (k * t)} :
    y ∈ replicateBlock k B ↔
      (⟨y.1 / k, Nat.div_lt_of_lt_mul (by linarith [y.2])⟩ : Fin t) ∈ B := by
  have hk : 0 < k := by
    rcases k with _ | k
    · exact (Nat.not_lt_zero y.1 (by simpa using y.2)).elim
    · exact Nat.succ_pos k
  simp only [replicateBlock, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, r, rfl⟩
    have hEq :
        (⟨(replicateVertex r x).1 / k,
          Nat.div_lt_of_lt_mul (by linarith [(replicateVertex r x).2])⟩ : Fin t) = x := by
      apply Fin.ext
      change (k * x.1 + r.1) / k = x.1
      rw [Nat.mul_add_div hk, Nat.div_eq_zero_iff.mpr (Or.inr r.2), add_zero]
    exact hEq.symm ▸ hx
  · intro hx
    refine ⟨⟨y.1 / k, Nat.div_lt_of_lt_mul (by linarith [y.2])⟩, hx,
      ⟨y.1 % k, Nat.mod_lt y.1 hk⟩, ?_⟩
    apply Fin.ext
    change k * (y.1 / k) + y.1 % k = y.1
    exact Nat.div_add_mod y.1 k

/-- Replicating a block $B \subseteq \mathrm{Fin}\ t$ by a factor of $k$ multiplies its cardinality
by $k$. -/
@[simp, grind =]
theorem card_replicateBlock (k : ℕ) {t : ℕ} (B : Finset (Fin t)) :
    (replicateBlock k B).card = k * B.card := by
  rw [replicateBlock, Finset.card_biUnion]
  · have hfiber : ∀ x ∈ B,
        (Finset.univ.image (fun r : Fin k ↦ replicateVertex r x)).card = k := by
      intro x _
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin k
      · intro r₁ r₂ h
        have hval : k * x.1 + r₁.1 = k * x.1 + r₂.1 := congrArg Fin.val h
        exact Fin.ext (Nat.add_left_cancel hval)
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hy₂
    have hval : r₁.1 + x₁.1 * k = r₂.1 + x₂.1 * k := by
      have h := congrArg Fin.val heq.symm
      dsimp only [val_replicateVertex] at h
      linarith
    exact hne (Fin.ext (add_mul_inj hval).2)

/-- For $k > 0$, `replicateBlock k` is injective. -/
theorem replicateBlock_injective {k t : ℕ} (hk : 0 < k) :
    Function.Injective (replicateBlock k (t := t)) := by
  intro B₁ B₂ h
  ext x
  have hmem : replicateVertex ⟨0, hk⟩ x ∈ replicateBlock k B₁ ↔
      replicateVertex ⟨0, hk⟩ x ∈ replicateBlock k B₂ := by
    rw [h]
  rw [mem_replicateBlock_iff_div, mem_replicateBlock_iff_div] at hmem
  have hEq :
      (⟨(replicateVertex ⟨0, hk⟩ x).1 / k,
        Nat.div_lt_of_lt_mul (by linarith [(replicateVertex ⟨0, hk⟩ x).2])⟩ : Fin t) = x := by
    apply Fin.ext
    change (k * x.1 + 0) / k = x.1
    rw [add_zero, Nat.mul_div_right x.1 hk]
  rwa [hEq] at hmem

/-- `replicateBlock k` commutes with set difference. -/
theorem replicateBlock_sdiff (k : ℕ) {t : ℕ} (A B : Finset (Fin t)) :
    replicateBlock k (A \ B) = replicateBlock k A \ replicateBlock k B := by
  ext y
  simp [mem_replicateBlock_iff_div]

/-- `replicateBlock k` commutes with indexed finite unions (`Finset.biUnion`). -/
theorem replicateBlock_biUnion (k : ℕ) {t : ℕ} {α : Type*}
    (s : Finset α) (f : α → Finset (Fin t)) :
    replicateBlock k (s.biUnion f) = s.biUnion (fun a ↦ replicateBlock k (f a)) := by
  ext y
  simp [mem_replicateBlock_iff_div]

/-- The $k$-fold replicated block design
$\mathcal{G}_k = \{\mathrm{replicateBlock}\ k\ B \mid B \in \mathcal{F}\}$ on $k t$ vertices. -/
def replicateDesign (k : ℕ) {t : ℕ} (F : Finset (Finset (Fin t))) :
    Finset (Finset (Fin (k * t))) :=
  F.image (replicateBlock k)

/-- Unfolding lemma for `replicateDesign`. -/
theorem replicateDesign_def (k : ℕ) {t : ℕ} (F : Finset (Finset (Fin t))) :
    replicateDesign k F = F.image (replicateBlock k) :=
  rfl

/-- If $\mathcal{F} \subseteq 2^{[t]}$ is $m$-fold $d$-disjunct on $t$ vertices, then its $k$-fold
vertex replication `replicateDesign k F` is $(k m)$-fold $d$-disjunct on $k t$ vertices. -/
theorem IsFoldDisjunctDesign.replicateDesign {k t d m : ℕ} {F : Finset (Finset (Fin t))}
    (hF : IsFoldDisjunctDesign F d m) :
    IsFoldDisjunctDesign (replicateDesign k F) d (k * m) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · intro Z' _ I' _ _ _
    simp
  · intro Z' hZ' I' hI'F hZ'I' hI'card
    obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hZ'
    let I : Finset (Finset (Fin t)) := F.filter fun B ↦ replicateBlock k B ∈ I'
    have hIF : I ⊆ F := Finset.filter_subset _ F
    have hZI : Z ∉ I := by simp [I, hZ'I']
    have hI_image : I.image (replicateBlock k) = I' := by
      ext B'
      simp only [I, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hB'⟩, hEq⟩ ↦ hEq ▸ hB', fun hB' ↦ ?_⟩
      obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp (hI'F hB')
      exact ⟨B, ⟨hBF, hB'⟩, rfl⟩
    have hIcard_eq : I.card = I'.card := by
      rw [← hI_image, Finset.card_image_of_injective I (replicateBlock_injective hk)]
    have hbi : I'.biUnion id = replicateBlock k (I.biUnion id) := by
      rw [← hI_image]
      ext y
      simp [mem_replicateBlock_iff_div]
    rw [hbi, ← replicateBlock_sdiff, card_replicateBlock]
    exact Nat.mul_le_mul_left k (hF Z hZ I hIF hZI (hIcard_eq ▸ hI'card))

/-- Exact-$d$ distinct-blocks version of `IsFoldDisjunctDesign.replicateDesign` for $k > 0$. -/
theorem IsExactFoldDisjunctDesign.replicateDesign {k t d m : ℕ} (hk : 0 < k)
    {F : Finset (Finset (Fin t))} (hF : IsExactFoldDisjunctDesign F d m) :
    IsExactFoldDisjunctDesign (replicateDesign k F) d (k * m) := by
  intro Z' hZ' I' hI'F hZ'I' hI'card
  obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hZ'
  let I : Finset (Finset (Fin t)) := F.filter fun B ↦ replicateBlock k B ∈ I'
  have hIF : I ⊆ F := Finset.filter_subset _ F
  have hZI : Z ∉ I := by simp [I, hZ'I']
  have hI_image : I.image (replicateBlock k) = I' := by
    ext B'
    simp only [I, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨_, ⟨_, hB'⟩, hEq⟩ ↦ hEq ▸ hB', fun hB' ↦ ?_⟩
    obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp (hI'F hB')
    exact ⟨B, ⟨hBF, hB'⟩, rfl⟩
  have hIcard_eq : I.card = d := by
    rw [← hI'card, ← hI_image, Finset.card_image_of_injective I (replicateBlock_injective hk)]
  have hbi : I'.biUnion id = replicateBlock k (I.biUnion id) := by
    rw [← hI_image]
    ext y
    simp [mem_replicateBlock_iff_div]
  rw [hbi, ← replicateBlock_sdiff, card_replicateBlock]
  exact Nat.mul_le_mul_left k (hF Z hZ I hIF hZI hIcard_eq)

/-- Replicating the vertices of a $d$-disjunct block design $\mathcal{F} \subseteq 2^{[t]}$ by a
factor of $k$ yields a $k$-fold $d$-disjunct block design on $k t$ vertices. -/
theorem IsDisjunctDesign.isFoldDisjunctDesign_replicateDesign {k t d : ℕ}
    {F : Finset (Finset (Fin t))} (hF : IsDisjunctDesign F d) :
    IsFoldDisjunctDesign (replicateDesign k F) d k := by
  simpa using IsFoldDisjunctDesign.replicateDesign (k := k) hF

private theorem fanoBlocks_cover_pair :
    ∀ x y : Fin 7, x ≠ y →
      ∃ i₀ i₁ : Fin 7, i₀ ≠ i₁ ∧ fanoBlocks i₀ \ {x, y} ⊆ fanoBlocks i₁ := by
  decide

private theorem fanoBlocks_mem_zero :
    ∀ x : Fin 7, x ≠ x + 1 ∧ x ∈ fanoBlocks x := by
  decide

/-- The Fano plane on $7$ vertices is a maximal $2$-disjunct block design (in the exact-$2$
distinct-blocks sense): adjoining any block $B \notin \mathrm{fanoPlane}$ destroys
$2$-disjunctness. -/
theorem not_isExactDisjunctDesign_insert_fanoPlane :
    ∀ B : Finset (Fin 7), B ∉ fanoPlane → ¬ IsExactDisjunctDesign (insert B fanoPlane) 2 := by
  intro B hB hExact
  have hmem_fano : ∀ i : Fin 7, fanoBlocks i ∈ fanoPlane := fun i ↦
    Finset.mem_image_of_mem fanoBlocks (Finset.mem_univ i)
  have hne_fano : ∀ i : Fin 7, B ≠ fanoBlocks i := fun i hEq ↦ hB (hEq ▸ hmem_fano i)
  by_cases hcard : 2 ≤ B.card
  · obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < B.card)
    obtain ⟨i₀, i₁, hi₀₁, hsub₀⟩ := fanoBlocks_cover_pair x y hxy
    let I : Finset (Finset (Fin 7)) := {B, fanoBlocks i₁}
    have hZ : fanoBlocks i₀ ∈ insert B fanoPlane :=
      Finset.mem_insert_of_mem (hmem_fano i₀)
    have hIF : I ⊆ insert B fanoPlane := by
      intro X hX
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with hXB | rfl
      · exact hXB ▸ Finset.mem_insert_self B fanoPlane
      · exact Finset.mem_insert_of_mem (hmem_fano i₁)
    have hZI : fanoBlocks i₀ ∉ I := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hne_fano i₀).symm, fun hEq ↦ hi₀₁ (fanoBlocks_injective hEq)⟩
    have hIcard : I.card = 2 := Finset.card_pair (hne_fano i₁)
    have h1 := hExact (fanoBlocks i₀) hZ I hIF hZI hIcard
    have hempty : fanoBlocks i₀ \ I.biUnion id = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro v hv
      simp only [I, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
      by_cases hvB : v ∈ B
      · exact ⟨B, Or.inl rfl, hvB⟩
      · have hv_sdiff : v ∈ fanoBlocks i₀ \ {x, y} := by
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hv, fun hEq ↦ hvB (hEq ▸ hx), fun hEq ↦ hvB (hEq ▸ hy)⟩
        exact ⟨fanoBlocks i₁, Or.inr rfl, hsub₀ hv_sdiff⟩
    rw [hempty, Finset.card_empty] at h1
    omega
  · have hsub_pair : ∃ i₁ i₂ : Fin 7, i₁ ≠ i₂ ∧ B ⊆ fanoBlocks i₁ ∪ fanoBlocks i₂ := by
      have hle1 : B.card ≤ 1 := by omega
      interval_cases hBcard : B.card
      · refine ⟨0, 1, by decide, ?_⟩
        rw [Finset.card_eq_zero.mp hBcard]
        exact Finset.empty_subset _
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hBcard
        refine ⟨x, x + 1, (fanoBlocks_mem_zero x).1, ?_⟩
        rw [Finset.singleton_subset_iff, Finset.mem_union]
        exact Or.inl (fanoBlocks_mem_zero x).2
    obtain ⟨i₁, i₂, hi₁₂, hsub⟩ := hsub_pair
    let I : Finset (Finset (Fin 7)) := {fanoBlocks i₁, fanoBlocks i₂}
    have hZ : B ∈ insert B fanoPlane := Finset.mem_insert_self B fanoPlane
    have hIF : I ⊆ insert B fanoPlane := by
      intro X hX
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_insert_of_mem (hmem_fano i₁)
      · exact Finset.mem_insert_of_mem (hmem_fano i₂)
    have hZI : B ∉ I := by simp [I, hne_fano i₁, hne_fano i₂]
    have hIcard : I.card = 2 :=
      Finset.card_pair (fun hEq ↦ hi₁₂ (fanoBlocks_injective hEq))
    have h1 := hExact B hZ I hIF hZI hIcard
    have hempty : B \ I.biUnion id = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro v hv
      simp only [I, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
      rcases Finset.mem_union.mp (hsub hv) with hv₁ | hv₂
      · exact ⟨fanoBlocks i₁, Or.inl rfl, hv₁⟩
      · exact ⟨fanoBlocks i₂, Or.inr rfl, hv₂⟩
    rw [hempty, Finset.card_empty] at h1
    omega

/-- The Fano plane on $7$ vertices is a maximal $2$-disjunct block design (in the at-most-$2$
sense): adjoining any block $B \notin \mathrm{fanoPlane}$ destroys $2$-disjunctness. -/
theorem not_isDisjunctDesign_insert_fanoPlane :
    ∀ B : Finset (Fin 7), B ∉ fanoPlane → ¬ IsDisjunctDesign (insert B fanoPlane) 2 := by
  intro B hB hDisj
  exact not_isExactDisjunctDesign_insert_fanoPlane B hB hDisj.isExactFoldDisjunctDesign

/-- The block of all $7$ even $0$-indexed vertices $\{0, 2, 4, 6, 8, 10, 12\}$ in `Fin 14`
(corresponding to $\{1, 3, 5, 7, 9, 11, 13\}$ in $1$-indexed notation). -/
def evenBlock14 : Finset (Fin 14) :=
  Finset.univ.image (doubleVertexEven (t := 7))

/-- Unfolding lemma for `evenBlock14`. -/
theorem evenBlock14_def :
    evenBlock14 = Finset.univ.image (doubleVertexEven (t := 7)) :=
  rfl

/-- `evenBlock14` is not one of the $7$ doubled blocks of the Fano plane. -/
theorem evenBlock14_notMem_doubleDesign_fanoPlane :
    evenBlock14 ∉ doubleDesign fanoPlane := by
  decide

/-- Adjoining `evenBlock14` to the doubled Fano plane `doubleDesign fanoPlane` produces an
$8$-block design on $14$ vertices. -/
@[simp, grind =]
theorem card_insert_evenBlock14_doubleDesign_fanoPlane :
    (insert evenBlock14 (doubleDesign fanoPlane)).card = 8 := by
  decide

private def extFanoBlocks14 : Fin 8 → Finset (Fin 14)
  | ⟨0, _⟩ => evenBlock14
  | ⟨i + 1, hi⟩ => doubleBlock (fanoBlocks ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private theorem image_extFanoBlocks14 :
    Finset.univ.image extFanoBlocks14 = insert evenBlock14 (doubleDesign fanoPlane) := by
  decide

private theorem extFanoBlocks14_injective :
    Function.Injective extFanoBlocks14 := by
  decide

private theorem extFanoBlocks14_two_le_card_sdiff :
    ∀ j k₁ k₂ : Fin 8, j ≠ k₁ → j ≠ k₂ →
      2 ≤ (extFanoBlocks14 j \ (extFanoBlocks14 k₁ ∪ extFanoBlocks14 k₂)).card := by
  decide

/-- Adjoining `evenBlock14` ($\{0, 2, 4, 6, 8, 10, 12\}$ in `Fin 14`, i.e.,
$\{1, 3, 5, 7, 9, 11, 13\}$ in $1$-indexed notation) to `doubleDesign fanoPlane` yields a
$2$-doubly disjunct block design of $8$ blocks on $14$ vertices (in the at-most-$2$ sense). -/
theorem isDoublyDisjunctDesign_insert_evenBlock14_doubleDesign_fanoPlane :
    IsDoublyDisjunctDesign (insert evenBlock14 (doubleDesign fanoPlane)) 2 := by
  change IsFoldDisjunctDesign (insert evenBlock14 (doubleDesign fanoPlane)) 2 2
  rw [← image_extFanoBlocks14,
    isFoldDisjunctDesign_image_iff extFanoBlocks14_injective]
  intro j I hjI hIcard
  have hsub : I ⊆ Finset.univ.erase j :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ I, hjI⟩
  have hcard : 2 ≤ (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    decide
  obtain ⟨J, hIJ, hJsub, hJcard⟩ := Finset.exists_subsuperset_card_eq hsub hIcard hcard
  have hjJ : j ∉ J := (Finset.subset_erase.mp hJsub).2
  obtain ⟨k₁, k₂, hk₁₂, rfl⟩ := Finset.card_eq_two.mp hJcard
  have hjk₁ : j ≠ k₁ := fun hEq ↦ hjJ (by simp [hEq])
  have hjk₂ : j ≠ k₂ := fun hEq ↦ hjJ (by simp [hEq])
  have hJbi : ({k₁, k₂} : Finset (Fin 8)).biUnion extFanoBlocks14 =
      extFanoBlocks14 k₁ ∪ extFanoBlocks14 k₂ := by
    ext x
    simp
  have h2 := extFanoBlocks14_two_le_card_sdiff j k₁ k₂ hjk₁ hjk₂
  rw [← hJbi] at h2
  refine le_trans h2 (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  refine ⟨hx.1, fun hxI ↦ hx.2 ?_⟩
  exact Finset.biUnion_subset_biUnion_of_subset_left extFanoBlocks14 hIJ hxI

/-- Exact-$2$ distinct-blocks counterpart of
`isDoublyDisjunctDesign_insert_evenBlock14_doubleDesign_fanoPlane`. -/
theorem isExactDoublyDisjunctDesign_insert_evenBlock14_doubleDesign_fanoPlane :
    IsExactDoublyDisjunctDesign (insert evenBlock14 (doubleDesign fanoPlane)) 2 :=
  isDoublyDisjunctDesign_insert_evenBlock14_doubleDesign_fanoPlane.isExactFoldDisjunctDesign

/-- The block of all $7$ odd $0$-indexed vertices $\{1, 3, 5, 7, 9, 11, 13\}$ in `Fin 14`, which
corresponds literally under $x \mapsto x + 1$ to the block $\{2, 4, 6, 8, 10, 12, 14\}$ named in
the Section III Remark. -/
def oddIndexBlock14 : Finset (Fin 14) :=
  Finset.univ.image (doubleVertexOdd (t := 7))

/-- Unfolding lemma for `oddIndexBlock14`. -/
theorem oddIndexBlock14_def :
    oddIndexBlock14 = Finset.univ.image (doubleVertexOdd (t := 7)) :=
  rfl

/-- `oddIndexBlock14` is not one of the $7$ doubled blocks of the Fano plane. -/
theorem oddIndexBlock14_notMem_doubleDesign_fanoPlane :
    oddIndexBlock14 ∉ doubleDesign fanoPlane := by
  decide

/-- Adjoining `oddIndexBlock14` ($\{2, 4, 6, 8, 10, 12, 14\}$ in $1$-indexed notation) to
`doubleDesign fanoPlane` produces an $8$-block design on $14$ vertices. -/
@[simp, grind =]
theorem card_insert_oddIndexBlock14_doubleDesign_fanoPlane :
    (insert oddIndexBlock14 (doubleDesign fanoPlane)).card = 8 := by
  decide

private def extFanoOddBlocks14 : Fin 8 → Finset (Fin 14)
  | ⟨0, _⟩ => oddIndexBlock14
  | ⟨i + 1, hi⟩ => doubleBlock (fanoBlocks ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private theorem image_extFanoOddBlocks14 :
    Finset.univ.image extFanoOddBlocks14 = insert oddIndexBlock14 (doubleDesign fanoPlane) := by
  decide

private theorem extFanoOddBlocks14_injective :
    Function.Injective extFanoOddBlocks14 := by
  decide

private theorem extFanoOddBlocks14_two_le_card_sdiff :
    ∀ j k₁ k₂ : Fin 8, j ≠ k₁ → j ≠ k₂ →
      2 ≤ (extFanoOddBlocks14 j \ (extFanoOddBlocks14 k₁ ∪ extFanoOddBlocks14 k₂)).card := by
  decide

/-- Adjoining `oddIndexBlock14` ($\{2, 4, 6, 8, 10, 12, 14\}$ in $1$-indexed notation) to
`doubleDesign fanoPlane` yields a $2$-doubly disjunct block design of $8$ blocks on $14$ vertices
(in the at-most-$2$ sense). -/
theorem isDoublyDisjunctDesign_insert_oddIndexBlock14_doubleDesign_fanoPlane :
    IsDoublyDisjunctDesign (insert oddIndexBlock14 (doubleDesign fanoPlane)) 2 := by
  change IsFoldDisjunctDesign (insert oddIndexBlock14 (doubleDesign fanoPlane)) 2 2
  rw [← image_extFanoOddBlocks14,
    isFoldDisjunctDesign_image_iff extFanoOddBlocks14_injective]
  intro j I hjI hIcard
  have hsub : I ⊆ Finset.univ.erase j :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ I, hjI⟩
  have hcard : 2 ≤ (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    decide
  obtain ⟨J, hIJ, hJsub, hJcard⟩ := Finset.exists_subsuperset_card_eq hsub hIcard hcard
  have hjJ : j ∉ J := (Finset.subset_erase.mp hJsub).2
  obtain ⟨k₁, k₂, hk₁₂, rfl⟩ := Finset.card_eq_two.mp hJcard
  have hjk₁ : j ≠ k₁ := fun hEq ↦ hjJ (by simp [hEq])
  have hjk₂ : j ≠ k₂ := fun hEq ↦ hjJ (by simp [hEq])
  have hJbi : ({k₁, k₂} : Finset (Fin 8)).biUnion extFanoOddBlocks14 =
      extFanoOddBlocks14 k₁ ∪ extFanoOddBlocks14 k₂ := by
    ext x
    simp
  have h2 := extFanoOddBlocks14_two_le_card_sdiff j k₁ k₂ hjk₁ hjk₂
  rw [← hJbi] at h2
  refine le_trans h2 (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_sdiff] at hx ⊢
  refine ⟨hx.1, fun hxI ↦ hx.2 ?_⟩
  exact Finset.biUnion_subset_biUnion_of_subset_left extFanoOddBlocks14 hIJ hxI

/-- Exact-$2$ distinct-blocks counterpart of
`isDoublyDisjunctDesign_insert_oddIndexBlock14_doubleDesign_fanoPlane`. -/
theorem isExactDoublyDisjunctDesign_insert_oddIndexBlock14_doubleDesign_fanoPlane :
    IsExactDoublyDisjunctDesign (insert oddIndexBlock14 (doubleDesign fanoPlane)) 2 :=
  isDoublyDisjunctDesign_insert_oddIndexBlock14_doubleDesign_fanoPlane.isExactFoldDisjunctDesign

end Papers.arxiv_2305_05112
