module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sups
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Cross-Sperner Families and Type-$(X, Y)$ Constructions

This module defines Cross-Sperner pairs of set families, their pairwise intersection family
$\mathcal{I}(\mathcal{F}, \mathcal{G}) = \{A \cap B : A \in \mathcal{F}, B \in \mathcal{G}\}$,
the Frankl--Wang extremal function $m(n)$ on the standard ground set $[n] = \{1, \dots, n\}$,
the common-intersection operator $\bigcap_{A \in \mathcal{F}} A$ on $[n]$, and the canonical
partition-based Cross-Sperner pairs of type $(X, Y)$.

## Main declarations

* `Papers.arxiv_2307_03531.groundSet`: the ground set $[n] = \{1, \dots, n\}$.
* `Papers.arxiv_2307_03531.IsCrossSperner`: incomparability of every $A \in \mathcal{F}$ and
  $B \in \mathcal{G}$ under inclusion.
* `Papers.arxiv_2307_03531.IsCrossSpernerPair`: Cross-Sperner pairs of families in $2^{[n]}$.
* `Papers.arxiv_2307_03531.interFamily`: the pairwise intersection family
  $\mathcal{I}(\mathcal{F}, \mathcal{G})$.
* `Papers.arxiv_2307_03531.maxInterCard`: the extremal function
  $m(n) = \max \{|\mathcal{I}(\mathcal{F}, \mathcal{G})| : (\mathcal{F}, \mathcal{G})
  \text{ Cross-Sperner in } 2^{[n]}\}$.
* `Papers.arxiv_2307_03531.typeLeft`, `Papers.arxiv_2307_03531.typeRight`,
  `Papers.arxiv_2307_03531.IsOfType`: Cross-Sperner pairs of type $(X, Y)$ where
  $\mathcal{F} = \{A \cup Y : A \subsetneq X\}$ and $\mathcal{G} = \{B \cup X : B \subsetneq Y\}$
  for a partition $X \sqcup Y = [n]$.
* `Papers.arxiv_2307_03531.familyInter`: the intersection $\bigcap_{A \in \mathcal{F}} A$
  inside $[n]$.

## Source correspondence

* Abstract & Section 1 (`main.tex`, lines 137, 150, 155): `[n]`, Cross-Sperner pairs,
  $\mathcal{I}(\mathcal{F}, \mathcal{G})$, and $m(n)$ -> `groundSet`, `IsCrossSperner`,
  `IsCrossSpernerPair`, `interFamily`, `maxInterCard`.
* Section 1 (`main.tex`, line 162, `[FW, Example 5.4]`): Cross-Sperner pair of type $(X, Y)$ and
  its intersection count -> `typeLeft`, `typeRight`, `IsOfType`,
  `isCrossSpernerPair_of_isOfType`, `card_interFamily_of_isOfType`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies in
Section 1 and Section 2 addressed in `Main.lean`.
-/

public section

open Finset
open scoped FinsetFamily

namespace Papers.arxiv_2307_03531

section GroundSet

/-- The standard $n$-element ground set $[n] = \{1, 2, \dots, n\}$. -/
def groundSet (n : ℕ) : Finset ℕ :=
  Icc 1 n

theorem groundSet_def (n : ℕ) : groundSet n = Icc 1 n := by
  rfl

@[simp]
theorem mem_groundSet {n x : ℕ} : x ∈ groundSet n ↔ 1 ≤ x ∧ x ≤ n := by
  rw [groundSet, mem_Icc]

@[simp]
theorem card_groundSet (n : ℕ) : #(groundSet n) = n := by
  simp [groundSet]

@[simp]
theorem groundSet_zero : groundSet 0 = ∅ := by
  simp [groundSet]

@[simp]
theorem groundSet_one : groundSet 1 = {1} := by
  simp [groundSet]

end GroundSet

section CrossSperner

variable {α : Type*}

/-- Two finite families of finite sets $(\mathcal{F}, \mathcal{G})$ form a Cross-Sperner pair if
no member of $\mathcal{F}$ is a subset of a member of $\mathcal{G}$ and no member of $\mathcal{G}$
is a subset of a member of $\mathcal{F}$. -/
def IsCrossSperner (ℱ 𝒢 : Finset (Finset α)) : Prop :=
  ∀ ⦃A⦄, A ∈ ℱ → ∀ ⦃B⦄, B ∈ 𝒢 → ¬ A ⊆ B ∧ ¬ B ⊆ A

@[simp]
theorem isCrossSperner_iff {ℱ 𝒢 : Finset (Finset α)} :
    IsCrossSperner ℱ 𝒢 ↔ ∀ A ∈ ℱ, ∀ B ∈ 𝒢, ¬ A ⊆ B ∧ ¬ B ⊆ A := by
  rfl

theorem IsCrossSperner.symm {ℱ 𝒢 : Finset (Finset α)} (h : IsCrossSperner ℱ 𝒢) :
    IsCrossSperner 𝒢 ℱ :=
  fun _B hB _A hA ↦ (h hA hB).symm

theorem isCrossSperner_comm {ℱ 𝒢 : Finset (Finset α)} :
    IsCrossSperner ℱ 𝒢 ↔ IsCrossSperner 𝒢 ℱ :=
  ⟨IsCrossSperner.symm, IsCrossSperner.symm⟩

theorem isCrossSperner_empty_left (𝒢 : Finset (Finset α)) : IsCrossSperner ∅ 𝒢 := by
  simp

theorem isCrossSperner_empty_right (ℱ : Finset (Finset α)) : IsCrossSperner ℱ ∅ := by
  simp

theorem IsCrossSperner.mono {ℱ₁ ℱ₂ 𝒢₁ 𝒢₂ : Finset (Finset α)}
    (h : IsCrossSperner ℱ₂ 𝒢₂) (hℱ : ℱ₁ ⊆ ℱ₂) (h𝒢 : 𝒢₁ ⊆ 𝒢₂) :
    IsCrossSperner ℱ₁ 𝒢₁ :=
  fun _A hA _B hB ↦ h (hℱ hA) (h𝒢 hB)

theorem IsCrossSperner.disjoint {ℱ 𝒢 : Finset (Finset α)} (h : IsCrossSperner ℱ 𝒢) :
    Disjoint ℱ 𝒢 :=
  disjoint_left.2 fun _A hA hAG ↦ (h hA hAG).1 Subset.rfl

/-- A pair of set families $(\mathcal{F}, \mathcal{G})$ is a Cross-Sperner pair of $[n]$ if
$\mathcal{F} \subseteq 2^{[n]}$, $\mathcal{G} \subseteq 2^{[n]}$, and $(\mathcal{F}, \mathcal{G})$
is Cross-Sperner. -/
def IsCrossSpernerPair (n : ℕ) (ℱ 𝒢 : Finset (Finset ℕ)) : Prop :=
  ℱ ⊆ (groundSet n).powerset ∧ 𝒢 ⊆ (groundSet n).powerset ∧ IsCrossSperner ℱ 𝒢

@[simp]
theorem isCrossSpernerPair_iff {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)} :
    IsCrossSpernerPair n ℱ 𝒢 ↔
      ℱ ⊆ (groundSet n).powerset ∧ 𝒢 ⊆ (groundSet n).powerset ∧ IsCrossSperner ℱ 𝒢 := by
  rfl

theorem IsCrossSpernerPair.symm {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) : IsCrossSpernerPair n 𝒢 ℱ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem isCrossSpernerPair_comm {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)} :
    IsCrossSpernerPair n ℱ 𝒢 ↔ IsCrossSpernerPair n 𝒢 ℱ :=
  ⟨IsCrossSpernerPair.symm, IsCrossSpernerPair.symm⟩

theorem isCrossSpernerPair_empty_left {n : ℕ} {𝒢 : Finset (Finset ℕ)}
    (h𝒢 : 𝒢 ⊆ (groundSet n).powerset) : IsCrossSpernerPair n ∅ 𝒢 :=
  ⟨empty_subset _, h𝒢, isCrossSperner_empty_left 𝒢⟩

theorem isCrossSpernerPair_empty_right {n : ℕ} {ℱ : Finset (Finset ℕ)}
    (hℱ : ℱ ⊆ (groundSet n).powerset) : IsCrossSpernerPair n ℱ ∅ :=
  ⟨hℱ, empty_subset _, isCrossSperner_empty_right ℱ⟩

end CrossSperner

section InterFamily

variable {α : Type*} [DecidableEq α]

/-- The pairwise intersection family
$\mathcal{I}(\mathcal{F}, \mathcal{G}) = \{A \cap B : A \in \mathcal{F}, B \in \mathcal{G}\}$. -/
def interFamily (ℱ 𝒢 : Finset (Finset α)) : Finset (Finset α) :=
  image₂ (· ∩ ·) ℱ 𝒢

theorem interFamily_def (ℱ 𝒢 : Finset (Finset α)) :
    interFamily ℱ 𝒢 = image₂ (· ∩ ·) ℱ 𝒢 := by
  rfl

theorem interFamily_eq_infs (ℱ 𝒢 : Finset (Finset α)) :
    interFamily ℱ 𝒢 = ℱ ⊼ 𝒢 := by
  rfl

@[simp]
theorem mem_interFamily {ℱ 𝒢 : Finset (Finset α)} {C : Finset α} :
    C ∈ interFamily ℱ 𝒢 ↔ ∃ A ∈ ℱ, ∃ B ∈ 𝒢, A ∩ B = C := by
  rw [interFamily, mem_image₂]

theorem inter_mem_interFamily {ℱ 𝒢 : Finset (Finset α)} {A B : Finset α}
    (hA : A ∈ ℱ) (hB : B ∈ 𝒢) : A ∩ B ∈ interFamily ℱ 𝒢 := by
  rw [interFamily]
  exact mem_image₂_of_mem hA hB

theorem interFamily_comm (ℱ 𝒢 : Finset (Finset α)) :
    interFamily ℱ 𝒢 = interFamily 𝒢 ℱ := by
  rw [interFamily, interFamily]
  exact image₂_comm inter_comm

@[simp]
theorem interFamily_empty_left (𝒢 : Finset (Finset α)) :
    interFamily ∅ 𝒢 = ∅ := by
  rw [interFamily, image₂_empty_left]

@[simp]
theorem interFamily_empty_right (ℱ : Finset (Finset α)) :
    interFamily ℱ ∅ = ∅ := by
  rw [interFamily, image₂_empty_right]

@[simp]
theorem interFamily_nonempty {ℱ 𝒢 : Finset (Finset α)} :
    (interFamily ℱ 𝒢).Nonempty ↔ ℱ.Nonempty ∧ 𝒢.Nonempty := by
  rw [interFamily, image₂_nonempty_iff]

theorem interFamily_mono {ℱ₁ ℱ₂ 𝒢₁ 𝒢₂ : Finset (Finset α)}
    (hℱ : ℱ₁ ⊆ ℱ₂) (h𝒢 : 𝒢₁ ⊆ 𝒢₂) :
    interFamily ℱ₁ 𝒢₁ ⊆ interFamily ℱ₂ 𝒢₂ := by
  rw [interFamily, interFamily]
  exact image₂_subset hℱ h𝒢

theorem card_interFamily_le_mul (ℱ 𝒢 : Finset (Finset α)) :
    #(interFamily ℱ 𝒢) ≤ #ℱ * #𝒢 := by
  rw [interFamily]
  exact card_image₂_le _ _ _

end InterFamily

section MaxInterCard

private def crossSpernerPairsFinset (n : ℕ) :
    Finset (Finset (Finset ℕ) × Finset (Finset ℕ)) :=
  let P := (groundSet n).powerset.powerset
  (P ×ˢ P).filter fun p ↦ ∀ A ∈ p.1, ∀ B ∈ p.2, ¬ A ⊆ B ∧ ¬ B ⊆ A

private theorem mem_crossSpernerPairsFinset {n : ℕ}
    {p : Finset (Finset ℕ) × Finset (Finset ℕ)} :
    p ∈ crossSpernerPairsFinset n ↔ IsCrossSpernerPair n p.1 p.2 := by
  simp only [crossSpernerPairsFinset, mem_filter, mem_product, mem_powerset,
    isCrossSpernerPair_iff, isCrossSperner_iff]
  tauto

private theorem crossSpernerPairsFinset_nonempty (n : ℕ) :
    (crossSpernerPairsFinset n).Nonempty :=
  ⟨(∅, ∅), mem_crossSpernerPairsFinset.2 ⟨empty_subset _, empty_subset _,
    isCrossSperner_empty_left _⟩⟩

/-- The Frankl--Wang extremal function
$m(n) = \max \{|\mathcal{I}(\mathcal{F}, \mathcal{G})| : \mathcal{F}, \mathcal{G} \subseteq 2^{[n]}
\text{ are Cross-Sperner}\}$. -/
def maxInterCard (n : ℕ) : ℕ :=
  (crossSpernerPairsFinset n).sup fun p ↦ #(interFamily p.1 p.2)

/-- Every Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ of $[n]$ has intersection family of size
at most $m(n)$. -/
theorem le_maxInterCard {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) :
    #(interFamily ℱ 𝒢) ≤ maxInterCard n := by
  rw [maxInterCard]
  exact le_sup (f := fun p : Finset (Finset ℕ) × Finset (Finset ℕ) ↦ #(interFamily p.1 p.2))
    ((mem_crossSpernerPairsFinset (p := (ℱ, 𝒢))).2 h)

/-- For every $n$, there exists a Cross-Sperner pair $(\mathcal{F}, \mathcal{G})$ of $[n]$
attaining $|\mathcal{I}(\mathcal{F}, \mathcal{G})| = m(n)$. -/
theorem exists_isCrossSpernerPair_card_eq_maxInterCard (n : ℕ) :
    ∃ ℱ 𝒢, IsCrossSpernerPair n ℱ 𝒢 ∧ #(interFamily ℱ 𝒢) = maxInterCard n := by
  rw [maxInterCard]
  obtain ⟨⟨ℱ, 𝒢⟩, hp, hsup⟩ :=
    exists_mem_eq_sup (crossSpernerPairsFinset n) (crossSpernerPairsFinset_nonempty n)
      (fun p ↦ #(interFamily p.1 p.2))
  exact ⟨ℱ, 𝒢, mem_crossSpernerPairsFinset.1 hp, hsup.symm⟩

theorem maxInterCard_le_iff {n k : ℕ} :
    maxInterCard n ≤ k ↔ ∀ ℱ 𝒢, IsCrossSpernerPair n ℱ 𝒢 → #(interFamily ℱ 𝒢) ≤ k := by
  constructor
  · intro hk ℱ 𝒢 hℱ𝒢
    exact (le_maxInterCard hℱ𝒢).trans hk
  · intro hk
    rw [maxInterCard]
    exact Finset.sup_le fun p hp ↦ hk p.1 p.2 (mem_crossSpernerPairsFinset.1 hp)

@[simp]
theorem maxInterCard_zero : maxInterCard 0 = 0 := by
  rw [← Nat.le_zero, maxInterCard_le_iff]
  intro ℱ 𝒢 ⟨hℱ, h𝒢, hcs⟩
  by_cases hℱe : ℱ = ∅
  · simp [hℱe]
  by_cases h𝒢e : 𝒢 = ∅
  · simp [h𝒢e]
  obtain ⟨A, hA⟩ := nonempty_iff_ne_empty.2 hℱe
  obtain ⟨B, hB⟩ := nonempty_iff_ne_empty.2 h𝒢e
  have hA0 : A = ∅ := subset_empty.1 ((mem_powerset.1 (hℱ hA)).trans (by simp))
  have hB0 : B = ∅ := subset_empty.1 ((mem_powerset.1 (h𝒢 hB)).trans (by simp))
  exact absurd (hA0 ▸ hB0 ▸ Subset.rfl) (hcs hA hB).1

@[simp]
theorem maxInterCard_one : maxInterCard 1 = 0 := by
  rw [← Nat.le_zero, maxInterCard_le_iff]
  intro ℱ 𝒢 ⟨hℱ, h𝒢, hcs⟩
  by_cases hℱe : ℱ = ∅
  · simp [hℱe]
  by_cases h𝒢e : 𝒢 = ∅
  · simp [h𝒢e]
  obtain ⟨A, hA⟩ := nonempty_iff_ne_empty.2 hℱe
  obtain ⟨B, hB⟩ := nonempty_iff_ne_empty.2 h𝒢e
  have hA1 : A ⊆ {1} := by simpa using mem_powerset.1 (hℱ hA)
  have hB1 : B ⊆ {1} := by simpa using mem_powerset.1 (h𝒢 hB)
  rcases subset_singleton_iff.1 hA1 with rfl | rfl
  · exact absurd (empty_subset B) (hcs hA hB).1
  · exact absurd hB1 (hcs hA hB).2

end MaxInterCard

section TypePair

variable {α : Type*} [DecidableEq α]

/-- The left family $\{A \cup Y : A \subsetneq X\}$ of a partition-type construction. -/
def typeLeft (X Y : Finset α) : Finset (Finset α) :=
  (X.powerset.erase X).image (· ∪ Y)

/-- The right family $\{B \cup X : B \subsetneq Y\}$ of a partition-type construction. -/
def typeRight (X Y : Finset α) : Finset (Finset α) :=
  (Y.powerset.erase Y).image (· ∪ X)

theorem typeRight_eq_typeLeft (X Y : Finset α) :
    typeRight X Y = typeLeft Y X := by
  rw [typeRight, typeLeft]

@[simp]
theorem mem_typeLeft {X Y F : Finset α} :
    F ∈ typeLeft X Y ↔ ∃ A, A ⊂ X ∧ A ∪ Y = F := by
  simp only [typeLeft, mem_image, mem_erase, mem_powerset, Finset.ssubset_iff_subset_ne, and_comm]

@[simp]
theorem mem_typeRight {X Y G : Finset α} :
    G ∈ typeRight X Y ↔ ∃ B, B ⊂ Y ∧ B ∪ X = G := by
  simp only [typeRight, mem_image, mem_erase, mem_powerset, Finset.ssubset_iff_subset_ne, and_comm]

theorem card_typeLeft {X Y : Finset α} (hXY : Disjoint X Y) :
    #(typeLeft X Y) = 2 ^ #X - 1 := by
  rw [typeLeft, card_image_of_injOn]
  · rw [card_erase_of_mem (mem_powerset_self X), card_powerset]
  · intro A₁ hA₁ A₂ hA₂ hEq
    dsimp only at hEq
    have h₁ : A₁ ⊆ X := mem_powerset.1 (mem_of_mem_erase hA₁)
    have h₂ : A₂ ⊆ X := mem_powerset.1 (mem_of_mem_erase hA₂)
    ext x
    constructor
    · intro hx
      have hxU : x ∈ A₂ ∪ Y := hEq ▸ mem_union_left Y hx
      rcases mem_union.1 hxU with hx₂ | hxY
      · exact hx₂
      · exact False.elim (disjoint_left.1 hXY (h₁ hx) hxY)
    · intro hx
      have hxU : x ∈ A₁ ∪ Y := hEq.symm ▸ mem_union_left Y hx
      rcases mem_union.1 hxU with hx₁ | hxY
      · exact hx₁
      · exact False.elim (disjoint_left.1 hXY (h₂ hx) hxY)

theorem card_typeRight {X Y : Finset α} (hXY : Disjoint X Y) :
    #(typeRight X Y) = 2 ^ #Y - 1 := by
  rw [typeRight_eq_typeLeft]
  exact card_typeLeft hXY.symm

private lemma inter_union_eq_union {X Y A B : Finset α}
    (hD : Disjoint X Y) (hAX : A ⊆ X) (hBY : B ⊆ Y) :
    (A ∪ Y) ∩ (B ∪ X) = A ∪ B := by
  ext z
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨hzA | hzY, hzB | hzX⟩
    · exact Or.inl hzA
    · exact Or.inl hzA
    · exact Or.inr hzB
    · exact False.elim (disjoint_right.1 hD hzY hzX)
  · rintro (hzA | hzB)
    · exact ⟨Or.inl hzA, Or.inr (hAX hzA)⟩
    · exact ⟨Or.inr (hBY hzB), Or.inl hzB⟩

/-- A pair of families $(\mathcal{F}, \mathcal{G})$ is a Cross-Sperner pair of type $(X, Y)$ on
$[n]$ if $X \cup Y = [n]$, $X \cap Y = \emptyset$, $\mathcal{F} = \{A \cup Y : A \subsetneq X\}$,
and $\mathcal{G} = \{B \cup X : B \subsetneq Y\}$. -/
def IsOfType (n : ℕ) (X Y : Finset ℕ) (ℱ 𝒢 : Finset (Finset ℕ)) : Prop :=
  X ∪ Y = groundSet n ∧ Disjoint X Y ∧ ℱ = typeLeft X Y ∧ 𝒢 = typeRight X Y

@[simp]
theorem isOfType_iff {n : ℕ} {X Y : Finset ℕ} {ℱ 𝒢 : Finset (Finset ℕ)} :
    IsOfType n X Y ℱ 𝒢 ↔
      X ∪ Y = groundSet n ∧ Disjoint X Y ∧ ℱ = typeLeft X Y ∧ 𝒢 = typeRight X Y := by
  rfl

theorem IsOfType.symm {n : ℕ} {X Y : Finset ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsOfType n X Y ℱ 𝒢) : IsOfType n Y X 𝒢 ℱ :=
  ⟨union_comm X Y ▸ h.1, h.2.1.symm,
    h.2.2.2.trans (typeRight_eq_typeLeft X Y),
    h.2.2.1.trans (typeRight_eq_typeLeft Y X).symm⟩

/-- Every pair $(\mathcal{F}, \mathcal{G})$ of type $(X, Y)$ on $[n]$ is a Cross-Sperner pair of
$[n]$. -/
theorem isCrossSpernerPair_of_isOfType {n : ℕ} {X Y : Finset ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsOfType n X Y ℱ 𝒢) : IsCrossSpernerPair n ℱ 𝒢 := by
  rcases h with ⟨hU, hD, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro F hF
    rcases mem_typeLeft.1 hF with ⟨A, hAX, rfl⟩
    exact mem_powerset.2 (hU ▸ union_subset_union_left hAX.1)
  · intro G hG
    rcases mem_typeRight.1 hG with ⟨B, hBY, rfl⟩
    exact mem_powerset.2 ((union_comm X Y ▸ hU) ▸ union_subset_union_left hBY.1)
  · intro F hF G hG
    rcases mem_typeLeft.1 hF with ⟨A, hAX, rfl⟩
    rcases mem_typeRight.1 hG with ⟨B, hBY, rfl⟩
    obtain ⟨x, hxX, hxA⟩ := exists_of_ssubset hAX
    obtain ⟨y, hyY, hyB⟩ := exists_of_ssubset hBY
    constructor
    · intro hsub
      have hyG : y ∈ B ∪ X := hsub (mem_union_right A hyY)
      rcases mem_union.1 hyG with hyB' | hyX
      · exact hyB hyB'
      · exact disjoint_right.1 hD hyY hyX
    · intro hsub
      have hxF : x ∈ A ∪ Y := hsub (mem_union_right B hxX)
      rcases mem_union.1 hxF with hxA' | hxY
      · exact hxA hxA'
      · exact disjoint_left.1 hD hxX hxY

/-- For a pair $(\mathcal{F}, \mathcal{G})$ of type $(X, Y)$, the intersection family consists of
all unions $A \cup B$ with $A \subsetneq X$ and $B \subsetneq Y$, and therefore has cardinality
$(2^{|X|} - 1)(2^{|Y|} - 1)$. -/
theorem card_interFamily_of_isOfType {n : ℕ} {X Y : Finset ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsOfType n X Y ℱ 𝒢) :
    #(interFamily ℱ 𝒢) = (2 ^ #X - 1) * (2 ^ #Y - 1) := by
  rcases h with ⟨_, hD, rfl, rfl⟩
  have hEq : interFamily (typeLeft X Y) (typeRight X Y) =
      image₂ (· ∪ ·) (X.powerset.erase X) (Y.powerset.erase Y) := by
    ext C
    simp only [mem_interFamily, mem_typeLeft, mem_typeRight, mem_image₂, mem_erase, mem_powerset]
    constructor
    · rintro ⟨_, ⟨A, hAX, rfl⟩, _, ⟨B, hBY, rfl⟩, rfl⟩
      exact ⟨A, ⟨ne_of_ssubset hAX, hAX.1⟩, B, ⟨ne_of_ssubset hBY, hBY.1⟩,
        (inter_union_eq_union hD hAX.1 hBY.1).symm⟩
    · rintro ⟨A, ⟨hAne, hAX⟩, B, ⟨hBne, hBY⟩, rfl⟩
      exact ⟨A ∪ Y, ⟨A, Finset.ssubset_iff_subset_ne.2 ⟨hAX, hAne⟩, rfl⟩,
        B ∪ X, ⟨B, Finset.ssubset_iff_subset_ne.2 ⟨hBY, hBne⟩, rfl⟩,
        inter_union_eq_union hD hAX hBY⟩
  rw [hEq, card_image₂_iff.2]
  · rw [card_erase_of_mem (mem_powerset_self X), card_erase_of_mem (mem_powerset_self Y),
      card_powerset, card_powerset]
  · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hU
    simp only [Set.mem_prod, mem_coe, mem_erase, mem_powerset] at h₁ h₂
    dsimp only at hU
    have hA : A₁ = A₂ := by
      ext z
      constructor
      · intro hz
        rcases mem_union.1 (hU ▸ mem_union_left B₁ hz) with hzA | hzB
        · exact hzA
        · exact False.elim (disjoint_left.1 hD (h₁.1.2 hz) (h₂.2.2 hzB))
      · intro hz
        rcases mem_union.1 (hU.symm ▸ mem_union_left B₂ hz) with hzA | hzB
        · exact hzA
        · exact False.elim (disjoint_left.1 hD (h₂.1.2 hz) (h₁.2.2 hzB))
    have hB : B₁ = B₂ := by
      ext z
      constructor
      · intro hz
        rcases mem_union.1 (hU ▸ mem_union_right A₁ hz) with hzA | hzB
        · exact False.elim (disjoint_right.1 hD (h₁.2.2 hz) (h₂.1.2 hzA))
        · exact hzB
      · intro hz
        rcases mem_union.1 (hU.symm ▸ mem_union_right A₂ hz) with hzA | hzB
        · exact False.elim (disjoint_right.1 hD (h₂.2.2 hz) (h₁.1.2 hzA))
        · exact hzB
    exact Prod.ext hA hB

/-- When $X$ and $Y$ are both nonempty and partition $[n]$, a pair $(\mathcal{F}, \mathcal{G})$ of
type $(X, Y)$ satisfies $|\mathcal{I}(\mathcal{F}, \mathcal{G})| = 2^n - 2^{|X|} - 2^{|Y|} + 1$. -/
theorem card_interFamily_of_isOfType_eq_sub {n : ℕ} {X Y : Finset ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsOfType n X Y ℱ 𝒢) (hX : X.Nonempty) (hY : Y.Nonempty) :
    #(interFamily ℱ 𝒢) = 2 ^ n - 2 ^ #X - 2 ^ #Y + 1 := by
  rw [card_interFamily_of_isOfType h]
  have hn : #X + #Y = n := by
    rw [← card_union_of_disjoint h.2.1, h.1, card_groundSet]
  have h2X : 2 ≤ 2 ^ #X := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ #X := Nat.pow_le_pow_right (by omega) hX.card_pos
  have h2Y : 2 ≤ 2 ^ #Y := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ #Y := Nat.pow_le_pow_right (by omega) hY.card_pos
  have hpow : 2 ^ n = 2 ^ #X * 2 ^ #Y := by
    rw [← hn, pow_add]
  have hsum : 2 ^ #X + 2 ^ #Y ≤ 2 ^ n := by
    rw [hpow]
    nlinarith
  have hsub1 : 2 ^ #X ≤ 2 ^ n := by omega
  have hsub2 : 2 ^ #Y ≤ 2 ^ n - 2 ^ #X := by omega
  have h1X : 1 ≤ 2 ^ #X := by omega
  have h1Y : 1 ≤ 2 ^ #Y := by omega
  zify [h1X, h1Y, hsub1, hsub2]
  rw [← hn, pow_add]
  ring

/-- Canonical construction of a Cross-Sperner pair of $[n]$ attaining intersection size
$(2^{\lfloor n/2 \rfloor} - 1)(2^{\lceil n/2 \rceil} - 1)$, establishing the lower bound on
$m(n)$ for all $n$. -/
theorem balanced_mul_le_maxInterCard (n : ℕ) :
    (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ maxInterCard n := by
  let X := Icc 1 (n / 2)
  let Y := Icc (n / 2 + 1) n
  have hD : Disjoint X Y := by
    rw [disjoint_left]
    intro x hxX hxY
    rw [mem_Icc] at hxX hxY
    omega
  have hU : X ∪ Y = groundSet n := by
    ext x
    simp only [X, Y, groundSet_def, mem_union, mem_Icc]
    omega
  have hType : IsOfType n X Y (typeLeft X Y) (typeRight X Y) := ⟨hU, hD, rfl, rfl⟩
  have hXcard : #X = n / 2 := by
    simp [X]
  have hYcard : #Y = (n + 1) / 2 := by
    simp [Y]
    omega
  calc
    (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1)
      = (2 ^ #X - 1) * (2 ^ #Y - 1) := by rw [hXcard, hYcard]
    _ = #(interFamily (typeLeft X Y) (typeRight X Y)) := (card_interFamily_of_isOfType hType).symm
    _ ≤ maxInterCard n := le_maxInterCard (isCrossSpernerPair_of_isOfType hType)

end TypePair

section FamilyInter

/-- The intersection $\bigcap_{A \in \mathcal{F}} A$ of a family $\mathcal{F}$ inside $[n]$. -/
def familyInter (n : ℕ) (ℱ : Finset (Finset ℕ)) : Finset ℕ :=
  (groundSet n).filter fun x ↦ ∀ A ∈ ℱ, x ∈ A

@[simp]
theorem mem_familyInter {n x : ℕ} {ℱ : Finset (Finset ℕ)} :
    x ∈ familyInter n ℱ ↔ x ∈ groundSet n ∧ ∀ A ∈ ℱ, x ∈ A := by
  rw [familyInter, mem_filter]

theorem familyInter_subset_groundSet (n : ℕ) (ℱ : Finset (Finset ℕ)) :
    familyInter n ℱ ⊆ groundSet n := by
  rw [familyInter]
  exact filter_subset _ _

/-- When $\mathcal{F} \subseteq 2^{[n]}$ is nonempty, `familyInter n ℱ` agrees with the
non-totalized lattice infimum `ℱ.inf' hℱ id`. -/
@[simp]
theorem familyInter_eq_inf' {n : ℕ} {ℱ : Finset (Finset ℕ)}
    (hℱn : ℱ ⊆ (groundSet n).powerset) (hℱ : ℱ.Nonempty) :
    familyInter n ℱ = ℱ.inf' hℱ id := by
  ext x
  simp only [mem_familyInter, mem_inf', id_eq]
  constructor
  · exact And.right
  · intro hx
    obtain ⟨A₀, hA₀⟩ := hℱ
    exact ⟨mem_powerset.1 (hℱn hA₀) (hx A₀ hA₀), hx⟩

theorem familyInter_typeLeft {n : ℕ} {X Y : Finset ℕ}
    (hU : X ∪ Y = groundSet n) (hX : X.Nonempty) :
    familyInter n (typeLeft X Y) = Y := by
  ext z
  simp only [mem_familyInter, mem_typeLeft]
  constructor
  · rintro ⟨_, hAll⟩
    have h0 : ∅ ⊂ X := empty_ssubset.2 hX
    simpa using hAll (∅ ∪ Y) ⟨∅, h0, rfl⟩
  · intro hzY
    refine ⟨hU ▸ mem_union_right X hzY, ?_⟩
    rintro _ ⟨A, _, rfl⟩
    exact mem_union_right A hzY

theorem familyInter_typeRight {n : ℕ} {X Y : Finset ℕ}
    (hU : X ∪ Y = groundSet n) (hY : Y.Nonempty) :
    familyInter n (typeRight X Y) = X := by
  rw [typeRight_eq_typeLeft]
  exact familyInter_typeLeft (union_comm X Y ▸ hU) hY

end FamilyInter

end Papers.arxiv_2307_03531
