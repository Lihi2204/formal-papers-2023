module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Definitions for Finite Translational Tilings of $\mathbb{Z}^d$

Core definitions and foundational API for translational tilings of finite subsets of $\mathbb{Z}$
and $\mathbb{Z}^d$ with tiles of fixed size, formalizing Section 2 and the tile-translation swap
symmetry of Jesse Stern, *On the Number of Distinct Tilings of Finite Subsets of $\mathbb{Z}^{d}$
With Tiles of Fixed Size* (`arXiv:2303.06717`).

## Main declarations

- `interval`, `box`, `IsContiguous`: discrete intervals $[n] = \{1, \dots, n\} \subset \mathbb{Z}$
  and contiguous $d$-dimensional boxes $[x_1] \times \cdots \times [x_d] \subset \mathbb{Z}^d$.
- `IsValidTiling`, `IsCongruent`, `congruenceClass`, `IsCanonical`: valid translational tilings,
  translation congruence classes, and canonical representatives.
- `tilings`, `projTilings`: finite sets $\mathcal{T}(\alpha, C)$ and
  $\mathcal{T}((\alpha_1, \dots, \alpha_d), C)$ of canonical valid tilings.
- `tilingLt`, `tilingLinearOrder`: strict total order on $\mathcal{T}(\alpha, C)$ for finite
  $C \subset \mathbb{Z}$.
- `abSwapEquiv`, `cor_abSwap`: tile-translation swap bijection between
  $\mathcal{T}(\alpha, [\alpha\beta])$ and $\mathcal{T}(\beta, [\alpha\beta])$.

## Source correspondence

Compiled `main.tex` (`arXiv:2303.06717`):
-  (L136–138): `interval`, `box`, `IsContiguous`.
-  (L142–144): `IsValidTiling`.
-  (L148–150): `IsCongruent`, `congruenceClass`, `IsCanonical`,
  `existsUnique_canonical_1d`, `existsUnique_canonical_box`.
- Unlabeled Definition (L154–156): `tilings`, `projTilings`.
-  (L160–162): `tilingLt`, `tilingLinearOrder`.
-  (L326–328): `abSwapEquiv`, `cor_abSwap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_06717

open scoped Pointwise

/-! ### 1. Intervals and Contiguous Boxes -/

/-- The discrete interval $[n] = \{1, \dots, n\} \subset \mathbb{Z}$. -/
def interval (n : ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) (n : ℤ)

lemma interval_def (n : ℕ) : interval n = Finset.Icc (1 : ℤ) (n : ℤ) := by
  unfold interval; rfl

@[simp]
lemma mem_interval {n : ℕ} {x : ℤ} : x ∈ interval n ↔ 1 ≤ x ∧ x ≤ n := by
  simp [interval]

@[simp]
lemma card_interval (n : ℕ) : (interval n).card = n := by
  simp [interval]

@[simp]
lemma interval_zero : interval 0 = ∅ := by
  ext x
  simp only [mem_interval, Nat.cast_zero, Finset.notMem_empty, iff_false]
  omega

lemma interval_nonempty {n : ℕ} (hn : 0 < n) : (interval n).Nonempty :=
  ⟨1, mem_interval.mpr ⟨le_rfl, by omega⟩⟩

lemma one_mem_interval {n : ℕ} (hn : 0 < n) : (1 : ℤ) ∈ interval n :=
  mem_interval.mpr ⟨le_rfl, by omega⟩

lemma natCast_mem_interval {n : ℕ} (hn : 0 < n) : (n : ℤ) ∈ interval n :=
  mem_interval.mpr ⟨by omega, le_rfl⟩

/-- The $d$-dimensional contiguous box $[x_1] \times \cdots \times [x_d] \subset \mathbb{Z}^d$. -/
def box {d : ℕ} (x : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ interval (x i)

lemma box_def {d : ℕ} (x : Fin d → ℕ) :
    box x = Fintype.piFinset fun i ↦ interval (x i) := by
  unfold box; rfl

@[simp]
lemma mem_box {d : ℕ} {x : Fin d → ℕ} {v : Fin d → ℤ} :
    v ∈ box x ↔ ∀ i : Fin d, 1 ≤ v i ∧ v i ≤ x i := by
  simp [box]

@[simp]
lemma card_box {d : ℕ} (x : Fin d → ℕ) : (box x).card = ∏ i : Fin d, x i := by
  simp [box, Fintype.card_piFinset]

lemma box_nonempty {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i, 0 < x i) : (box x).Nonempty :=
  ⟨fun _ ↦ 1, mem_box.mpr fun i ↦ ⟨le_rfl, by have := hx i; omega⟩⟩

lemma const_one_mem_box {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i, 0 < x i) :
    (fun _ : Fin d ↦ (1 : ℤ)) ∈ box x :=
  mem_box.mpr fun i ↦ ⟨le_rfl, by have := hx i; omega⟩

/-- A finite subset $C \subset \mathbb{Z}^d$ is contiguous if $C = [x_1] \times \cdots \times [x_d]$
for some $x_1, \dots, x_d \in \mathbb{Z}^+$. -/
def IsContiguous {d : ℕ} (C : Finset (Fin d → ℤ)) : Prop :=
  ∃ x : Fin d → ℕ, (∀ i, 0 < x i) ∧ C = box x

lemma isContiguous_def {d : ℕ} (C : Finset (Fin d → ℤ)) :
    IsContiguous C = ∃ x : Fin d → ℕ, (∀ i, 0 < x i) ∧ C = box x := by
  unfold IsContiguous; rfl

@[simp]
lemma isContiguous_iff {d : ℕ} {C : Finset (Fin d → ℤ)} :
    IsContiguous C ↔ ∃ x : Fin d → ℕ, (∀ i, 0 < x i) ∧ C = box x := by
  rw [isContiguous_def]

lemma isContiguous_box {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i, 0 < x i) :
    IsContiguous (box x) :=
  ⟨x, hx, rfl⟩

/-! ### 2. Valid Translational Tilings, Congruence Classes, and Canonical Representatives -/

/-- A pair $(A, B)$ of finite subsets of an additive abelian group $G$ is a valid translational
tiling of $C$ if $A + B = C$ and $|C| = |A| \cdot |B|$. -/
def IsValidTiling {G : Type*} [AddCommGroup G] [DecidableEq G] (A B C : Finset G) : Prop :=
  A + B = C ∧ C.card = A.card * B.card

lemma isValidTiling_def {G : Type*} [AddCommGroup G] [DecidableEq G] (A B C : Finset G) :
    IsValidTiling A B C = (A + B = C ∧ C.card = A.card * B.card) := by
  unfold IsValidTiling; rfl

@[simp]
lemma isValidTiling_iff {G : Type*} [AddCommGroup G] [DecidableEq G] {A B C : Finset G} :
    IsValidTiling A B C ↔ A + B = C ∧ C.card = A.card * B.card := by
  rw [isValidTiling_def]

section ValidTilingAPI

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma finset_add_singleton_zero (S : Finset G) : S + ({0} : Finset G) = S := by
  ext x
  simp [Finset.mem_add]

private lemma card_finset_add_singleton (S : Finset G) (m : G) :
    (S + ({m} : Finset G)).card = S.card := by
  have heq : S + ({m} : Finset G) = S.image (· + m) := by
    ext x
    simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image, exists_eq_left]
  rw [heq, Finset.card_image_of_injective _ (add_left_injective m)]

lemma IsValidTiling.add_eq {A B C : Finset G} (h : IsValidTiling A B C) : A + B = C := h.1

lemma IsValidTiling.card_eq {A B C : Finset G} (h : IsValidTiling A B C) :
    C.card = A.card * B.card := h.2

lemma IsValidTiling.symm {A B C : Finset G} (h : IsValidTiling A B C) :
    IsValidTiling B A C :=
  ⟨by rw [add_comm, h.1], by rw [mul_comm, h.2]⟩

lemma IsValidTiling.card_dvd {A B C : Finset G} (h : IsValidTiling A B C) :
    A.card ∣ C.card :=
  ⟨B.card, h.2⟩

lemma IsValidTiling.add_mem {A B C : Finset G} (h : IsValidTiling A B C)
    {a b : G} (ha : a ∈ A) (hb : b ∈ B) : a + b ∈ C := by
  rw [← h.1]
  exact Finset.add_mem_add ha hb

/-- Every valid tiling has unique pairwise sums: addition is injective on $A \times B$. -/
theorem IsValidTiling.add_injOn {A B C : Finset G} (h : IsValidTiling A B C)
    {a₁ a₂ b₁ b₂ : G} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ B)
    (heq : a₁ + b₁ = a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have himg : (A ×ˢ B).image (fun p : G × G ↦ p.1 + p.2) = A + B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_add]
    exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
      fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩
  have hcard : ((A ×ˢ B).image (fun p : G × G ↦ p.1 + p.2)).card = (A ×ˢ B).card := by
    rw [himg, h.1, h.2, Finset.card_product]
  have hinj := Finset.injOn_of_card_image_eq hcard
  have hp := hinj (x₁ := (a₁, b₁)) (x₂ := (a₂, b₂))
    (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha₁, hb₁⟩))
    (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha₂, hb₂⟩)) heq
  exact Prod.ext_iff.mp hp

/-- Every element of $C$ has a unique representation $a + b$ with $a \in A$ and $b \in B$. -/
theorem IsValidTiling.existsUnique_add {A B C : Finset G} (h : IsValidTiling A B C)
    {c : G} (hc : c ∈ C) : ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = c := by
  rw [← h.1] at hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hc
  refine ⟨(a, b), ⟨ha, hb, hab⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hab'⟩
  have ⟨h1, h2⟩ := h.add_injOn ha' hb' ha hb (hab'.trans hab.symm)
  exact Prod.ext h1 h2

/-- A valid tiling is characterized by $A + B = C$ and injectivity of addition on $A \times B$. -/
theorem isValidTiling_iff_add_subset_and_injOn {A B C : Finset G} :
    IsValidTiling A B C ↔
      A + B = C ∧ ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
        a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    exact ⟨h.1, fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ h.add_injOn ha₁ hb₁ ha₂ hb₂ heq⟩
  · rintro ⟨hadd, hinj⟩
    refine ⟨hadd, ?_⟩
    have himg : (A ×ˢ B).image (fun p : G × G ↦ p.1 + p.2) = A + B := by
      ext x
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_add]
      exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hab⟩ ↦ ⟨a, ha, b, hb, hab⟩,
        fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hab⟩⟩
    rw [← hadd, ← himg, Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    exact Prod.ext_iff.mpr (hinj a₁ h₁.1 b₁ h₁.2 a₂ h₂.1 b₂ h₂.2 heq)

/-- Two tilings $(A, B)$ and $(A', B')$ are congruent if $A' = A + \{m\}$ and $B' = B + \{-m\}$
for some $m \in G$. -/
def IsCongruent (T T' : Finset G × Finset G) : Prop :=
  ∃ m : G, T.1 + {m} = T'.1 ∧ T.2 + {-m} = T'.2

lemma isCongruent_def (T T' : Finset G × Finset G) :
    IsCongruent T T' = ∃ m : G, T.1 + {m} = T'.1 ∧ T.2 + {-m} = T'.2 := by
  unfold IsCongruent; rfl

@[simp]
lemma isCongruent_iff {T T' : Finset G × Finset G} :
    IsCongruent T T' ↔ ∃ m : G, T.1 + {m} = T'.1 ∧ T.2 + {-m} = T'.2 := by
  rw [isCongruent_def]

lemma IsCongruent.refl (T : Finset G × Finset G) : IsCongruent T T :=
  ⟨0, finset_add_singleton_zero T.1, by rw [neg_zero]; exact finset_add_singleton_zero T.2⟩

lemma IsCongruent.symm {T T' : Finset G × Finset G} (h : IsCongruent T T') :
    IsCongruent T' T := by
  obtain ⟨m, h1, h2⟩ := h
  refine ⟨-m, ?_, ?_⟩
  · rw [← h1, add_assoc, Finset.singleton_add_singleton, add_neg_cancel, finset_add_singleton_zero]
  · rw [neg_neg, ← h2, add_assoc, Finset.singleton_add_singleton, neg_add_cancel,
      finset_add_singleton_zero]

lemma IsCongruent.trans {T₁ T₂ T₃ : Finset G × Finset G}
    (h₁₂ : IsCongruent T₁ T₂) (h₂₃ : IsCongruent T₂ T₃) : IsCongruent T₁ T₃ := by
  obtain ⟨m₁, h1, h2⟩ := h₁₂
  obtain ⟨m₂, h3, h4⟩ := h₂₃
  refine ⟨m₁ + m₂, ?_, ?_⟩
  · rw [← h3, ← h1, add_assoc, Finset.singleton_add_singleton]
  · rw [← h4, ← h2, add_assoc, Finset.singleton_add_singleton, neg_add]

lemma IsValidTiling.of_isCongruent {T T' : Finset G × Finset G} {C : Finset G}
    (hT : IsValidTiling T.1 T.2 C) (hcong : IsCongruent T T') :
    IsValidTiling T'.1 T'.2 C := by
  obtain ⟨m, h1, h2⟩ := hcong
  refine ⟨?_, ?_⟩
  · rw [← h1, ← h2]
    calc
      (T.1 + {m}) + (T.2 + {-m}) = (T.1 + T.2) + ({m} + {-m}) := by ac_rfl
      _ = C + {0} := by rw [hT.1, Finset.singleton_add_singleton, add_neg_cancel]
      _ = C := finset_add_singleton_zero C
  · rw [hT.2, ← h1, ← h2, card_finset_add_singleton, card_finset_add_singleton]

/-- The congruence class of a tiling $T$ of $C$. -/
def congruenceClass (C : Finset G) (T : Finset G × Finset G) : Set (Finset G × Finset G) :=
  {T' | IsValidTiling T'.1 T'.2 C ∧ IsCongruent T T'}

lemma congruenceClass_def (C : Finset G) (T : Finset G × Finset G) :
    congruenceClass C T = {T' | IsValidTiling T'.1 T'.2 C ∧ IsCongruent T T'} := by
  unfold congruenceClass; rfl

@[simp]
lemma mem_congruenceClass {C : Finset G} {T T' : Finset G × Finset G} :
    T' ∈ congruenceClass C T ↔ IsValidTiling T'.1 T'.2 C ∧ IsCongruent T T' := by
  rw [congruenceClass_def]; rfl

end ValidTilingAPI

/-- A translation set $B$ is canonical if $0 \in B$ and every element of $B$ is nonnegative
coordinatewise. -/
def IsCanonical {G : Type*} [Zero G] [LE G] (B : Finset G) : Prop :=
  (0 : G) ∈ B ∧ ∀ b ∈ B, (0 : G) ≤ b

lemma isCanonical_def {G : Type*} [Zero G] [LE G] (B : Finset G) :
    IsCanonical B = ((0 : G) ∈ B ∧ ∀ b ∈ B, (0 : G) ≤ b) := by
  unfold IsCanonical; rfl

@[simp]
lemma isCanonical_iff {G : Type*} [Zero G] [LE G] {B : Finset G} :
    IsCanonical B ↔ (0 : G) ∈ B ∧ ∀ b ∈ B, (0 : G) ≤ b := by
  rw [isCanonical_def]

lemma IsCanonical.zero_mem {G : Type*} [Zero G] [LE G] {B : Finset G} (h : IsCanonical B) :
    (0 : G) ∈ B := h.1

lemma IsCanonical.nonneg {G : Type*} [Zero G] [LE G] {B : Finset G} (h : IsCanonical B)
    {b : G} (hb : b ∈ B) : (0 : G) ≤ b := h.2 b hb

lemma IsCanonical.nonempty {G : Type*} [Zero G] [LE G] {B : Finset G} (h : IsCanonical B) :
    B.Nonempty := ⟨0, h.1⟩

/-- In a linearly ordered additive abelian group, a nonempty tile $A$ uniquely determines $B$. -/
private theorem right_unique_of_linearOrder {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {A B₁ B₂ C : Finset G} (hA : A.Nonempty)
    (h₁ : IsValidTiling A B₁ C) (h₂ : IsValidTiling A B₂ C) : B₁ = B₂ := by
  classical
  by_contra hne
  have hsym : ((B₁ \ B₂) ∪ (B₂ \ B₁)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    ext x
    have h12 : B₁ \ B₂ = ∅ := (Finset.union_eq_empty.mp hemp).1
    have h21 : B₂ \ B₁ = ∅ := (Finset.union_eq_empty.mp hemp).2
    exact ⟨fun hx ↦ Finset.sdiff_eq_empty_iff_subset.mp h12 hx,
      fun hx ↦ Finset.sdiff_eq_empty_iff_subset.mp h21 hx⟩
  set b₀ := ((B₁ \ B₂) ∪ (B₂ \ B₁)).min' hsym
  have hb₀_mem : b₀ ∈ (B₁ \ B₂) ∪ (B₂ \ B₁) := Finset.min'_mem _ hsym
  set a₀ := A.min' hA
  have ha₀ : a₀ ∈ A := Finset.min'_mem _ hA
  have hless : ∀ b : G, b < b₀ → (b ∈ B₁ ↔ b ∈ B₂) := by
    intro b hb
    constructor
    · intro hb1
      by_contra hb2
      exact not_le_of_gt hb (Finset.min'_le _ _
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb1, hb2⟩)))
    · intro hb2
      by_contra hb1
      exact not_le_of_gt hb (Finset.min'_le _ _
        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb2, hb1⟩)))
  rcases Finset.mem_union.mp hb₀_mem with hmem | hmem
  · obtain ⟨hb₀1, hb₀2⟩ := Finset.mem_sdiff.mp hmem
    have hc : a₀ + b₀ ∈ C := h₁.add_mem ha₀ hb₀1
    rw [← h₂.1] at hc
    obtain ⟨a, ha, b, hb2, hab⟩ := Finset.mem_add.mp hc
    have ha_ge : a₀ ≤ a := Finset.min'_le _ _ ha
    have hb_le : b ≤ b₀ := by
      have : a₀ + b ≤ a + b := add_le_add ha_ge le_rfl
      rw [hab] at this
      exact le_of_add_le_add_left this
    rcases eq_or_lt_of_le hb_le with rfl | hblt
    · exact hb₀2 hb2
    · have hb1 : b ∈ B₁ := (hless b hblt).mpr hb2
      exact ne_of_lt hblt (h₁.add_injOn ha hb1 ha₀ hb₀1 hab).2
  · obtain ⟨hb₀2, hb₀1⟩ := Finset.mem_sdiff.mp hmem
    have hc : a₀ + b₀ ∈ C := h₂.add_mem ha₀ hb₀2
    rw [← h₁.1] at hc
    obtain ⟨a, ha, b, hb1, hab⟩ := Finset.mem_add.mp hc
    have ha_ge : a₀ ≤ a := Finset.min'_le _ _ ha
    have hb_le : b ≤ b₀ := by
      have : a₀ + b ≤ a + b := add_le_add ha_ge le_rfl
      rw [hab] at this
      exact le_of_add_le_add_left this
    rcases eq_or_lt_of_le hb_le with rfl | hblt
    · exact hb₀1 hb1
    · have hb2 : b ∈ B₂ := (hless b hblt).mp hb1
      exact ne_of_lt hblt (h₂.add_injOn ha hb2 ha₀ hb₀2 hab).2

/-- In $\mathbb{Z}$, a nonempty tile $A$ uniquely determines its translation set $B$. -/
theorem IsValidTiling.right_unique_int {A B₁ B₂ C : Finset ℤ} (hA : A.Nonempty)
    (h₁ : IsValidTiling A B₁ C) (h₂ : IsValidTiling A B₂ C) : B₁ = B₂ :=
  right_unique_of_linearOrder hA h₁ h₂

/-- In $\mathbb{Z}$, a nonempty translation set $B$ uniquely determines its tile $A$. -/
theorem IsValidTiling.left_unique_int {A₁ A₂ B C : Finset ℤ} (hB : B.Nonempty)
    (h₁ : IsValidTiling A₁ B C) (h₂ : IsValidTiling A₂ B C) : A₁ = A₂ :=
  right_unique_of_linearOrder hB h₁.symm h₂.symm

/-- In $\mathbb{Z}^d$, a nonempty tile $A$ uniquely determines its translation set $B$. -/
theorem IsValidTiling.right_unique_pi : ∀ {d : ℕ} {A B₁ B₂ C : Finset (Fin d → ℤ)},
    A.Nonempty → IsValidTiling A B₁ C → IsValidTiling A B₂ C → B₁ = B₂
  | 0, A, B₁, B₂, C, hA, h₁, h₂ => by
    have hcard : B₁.card = B₂.card :=
      Nat.eq_of_mul_eq_mul_left (Finset.card_pos.mpr hA) (h₁.2.symm.trans h₂.2)
    ext x
    constructor
    · intro hx1
      have hne2 : B₂.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr ⟨x, hx1⟩)
      obtain ⟨y, hy2⟩ := hne2
      have : x = y := Subsingleton.elim x y
      rwa [this]
    · intro hx2
      have hne1 : B₁.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Finset.card_pos.mpr ⟨x, hx2⟩)
      obtain ⟨y, hy1⟩ := hne1
      have : x = y := Subsingleton.elim x y
      rwa [this]
  | d + 1, A, B₁, B₂, C, hA, h₁, h₂ => by
    classical
    let init : (Fin (d + 1) → ℤ) → (Fin d → ℤ) := Fin.init
    let last : (Fin (d + 1) → ℤ) → ℤ := fun v ↦ v (Fin.last d)
    by_contra hne
    have hsym : ((B₁ \ B₂) ∪ (B₂ \ B₁)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      ext x
      have h12 : B₁ \ B₂ = ∅ := (Finset.union_eq_empty.mp hemp).1
      have h21 : B₂ \ B₁ = ∅ := (Finset.union_eq_empty.mp hemp).2
      exact ⟨fun hx ↦ Finset.sdiff_eq_empty_iff_subset.mp h12 hx,
        fun hx ↦ Finset.sdiff_eq_empty_iff_subset.mp h21 hx⟩
    set z_B := (((B₁ \ B₂) ∪ (B₂ \ B₁)).image last).min' (hsym.image last)
    set z_A := (A.image last).min' (hA.image last)
    have hless : ∀ b : Fin (d + 1) → ℤ, last b < z_B → (b ∈ B₁ ↔ b ∈ B₂) := by
      intro b hb
      constructor
      · intro hb1
        by_contra hb2
        have hmem : last b ∈ ((B₁ \ B₂) ∪ (B₂ \ B₁)).image last :=
          Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb1, hb2⟩))
        exact not_le_of_gt hb (Finset.min'_le _ _ hmem)
      · intro hb2
        by_contra hb1
        have hmem : last b ∈ ((B₁ \ B₂) ∪ (B₂ \ B₁)).image last :=
          Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb2, hb1⟩))
        exact not_le_of_gt hb (Finset.min'_le _ _ hmem)
    set A₀ := (A.filter fun a ↦ last a = z_A).image init
    set B₁₀ := (B₁.filter fun b ↦ last b = z_B).image init
    set B₂₀ := (B₂.filter fun b ↦ last b = z_B).image init
    have hA₀_ne : A₀.Nonempty := by
      obtain ⟨a, ha, hza⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image last))
      exact ⟨init a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hza⟩)⟩
    have hsum_eq : A₀ + B₁₀ = A₀ + B₂₀ := by
      ext u
      simp only [Finset.mem_add]
      have hiff : ∀ (B : Finset (Fin (d + 1) → ℤ)) (hB : IsValidTiling A B C),
          (∃ a' ∈ A₀, ∃ b' ∈ (B.filter fun b ↦ last b = z_B).image init, a' + b' = u) ↔
            Fin.snoc u (z_A + z_B) ∈ C ∧
              ∀ a ∈ A, ∀ b ∈ B, last b < z_B → a + b ≠ Fin.snoc u (z_A + z_B) := by
        intro B hB
        constructor
        · rintro ⟨_, ha', _, hb', rfl⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
          obtain ⟨haA, haz⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbB, hbz⟩ := Finset.mem_filter.mp hb
          have hsnoc : a + b = Fin.snoc (init a + init b) (z_A + z_B) := by
            ext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp [Fin.snoc_last, last] at *; omega
            · simp [init, Fin.init, Fin.snoc_castSucc]
          refine ⟨hsnoc ▸ hB.add_mem haA hbB, fun a₂ ha₂ b₂ hb₂ hlt heq ↦ ?_⟩
          have hpair := hB.add_injOn ha₂ hb₂ haA hbB (heq.trans hsnoc.symm)
          rw [hpair.2] at hlt
          omega
        · rintro ⟨hmemC, hno_lower⟩
          rw [← hB.1] at hmemC
          obtain ⟨a, haA, b, hbB, hab⟩ := Finset.mem_add.mp hmemC
          have ha_ge : z_A ≤ last a := Finset.min'_le _ _ (Finset.mem_image_of_mem _ haA)
          have hlast_sum : last a + last b = z_A + z_B := by
            have := congr_fun hab (Fin.last d)
            simpa [last, Fin.snoc_last] using this
          have hb_le : last b ≤ z_B := by omega
          have hb_eq : last b = z_B := by
            rcases eq_or_lt_of_le hb_le with heq | hlt
            · exact heq
            · exact absurd hab (hno_lower a haA b hbB hlt)
          have ha_eq : last a = z_A := by omega
          refine ⟨init a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨haA, ha_eq⟩),
            init b, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hbB, hb_eq⟩), ?_⟩
          ext j
          have := congr_fun hab j.castSucc
          simpa [init, Fin.init, Fin.snoc_castSucc] using this
      rw [hiff B₁ h₁, hiff B₂ h₂]
      exact and_congr_right fun _ ↦ forall₂_congr fun a _ ↦ forall_congr' fun b ↦
        ⟨fun h hb2 hlt ↦ h ((hless b hlt).mpr hb2) hlt,
         fun h hb1 hlt ↦ h ((hless b hlt).mp hb1) hlt⟩
    have hTslice : ∀ (B : Finset (Fin (d + 1) → ℤ)), IsValidTiling A B C →
        IsValidTiling A₀ ((B.filter fun b ↦ last b = z_B).image init)
          (A₀ + (B.filter fun b ↦ last b = z_B).image init) := by
      intro B hB
      rw [isValidTiling_iff_add_subset_and_injOn]
      refine ⟨rfl, fun a₁' ha₁' b₁' hb₁' a₂' ha₂' b₂' hb₂' heq ↦ ?_⟩
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp ha₁'
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hb₁'
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp ha₂'
      obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hb₂'
      obtain ⟨ha₁A, ha₁z⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨hb₁B, hb₁z⟩ := Finset.mem_filter.mp hb₁
      obtain ⟨ha₂A, ha₂z⟩ := Finset.mem_filter.mp ha₂
      obtain ⟨hb₂B, hb₂z⟩ := Finset.mem_filter.mp hb₂
      have heq_full : a₁ + b₁ = a₂ + b₂ := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Pi.add_apply]; change last a₁ + last b₁ = last a₂ + last b₂; omega
        · exact congr_fun heq j
      have ⟨ha_eq, hb_eq⟩ := hB.add_injOn ha₁A hb₁B ha₂A hb₂B heq_full
      exact ⟨congrArg init ha_eq, congrArg init hb_eq⟩
    have hBslice : B₁₀ = B₂₀ :=
      IsValidTiling.right_unique_pi hA₀_ne (hTslice B₁ h₁) (hsum_eq ▸ hTslice B₂ h₂)
    obtain ⟨b₀, hb₀_mem, hb₀_z⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hsym.image last))
    have hsnoc_eq : ∀ {b : Fin (d + 1) → ℤ}, last b = z_B → Fin.snoc (init b) z_B = b := by
      intro b hbz
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact hbz.symm
      · simp [init, Fin.init, Fin.snoc_castSucc]
    rcases Finset.mem_union.mp hb₀_mem with hmem | hmem
    · obtain ⟨hb₀1, hb₀2⟩ := Finset.mem_sdiff.mp hmem
      have hmem1 : init b₀ ∈ B₁₀ := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb₀1, hb₀_z⟩)
      rw [hBslice] at hmem1
      obtain ⟨b', hb', hinit⟩ := Finset.mem_image.mp hmem1
      obtain ⟨hb'2, hb'z⟩ := Finset.mem_filter.mp hb'
      have : b' = b₀ := by rw [← hsnoc_eq hb'z, ← hsnoc_eq hb₀_z, hinit]
      exact hb₀2 (this ▸ hb'2)
    · obtain ⟨hb₀2, hb₀1⟩ := Finset.mem_sdiff.mp hmem
      have hmem2 : init b₀ ∈ B₂₀ := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hb₀2, hb₀_z⟩)
      rw [← hBslice] at hmem2
      obtain ⟨b', hb', hinit⟩ := Finset.mem_image.mp hmem2
      obtain ⟨hb'1, hb'z⟩ := Finset.mem_filter.mp hb'
      have : b' = b₀ := by rw [← hsnoc_eq hb'z, ← hsnoc_eq hb₀_z, hinit]
      exact hb₀1 (this ▸ hb'1)

/-- In $\mathbb{Z}^d$, a nonempty translation set $B$ uniquely determines its tile $A$. -/
theorem IsValidTiling.left_unique_pi {d : ℕ} {A₁ A₂ B C : Finset (Fin d → ℤ)} (hB : B.Nonempty)
    (h₁ : IsValidTiling A₁ B C) (h₂ : IsValidTiling A₂ B C) : A₁ = A₂ :=
  IsValidTiling.right_unique_pi hB h₁.symm h₂.symm

/-- Every valid tiling of a finite nonempty subset of $\mathbb{Z}$ has a unique canonical
representative in its congruence class. -/
theorem existsUnique_canonical_1d {A B C : Finset ℤ} (hC : C.Nonempty)
    (hT : IsValidTiling A B C) :
    ∃! T' : Finset ℤ × Finset ℤ, T' ∈ congruenceClass C (A, B) ∧ IsCanonical T'.2 := by
  have hB : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hc := hT.card_eq
    rw [h, Finset.card_empty, mul_zero] at hc
    exact (Finset.card_pos.mpr hC).ne' hc
  set m := B.min' hB
  have hcong : IsCongruent (A, B) (A + {m}, B + {-m}) := ⟨m, rfl, rfl⟩
  refine ⟨(A + {m}, B + {-m}), ⟨⟨hT.of_isCongruent hcong, hcong⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact Finset.mem_add.mpr ⟨m, Finset.min'_mem _ hB, -m, Finset.mem_singleton_self _,
        add_neg_cancel m⟩
    · intro b hb
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hb
      rw [Finset.mem_singleton.mp hy]
      have hle : m ≤ x := Finset.min'_le _ _ hx
      omega
  · rintro ⟨A', B'⟩ ⟨⟨_, ⟨m', h1, h2⟩⟩, hcan⟩
    change A + {m'} = A' at h1
    change B + {-m'} = B' at h2
    have hm'_mem : m' ∈ B := by
      have h0 := hcan.zero_mem
      rw [← h2] at h0
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp h0
      rw [Finset.mem_singleton.mp hy] at hxy
      have : x = m' := by omega
      rwa [← this]
    have hm'_le : ∀ b ∈ B, m' ≤ b := by
      intro b hb
      have hmem : b + (-m') ∈ B' := by
        rw [← h2]
        exact Finset.add_mem_add hb (Finset.mem_singleton_self _)
      have h0 := hcan.nonneg hmem
      omega
    have heq : m' = m := le_antisymm (hm'_le m (Finset.min'_mem _ hB)) (Finset.min'_le _ _ hm'_mem)
    subst heq
    exact Prod.ext h1.symm h2.symm

/-- Every valid tiling of a contiguous $d$-dimensional box has a unique canonical
representative in its congruence class. -/
theorem existsUnique_canonical_box {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i, 0 < x i)
    {A B : Finset (Fin d → ℤ)} (hT : IsValidTiling A B (box x)) :
    ∃! T' : Finset (Fin d → ℤ) × Finset (Fin d → ℤ),
      T' ∈ congruenceClass (box x) (A, B) ∧ IsCanonical T'.2 := by
  have h1 : (fun _ : Fin d ↦ (1 : ℤ)) ∈ A + B := by
    rw [hT.1]
    exact const_one_mem_box hx
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.mem_add.mp h1
  have hb₀_min : ∀ b ∈ B, b₀ ≤ b := by
    intro b hb i
    have hmem : a₀ + b ∈ box x := hT.add_mem ha₀ hb
    have hge : 1 ≤ a₀ i + b i := (mem_box.mp hmem i).1
    have heq : a₀ i + b₀ i = 1 := congr_fun hab₀ i
    linarith
  have hcong : IsCongruent (A, B) (A + {b₀}, B + {-b₀}) := ⟨b₀, rfl, rfl⟩
  refine ⟨(A + {b₀}, B + {-b₀}), ⟨⟨hT.of_isCongruent hcong, hcong⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact Finset.mem_add.mpr ⟨b₀, hb₀, -b₀, Finset.mem_singleton_self _, add_neg_cancel b₀⟩
    · intro b hb i
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hb
      rw [Finset.mem_singleton.mp hv]
      have hle : b₀ i ≤ u i := hb₀_min u hu i
      change (0 : ℤ) ≤ u i + -b₀ i
      linarith
  · rintro ⟨A', B'⟩ ⟨⟨_, ⟨m', h1', h2'⟩⟩, hcan⟩
    change A + {m'} = A' at h1'
    change B + {-m'} = B' at h2'
    have hm'_mem : m' ∈ B := by
      have h0 := hcan.zero_mem
      rw [← h2'] at h0
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp h0
      rw [Finset.mem_singleton.mp hv] at huv
      have : u = m' := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using huv)
      rwa [← this]
    have hm'_le : ∀ b ∈ B, m' ≤ b := by
      intro b hb i
      have hmem : b + (-m') ∈ B' := by
        rw [← h2']
        exact Finset.add_mem_add hb (Finset.mem_singleton_self _)
      have h0 : (0 : ℤ) ≤ b i + -m' i := hcan.nonneg hmem i
      linarith
    have heq : m' = b₀ := le_antisymm (hm'_le b₀ hb₀) (hb₀_min m' hm'_mem)
    subst heq
    exact Prod.ext h1'.symm h2'.symm

/-! ### 3. Fixed-Tile-Size Tiling Sets $\mathcal{T}(\alpha, C)$ and $\mathcal{T}(\vec\alpha, C)$ -/

/-- The finite set $\mathcal{T}(\alpha, C)$ of canonical valid translational tilings $(A, B)$ of
$C$ with $|A| = \alpha$ (empty when $\alpha = 0$). -/
noncomputable def tilings {G : Type*} [AddCommGroup G] [LE G] [DecidableEq G]
    (α : ℕ) (C : Finset G) : Finset (Finset G × Finset G) := by
  classical
  exact if α = 0 then ∅
    else ((C.powerset.filter (fun A ↦ A.card = α)) ×ˢ (C - C).powerset).filter
      (fun p ↦ IsValidTiling p.1 p.2 C ∧ IsCanonical p.2)

@[simp]
lemma tilings_zero {G : Type*} [AddCommGroup G] [LE G] [DecidableEq G] (C : Finset G) :
    tilings 0 C = ∅ := by
  classical
  simp [tilings]

/-- Membership characterization for $\mathcal{T}(\alpha, C)$ when $\alpha > 0$. -/
theorem mem_tilings {G : Type*} [AddCommGroup G] [LE G] [DecidableEq G]
    {α : ℕ} (hα : 0 < α) {C A B : Finset G} :
    (A, B) ∈ tilings α C ↔ IsValidTiling A B C ∧ IsCanonical B ∧ A.card = α := by
  classical
  simp only [tilings, Nat.ne_of_gt hα, ↓reduceIte, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powerset]
  constructor
  · rintro ⟨⟨⟨_, hAcard⟩, _⟩, hT, hcan⟩
    exact ⟨hT, hcan, hAcard⟩
  · rintro ⟨hT, hcan, hAcard⟩
    refine ⟨⟨⟨?_, hAcard⟩, ?_⟩, hT, hcan⟩
    · intro a ha
      simpa using hT.add_mem ha hcan.zero_mem
    · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hAcard.symm ▸ hα)
      have ha₀C : a₀ ∈ C := by simpa using hT.add_mem ha₀ hcan.zero_mem
      intro b hb
      have hab : a₀ + b ∈ C := hT.add_mem ha₀ hb
      exact Finset.mem_sub.mpr ⟨a₀ + b, hab, a₀, ha₀C, add_sub_cancel_left a₀ b⟩

lemma subset_of_mem_tilings {G : Type*} [AddCommGroup G] [LE G] [DecidableEq G]
    {α : ℕ} {C A B : Finset G} (h : (A, B) ∈ tilings α C) : A ⊆ C := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp at h
  · obtain ⟨hT, hcan, _⟩ := (mem_tilings hα).mp h
    intro a ha
    simpa using hT.add_mem ha hcan.zero_mem

lemma tilings_eq_empty_of_not_dvd {G : Type*} [AddCommGroup G] [LE G] [DecidableEq G]
    {α : ℕ} {C : Finset G} (h : ¬ α ∣ C.card) : tilings α C = ∅ := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · exact tilings_zero C
  · rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨A, B⟩ hmem
    obtain ⟨hT, _, hAcard⟩ := (mem_tilings hα).mp hmem
    exact h (hAcard ▸ hT.card_dvd)

lemma tilings_empty {G : Type*} [AddCommGroup G] [LE G] [DecidableEq G] {α : ℕ} (hα : 0 < α) :
    tilings α (∅ : Finset G) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  rintro ⟨A, B⟩ hmem
  have hsub := subset_of_mem_tilings hmem
  obtain ⟨_, _, hcard⟩ := (mem_tilings hα).mp hmem
  rw [Finset.subset_empty.mp hsub, Finset.card_empty] at hcard
  omega

/-- For any canonical tiling $(A, B) \in \mathcal{T}(\alpha, [n])$, we have $1 \in A$. -/
theorem one_mem_fst_of_mem_tilings_interval {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) : (1 : ℤ) ∈ A := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp at h
  · obtain ⟨hT, hcan, _⟩ := (mem_tilings hα).mp h
    have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      rw [interval_zero] at h
      exact (Finset.eq_empty_iff_forall_notMem.mp (tilings_empty hα)) (A, B) h
    have h1 : (1 : ℤ) ∈ A + B := hT.1.symm ▸ one_mem_interval hn
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h1
    have ha1 : 1 ≤ a := (mem_interval.mp (subset_of_mem_tilings h ha)).1
    have hb0 : 0 ≤ b := hcan.nonneg hb
    have : a = 1 := by omega
    rwa [← this]

/-- For any canonical tiling $(A, B) \in \mathcal{T}(\alpha, [n])$, every element of $B$ lies in
$[0, n - 1]$. -/
lemma mem_Icc_of_mem_snd_tilings_interval {α n : ℕ} {A B : Finset ℤ}
    (h : (A, B) ∈ tilings α (interval n)) {b : ℤ} (hb : b ∈ B) :
    0 ≤ b ∧ b ≤ (n : ℤ) - 1 := by
  rcases Nat.eq_zero_or_pos α with rfl | hα
  · simp at h
  · obtain ⟨hT, hcan, _⟩ := (mem_tilings hα).mp h
    have h1 : (1 : ℤ) ∈ A := one_mem_fst_of_mem_tilings_interval h
    have hmem : 1 + b ∈ interval n := hT.add_mem h1 hb
    have hle := (mem_interval.mp hmem).2
    exact ⟨hcan.nonneg hb, by omega⟩

/-- The finite set $\mathcal{T}((\alpha_1, \dots, \alpha_d), C)$ of canonical valid tilings $(A, B)$
of $C \subset \mathbb{Z}^d$ whose $i$-th coordinate projection of $A$ has cardinality $\alpha_i$. -/
noncomputable def projTilings {d : ℕ} (α : Fin d → ℕ) (C : Finset (Fin d → ℤ)) :
    Finset (Finset (Fin d → ℤ) × Finset (Fin d → ℤ)) := by
  classical
  exact ((C.powerset.filter Finset.Nonempty) ×ˢ (C - C).powerset).filter
    (fun p ↦ IsValidTiling p.1 p.2 C ∧ IsCanonical p.2 ∧
      ∀ i : Fin d, (p.1.image (fun v ↦ v i)).card = α i)

/-- Membership characterization for $\mathcal{T}((\alpha_1, \dots, \alpha_d), C)$ when $d > 0$
and every $\alpha_i > 0$. -/
theorem mem_projTilings {d : ℕ} (hd : 0 < d) {α : Fin d → ℕ} (hα : ∀ i, 0 < α i)
    {C A B : Finset (Fin d → ℤ)} :
    (A, B) ∈ projTilings α C ↔
      IsValidTiling A B C ∧ IsCanonical B ∧
        ∀ i : Fin d, (A.image (fun v ↦ v i)).card = α i := by
  classical
  simp only [projTilings, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
  constructor
  · rintro ⟨_, hT, hcan, hproj⟩
    exact ⟨hT, hcan, hproj⟩
  · rintro ⟨hT, hcan, hproj⟩
    have hAne : A.Nonempty := by
      have hi : 0 < (A.image (fun v ↦ v ⟨0, hd⟩)).card := by
        rw [hproj ⟨0, hd⟩]
        exact hα ⟨0, hd⟩
      exact Finset.nonempty_of_ne_empty (by
        intro hemp
        rw [hemp, Finset.image_empty, Finset.card_empty] at hi
        omega)
    refine ⟨⟨⟨?_, hAne⟩, ?_⟩, hT, hcan, hproj⟩
    · intro a ha
      simpa using hT.add_mem ha hcan.zero_mem
    · obtain ⟨a₀, ha₀⟩ := hAne
      have ha₀C : a₀ ∈ C := by simpa using hT.add_mem ha₀ hcan.zero_mem
      intro b hb
      have hab : a₀ + b ∈ C := hT.add_mem ha₀ hb
      exact Finset.mem_sub.mpr ⟨a₀ + b, hab, a₀, ha₀C, add_sub_cancel_left a₀ b⟩

/-! ### 4. Total Order on $\mathcal{T}(\alpha, C)$ for $C \subset \mathbb{Z}$ -/

/-- Strict order on tilings of a finite subset $C \subset \mathbb{Z}$:
$T < T'$ iff $\min(A \setminus A') < \min(A' \setminus A)$. -/
def tilingLt (T T' : Finset ℤ × Finset ℤ) : Prop :=
  ∃ h₁ : (T.1 \ T'.1).Nonempty, ∃ h₂ : (T'.1 \ T.1).Nonempty,
    (T.1 \ T'.1).min' h₁ < (T'.1 \ T.1).min' h₂

lemma tilingLt_def (T T' : Finset ℤ × Finset ℤ) :
    tilingLt T T' =
      (∃ h₁ : (T.1 \ T'.1).Nonempty, ∃ h₂ : (T'.1 \ T.1).Nonempty,
        (T.1 \ T'.1).min' h₁ < (T'.1 \ T.1).min' h₂) := by
  unfold tilingLt; rfl

lemma tilingLt_irrefl (T : Finset ℤ × Finset ℤ) : ¬ tilingLt T T := by
  rintro ⟨h₁, _, _⟩
  simp at h₁

lemma tilingLt_asymm {T₁ T₂ : Finset ℤ × Finset ℤ} (h : tilingLt T₁ T₂) :
    ¬ tilingLt T₂ T₁ := by
  obtain ⟨h₁, h₂, hlt⟩ := h
  rintro ⟨h₂', h₁', hlt'⟩
  exact lt_asymm hlt hlt'

lemma tilingLt_trans_of_card_eq {T₁ T₂ T₃ : Finset ℤ × Finset ℤ}
    (hc13 : T₁.1.card = T₃.1.card)
    (h12 : tilingLt T₁ T₂) (h23 : tilingLt T₂ T₃) : tilingLt T₁ T₃ := by
  obtain ⟨h12a, h12b, hlt12⟩ := h12
  obtain ⟨h23a, h23b, hlt23⟩ := h23
  set x₁ := (T₁.1 \ T₂.1).min' h12a
  set y₁ := (T₂.1 \ T₁.1).min' h12b
  set x₂ := (T₂.1 \ T₃.1).min' h23a
  set y₂ := (T₃.1 \ T₂.1).min' h23b
  have hx₁_mem : x₁ ∈ T₁.1 ∧ x₁ ∉ T₂.1 := Finset.mem_sdiff.mp (Finset.min'_mem _ h12a)
  have hx₂_mem : x₂ ∈ T₂.1 ∧ x₂ ∉ T₃.1 := Finset.mem_sdiff.mp (Finset.min'_mem _ h23a)
  have h12_eq : ∀ z : ℤ, z < x₁ → (z ∈ T₁.1 ↔ z ∈ T₂.1) := by
    intro z hz
    constructor
    · intro hz1
      by_contra hz2
      exact not_le_of_gt hz (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩))
    · intro hz2
      by_contra hz1
      have : y₁ ≤ z := Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hz2, hz1⟩)
      omega
  have h23_eq : ∀ z : ℤ, z < x₂ → (z ∈ T₂.1 ↔ z ∈ T₃.1) := by
    intro z hz
    constructor
    · intro hz2
      by_contra hz3
      exact not_le_of_gt hz (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hz2, hz3⟩))
    · intro hz3
      by_contra hz2
      have : y₂ ≤ z := Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hz3, hz2⟩)
      omega
  set m := min x₁ x₂
  have hm_mem : m ∈ T₁.1 \ T₃.1 := by
    rcases le_total x₁ x₂ with hle | hle
    · have hm_eq : m = x₁ := min_eq_left hle
      rw [hm_eq, Finset.mem_sdiff]
      refine ⟨hx₁_mem.1, ?_⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq ▸ hx₂_mem.2
      · intro h3
        exact hx₁_mem.2 ((h23_eq x₁ hlt).mpr h3)
    · have hm_eq : m = x₂ := min_eq_right hle
      rw [hm_eq, Finset.mem_sdiff]
      refine ⟨?_, hx₂_mem.2⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq ▸ hx₁_mem.1
      · exact (h12_eq x₂ hlt).mpr hx₂_mem.1
  have h13a : (T₁.1 \ T₃.1).Nonempty := ⟨m, hm_mem⟩
  have h13b : (T₃.1 \ T₁.1).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have heq := Finset.eq_of_subset_of_card_le hemp hc13.le
    rw [heq, Finset.sdiff_self] at h13a
    exact Finset.not_nonempty_empty h13a
  refine ⟨h13a, h13b, lt_of_le_of_lt (Finset.min'_le _ _ hm_mem) ?_⟩
  set z := (T₃.1 \ T₁.1).min' h13b
  obtain ⟨hz3, hz1⟩ := Finset.mem_sdiff.mp (Finset.min'_mem _ h13b)
  change z ∈ T₃.1 at hz3
  change z ∉ T₁.1 at hz1
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le (le_trans hle (min_le_left _ _)) with hzlt1 | hzeq1
  · have hz2 : z ∉ T₂.1 := fun h2 ↦ hz1 ((h12_eq z hzlt1).mpr h2)
    rcases lt_or_eq_of_le (le_trans hle (min_le_right _ _)) with hzlt2 | hzeq2
    · exact hz2 ((h23_eq z hzlt2).mpr hz3)
    · rw [hzeq2] at hz2; exact hz2 hx₂_mem.1
  · rw [hzeq1] at hz1; exact hz1 hx₁_mem.1

/-- `tilingLt` defines a strict total order (hence a `LinearOrder`) on
$\mathcal{T}(\alpha, C)$ for any finite $C \subset \mathbb{Z}$ and $\alpha > 0$. -/
@[instance_reducible]
noncomputable def tilingLinearOrder {α : ℕ} (hα : 0 < α) (C : Finset ℤ) :
    LinearOrder {T // T ∈ tilings α C} := by
  classical
  let lt : {T // T ∈ tilings α C} → {T // T ∈ tilings α C} → Prop :=
    fun x y ↦ tilingLt x.1 y.1
  have : IsTrans {T // T ∈ tilings α C} lt :=
    ⟨fun x y z h12 h23 ↦ by
      have hc1 := ((mem_tilings hα).mp x.2).2.2
      have hc3 := ((mem_tilings hα).mp z.2).2.2
      exact tilingLt_trans_of_card_eq (hc1.trans hc3.symm) h12 h23⟩
  have : Std.Irrefl lt := ⟨fun x ↦ tilingLt_irrefl x.1⟩
  have : Std.Trichotomous lt := ⟨by
    rintro ⟨⟨A₁, B₁⟩, h₁⟩ ⟨⟨A₂, B₂⟩, h₂⟩ h12 h21
    obtain ⟨hT₁, _, hcard₁⟩ := (mem_tilings hα).mp h₁
    obtain ⟨hT₂, _, hcard₂⟩ := (mem_tilings hα).mp h₂
    by_cases hA : A₁ = A₂
    · subst hA
      have hAne : A₁.Nonempty := Finset.card_pos.mp (hcard₁.symm ▸ hα)
      have hB : B₁ = B₂ := hT₁.right_unique_int hAne hT₂
      subst hB
      rfl
    · have hne1 : (A₁ \ A₂).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hA (Finset.eq_of_subset_of_card_le hemp (hcard₁.trans hcard₂.symm).ge)
      have hne2 : (A₂ \ A₁).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hA (Finset.eq_of_subset_of_card_le hemp (hcard₂.trans hcard₁.symm).ge).symm
      have hdisj : (A₁ \ A₂).min' hne1 ≠ (A₂ \ A₁).min' hne2 := by
        intro heq
        have hmem1 := Finset.mem_sdiff.mp (Finset.min'_mem _ hne1)
        have hmem2 := Finset.mem_sdiff.mp (Finset.min'_mem _ hne2)
        rw [heq] at hmem1
        exact hmem1.2 hmem2.1
      rcases lt_or_gt_of_ne hdisj with hlt | hgt
      · exact absurd ⟨hne1, hne2, hlt⟩ h12
      · exact absurd ⟨hne2, hne1, hgt⟩ h21⟩
  have : IsStrictOrder {T // T ∈ tilings α C} lt := {}
  have : IsStrictTotalOrder {T // T ∈ tilings α C} lt := {}
  exact linearOrderOfSTO lt

/-! ### 5. Tile-Translation Swap Symmetry -/

/-- The tile-translation swap map $(A, B) \mapsto (B + \{1\}, A + \{-1\})$. -/
def abSwapMap (p : Finset ℤ × Finset ℤ) : Finset ℤ × Finset ℤ :=
  (p.2 + {1}, p.1 + {-1})

lemma abSwapMap_def (p : Finset ℤ × Finset ℤ) :
    abSwapMap p = (p.2 + {1}, p.1 + {-1}) := by
  unfold abSwapMap; rfl

@[simp]
lemma abSwapMap_involutive (p : Finset ℤ × Finset ℤ) :
    abSwapMap (abSwapMap p) = p := by
  rcases p with ⟨A, B⟩
  simp only [abSwapMap, add_assoc, Finset.singleton_add_singleton, neg_add_cancel, add_neg_cancel,
    finset_add_singleton_zero]

lemma abSwapMap_mem_tilings {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) {p : Finset ℤ × Finset ℤ}
    (hp : p ∈ tilings α (interval (α * β))) :
    abSwapMap p ∈ tilings β (interval (α * β)) := by
  rcases p with ⟨A, B⟩
  obtain ⟨hT, hcan, hAcard⟩ := (mem_tilings hα).mp hp
  have h1A : (1 : ℤ) ∈ A := one_mem_fst_of_mem_tilings_interval hp
  have hBcard : B.card = β := by
    have hc := hT.card_eq
    rw [card_interval, hAcard] at hc
    exact Nat.eq_of_mul_eq_mul_left hα hc.symm
  rw [mem_tilings hβ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · simp only [abSwapMap]
    calc
      (B + {1}) + (A + {-1}) = (A + B) + ({1} + {-1}) := by ac_rfl
      _ = interval (α * β) + {0} := by
        rw [hT.1, Finset.singleton_add_singleton]
        norm_num
      _ = interval (α * β) := finset_add_singleton_zero _
  · simp only [abSwapMap]
    rw [card_finset_add_singleton, card_finset_add_singleton, hT.2, mul_comm]
  · simp only [abSwapMap]
    exact Finset.mem_add.mpr ⟨1, h1A, -1, Finset.mem_singleton_self _, by norm_num⟩
  · intro x hx
    simp only [abSwapMap] at hx
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_add.mp hx
    rw [Finset.mem_singleton.mp hy]
    have ha1 : 1 ≤ a := (mem_interval.mp (subset_of_mem_tilings hp ha)).1
    omega
  · simp only [abSwapMap]
    rw [card_finset_add_singleton, hBcard]

/-- Explicit bijection between $\mathcal{T}(\alpha, [\alpha\beta])$ and
$\mathcal{T}(\beta, [\alpha\beta])$. -/
noncomputable def abSwapEquiv {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    {p // p ∈ tilings α (interval (α * β))} ≃ {p // p ∈ tilings β (interval (α * β))} where
  toFun x := ⟨abSwapMap x.1, abSwapMap_mem_tilings hα hβ x.2⟩
  invFun y := ⟨abSwapMap y.1, by
    have hy : y.1 ∈ tilings β (interval (β * α)) := by rw [mul_comm]; exact y.2
    have h := abSwapMap_mem_tilings hβ hα hy
    rwa [mul_comm] at h⟩
  left_inv x := Subtype.ext (abSwapMap_involutive x.1)
  right_inv y := Subtype.ext (abSwapMap_involutive y.1)

/-- Corollary: $|\mathcal{T}(\alpha, [\alpha\beta])| =
|\mathcal{T}(\beta, [\alpha\beta])|$ for all $\alpha, \beta \in \mathbb{Z}^+$. -/
theorem cor_abSwap {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    (tilings α (interval (α * β))).card = (tilings β (interval (α * β))).card := by
  simpa using Fintype.card_congr (abSwapEquiv hα hβ)

end Papers.arxiv_2303_06717
