module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamari Nakic, "A few more Hadamard
   Partitioned Difference Families", arXiv:2307.09852, https://arxiv.org/abs/2307.09852.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Difference Families, PDFs, HPDFs, and Two-Block Classifications

Formalization of Sections 1 and 2 of Anamari Nakić, *A few more Hadamard Partitioned Difference
Families* (`arXiv:2307.09852v1`) under standard Lean axioms, in full finite-group generality
(`[Group G]` and `[AddGroup G]`, bridged via `Multiplicative.ofAdd` and `Additive.ofMul`).

## Main declarations

- **Difference multisets & families**: `mulDiffMultiset`, `addDiffMultiset`,
  `familyMulDiffMultiset`, `familyAddDiffMultiset`, `IsMulDifferenceFamily`, `IsDifferenceFamily`,
  `IsMulPDF`, `IsPDF`, `IsMulHPDF`, `IsHPDF`, `IsMulPDFOfSizes`, `IsPDFOfSizes`,
  `IsMulHPDFOfSizes`, `IsHPDFOfSizes`, `IsMulHadamardDifferenceSet`, `IsHadamardDifferenceSet`.
- **Bridges, transport & parameter identities**: `Finpartition` bridges, transport under
  `ofAdd`/`ofMul`/group isomorphisms/right translation/reindexing, `sum_eq_card`,
  `sum_mul_sub_one_eq`.
- **Complement counting & two-block classification**: `mulDiffCount_compl*`, `addDiffCount_compl*`,
  `isMulHPDF_snoc_sdiff_iff` / `isHPDF_snoc_sdiff_iff`, `isMulDifferenceSet_sdiff_univ`,
  `isMulPDF_pair_sdiff_univ`, `isMulHPDF_pair_sdiff_univ_*`, `isSquare_sub_of_*`, `two_block_*`,
  and benchmarks in `ZMod 4` and `(ZMod 2)^4`.

## Source correspondence

- `main.tex` Section 1 (`main.tex:47-125`), Section 2
  (`main.tex:127-184`, `\label{complementary}`, `\label{anderson}`, `\label{trivialHPDFs}`).
-/

@[expose] public section

namespace Papers.arxiv_2307_09852

open Finset

section DiffMultiset

/-- Difference multiset `\Delta B` of ratios `x * y⁻¹` (`x ≠ y`) in a multiplicative group. -/
def mulDiffMultiset {G : Type*} [Group G] [DecidableEq G] (B : Finset G) : Multiset G :=
  ((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2).val.map fun p ↦ p.1 * p.2⁻¹
/-- Definitional unfolding of `mulDiffMultiset`. -/
lemma mulDiffMultiset_def {G : Type*} [Group G] [DecidableEq G] (B : Finset G) :
    mulDiffMultiset B = ((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2).val.map fun p ↦ p.1 * p.2⁻¹ := rfl
/-- Difference multiset `\Delta B` of differences `x - y` (`x ≠ y`) in an additive group. -/
def addDiffMultiset {G : Type*} [AddGroup G] [DecidableEq G] (B : Finset G) : Multiset G :=
  ((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2).val.map fun p ↦ p.1 - p.2
/-- Definitional unfolding of `addDiffMultiset`. -/
lemma addDiffMultiset_def {G : Type*} [AddGroup G] [DecidableEq G] (B : Finset G) :
    addDiffMultiset B = ((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2).val.map fun p ↦ p.1 - p.2 := rfl

private lemma prod_filter_ne_map_val {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (B : Finset α) : ((B.map e ×ˢ B.map e).filter fun p ↦ p.1 ≠ p.2).val =
      (((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2).map (e.prodMap e)).val := by
  congr 1; ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_map, Prod.exists]; constructor
  · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hab⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, fun h ↦ hab (congrArg e h)⟩, rfl⟩
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, fun h ↦ hab (e.injective h)⟩

/-- Mapping along `Multiplicative.ofAdd` transports `addDiffMultiset` to `mulDiffMultiset`. -/
theorem mulDiffMultiset_map_ofAdd {G : Type*} [AddGroup G] [DecidableEq G] (B : Finset G) :
    mulDiffMultiset (B.map Multiplicative.ofAdd.toEmbedding) =
      (addDiffMultiset B).map Multiplicative.ofAdd := by
  rw [mulDiffMultiset_def, addDiffMultiset_def,
    prod_filter_ne_map_val Multiplicative.ofAdd.toEmbedding B,
    Finset.map_val, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  change Multiplicative.ofAdd p.1 * (Multiplicative.ofAdd p.2)⁻¹ = Multiplicative.ofAdd (p.1 - p.2)
  rw [sub_eq_add_neg]; rfl
/-- Mapping along `Additive.ofMul` transports `mulDiffMultiset` to `addDiffMultiset`. -/
theorem addDiffMultiset_map_ofMul {G : Type*} [Group G] [DecidableEq G] (B : Finset G) :
    addDiffMultiset (B.map Additive.ofMul.toEmbedding) =
      (mulDiffMultiset B).map Additive.ofMul := by
  rw [addDiffMultiset_def, mulDiffMultiset_def, prod_filter_ne_map_val Additive.ofMul.toEmbedding B,
    Finset.map_val, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ ↦ ?_
  change Additive.ofMul p.1 - Additive.ofMul p.2 = Additive.ofMul (p.1 * p.2⁻¹)
  rw [sub_eq_add_neg]; rfl

/-- The identity `1` never occurs in `mulDiffMultiset B`. -/
@[simp, grind =] lemma count_mulDiffMultiset_one {G : Type*} [Group G] [DecidableEq G]
    (B : Finset G) : (mulDiffMultiset B).count (1 : G) = 0 := by
  rw [mulDiffMultiset_def, Multiset.count_eq_zero, Multiset.mem_map]
  rintro ⟨⟨a, b⟩, hab, heq⟩; exact (mem_filter.mp (mem_val.mp hab)).2 (mul_inv_eq_one.mp heq)
/-- For `g ≠ 1`, `(mulDiffMultiset B).count g = Finset.mulDiffCount B B g`. -/
theorem count_mulDiffMultiset_of_ne_one {G : Type*} [Group G] [DecidableEq G]
    (B : Finset G) {g : G} (hg : g ≠ 1) :
    (mulDiffMultiset B).count g = Finset.mulDiffCount B B g := by
  rw [mulDiffMultiset_def, Finset.mulDiffCount_def, Multiset.count_map]
  change #(((B ×ˢ B).filter fun p ↦ p.1 ≠ p.2).filter fun p ↦ g = p.1 * p.2⁻¹) = _
  congr 1; ext ⟨a, b⟩; simp only [mem_filter, mem_product]
  exact ⟨fun ⟨⟨⟨ha, hb⟩, _⟩, h⟩ ↦ ⟨⟨ha, hb⟩, h.symm⟩,
    fun ⟨⟨ha, hb⟩, h⟩ ↦ ⟨⟨⟨ha, hb⟩, fun he ↦ hg (by rw [← h, he, mul_inv_cancel])⟩, h.symm⟩⟩
/-- The cardinality of `mulDiffMultiset B` is `#B * (#B - 1)`. -/
@[simp, grind =] lemma card_mulDiffMultiset {G : Type*} [Group G] [DecidableEq G] (B : Finset G) :
    Multiset.card (mulDiffMultiset B) = #B * (#B - 1) := by
  rw [mulDiffMultiset_def, Multiset.card_map, ← Finset.card_def,
    show (B ×ˢ B).filter (fun p ↦ p.1 ≠ p.2) = B.offDiag by
      ext ⟨a, b⟩; simp [mem_offDiag, and_assoc],
    Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

/-- Zero never occurs in `addDiffMultiset B`. -/
@[simp, grind =] lemma count_addDiffMultiset_zero {G : Type*} [AddGroup G] [DecidableEq G]
    (B : Finset G) : (addDiffMultiset B).count (0 : G) = 0 := by
  have h := count_mulDiffMultiset_one (B.map Multiplicative.ofAdd.toEmbedding)
  rw [mulDiffMultiset_map_ofAdd] at h
  exact (Multiset.count_map_eq_count' _ _ Multiplicative.ofAdd.injective 0).symm.trans h
/-- For `g ≠ 0`, `(addDiffMultiset B).count g = Finset.addDiffCount B B g`. -/
theorem count_addDiffMultiset_of_ne_zero {G : Type*} [AddGroup G] [DecidableEq G]
    (B : Finset G) {g : G} (hg : g ≠ 0) :
    (addDiffMultiset B).count g = Finset.addDiffCount B B g := by
  have h := count_mulDiffMultiset_of_ne_one (B.map Multiplicative.ofAdd.toEmbedding)
    (show Multiplicative.ofAdd g ≠ 1 by simpa using hg)
  rwa [mulDiffMultiset_map_ofAdd, Multiset.count_map_eq_count' _ _ Multiplicative.ofAdd.injective,
    Finset.mulDiffCount_map_ofAdd] at h
/-- The cardinality of `addDiffMultiset B` is `#B * (#B - 1)`. -/
@[simp, grind =] lemma card_addDiffMultiset {G : Type*} [AddGroup G] [DecidableEq G]
    (B : Finset G) : Multiset.card (addDiffMultiset B) = #B * (#B - 1) := by
  have h := card_mulDiffMultiset (B.map Multiplicative.ofAdd.toEmbedding)
  rwa [mulDiffMultiset_map_ofAdd, Multiset.card_map, Finset.card_map] at h

/-- Difference multiset `\Delta \mathcal{F}` of a multiplicative family `B : Fin t → Finset G`. -/
def familyMulDiffMultiset {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) : Multiset G := ∑ i, mulDiffMultiset (B i)
/-- Definitional unfolding of `familyMulDiffMultiset`. -/
lemma familyMulDiffMultiset_def {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) : familyMulDiffMultiset B = ∑ i, mulDiffMultiset (B i) := rfl
/-- Difference multiset `\Delta \mathcal{F}` of an additive family `B : Fin t → Finset G`. -/
def familyAddDiffMultiset {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) : Multiset G := ∑ i, addDiffMultiset (B i)
/-- Definitional unfolding of `familyAddDiffMultiset`. -/
lemma familyAddDiffMultiset_def {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) : familyAddDiffMultiset B = ∑ i, addDiffMultiset (B i) := rfl
/-- Transport of `familyAddDiffMultiset` along `Multiplicative.ofAdd`. -/
theorem familyMulDiffMultiset_map_ofAdd {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) : familyMulDiffMultiset (fun i ↦ (B i).map
      Multiplicative.ofAdd.toEmbedding) = (familyAddDiffMultiset B).map Multiplicative.ofAdd := by
  simp only [familyMulDiffMultiset_def, familyAddDiffMultiset_def, mulDiffMultiset_map_ofAdd]
  exact (map_sum (⟨⟨Multiset.map Multiplicative.ofAdd, Multiset.map_zero _⟩,
    Multiset.map_add _⟩ : Multiset G →+ Multiset (Multiplicative G)) _ _).symm
/-- Transport of `familyMulDiffMultiset` along `Additive.ofMul`. -/
theorem familyAddDiffMultiset_map_ofMul {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) : familyAddDiffMultiset (fun i ↦ (B i).map
      Additive.ofMul.toEmbedding) = (familyMulDiffMultiset B).map Additive.ofMul := by
  simp only [familyAddDiffMultiset_def, familyMulDiffMultiset_def, addDiffMultiset_map_ofMul]
  exact (map_sum (⟨⟨Multiset.map Additive.ofMul, Multiset.map_zero _⟩,
    Multiset.map_add _⟩ : Multiset G →+ Multiset (Additive G)) _ _).symm
/-- The identity `1` never occurs in `familyMulDiffMultiset B`. -/
@[simp, grind =] lemma count_familyMulDiffMultiset_one {G : Type*} [Group G] [DecidableEq G]
    {t : ℕ} (B : Fin t → Finset G) : (familyMulDiffMultiset B).count (1 : G) = 0 := by
  simp [familyMulDiffMultiset_def, Multiset.count_sum']
/-- For `g ≠ 1`, `(familyMulDiffMultiset B).count g = ∑ i, mulDiffCount (B i) (B i) g`. -/
theorem count_familyMulDiffMultiset_of_ne_one {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) {g : G} (hg : g ≠ 1) :
    (familyMulDiffMultiset B).count g = ∑ i, Finset.mulDiffCount (B i) (B i) g := by
  simp only [familyMulDiffMultiset_def, Multiset.count_sum']
  exact Finset.sum_congr rfl fun i _ ↦ count_mulDiffMultiset_of_ne_one (B i) hg
/-- The cardinality of `familyMulDiffMultiset B` is `∑ i, #(B i) * (#(B i) - 1)`. -/
@[simp, grind =] lemma card_familyMulDiffMultiset {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) : Multiset.card (familyMulDiffMultiset B) =
      ∑ i, #(B i) * (#(B i) - 1) := by simp [familyMulDiffMultiset_def, Multiset.card_sum]
/-- Zero never occurs in `familyAddDiffMultiset B`. -/
@[simp, grind =] lemma count_familyAddDiffMultiset_zero {G : Type*} [AddGroup G] [DecidableEq G]
    {t : ℕ} (B : Fin t → Finset G) : (familyAddDiffMultiset B).count (0 : G) = 0 := by
  simp [familyAddDiffMultiset_def, Multiset.count_sum']
/-- For `g ≠ 0`, `(familyAddDiffMultiset B).count g = ∑ i, addDiffCount (B i) (B i) g`. -/
theorem count_familyAddDiffMultiset_of_ne_zero {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) {g : G} (hg : g ≠ 0) :
    (familyAddDiffMultiset B).count g = ∑ i, Finset.addDiffCount (B i) (B i) g := by
  simp only [familyAddDiffMultiset_def, Multiset.count_sum']
  exact Finset.sum_congr rfl fun i _ ↦ count_addDiffMultiset_of_ne_zero (B i) hg
/-- The cardinality of `familyAddDiffMultiset B` is `∑ i, #(B i) * (#(B i) - 1)`. -/
@[simp, grind =] lemma card_familyAddDiffMultiset {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) : Multiset.card (familyAddDiffMultiset B) =
      ∑ i, #(B i) * (#(B i) - 1) := by simp [familyAddDiffMultiset_def, Multiset.card_sum]

end DiffMultiset

section DifferenceFamilyDefs

/-- A multiplicative `(G, k, l)`-difference family `B : Fin t → Finset G`. -/
def IsMulDifferenceFamily {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) : Prop :=
  (∀ i, #(B i) = k i) ∧ ∀ g : G, g ≠ 1 → (∑ i, Finset.mulDiffCount (B i) (B i) g) = l
/-- Definitional unfolding of `IsMulDifferenceFamily`. -/
lemma isMulDifferenceFamily_def {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) : IsMulDifferenceFamily k l B =
    ((∀ i, #(B i) = k i) ∧ ∀ g : G, g ≠ 1 → (∑ i, Finset.mulDiffCount (B i) (B i) g) = l) := rfl
/-- Characterization of `IsMulDifferenceFamily`. -/
@[simp, grind =] lemma isMulDifferenceFamily_iff {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} : IsMulDifferenceFamily k l B ↔
    (∀ i, #(B i) = k i) ∧ ∀ g : G, g ≠ 1 → (∑ i, Finset.mulDiffCount (B i) (B i) g) = l := Iff.rfl
/-- An additive `(G, k, l)`-difference family `B : Fin t → Finset G`. -/
def IsDifferenceFamily {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) : Prop :=
  (∀ i, #(B i) = k i) ∧ ∀ g : G, g ≠ 0 → (∑ i, Finset.addDiffCount (B i) (B i) g) = l
/-- Definitional unfolding of `IsDifferenceFamily`. -/
lemma isDifferenceFamily_def {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) : IsDifferenceFamily k l B =
    ((∀ i, #(B i) = k i) ∧ ∀ g : G, g ≠ 0 → (∑ i, Finset.addDiffCount (B i) (B i) g) = l) := rfl
/-- Characterization of `IsDifferenceFamily`. -/
@[simp, grind =] lemma isDifferenceFamily_iff {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} : IsDifferenceFamily k l B ↔
    (∀ i, #(B i) = k i) ∧ ∀ g : G, g ≠ 0 → (∑ i, Finset.addDiffCount (B i) (B i) g) = l := Iff.rfl
/-- Multiset characterization of `IsMulDifferenceFamily`. -/
theorem isMulDifferenceFamily_iff_count_familyMulDiffMultiset {G : Type*} [Group G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} : IsMulDifferenceFamily k l B ↔
      (∀ i, #(B i) = k i) ∧ ∀ g : G, g ≠ 1 → (familyMulDiffMultiset B).count g = l := by
  simp only [isMulDifferenceFamily_iff]
  exact and_congr_right fun _ ↦
    forall₂_congr fun g hg ↦ by rw [count_familyMulDiffMultiset_of_ne_one B hg]
/-- Multiset characterization of `IsDifferenceFamily`. -/
theorem isDifferenceFamily_iff_count_familyAddDiffMultiset {G : Type*} [AddGroup G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} : IsDifferenceFamily k l B ↔
      (∀ i, #(B i) = k i) ∧ ∀ g : G, g ≠ 0 → (familyAddDiffMultiset B).count g = l := by
  simp only [isDifferenceFamily_iff]
  exact and_congr_right fun _ ↦
    forall₂_congr fun g hg ↦ by rw [count_familyAddDiffMultiset_of_ne_zero B hg]

/-- A multiplicative `(G, k, l)`-partitioned difference family (PDF). -/
def IsMulPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) : Prop :=
  IsMulDifferenceFamily k l B ∧ (∀ i, (B i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = Finset.univ
/-- Definitional unfolding of `IsMulPDF`. -/
lemma isMulPDF_def {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) :
    IsMulPDF k l B = (IsMulDifferenceFamily k l B ∧ (∀ i, (B i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = Finset.univ) := rfl
/-- Characterization of `IsMulPDF`. -/
@[simp, grind =] lemma isMulPDF_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsMulPDF k l B ↔ IsMulDifferenceFamily k l B ∧ (∀ i, (B i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = Finset.univ := Iff.rfl
/-- An additive `(G, k, l)`-partitioned difference family (PDF). -/
def IsPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) : Prop :=
  IsDifferenceFamily k l B ∧ (∀ i, (B i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = Finset.univ
/-- Definitional unfolding of `IsPDF`. -/
lemma isPDF_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) :
    IsPDF k l B = (IsDifferenceFamily k l B ∧ (∀ i, (B i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = Finset.univ) := rfl
/-- Characterization of `IsPDF`. -/
@[simp, grind =] lemma isPDF_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsPDF k l B ↔ IsDifferenceFamily k l B ∧ (∀ i, (B i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ Finset.univ.biUnion B = Finset.univ := Iff.rfl

/-- A multiplicative `(G, k, l)`-Hadamard partitioned difference family (HPDF). -/
def IsMulHPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) : Prop := IsMulPDF k l B ∧ Fintype.card G = 2 * l
/-- Definitional unfolding of `IsMulHPDF`. -/
lemma isMulHPDF_def {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) :
    IsMulHPDF k l B = (IsMulPDF k l B ∧ Fintype.card G = 2 * l) := rfl
/-- Characterization of `IsMulHPDF`. -/
@[simp, grind =] lemma isMulHPDF_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsMulHPDF k l B ↔ IsMulPDF k l B ∧ Fintype.card G = 2 * l := Iff.rfl
/-- An additive `(G, k, l)`-Hadamard partitioned difference family (HPDF). -/
def IsHPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) : Prop := IsPDF k l B ∧ Fintype.card G = 2 * l
/-- Definitional unfolding of `IsHPDF`. -/
lemma isHPDF_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    (k : Fin t → ℕ) (l : ℕ) (B : Fin t → Finset G) :
    IsHPDF k l B = (IsPDF k l B ∧ Fintype.card G = 2 * l) := rfl
/-- Characterization of `IsHPDF`. -/
@[simp, grind =] lemma isHPDF_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsHPDF k l B ↔ IsPDF k l B ∧ Fintype.card G = 2 * l := Iff.rfl

/-- A partition `P` of a multiplicative group `G` is a `(G, K, l)`-PDF. -/
def IsMulPDFOfSizes {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (K : Multiset ℕ) (l : ℕ) (P : Finpartition (Finset.univ : Finset G)) : Prop :=
  P.parts.val.map Finset.card = K ∧
    ∀ g : G, g ≠ 1 → (∑ B ∈ P.parts, Finset.mulDiffCount B B g) = l
/-- Definitional unfolding of `IsMulPDFOfSizes`. -/
lemma isMulPDFOfSizes_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (K : Multiset ℕ) (l : ℕ) (P : Finpartition (Finset.univ : Finset G)) : IsMulPDFOfSizes K l P =
    (P.parts.val.map Finset.card = K ∧
      ∀ g : G, g ≠ 1 → (∑ B ∈ P.parts, Finset.mulDiffCount B B g) = l) := rfl
/-- Characterization of `IsMulPDFOfSizes`. -/
@[simp, grind =] lemma isMulPDFOfSizes_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)} : IsMulPDFOfSizes K l P ↔
    P.parts.val.map Finset.card = K ∧
      ∀ g : G, g ≠ 1 → (∑ B ∈ P.parts, Finset.mulDiffCount B B g) = l := Iff.rfl
/-- A partition `P` of an additive group `G` is a `(G, K, l)`-PDF. -/
def IsPDFOfSizes {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (K : Multiset ℕ) (l : ℕ) (P : Finpartition (Finset.univ : Finset G)) : Prop :=
  P.parts.val.map Finset.card = K ∧
    ∀ g : G, g ≠ 0 → (∑ B ∈ P.parts, Finset.addDiffCount B B g) = l
/-- Definitional unfolding of `IsPDFOfSizes`. -/
lemma isPDFOfSizes_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (K : Multiset ℕ) (l : ℕ) (P : Finpartition (Finset.univ : Finset G)) : IsPDFOfSizes K l P =
    (P.parts.val.map Finset.card = K ∧
      ∀ g : G, g ≠ 0 → (∑ B ∈ P.parts, Finset.addDiffCount B B g) = l) := rfl
/-- Characterization of `IsPDFOfSizes`. -/
@[simp, grind =] lemma isPDFOfSizes_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)} : IsPDFOfSizes K l P ↔
    P.parts.val.map Finset.card = K ∧
      ∀ g : G, g ≠ 0 → (∑ B ∈ P.parts, Finset.addDiffCount B B g) = l := Iff.rfl

/-- A partition `P` of a multiplicative group `G` is a `(G, K, l)`-HPDF. -/
def IsMulHPDFOfSizes {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (K : Multiset ℕ) (l : ℕ) (P : Finpartition (Finset.univ : Finset G)) : Prop :=
  IsMulPDFOfSizes K l P ∧ Fintype.card G = 2 * l
/-- Definitional unfolding of `IsMulHPDFOfSizes`. -/
lemma isMulHPDFOfSizes_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (K : Multiset ℕ) (l : ℕ) (P : Finpartition (Finset.univ : Finset G)) :
    IsMulHPDFOfSizes K l P = (IsMulPDFOfSizes K l P ∧ Fintype.card G = 2 * l) := rfl
/-- Characterization of `IsMulHPDFOfSizes`. -/
@[simp, grind =] lemma isMulHPDFOfSizes_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)} :
    IsMulHPDFOfSizes K l P ↔ IsMulPDFOfSizes K l P ∧ Fintype.card G = 2 * l := Iff.rfl
/-- A partition `P` of an additive group `G` is a `(G, K, l)`-HPDF. -/
def IsHPDFOfSizes {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (K : Multiset ℕ) (l : ℕ) (P : Finpartition (Finset.univ : Finset G)) : Prop :=
  IsPDFOfSizes K l P ∧ Fintype.card G = 2 * l
/-- Definitional unfolding of `IsHPDFOfSizes`. -/
lemma isHPDFOfSizes_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (K : Multiset ℕ) (l : ℕ) (P : Finpartition (Finset.univ : Finset G)) :
    IsHPDFOfSizes K l P = (IsPDFOfSizes K l P ∧ Fintype.card G = 2 * l) := rfl
/-- Characterization of `IsHPDFOfSizes`. -/
@[simp, grind =] lemma isHPDFOfSizes_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)} :
    IsHPDFOfSizes K l P ↔ IsPDFOfSizes K l P ∧ Fintype.card G = 2 * l := Iff.rfl

/-- A multiplicative Hadamard `(4 * u ^ 2, 2 * u ^ 2 - u, u ^ 2 - u)`-difference set (`0 < u`). -/
def IsMulHadamardDifferenceSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (u : ℕ) (D : Finset G) : Prop :=
  0 < u ∧ D.IsMulDifferenceSet (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u)
/-- Definitional unfolding of `IsMulHadamardDifferenceSet`. -/
lemma isMulHadamardDifferenceSet_def {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (u : ℕ) (D : Finset G) : IsMulHadamardDifferenceSet u D =
    (0 < u ∧ D.IsMulDifferenceSet (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u)) := rfl
/-- Characterization of `IsMulHadamardDifferenceSet`. -/
@[simp, grind =] lemma isMulHadamardDifferenceSet_iff {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {u : ℕ} {D : Finset G} : IsMulHadamardDifferenceSet u D ↔
    0 < u ∧ D.IsMulDifferenceSet (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u) := Iff.rfl
/-- An additive Hadamard `(4 * u ^ 2, 2 * u ^ 2 - u, u ^ 2 - u)`-difference set (`0 < u`). -/
def IsHadamardDifferenceSet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (u : ℕ) (D : Finset G) : Prop :=
  0 < u ∧ D.IsDifferenceSet (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u)
/-- Definitional unfolding of `IsHadamardDifferenceSet`. -/
lemma isHadamardDifferenceSet_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (u : ℕ) (D : Finset G) : IsHadamardDifferenceSet u D =
    (0 < u ∧ D.IsDifferenceSet (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u)) := rfl
/-- Characterization of `IsHadamardDifferenceSet`. -/
@[simp, grind =] lemma isHadamardDifferenceSet_iff {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {u : ℕ} {D : Finset G} : IsHadamardDifferenceSet u D ↔
    0 < u ∧ D.IsDifferenceSet (4 * u ^ 2) (2 * u ^ 2 - u) (u ^ 2 - u) := Iff.rfl

end DifferenceFamilyDefs

section BridgesAndSymmetries

private lemma sdiff_univ_map_ofAdd {G : Type*} [Fintype G] [DecidableEq G]
    (D : Finset G) : Finset.univ \ D.map Multiplicative.ofAdd.toEmbedding =
      (Finset.univ \ D).map Multiplicative.ofAdd.toEmbedding := by ext x; simp

private lemma coe_list_ofFn_eq_map_univ {t : ℕ} {α : Type*} (f : Fin t → α) :
    (List.ofFn f : Multiset α) = (Finset.univ : Finset (Fin t)).val.map f := by
  rw [List.ofFn_eq_map, ← Multiset.map_coe]; rfl

private lemma injective_of_nonempty_disjoint {α ι : Type*} {B : ι → Finset α}
    (hne : ∀ i, (B i).Nonempty) (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    Function.Injective B := by
  intro i j hij; by_contra hne_ij
  have hd : Disjoint (B i) (B j) := hdisj hne_ij
  rw [hij, disjoint_self] at hd; exact (hne j).ne_empty hd

private lemma supIndep_image_of_pairwise {α : Type*} [DecidableEq α] {t : ℕ} (B : Fin t → Finset α)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    (Finset.univ.image B : Set (Finset α)).PairwiseDisjoint id := by
  intro x hx y hy hxy
  rcases mem_image.mp (mem_coe.mp hx) with ⟨i, -, rfl⟩
  rcases mem_image.mp (mem_coe.mp hy) with ⟨j, -, rfl⟩
  exact hdisj fun hij ↦ hxy (congrArg B hij)

private lemma mkFinpartition_sizes {α : Type*} [DecidableEq α] {t : ℕ} {B : Fin t → Finset α}
    {k : Fin t → ℕ} (hinj : Function.Injective B) (hk : ∀ i, #(B i) = k i) :
    (Finset.univ.image B).val.map Finset.card = (List.ofFn k : Multiset ℕ) := by
  have hmap : Finset.univ.image B = Finset.univ.map ⟨B, hinj⟩ := by ext x; simp
  rw [hmap, Finset.map_val]; change ((Finset.univ : Finset (Fin t)).val.map B).map Finset.card = _
  rw [Multiset.map_map, coe_list_ofFn_eq_map_univ]; exact Multiset.map_congr rfl fun i _ ↦ hk i

private lemma parts_card_map_eq {α β : Type*} [DecidableEq β] (e : α ↪ β)
    (parts : Finset (Finset α)) :
    (parts.image (Finset.map e)).val.map Finset.card = parts.val.map Finset.card := by
  have hmap : parts.image (Finset.map e) = parts.map ⟨Finset.map e, Finset.map_injective e⟩ := by
    ext x; simp
  rw [hmap, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun A _ ↦ Finset.card_map _

/-- The blocks of a multiplicative PDF are pairwise distinct (`Function.Injective B`). -/
theorem IsMulPDF.injective {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulPDF k l B) :
    Function.Injective B := injective_of_nonempty_disjoint hB.2.1 hB.2.2.1
/-- The blocks of an additive PDF are pairwise distinct (`Function.Injective B`). -/
theorem IsPDF.injective {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsPDF k l B) :
    Function.Injective B := injective_of_nonempty_disjoint hB.2.1 hB.2.2.1

/-- Canonical `Finpartition (Finset.univ : Finset G)` induced by a multiplicative PDF. -/
def IsMulPDF.toFinpartition {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulPDF k l B) :
    Finpartition (Finset.univ : Finset G) where
  parts := Finset.univ.image B
  supIndep := by exact (supIndep_image_of_pairwise B hB.2.2.1).supIndep
  sup_parts := by rw [sup_image, sup_eq_biUnion]; simpa using hB.2.2.2
  bot_notMem := by rw [mem_image]; rintro ⟨i, -, hi⟩; exact (hB.2.1 i).ne_empty hi
/-- The parts of `IsMulPDF.toFinpartition` are `Finset.univ.image B`. -/
@[simp, grind =] lemma IsMulPDF.toFinpartition_parts {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulPDF k l B) :
    hB.toFinpartition.parts = Finset.univ.image B := rfl

/-- Canonical `Finpartition (Finset.univ : Finset G)` induced by an additive PDF. -/
def IsPDF.toFinpartition {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsPDF k l B) :
    Finpartition (Finset.univ : Finset G) where
  parts := Finset.univ.image B
  supIndep := by exact (supIndep_image_of_pairwise B hB.2.2.1).supIndep
  sup_parts := by rw [sup_image, sup_eq_biUnion]; simpa using hB.2.2.2
  bot_notMem := by rw [mem_image]; rintro ⟨i, -, hi⟩; exact (hB.2.1 i).ne_empty hi
/-- The parts of `IsPDF.toFinpartition` are `Finset.univ.image B`. -/
@[simp, grind =] lemma IsPDF.toFinpartition_parts {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsPDF k l B) :
    hB.toFinpartition.parts = Finset.univ.image B := rfl

/-- The `Finpartition` of a multiplicative PDF satisfies `IsMulPDFOfSizes (List.ofFn k) l`. -/
theorem IsMulPDF.isMulPDFOfSizes_toFinpartition {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulPDF k l B) :
    IsMulPDFOfSizes (List.ofFn k : Multiset ℕ) l hB.toFinpartition := by
  refine ⟨mkFinpartition_sizes hB.injective hB.1.1, fun g hg ↦ ?_⟩
  rw [IsMulPDF.toFinpartition_parts, Finset.sum_image fun i _ j _ h ↦ hB.injective h]
  exact hB.1.2 g hg
/-- The `Finpartition` of a multiplicative HPDF satisfies `IsMulHPDFOfSizes (List.ofFn k) l`. -/
theorem IsMulHPDF.isMulHPDFOfSizes_toFinpartition {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) :
    IsMulHPDFOfSizes (List.ofFn k : Multiset ℕ) l hB.1.toFinpartition :=
  ⟨hB.1.isMulPDFOfSizes_toFinpartition, hB.2⟩
/-- The `Finpartition` of an additive PDF satisfies `IsPDFOfSizes (List.ofFn k) l`. -/
theorem IsPDF.isPDFOfSizes_toFinpartition {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsPDF k l B) :
    IsPDFOfSizes (List.ofFn k : Multiset ℕ) l hB.toFinpartition := by
  refine ⟨mkFinpartition_sizes hB.injective hB.1.1, fun g hg ↦ ?_⟩
  rw [IsPDF.toFinpartition_parts, Finset.sum_image fun i _ j _ h ↦ hB.injective h]
  exact hB.1.2 g hg
/-- The `Finpartition` of an additive HPDF satisfies `IsHPDFOfSizes (List.ofFn k) l`. -/
theorem IsHPDF.isHPDFOfSizes_toFinpartition {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {t : ℕ} {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) :
    IsHPDFOfSizes (List.ofFn k : Multiset ℕ) l hB.1.toFinpartition :=
  ⟨hB.1.isPDFOfSizes_toFinpartition, hB.2⟩
/-- Transport a `Finpartition` of `univ : Finset α` along an equivalence `e : α ≃ β`. -/
def finpartitionMapEquiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (P : Finpartition (Finset.univ : Finset α)) :
    Finpartition (Finset.univ : Finset β) where
  parts := P.parts.image (Finset.map e.toEmbedding)
  supIndep := by
    refine Set.PairwiseDisjoint.supIndep fun x hx y hy hxy ↦ ?_
    rcases mem_image.mp (mem_coe.mp hx) with ⟨A, hA, rfl⟩
    rcases mem_image.mp (mem_coe.mp hy) with ⟨B, hB, rfl⟩
    exact (Finset.disjoint_map e.toEmbedding).mpr
      (P.disjoint hA hB fun h ↦ hxy (congrArg (Finset.map e.toEmbedding) h))
  sup_parts := by
    rw [sup_image]; ext b; simp only [mem_sup, id_eq, Function.comp_apply, mem_map,
      Equiv.coe_toEmbedding, mem_univ, iff_true]
    obtain ⟨A, hA, ha⟩ := P.exists_mem (mem_univ (e.symm b))
    exact ⟨A, hA, e.symm b, ha, e.apply_symm_apply b⟩
  bot_notMem := by
    rw [mem_image]; rintro ⟨A, hA, hbot⟩
    exact (Finset.Nonempty.map (P.nonempty_of_mem_parts hA)).ne_empty hbot
/-- The parts of `finpartitionMapEquiv e P` are images of parts of `P` under `e`. -/
@[simp, grind =] lemma finpartitionMapEquiv_parts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (P : Finpartition (Finset.univ : Finset α)) :
    (finpartitionMapEquiv e P).parts = P.parts.image (Finset.map e.toEmbedding) := rfl

private theorem exists_isMulPDF_of_isMulPDFOfSizes {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulPDFOfSizes K l P) : ∃ (k : Fin #P.parts → ℕ) (B : Fin #P.parts → Finset G),
      (List.ofFn k : Multiset ℕ) = K ∧ IsMulPDF k l B ∧ Finset.univ.image B = P.parts := by
  classical
  let e : Fin #P.parts ≃ P.parts := (P.parts.equivFin).symm
  let B : Fin #P.parts → Finset G := fun i ↦ (e i).1
  have hinj : Function.Injective B := fun i j h ↦ e.injective (Subtype.ext h)
  have hmap : Finset.univ.map ⟨B, hinj⟩ = P.parts := by
    ext A; simp only [mem_map, mem_univ, true_and, B]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hA ↦ ⟨e.symm ⟨A, hA⟩, by simp⟩⟩
  refine ⟨fun i ↦ #(B i), B, ?_, ⟨⟨fun _ ↦ rfl, fun g hg ↦ ?_⟩,
    fun i ↦ P.nonempty_of_mem_parts (e i).2,
    fun i j hij ↦ P.disjoint (e i).2 (e j).2 fun h ↦ hij (hinj h), ?_⟩, ?_⟩
  · have hval : (Finset.univ : Finset (Fin #P.parts)).val.map B = P.parts.val := by
      have h' := congrArg Finset.val hmap; rwa [Finset.map_val] at h'
    rw [coe_list_ofFn_eq_map_univ, ← hP.1, ← hval, Multiset.map_map]; rfl
  · rw [Fintype.sum_equiv e _ (fun A : P.parts ↦ Finset.mulDiffCount A.1 A.1 g) (fun _ ↦ rfl),
      Finset.sum_coe_sort P.parts fun A ↦ Finset.mulDiffCount A A g]; exact hP.2 g hg
  · ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true, B]
    obtain ⟨A, hA, hx⟩ := P.exists_mem (mem_univ x); exact ⟨e.symm ⟨A, hA⟩, by simpa using hx⟩
  · ext A; simp only [mem_image, mem_univ, true_and, B]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hA ↦ ⟨e.symm ⟨A, hA⟩, by simp⟩⟩

/-- Every `IsMulPDFOfSizes K l P` yields an indexed `IsMulPDF k l B`. -/
theorem IsMulPDFOfSizes.exists_isMulPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulPDFOfSizes K l P) : ∃ (t : ℕ) (k : Fin t → ℕ) (B : Fin t → Finset G),
      (List.ofFn k : Multiset ℕ) = K ∧ IsMulPDF k l B := by
  obtain ⟨k, B, hk, hB, _⟩ := exists_isMulPDF_of_isMulPDFOfSizes hP; exact ⟨#P.parts, k, B, hk, hB⟩
/-- Every `IsMulHPDFOfSizes K l P` yields an indexed `IsMulHPDF k l B`. -/
theorem IsMulHPDFOfSizes.exists_isMulHPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) : ∃ (t : ℕ) (k : Fin t → ℕ) (B : Fin t → Finset G),
      (List.ofFn k : Multiset ℕ) = K ∧ IsMulHPDF k l B := by
  obtain ⟨t, k, B, hk, hB⟩ := hP.1.exists_isMulPDF; exact ⟨t, k, B, hk, hB, hP.2⟩

/-- Passing from `G` to `Multiplicative G` preserves and reflects difference families. -/
theorem isMulDifferenceFamily_map_ofAdd_iff {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsMulDifferenceFamily k l (fun i ↦ (B i).map Multiplicative.ofAdd.toEmbedding) ↔
      IsDifferenceFamily k l B := by
  simp only [isMulDifferenceFamily_iff, isDifferenceFamily_iff, card_map]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · simpa only [Finset.mulDiffCount_map_ofAdd] using h (Multiplicative.ofAdd g) (by simpa using hg)
  · have hga : Multiplicative.ofAdd (Multiplicative.toAdd g) = g := rfl
    rw [← hga]; simp_rw [Finset.mulDiffCount_map_ofAdd]; exact h _ (by simpa using hg)
/-- Passing from `G` to `Additive G` preserves and reflects difference families. -/
theorem isDifferenceFamily_map_ofMul_iff {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsDifferenceFamily k l (fun i ↦ (B i).map Additive.ofMul.toEmbedding) ↔
      IsMulDifferenceFamily k l B := by
  simp only [isDifferenceFamily_iff, isMulDifferenceFamily_iff, card_map]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · simpa only [Finset.addDiffCount_map_ofMul] using h (Additive.ofMul g) (by simpa using hg)
  · have hga : Additive.ofMul (Additive.toMul g) = g := rfl
    rw [← hga]; simp_rw [Finset.addDiffCount_map_ofMul]; exact h _ (by simpa using hg)
private lemma pairwise_disjoint_map_iff {α β : Type*} {t : ℕ} (e : α ↪ β) (B : Fin t → Finset α) :
    Pairwise (fun i j ↦ Disjoint ((B i).map e) ((B j).map e)) ↔
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by simp only [Pairwise, Finset.disjoint_map]
private lemma biUnion_map_eq_univ_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {t : ℕ} (e : α ≃ β) (B : Fin t → Finset α) :
    Finset.univ.biUnion (fun i ↦ (B i).map e.toEmbedding) = Finset.univ ↔
      Finset.univ.biUnion B = Finset.univ := by
  constructor <;> intro h <;> ext x <;> simp only [mem_biUnion, mem_univ, true_and, iff_true]
  · obtain ⟨i, -, hi⟩ := mem_biUnion.mp (h ▸ mem_univ (e x))
    rcases mem_map.mp hi with ⟨a, ha, hae⟩; exact ⟨i, e.injective hae ▸ ha⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.mp (h ▸ mem_univ (e.symm x))
    exact ⟨i, mem_map.mpr ⟨e.symm x, hi, e.apply_symm_apply x⟩⟩
/-- Passing from `G` to `Multiplicative G` preserves and reflects PDFs. -/
theorem isMulPDF_map_ofAdd_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsMulPDF k l (fun i ↦ (B i).map Multiplicative.ofAdd.toEmbedding) ↔ IsPDF k l B := by
  simp only [isMulPDF_iff, isPDF_iff, isMulDifferenceFamily_map_ofAdd_iff, map_nonempty,
    pairwise_disjoint_map_iff, biUnion_map_eq_univ_iff Multiplicative.ofAdd]
/-- Passing from `G` to `Additive G` preserves and reflects PDFs. -/
theorem isPDF_map_ofMul_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsPDF k l (fun i ↦ (B i).map Additive.ofMul.toEmbedding) ↔ IsMulPDF k l B := by
  simp only [isPDF_iff, isMulPDF_iff, isDifferenceFamily_map_ofMul_iff, map_nonempty,
    pairwise_disjoint_map_iff, biUnion_map_eq_univ_iff Additive.ofMul]
/-- Passing from `G` to `Multiplicative G` preserves and reflects HPDFs. -/
theorem isMulHPDF_map_ofAdd_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsMulHPDF k l (fun i ↦ (B i).map Multiplicative.ofAdd.toEmbedding) ↔ IsHPDF k l B := by
  simp only [isMulHPDF_iff, isHPDF_iff, isMulPDF_map_ofAdd_iff,
    (Fintype.card_congr Multiplicative.ofAdd).symm]
/-- Passing from `G` to `Additive G` preserves and reflects HPDFs. -/
theorem isHPDF_map_ofMul_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsHPDF k l (fun i ↦ (B i).map Additive.ofMul.toEmbedding) ↔ IsMulHPDF k l B := by
  simp only [isHPDF_iff, isMulHPDF_iff, isPDF_map_ofMul_iff,
    (Fintype.card_congr Additive.ofMul).symm]
/-- Passing from `G` to `Multiplicative G` preserves and reflects `IsPDFOfSizes`. -/
theorem isMulPDFOfSizes_map_ofAdd_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)} :
    IsMulPDFOfSizes K l (finpartitionMapEquiv Multiplicative.ofAdd P) ↔ IsPDFOfSizes K l P := by
  have hinj := Finset.map_injective (Multiplicative.ofAdd.toEmbedding : G ↪ _)
  simp only [isMulPDFOfSizes_iff, isPDFOfSizes_iff, finpartitionMapEquiv_parts, parts_card_map_eq]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · have h1 := h (Multiplicative.ofAdd g) (by simpa using hg)
    rw [Finset.sum_image fun A _ B _ heq ↦ hinj heq] at h1
    simpa only [Finset.mulDiffCount_map_ofAdd] using h1
  · have hga : Multiplicative.ofAdd (Multiplicative.toAdd g) = g := rfl
    rw [Finset.sum_image fun A _ B _ heq ↦ hinj heq, ← hga]
    simp_rw [Finset.mulDiffCount_map_ofAdd]; exact h _ (by simpa using hg)
/-- Passing from `G` to `Additive G` preserves and reflects `IsMulPDFOfSizes`. -/
theorem isPDFOfSizes_map_ofMul_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)} :
    IsPDFOfSizes K l (finpartitionMapEquiv Additive.ofMul P) ↔ IsMulPDFOfSizes K l P := by
  have hinj := Finset.map_injective (Additive.ofMul.toEmbedding : G ↪ _)
  simp only [isPDFOfSizes_iff, isMulPDFOfSizes_iff, finpartitionMapEquiv_parts, parts_card_map_eq]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · have h1 := h (Additive.ofMul g) (by simpa using hg)
    rw [Finset.sum_image fun A _ B _ heq ↦ hinj heq] at h1
    simpa only [Finset.addDiffCount_map_ofMul] using h1
  · have hga : Additive.ofMul (Additive.toMul g) = g := rfl
    rw [Finset.sum_image fun A _ B _ heq ↦ hinj heq, ← hga]
    simp_rw [Finset.addDiffCount_map_ofMul]; exact h _ (by simpa using hg)
/-- Passing from `G` to `Multiplicative G` preserves and reflects `IsHPDFOfSizes`. -/
theorem isMulHPDFOfSizes_map_ofAdd_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)} :
    IsMulHPDFOfSizes K l (finpartitionMapEquiv Multiplicative.ofAdd P) ↔ IsHPDFOfSizes K l P := by
  simp only [isMulHPDFOfSizes_iff, isHPDFOfSizes_iff, isMulPDFOfSizes_map_ofAdd_iff,
    (Fintype.card_congr Multiplicative.ofAdd).symm]
/-- Passing from `G` to `Additive G` preserves and reflects `IsMulHPDFOfSizes`. -/
theorem isHPDFOfSizes_map_ofMul_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)} :
    IsHPDFOfSizes K l (finpartitionMapEquiv Additive.ofMul P) ↔ IsMulHPDFOfSizes K l P := by
  simp only [isHPDFOfSizes_iff, isMulHPDFOfSizes_iff, isPDFOfSizes_map_ofMul_iff,
    (Fintype.card_congr Additive.ofMul).symm]
/-- Every `IsPDFOfSizes K l P` yields an indexed `IsPDF k l B`. -/
theorem IsPDFOfSizes.exists_isPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsPDFOfSizes K l P) : ∃ (t : ℕ) (k : Fin t → ℕ) (B : Fin t → Finset G),
      (List.ofFn k : Multiset ℕ) = K ∧ IsPDF k l B := by
  obtain ⟨t, k, B, hk, hB⟩ := (isMulPDFOfSizes_map_ofAdd_iff.mpr hP).exists_isMulPDF
  let B' : Fin t → Finset G := fun i ↦ (B i).map Multiplicative.toAdd.toEmbedding
  have hBmap : (fun i ↦ (B' i).map Multiplicative.ofAdd.toEmbedding) = B := by ext i x; simp [B']
  exact ⟨t, k, B', hk, isMulPDF_map_ofAdd_iff.mp (hBmap ▸ hB)⟩
/-- Every `IsHPDFOfSizes K l P` yields an indexed `IsHPDF k l B`. -/
theorem IsHPDFOfSizes.exists_isHPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) : ∃ (t : ℕ) (k : Fin t → ℕ) (B : Fin t → Finset G),
      (List.ofFn k : Multiset ℕ) = K ∧ IsHPDF k l B := by
  obtain ⟨t, k, B, hk, hB⟩ := hP.1.exists_isPDF; exact ⟨t, k, B, hk, hB, hP.2⟩
/-- Passing from `G` to `Multiplicative G` preserves and reflects Hadamard DSs. -/
theorem isMulHadamardDifferenceSet_map_ofAdd_iff {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {u : ℕ} {D : Finset G} : IsMulHadamardDifferenceSet u
      (D.map Multiplicative.ofAdd.toEmbedding) ↔ IsHadamardDifferenceSet u D := by
  simp only [isMulHadamardDifferenceSet_iff, isHadamardDifferenceSet_iff,
    Finset.isMulDifferenceSet_map_ofAdd_iff]
/-- Passing from `G` to `Additive G` preserves and reflects Hadamard DSs. -/
theorem isHadamardDifferenceSet_map_ofMul_iff {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {u : ℕ} {D : Finset G} : IsHadamardDifferenceSet u
      (D.map Additive.ofMul.toEmbedding) ↔ IsMulHadamardDifferenceSet u D := by
  simp only [isHadamardDifferenceSet_iff, isMulHadamardDifferenceSet_iff,
    Finset.isDifferenceSet_map_ofMul_iff]
/-- Transport along `e : G ≃* H` preserves and reflects multiplicative difference families. -/
theorem isMulDifferenceFamily_map_mulEquiv_iff {G H : Type*} [Group G] [DecidableEq G]
    [Group H] [DecidableEq H] (e : G ≃* H) {t : ℕ} {k : Fin t → ℕ} {l : ℕ}
    {B : Fin t → Finset G} :
    IsMulDifferenceFamily k l (fun i ↦ (B i).map e.toEmbedding) ↔ IsMulDifferenceFamily k l B := by
  simp only [isMulDifferenceFamily_iff, card_map]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g' hg' ↦ ?_⟩
  · simpa only [Finset.mulDiffCount_map_mulEquiv] using h (e g) (by simpa using hg)
  · have heq : g' = e (e.symm g') := (e.apply_symm_apply g').symm
    simpa only [← Finset.mulDiffCount_map_mulEquiv e, ← heq] using
      h (e.symm g') (by simpa using hg')
/-- Transport along `e : G ≃+ H` preserves and reflects additive difference families. -/
theorem isDifferenceFamily_map_addEquiv_iff {G H : Type*} [AddGroup G] [DecidableEq G]
    [AddGroup H] [DecidableEq H] (e : G ≃+ H) {t : ℕ} {k : Fin t → ℕ} {l : ℕ}
    {B : Fin t → Finset G} :
    IsDifferenceFamily k l (fun i ↦ (B i).map e.toEmbedding) ↔ IsDifferenceFamily k l B := by
  have hM := isMulDifferenceFamily_map_mulEquiv_iff (AddEquiv.toMultiplicative e) (k := k)
    (l := l) (B := fun i ↦ (B i).map Multiplicative.ofAdd.toEmbedding)
  have heq : (fun i ↦ ((B i).map Multiplicative.ofAdd.toEmbedding).map
      (AddEquiv.toMultiplicative e).toEmbedding) =
      (fun i ↦ ((B i).map e.toEmbedding).map Multiplicative.ofAdd.toEmbedding) := by ext i x; simp
  rwa [heq, isMulDifferenceFamily_map_ofAdd_iff, isMulDifferenceFamily_map_ofAdd_iff] at hM
/-- Transport along `e : G ≃* H` preserves and reflects multiplicative PDFs. -/
theorem isMulPDF_map_mulEquiv_iff {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] (e : G ≃* H) {t : ℕ} {k : Fin t → ℕ} {l : ℕ}
    {B : Fin t → Finset G} :
    IsMulPDF k l (fun i ↦ (B i).map e.toEmbedding) ↔ IsMulPDF k l B := by
  simp only [isMulPDF_iff, isMulDifferenceFamily_map_mulEquiv_iff, map_nonempty,
    pairwise_disjoint_map_iff, biUnion_map_eq_univ_iff e.toEquiv]
/-- Transport along `e : G ≃+ H` preserves and reflects additive PDFs. -/
theorem isPDF_map_addEquiv_iff {G H : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) {t : ℕ} {k : Fin t → ℕ} {l : ℕ}
    {B : Fin t → Finset G} : IsPDF k l (fun i ↦ (B i).map e.toEmbedding) ↔ IsPDF k l B := by
  simp only [isPDF_iff, isDifferenceFamily_map_addEquiv_iff, map_nonempty,
    pairwise_disjoint_map_iff, biUnion_map_eq_univ_iff e.toEquiv]
/-- Transport along `e : G ≃* H` preserves and reflects multiplicative HPDFs. -/
theorem isMulHPDF_map_mulEquiv_iff {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] (e : G ≃* H) {t : ℕ} {k : Fin t → ℕ} {l : ℕ}
    {B : Fin t → Finset G} :
    IsMulHPDF k l (fun i ↦ (B i).map e.toEmbedding) ↔ IsMulHPDF k l B := by
  simp only [isMulHPDF_iff, isMulPDF_map_mulEquiv_iff, Fintype.card_congr e.toEquiv.symm]
/-- Transport along `e : G ≃+ H` preserves and reflects additive HPDFs. -/
theorem isHPDF_map_addEquiv_iff {G H : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [AddGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) {t : ℕ} {k : Fin t → ℕ} {l : ℕ}
    {B : Fin t → Finset G} : IsHPDF k l (fun i ↦ (B i).map e.toEmbedding) ↔ IsHPDF k l B := by
  simp only [isHPDF_iff, isPDF_map_addEquiv_iff, Fintype.card_congr e.toEquiv.symm]
/-- Transport along `e : G ≃* H` preserves and reflects multiplicative Hadamard DSs. -/
theorem isMulHadamardDifferenceSet_map_mulEquiv_iff {G H : Type*} [Group G] [Fintype G]
    [DecidableEq G] [Group H] [Fintype H] [DecidableEq H] (e : G ≃* H) {u : ℕ} {D : Finset G} :
    IsMulHadamardDifferenceSet u (D.map e.toEmbedding) ↔ IsMulHadamardDifferenceSet u D := by
  simp only [isMulHadamardDifferenceSet_iff, e.isMulDifferenceSet_map_iff]
/-- Transport along `e : G ≃+ H` preserves and reflects additive Hadamard DSs. -/
theorem isHadamardDifferenceSet_map_addEquiv_iff {G H : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [AddGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) {u : ℕ} {D : Finset G} :
    IsHadamardDifferenceSet u (D.map e.toEmbedding) ↔ IsHadamardDifferenceSet u D := by
  simp only [isHadamardDifferenceSet_iff, e.isDifferenceSet_map_iff]
private lemma image_add_ofAdd_eq {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    (B : Fin t → Finset G) (x : G) :
    (fun i ↦ ((B i).map Multiplicative.ofAdd.toEmbedding).image (· * Multiplicative.ofAdd x)) =
      (fun i ↦ ((B i).image (· + x)).map Multiplicative.ofAdd.toEmbedding) := by ext i y; simp
/-- Simultaneous right translation preserves multiplicative difference families. -/
theorem IsMulDifferenceFamily.image_mul_right {G : Type*} [Group G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulDifferenceFamily k l B) (x : G) :
    IsMulDifferenceFamily k l (fun i ↦ (B i).image (· * x)) := by
  refine ⟨fun i ↦ ?_, fun g hg ↦ ?_⟩
  · rw [card_image_of_injective _ (mul_left_injective x), hB.1 i]
  · simp_rw [Finset.mulDiffCount_image_mul_right]; exact hB.2 g hg
/-- Simultaneous right translation preserves additive difference families. -/
theorem IsDifferenceFamily.image_add_right {G : Type*} [AddGroup G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsDifferenceFamily k l B) (x : G) :
    IsDifferenceFamily k l (fun i ↦ (B i).image (· + x)) := by
  have hM := (isMulDifferenceFamily_map_ofAdd_iff.mpr hB).image_mul_right (Multiplicative.ofAdd x)
  rwa [image_add_ofAdd_eq, isMulDifferenceFamily_map_ofAdd_iff] at hM
/-- Simultaneous right translation preserves multiplicative PDFs. -/
theorem IsMulPDF.image_mul_right {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulPDF k l B) (x : G) :
    IsMulPDF k l (fun i ↦ (B i).image (· * x)) := by
  refine ⟨hB.1.image_mul_right x, fun i ↦ (hB.2.1 i).image _, ?_, ?_⟩
  · intro i j hij; rw [Finset.disjoint_left]; intro y hyi hyj
    rcases mem_image.mp hyi with ⟨a, ha, rfl⟩; rcases mem_image.mp hyj with ⟨b, hb, hab⟩
    exact Finset.disjoint_left.mp (hB.2.2.1 hij) ha (mul_right_cancel hab.symm ▸ hb)
  · ext y; simp only [mem_biUnion, mem_univ, true_and, mem_image, iff_true]
    have hy : y * x⁻¹ ∈ Finset.univ.biUnion B := by rw [hB.2.2.2]; exact mem_univ _
    rcases mem_biUnion.mp hy with ⟨i, -, hi⟩; exact ⟨i, y * x⁻¹, hi, by simp⟩
/-- Simultaneous right translation preserves additive PDFs. -/
theorem IsPDF.image_add_right {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsPDF k l B) (x : G) :
    IsPDF k l (fun i ↦ (B i).image (· + x)) := by
  have hM := (isMulPDF_map_ofAdd_iff.mpr hB).image_mul_right (Multiplicative.ofAdd x)
  rwa [image_add_ofAdd_eq, isMulPDF_map_ofAdd_iff] at hM
/-- Simultaneous right translation preserves multiplicative HPDFs. -/
theorem IsMulHPDF.image_mul_right {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulHPDF k l B) (x : G) :
    IsMulHPDF k l (fun i ↦ (B i).image (· * x)) := ⟨hB.1.image_mul_right x, hB.2⟩
/-- Simultaneous right translation preserves additive HPDFs. -/
theorem IsHPDF.image_add_right {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsHPDF k l B) (x : G) :
    IsHPDF k l (fun i ↦ (B i).image (· + x)) := ⟨hB.1.image_add_right x, hB.2⟩
/-- Right translation preserves multiplicative Hadamard difference sets. -/
theorem IsMulHadamardDifferenceSet.image_mul_right {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {u : ℕ} {D : Finset G} (hD : IsMulHadamardDifferenceSet u D) (x : G) :
    IsMulHadamardDifferenceSet u (D.image (· * x)) := ⟨hD.1, hD.2.image_mul_right x⟩
/-- Right translation preserves additive Hadamard difference sets. -/
theorem IsHadamardDifferenceSet.image_add_right {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {u : ℕ} {D : Finset G} (hD : IsHadamardDifferenceSet u D) (x : G) :
    IsHadamardDifferenceSet u (D.image (· + x)) := ⟨hD.1, hD.2.image_add_right x⟩
/-- Reindexing along `e : Fin t' ≃ Fin t` preserves multiplicative DFs (includes `Perm`). -/
theorem isMulDifferenceFamily_comp_equiv_iff {G : Type*} [Group G] [DecidableEq G] {t t' : ℕ}
    (e : Fin t' ≃ Fin t) {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsMulDifferenceFamily (k ∘ e) l (B ∘ e) ↔ IsMulDifferenceFamily k l B := by
  simp only [isMulDifferenceFamily_iff, Function.comp_apply]
  refine ⟨fun ⟨hk, hdiff⟩ ↦ ⟨fun i ↦ by simpa using hk (e.symm i), fun g hg ↦ ?_⟩,
    fun ⟨hk, hdiff⟩ ↦ ⟨fun i ↦ hk (e i), fun g hg ↦ ?_⟩⟩
  · rw [← Equiv.sum_comp e fun i ↦ Finset.mulDiffCount (B i) (B i) g]; exact hdiff g hg
  · rw [Equiv.sum_comp e fun i ↦ Finset.mulDiffCount (B i) (B i) g]; exact hdiff g hg
/-- Reindexing along `e : Fin t' ≃ Fin t` preserves additive DFs (includes `Perm`). -/
theorem isDifferenceFamily_comp_equiv_iff {G : Type*} [AddGroup G] [DecidableEq G] {t t' : ℕ}
    (e : Fin t' ≃ Fin t) {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsDifferenceFamily (k ∘ e) l (B ∘ e) ↔ IsDifferenceFamily k l B := by
  simpa only [Function.comp_def, isMulDifferenceFamily_map_ofAdd_iff] using
    isMulDifferenceFamily_comp_equiv_iff e (k := k) (l := l)
      (B := fun i ↦ (B i).map Multiplicative.ofAdd.toEmbedding)
/-- Reindexing along `e : Fin t' ≃ Fin t` preserves multiplicative PDFs (includes `Perm`). -/
theorem isMulPDF_comp_equiv_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t t' : ℕ}
    (e : Fin t' ≃ Fin t) {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsMulPDF (k ∘ e) l (B ∘ e) ↔ IsMulPDF k l B := by
  simp only [isMulPDF_iff, isMulDifferenceFamily_comp_equiv_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦ ?_
  rw [show ((∀ i, (B (e i)).Nonempty) ↔ ∀ i, (B i).Nonempty) from
      ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩,
    show (Pairwise (fun i j ↦ Disjoint (B (e i)) (B (e j))) ↔
        Pairwise (fun i j ↦ Disjoint (B i) (B j))) from
      ⟨fun h i j hij ↦ by simpa using h (e.symm.injective.ne hij), fun h i j hij ↦
        h (e.injective.ne hij)⟩,
    show Finset.univ.biUnion (B ∘ e) = Finset.univ.biUnion B from by
      ext x; simp only [mem_biUnion, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩]
/-- Reindexing along `e : Fin t' ≃ Fin t` preserves additive PDFs (includes `Perm`). -/
theorem isPDF_comp_equiv_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t t' : ℕ}
    (e : Fin t' ≃ Fin t) {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsPDF (k ∘ e) l (B ∘ e) ↔ IsPDF k l B := by
  simpa only [Function.comp_def, isMulPDF_map_ofAdd_iff] using isMulPDF_comp_equiv_iff e
    (k := k) (l := l) (B := fun i ↦ (B i).map Multiplicative.ofAdd.toEmbedding)
/-- Reindexing along `e : Fin t' ≃ Fin t` preserves multiplicative HPDFs (includes `Perm`). -/
theorem isMulHPDF_comp_equiv_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t t' : ℕ}
    (e : Fin t' ≃ Fin t) {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsMulHPDF (k ∘ e) l (B ∘ e) ↔ IsMulHPDF k l B := by
  simp only [isMulHPDF_iff, isMulPDF_comp_equiv_iff]
/-- Reindexing along `e : Fin t' ≃ Fin t` preserves additive HPDFs (includes `Perm`). -/
theorem isHPDF_comp_equiv_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t t' : ℕ}
    (e : Fin t' ≃ Fin t) {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} :
    IsHPDF (k ∘ e) l (B ∘ e) ↔ IsHPDF k l B := by simp only [isHPDF_iff, isPDF_comp_equiv_iff]
/-- A single-block multiplicative DF is equivalent to a multiplicative difference set. -/
theorem isMulDifferenceFamily_one_iff_isMulDifferenceSet {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {k : Fin 1 → ℕ} {l : ℕ} {B : Fin 1 → Finset G} :
    IsMulDifferenceFamily k l B ↔ (B 0).IsMulDifferenceSet (Fintype.card G) (k 0) l := by
  simp only [isMulDifferenceFamily_iff, Fin.forall_fin_one, Fin.sum_univ_one,
    Finset.isMulDifferenceSet_iff, true_and]
/-- A single-block additive DF is equivalent to an additive difference set. -/
theorem isDifferenceFamily_one_iff_isDifferenceSet {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {k : Fin 1 → ℕ} {l : ℕ} {B : Fin 1 → Finset G} :
    IsDifferenceFamily k l B ↔ (B 0).IsDifferenceSet (Fintype.card G) (k 0) l := by
  simp only [isDifferenceFamily_iff, Fin.forall_fin_one, Fin.sum_univ_one,
    Finset.isDifferenceSet_iff_addDiffCount, true_and]
/-- Block sizes of a multiplicative PDF sum to `Fintype.card G`. -/
theorem IsMulPDF.sum_eq_card {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulPDF k l B) :
    ∑ i, k i = Fintype.card G := by
  rw [show ∑ i, k i = ∑ i, #(B i) from Finset.sum_congr rfl fun i _ ↦ (hB.1.1 i).symm,
    ← Finset.card_biUnion fun i _ j _ hij ↦ hB.2.2.1 hij, hB.2.2.2, Finset.card_univ]
/-- Parameter identity for a multiplicative PDF: `∑ i, k i * (k i - 1) = l * (|G| - 1)`. -/
theorem IsMulPDF.sum_mul_sub_one_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsMulPDF k l B) :
    ∑ i, k i * (k i - 1) = l * (Fintype.card G - 1) := by
  rw [show ∑ i, k i * (k i - 1) = ∑ i, ∑ g ∈ (Finset.univ : Finset G).erase 1,
      Finset.mulDiffCount (B i) (B i) g from Finset.sum_congr rfl fun i _ ↦ by
        rw [← hB.1.1 i, Finset.sum_mulDiffCount_erase_one], Finset.sum_comm,
    Finset.sum_congr rfl fun g hg ↦ hB.1.2 g (Finset.mem_erase.mp hg).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ, smul_eq_mul, Nat.mul_comm]
/-- Block sizes of an additive PDF sum to `Fintype.card G`. -/
theorem IsPDF.sum_eq_card {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsPDF k l B) :
    ∑ i, k i = Fintype.card G := by simpa only [Fintype.card_congr Multiplicative.ofAdd] using
  (isMulPDF_map_ofAdd_iff.mpr hB).sum_eq_card
/-- Parameter identity for an additive PDF: `∑ i, k i * (k i - 1) = l * (|G| - 1)`. -/
theorem IsPDF.sum_mul_sub_one_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {t : ℕ}
    {k : Fin t → ℕ} {l : ℕ} {B : Fin t → Finset G} (hB : IsPDF k l B) :
    ∑ i, k i * (k i - 1) = l * (Fintype.card G - 1) := by
  simpa only [Fintype.card_congr Multiplicative.ofAdd] using
    (isMulPDF_map_ofAdd_iff.mpr hB).sum_mul_sub_one_eq
/-- For `IsMulPDFOfSizes K l P`, `K.sum = Fintype.card G`. -/
theorem IsMulPDFOfSizes.sum_eq_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulPDFOfSizes K l P) : K.sum = Fintype.card G := by
  rw [← hP.1]; change ∑ B ∈ P.parts, #B = Fintype.card G; simpa using P.sum_card_parts
/-- For `IsMulPDFOfSizes K l P`, `(K.map fun x ↦ x * (x - 1)).sum = l * (|G| - 1)`. -/
theorem IsMulPDFOfSizes.sum_mul_sub_one_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulPDFOfSizes K l P) :
    (K.map fun x ↦ x * (x - 1)).sum = l * (Fintype.card G - 1) := by
  obtain ⟨t, k, B, hk, hB⟩ := hP.exists_isMulPDF
  rw [← hk, coe_list_ofFn_eq_map_univ, Multiset.map_map]; exact hB.sum_mul_sub_one_eq
/-- For `IsPDFOfSizes K l P`, `K.sum = Fintype.card G`. -/
theorem IsPDFOfSizes.sum_eq_card {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsPDFOfSizes K l P) : K.sum = Fintype.card G := by
  simpa only [Fintype.card_congr Multiplicative.ofAdd] using
    (isMulPDFOfSizes_map_ofAdd_iff.mpr hP).sum_eq_card
/-- For `IsPDFOfSizes K l P`, `(K.map fun x ↦ x * (x - 1)).sum = l * (|G| - 1)`. -/
theorem IsPDFOfSizes.sum_mul_sub_one_eq {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsPDFOfSizes K l P) : (K.map fun x ↦ x * (x - 1)).sum = l * (Fintype.card G - 1) := by
  simpa only [Fintype.card_congr Multiplicative.ofAdd] using
    (isMulPDFOfSizes_map_ofAdd_iff.mpr hP).sum_mul_sub_one_eq
/-- For `IsMulPDFOfSizes K l P`, `#P.parts = Multiset.card K`. -/
lemma IsMulPDFOfSizes.card_parts_eq_card_sizes {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulPDFOfSizes K l P) : #P.parts = Multiset.card K := by
  rw [← hP.1, Multiset.card_map]; rfl
/-- For `IsPDFOfSizes K l P`, `#P.parts = Multiset.card K`. -/
lemma IsPDFOfSizes.card_parts_eq_card_sizes {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsPDFOfSizes K l P) : #P.parts = Multiset.card K := by
  rw [← hP.1, Multiset.card_map]; rfl

end BridgesAndSymmetries

section ComplementCounting

/-- `Finset.mulDiffCount A univ g = #A` for any `A` and `g`. -/
theorem mulDiffCount_univ_right {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset G) (g : G) : Finset.mulDiffCount A Finset.univ g = #A := by
  rw [Finset.mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
    ?_ (fun a ha ↦ ⟨(a, g⁻¹ * a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_univ _⟩, by simp⟩, rfl⟩)
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂); rw [mem_filter] at hp₁ hp₂
  exact Prod.ext rfl (inv_injective (mul_left_cancel (hp₁.2.trans hp₂.2.symm)))
/-- `Finset.mulDiffCount univ B g = #B` for any `B` and `g`. -/
theorem mulDiffCount_univ_left {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : Finset.mulDiffCount Finset.univ B g = #B := by
  rw [Finset.mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2)
    ?_ (fun b hb ↦ ⟨(g * b, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, hb⟩, by simp⟩, rfl⟩)
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : b₁ = b₂); rw [mem_filter] at hp₁ hp₂
  exact Prod.ext (mul_right_cancel (hp₁.2.trans hp₂.2.symm)) rfl
private lemma mulDiffCount_univ_univ {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    Finset.mulDiffCount (Finset.univ : Finset G) Finset.univ g = Fintype.card G := by
  rw [mulDiffCount_univ_right, card_univ]

private lemma mulDiffCount_union_right {G : Type*} [Group G] [DecidableEq G]
    {A B₁ B₂ : Finset G} (hdisj : Disjoint B₁ B₂) (g : G) :
    Finset.mulDiffCount A (B₁ ∪ B₂) g =
      Finset.mulDiffCount A B₁ g + Finset.mulDiffCount A B₂ g := by
  simp only [Finset.mulDiffCount_def]
  rw [show (A ×ˢ (B₁ ∪ B₂)).filter (fun p ↦ p.1 * p.2⁻¹ = g) = (A ×ˢ B₁).filter
      (fun p ↦ p.1 * p.2⁻¹ = g) ∪ (A ×ˢ B₂).filter (fun p ↦ p.1 * p.2⁻¹ = g) from by
    ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_union]; tauto]
  refine card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ ?_)
  exact Finset.disjoint_left.mp hdisj
    (mem_product.mp (mem_filter.mp h₁).1).2 (mem_product.mp (mem_filter.mp h₂).1).2

private lemma mulDiffCount_union_left {G : Type*} [Group G] [DecidableEq G]
    {A₁ A₂ B : Finset G} (hdisj : Disjoint A₁ A₂) (g : G) :
    Finset.mulDiffCount (A₁ ∪ A₂) B g =
      Finset.mulDiffCount A₁ B g + Finset.mulDiffCount A₂ B g := by
  simp only [Finset.mulDiffCount_def]
  rw [show ((A₁ ∪ A₂) ×ˢ B).filter (fun p ↦ p.1 * p.2⁻¹ = g) = (A₁ ×ˢ B).filter
      (fun p ↦ p.1 * p.2⁻¹ = g) ∪ (A₂ ×ˢ B).filter (fun p ↦ p.1 * p.2⁻¹ = g) from by
    ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_union]; tauto]
  refine card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨a, b⟩ h₁ h₂ ↦ ?_)
  exact Finset.disjoint_left.mp hdisj
    (mem_product.mp (mem_filter.mp h₁).1).1 (mem_product.mp (mem_filter.mp h₂).1).1

/-- Subtraction-free complement difference-count identity:
`mulDiffCount (univ \ B) (univ \ B) g + 2 * #B = Fintype.card G + mulDiffCount B B g`. -/
theorem mulDiffCount_compl_add {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : Finset.mulDiffCount (Finset.univ \ B) (Finset.univ \ B) g + 2 * #B =
      Fintype.card G + Finset.mulDiffCount B B g := by
  have huniv : B ∪ (Finset.univ \ B) = Finset.univ := union_sdiff_of_subset (subset_univ B)
  have hr : Finset.mulDiffCount B B g + Finset.mulDiffCount B (Finset.univ \ B) g = #B := by
    rw [← mulDiffCount_union_right disjoint_sdiff_self_right, huniv, mulDiffCount_univ_right]
  have hl : Finset.mulDiffCount B B g + Finset.mulDiffCount (Finset.univ \ B) B g = #B := by
    rw [← mulDiffCount_union_left disjoint_sdiff_self_right, huniv, mulDiffCount_univ_left]
  have hsplit : Fintype.card G =
      (Finset.mulDiffCount B B g + Finset.mulDiffCount B (Finset.univ \ B) g) +
        (Finset.mulDiffCount (Finset.univ \ B) B g +
          Finset.mulDiffCount (Finset.univ \ B) (Finset.univ \ B) g) := by
    rw [← mulDiffCount_univ_univ g]; conv_lhs => rw [← huniv]
    rw [mulDiffCount_union_left disjoint_sdiff_self_right,
      mulDiffCount_union_right disjoint_sdiff_self_right,
      mulDiffCount_union_right disjoint_sdiff_self_right]
  omega

/-- Lower bound `2 * #B ≤ Fintype.card G + Finset.mulDiffCount B B g`. -/
theorem two_mul_card_le_card_add_mulDiffCount {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : 2 * #B ≤ Fintype.card G + Finset.mulDiffCount B B g := by
  have := mulDiffCount_compl_add B g; omega
/-- Complement difference multiplicity formula in `ℕ`. -/
theorem mulDiffCount_compl {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : Finset.mulDiffCount (Finset.univ \ B) (Finset.univ \ B) g =
      Fintype.card G + Finset.mulDiffCount B B g - 2 * #B := by
  have := mulDiffCount_compl_add B g; omega
/-- Complement difference multiplicity formula in `ℤ`. -/
theorem mulDiffCount_compl_int {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : (Finset.mulDiffCount (Finset.univ \ B) (Finset.univ \ B) g : ℤ) =
      (Fintype.card G : ℤ) - 2 * (#B : ℤ) + Finset.mulDiffCount B B g := by
  have := mulDiffCount_compl_add B g; omega
/-- Multiset form of the complement difference multiplicity identity for `g ≠ 1`. -/
theorem count_mulDiffMultiset_compl {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (B : Finset G) {g : G} (hg : g ≠ 1) : (mulDiffMultiset (Finset.univ \ B)).count g =
      Fintype.card G + (mulDiffMultiset B).count g - 2 * #B := by
  rw [count_mulDiffMultiset_of_ne_one _ hg, count_mulDiffMultiset_of_ne_one _ hg]
  exact mulDiffCount_compl B g
/-- Additive version of `mulDiffCount_compl_add`. -/
theorem addDiffCount_compl_add {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : Finset.addDiffCount (Finset.univ \ B) (Finset.univ \ B) g + 2 * #B =
      Fintype.card G + Finset.addDiffCount B B g := by
  have h := mulDiffCount_compl_add (B.map Multiplicative.ofAdd.toEmbedding) (Multiplicative.ofAdd g)
  rwa [sdiff_univ_map_ofAdd, Finset.mulDiffCount_map_ofAdd, Finset.mulDiffCount_map_ofAdd,
    Finset.card_map, Fintype.card_congr Multiplicative.ofAdd.symm] at h
/-- Additive version of `two_mul_card_le_card_add_mulDiffCount`. -/
theorem two_mul_card_le_card_add_addDiffCount {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : 2 * #B ≤ Fintype.card G + Finset.addDiffCount B B g := by
  have := addDiffCount_compl_add B g; omega
/-- Additive version of `mulDiffCount_compl`. -/
theorem addDiffCount_compl {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : Finset.addDiffCount (Finset.univ \ B) (Finset.univ \ B) g =
      Fintype.card G + Finset.addDiffCount B B g - 2 * #B := by
  have := addDiffCount_compl_add B g; omega
/-- Additive version of `mulDiffCount_compl_int`. -/
theorem addDiffCount_compl_int {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (g : G) : (Finset.addDiffCount (Finset.univ \ B) (Finset.univ \ B) g : ℤ) =
      (Fintype.card G : ℤ) - 2 * (#B : ℤ) + Finset.addDiffCount B B g := by
  have := addDiffCount_compl_add B g; omega
/-- Additive multiset form of the complement difference multiplicity identity for `g ≠ 0`. -/
theorem count_addDiffMultiset_compl {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) {g : G} (hg : g ≠ 0) : (addDiffMultiset (Finset.univ \ B)).count g =
      Fintype.card G + (addDiffMultiset B).count g - 2 * #B := by
  rw [count_addDiffMultiset_of_ne_zero _ hg, count_addDiffMultiset_of_ne_zero _ hg]
  exact addDiffCount_compl B g

/-- Complement-block HPDF criterion (multiplicative). -/
theorem isMulHPDF_snoc_sdiff_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m l : ℕ}
    {B₀ : Fin m → Finset G} {k₀ : Fin m → ℕ}
    (hcardG : Fintype.card G = 2 * l) (hk₀ : ∀ i, #(B₀ i) = k₀ i)
    (hne₀ : ∀ i, (B₀ i).Nonempty) (hdisj₀ : Pairwise (fun i j ↦ Disjoint (B₀ i) (B₀ j)))
    (hu_lt : (∑ i, k₀ i) < 2 * l) (hl_le : l ≤ 2 * ∑ i, k₀ i) :
    IsMulHPDF (Fin.snoc k₀ (2 * l - ∑ i, k₀ i)) l
        (Fin.snoc B₀ (Finset.univ \ Finset.univ.biUnion B₀)) ↔
      ∀ g : G, g ≠ 1 → (∑ i, Finset.mulDiffCount (B₀ i) (B₀ i) g) +
          Finset.mulDiffCount (Finset.univ.biUnion B₀) (Finset.univ.biUnion B₀) g =
          2 * (∑ i, k₀ i) - l := by
  let B : Fin (m + 1) → Finset G := Fin.snoc B₀ (Finset.univ \ Finset.univ.biUnion B₀)
  let k : Fin (m + 1) → ℕ := Fin.snoc k₀ (2 * l - ∑ i, k₀ i)
  have hUcard : #(Finset.univ.biUnion B₀) = ∑ i, k₀ i := by
    rw [Finset.card_biUnion fun i _ j _ hij ↦ hdisj₀ hij]
    exact Finset.sum_congr rfl fun i _ ↦ hk₀ i
  have hCcard : #(Finset.univ \ Finset.univ.biUnion B₀) = 2 * l - ∑ i, k₀ i := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcardG, hUcard]
  have hsizes : ∀ i, #(B i) = k i := Fin.lastCases
    (by simpa [B, k] using hCcard) (fun i ↦ by simpa [B, k] using hk₀ i)
  have hnonempty : ∀ i, (B i).Nonempty := Fin.lastCases
    (by simpa [B] using (Finset.card_pos.mp (by rw [hCcard]; omega)))
    (fun i ↦ by simpa [B] using hne₀ i)
  have hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := fun i j hij ↦ by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact absurd rfl hij
    · simpa [B] using disjoint_sdiff_self_left.mono_right (subset_biUnion_of_mem _ (mem_univ _))
    · simpa [B] using disjoint_sdiff_self_right.mono_left (subset_biUnion_of_mem _ (mem_univ _))
    · simp only [B, Fin.snoc_castSucc]; exact hdisj₀ fun h ↦ hij (congrArg Fin.castSucc h)
  have hcov : Finset.univ.biUnion B = Finset.univ := by
    ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true]
    by_cases hx : x ∈ Finset.univ.biUnion B₀
    · rcases mem_biUnion.mp hx with ⟨i, -, hi⟩; exact ⟨i.castSucc, by simpa [B] using hi⟩
    · exact ⟨Fin.last m, by simpa [B] using hx⟩
  change IsMulHPDF k l B ↔ _
  simp only [isMulHPDF_iff, isMulPDF_iff, isMulDifferenceFamily_iff, hcardG, hsizes, hnonempty,
    hdisj, hcov, forall_const, true_and, and_true]
  refine forall₂_congr fun g _ ↦ ?_
  rw [Fin.sum_univ_castSucc]; simp only [B, Fin.snoc_castSucc, Fin.snoc_last]
  have hcompl := mulDiffCount_compl_add (Finset.univ.biUnion B₀) g
  rw [hcardG, hUcard] at hcompl; omega
/-- Complement-block HPDF criterion (additive). -/
theorem isHPDF_snoc_sdiff_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {m l : ℕ}
    {B₀ : Fin m → Finset G} {k₀ : Fin m → ℕ}
    (hcardG : Fintype.card G = 2 * l) (hk₀ : ∀ i, #(B₀ i) = k₀ i)
    (hne₀ : ∀ i, (B₀ i).Nonempty) (hdisj₀ : Pairwise (fun i j ↦ Disjoint (B₀ i) (B₀ j)))
    (hu_lt : (∑ i, k₀ i) < 2 * l) (hl_le : l ≤ 2 * ∑ i, k₀ i) :
    IsHPDF (Fin.snoc k₀ (2 * l - ∑ i, k₀ i)) l
        (Fin.snoc B₀ (Finset.univ \ Finset.univ.biUnion B₀)) ↔
      ∀ g : G, g ≠ 0 → (∑ i, Finset.addDiffCount (B₀ i) (B₀ i) g) +
          Finset.addDiffCount (Finset.univ.biUnion B₀) (Finset.univ.biUnion B₀) g =
          2 * (∑ i, k₀ i) - l := by
  let e : G ↪ Multiplicative G := Multiplicative.ofAdd.toEmbedding
  let B : Fin (m + 1) → Finset G := Fin.snoc B₀ (Finset.univ \ Finset.univ.biUnion B₀)
  have hcardM : Fintype.card (Multiplicative G) = 2 * l :=
    (Fintype.card_congr Multiplicative.ofAdd).symm.trans hcardG
  have hUmap : (Finset.univ.biUnion B₀).map e = Finset.univ.biUnion (fun i ↦ (B₀ i).map e) := by
    ext x; simp only [mem_map, mem_biUnion, mem_univ, true_and]
    exact ⟨fun ⟨a, ⟨i, ha⟩, hax⟩ ↦ ⟨i, a, ha, hax⟩, fun ⟨i, a, ha, hax⟩ ↦ ⟨a, ⟨i, ha⟩, hax⟩⟩
  have hsnoc : (fun i ↦ (B i).map e) = Fin.snoc (fun i ↦ (B₀ i).map e)
      (Finset.univ \ Finset.univ.biUnion (fun i ↦ (B₀ i).map e)) := by
    funext i; induction i using Fin.lastCases
    · simp only [B, Fin.snoc_last]; rw [← hUmap, ← sdiff_univ_map_ofAdd]
    · simp only [B, Fin.snoc_castSucc]
  change IsHPDF _ l B ↔ _; rw [← isMulHPDF_map_ofAdd_iff, hsnoc,
    isMulHPDF_snoc_sdiff_iff hcardM (fun i ↦ by simpa using hk₀ i)
      (fun i ↦ (hne₀ i).map) ((pairwise_disjoint_map_iff e B₀).mpr hdisj₀) hu_lt hl_le]
  refine ⟨fun h g hg ↦ ?_, fun h g hg ↦ ?_⟩
  · have h1 := h (Multiplicative.ofAdd g) (by simpa using hg)
    rwa [← hUmap, Finset.mulDiffCount_map_ofAdd,
      Finset.sum_congr rfl fun i _ ↦ Finset.mulDiffCount_map_ofAdd (B₀ i) (B₀ i) g] at h1
  · have hga : Multiplicative.ofAdd (Multiplicative.toAdd g) = g := rfl
    rw [← hga, ← hUmap]; dsimp only [e]; simp_rw [Finset.mulDiffCount_map_ofAdd]
    exact h (Multiplicative.toAdd g) (by simpa using hg)

end ComplementCounting

section ComplementaryDSAndElementaryHPDF

/-- In a nontrivial multiplicative group, a `(v, k, l)`-DS satisfies `2 * k ≤ v + l`. -/
theorem two_mul_le_add_of_isMulDifferenceSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Nontrivial G] {v k l : ℕ} {D : Finset G} (hD : D.IsMulDifferenceSet v k l) :
    2 * k ≤ v + l := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := two_mul_card_le_card_add_mulDiffCount D g
  rwa [hD.card_group, hD.card, hD.mulDiffCount_eq hg] at h
/-- In a nontrivial additive group, a `(v, k, l)`-DS satisfies `2 * k ≤ v + l`. -/
theorem two_mul_le_add_of_isDifferenceSet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l) :
    2 * k ≤ v + l := by
  have : Nontrivial (Multiplicative G) := Multiplicative.ofAdd.nontrivial
  exact two_mul_le_add_of_isMulDifferenceSet (Finset.isMulDifferenceSet_map_ofAdd_iff.mpr hD)

/-- The complement of a `(v, k, l)`-multiplicative DS is a `(v, v - k, v + l - 2 * k)`-DS. -/
theorem isMulDifferenceSet_sdiff_univ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : D.IsMulDifferenceSet v k l) :
    (Finset.univ \ D).IsMulDifferenceSet v (v - k) (v + l - 2 * k) := by
  refine ⟨hD.card_group, ?_, fun g hg ↦ ?_⟩
  · rw [card_sdiff_of_subset (subset_univ D), card_univ, hD.card_group, hD.card]
  · rw [mulDiffCount_compl D g, hD.card_group, hD.card, hD.mulDiffCount_eq hg]
/-- The complement of a `(v, k, l)`-additive DS is a `(v, v - k, v + l - 2 * k)`-DS. -/
theorem isDifferenceSet_sdiff_univ {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l) :
    (Finset.univ \ D).IsDifferenceSet v (v - k) (v + l - 2 * k) := by
  have hM := isMulDifferenceSet_sdiff_univ (Finset.isMulDifferenceSet_map_ofAdd_iff.mpr hD)
  rwa [sdiff_univ_map_ofAdd, Finset.isMulDifferenceSet_map_ofAdd_iff] at hM

private lemma pair_sdiff_map_ofAdd {G : Type*} [Fintype G] [DecidableEq G]
    (D : Finset G) : ![D.map Multiplicative.ofAdd.toEmbedding,
      Finset.univ \ D.map Multiplicative.ofAdd.toEmbedding] =
      fun i ↦ (![D, Finset.univ \ D] i).map Multiplicative.ofAdd.toEmbedding := by
  ext i x; fin_cases i <;> simp [sdiff_univ_map_ofAdd]

/-- A nontrivial multiplicative DS `D` (`0 < k < v`) and its complement form a PDF. -/
theorem isMulPDF_pair_sdiff_univ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : D.IsMulDifferenceSet v k l)
    (hk0 : 0 < k) (hkv : k < v) :
    IsMulPDF ![k, v - k] (v + 2 * l - 2 * k) ![D, Finset.univ \ D] := by
  have hv2 : 1 < Fintype.card G := by rw [hD.card_group]; omega
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hv2
  have hle : 2 * k ≤ v + l := two_mul_le_add_of_isMulDifferenceSet hD
  have hC := isMulDifferenceSet_sdiff_univ hD
  refine ⟨⟨fun i ↦ by fin_cases i <;> [exact hD.card; exact hC.card], fun g hg ↦ ?_⟩,
    fun i ↦ by fin_cases i <;> dsimp <;> rw [← Finset.card_pos] <;>
      [rw [hD.card]; rw [hC.card]] <;> omega,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact disjoint_sdiff_self_right |
        exact disjoint_sdiff_self_left, ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hD.mulDiffCount_eq hg, hC.mulDiffCount_eq hg]; omega
  · ext x; simp only [mem_biUnion, mem_univ, true_and, iff_true, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_sdiff]; exact em (x ∈ D)
/-- A nontrivial additive DS `D` (`0 < k < v`) and its complement form a PDF. -/
theorem isPDF_pair_sdiff_univ {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k l : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k l) (hk0 : 0 < k) (hkv : k < v) :
    IsPDF ![k, v - k] (v + 2 * l - 2 * k) ![D, Finset.univ \ D] := by
  have hM := isMulPDF_pair_sdiff_univ (Finset.isMulDifferenceSet_map_ofAdd_iff.mpr hD) hk0 hkv
  rwa [pair_sdiff_map_ofAdd, isMulPDF_map_ofAdd_iff] at hM

/-- Multiplicative Hadamard DS `D` and its complement form an HPDF `![D, univ \ D]`. -/
theorem isMulHPDF_pair_sdiff_univ_of_isMulHadamardDifferenceSet
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {u : ℕ} {D : Finset G}
    (hD : IsMulHadamardDifferenceSet u D) :
    IsMulHPDF ![2 * u ^ 2 - u, 2 * u ^ 2 + u] (2 * u ^ 2) ![D, Finset.univ \ D] := by
  rcases hD with ⟨hu, hDS⟩; have hu2 : u ≤ u ^ 2 := by nlinarith
  have hpdf := isMulPDF_pair_sdiff_univ hDS (by omega) (by omega)
  rw [show ![2 * u ^ 2 - u, 4 * u ^ 2 - (2 * u ^ 2 - u)] = ![2 * u ^ 2 - u, 2 * u ^ 2 + u] by
    rw [show 4 * u ^ 2 - (2 * u ^ 2 - u) = 2 * u ^ 2 + u by omega],
    show 4 * u ^ 2 + 2 * (u ^ 2 - u) - 2 * (2 * u ^ 2 - u) = 2 * u ^ 2 by omega] at hpdf
  exact ⟨hpdf, by rw [hDS.card_group]; ring⟩
/-- Multiplicative Hadamard DS `D` and its complement form an HPDF `![univ \ D, D]`. -/
theorem isMulHPDF_sdiff_univ_pair_of_isMulHadamardDifferenceSet
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {u : ℕ} {D : Finset G}
    (hD : IsMulHadamardDifferenceSet u D) :
    IsMulHPDF ![2 * u ^ 2 + u, 2 * u ^ 2 - u] (2 * u ^ 2) ![Finset.univ \ D, D] := by
  have hperm := (isMulHPDF_comp_equiv_iff (Equiv.swap (0 : Fin 2) 1)).mpr
    (isMulHPDF_pair_sdiff_univ_of_isMulHadamardDifferenceSet hD)
  rwa [show ![2 * u ^ 2 - u, 2 * u ^ 2 + u] ∘ (Equiv.swap (0 : Fin 2) 1) =
    ![2 * u ^ 2 + u, 2 * u ^ 2 - u] by ext i; fin_cases i <;> rfl,
    show (![D, Finset.univ \ D] : Fin 2 → Finset G) ∘ (Equiv.swap (0 : Fin 2) 1) =
    ![Finset.univ \ D, D] by ext i; fin_cases i <;> rfl] at hperm
/-- Additive Hadamard DS `D` and its complement form an HPDF `![D, univ \ D]`. -/
theorem isHPDF_pair_sdiff_univ_of_isHadamardDifferenceSet
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {u : ℕ} {D : Finset G}
    (hD : IsHadamardDifferenceSet u D) :
    IsHPDF ![2 * u ^ 2 - u, 2 * u ^ 2 + u] (2 * u ^ 2) ![D, Finset.univ \ D] := by
  have hM := isMulHPDF_pair_sdiff_univ_of_isMulHadamardDifferenceSet
    (isMulHadamardDifferenceSet_map_ofAdd_iff.mpr hD)
  rwa [pair_sdiff_map_ofAdd, isMulHPDF_map_ofAdd_iff] at hM
/-- Additive Hadamard DS `D` and its complement form an HPDF `![univ \ D, D]`. -/
theorem isHPDF_sdiff_univ_pair_of_isHadamardDifferenceSet
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {u : ℕ} {D : Finset G}
    (hD : IsHadamardDifferenceSet u D) :
    IsHPDF ![2 * u ^ 2 + u, 2 * u ^ 2 - u] (2 * u ^ 2) ![Finset.univ \ D, D] := by
  have hperm := (isHPDF_comp_equiv_iff (Equiv.swap (0 : Fin 2) 1)).mpr
    (isHPDF_pair_sdiff_univ_of_isHadamardDifferenceSet hD)
  rwa [show ![2 * u ^ 2 - u, 2 * u ^ 2 + u] ∘ (Equiv.swap (0 : Fin 2) 1) =
    ![2 * u ^ 2 + u, 2 * u ^ 2 - u] by ext i; fin_cases i <;> rfl,
    show (![D, Finset.univ \ D] : Fin 2 → Finset G) ∘ (Equiv.swap (0 : Fin 2) 1) =
    ![Finset.univ \ D, D] by ext i; fin_cases i <;> rfl] at hperm

end ComplementaryDSAndElementaryHPDF

section EvenOrderSquarenessAndTwoBlocks

/-- Even-order Bruck–Ryser–Chowla squareness for difference sets in finite multiplicative
groups: if `D` is a `(v, k, μ)`-DS and `Even v`, then `μ ≤ k` and `IsSquare (k - μ)`. -/
theorem isSquare_sub_of_isMulDifferenceSet_of_even
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {v k μ : ℕ} {D : Finset G} (hD : D.IsMulDifferenceSet v k μ) (hv : Even v) :
    μ ≤ k ∧ IsSquare (k - μ) := by
  classical
  have hvpos : 0 < v := hD.card_group ▸ Fintype.card_pos
  rcases hv with ⟨m, hvm⟩; have hm_pos : 1 ≤ m := by omega
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hD.card_group]; omega)
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hμ_le : μ ≤ k := by
    have hcard : Finset.mulDiffCount D D g₀ ≤ #D := by
      rw [Finset.mulDiffCount_def]
      refine Finset.card_le_card_of_injOn (fun p ↦ p.1)
        (fun p hp ↦ (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
      rw [mem_coe, mem_filter] at hp₁ hp₂
      have hp1 : p₂.1 * p₁.2⁻¹ = g₀ := by simpa [h] using hp₁.2
      exact Prod.ext h (inv_injective (mul_left_cancel (hp1.trans hp₂.2.symm)))
    rwa [hD.mulDiffCount_eq hg₀, hD.card] at hcard
  refine ⟨hμ_le, ?_⟩; by_cases hkm : k = μ
  · subst hkm; simp
  have hn_pos : 0 < k - μ := by omega
  have hk_pos : 0 < k := by omega
  let n : ℕ := k - μ
  let M : Matrix G G ℚ := Matrix.of fun x y ↦ if x * y⁻¹ ∈ D then 1 else 0
  have hMMT : M * M.transpose = (n : ℚ) • (1 : Matrix G G ℚ) +
      (μ : ℚ) • Matrix.of (fun _ _ ↦ (1 : ℚ)) := by
    ext x z; rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, smul_eq_mul, mul_one]
    have hsum : (∑ y : G, M x y * M.transpose y z) =
        ((#((Finset.univ : Finset G).filter fun y ↦ x * y⁻¹ ∈ D ∧ z * y⁻¹ ∈ D) : ℕ) : ℚ) := by
      rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [M, Matrix.transpose_apply, Matrix.of_apply]; split_ifs <;> simp_all
    have hbij : #((Finset.univ : Finset G).filter fun y ↦ x * y⁻¹ ∈ D ∧ z * y⁻¹ ∈ D) =
        Finset.mulDiffCount D D (x * z⁻¹) := by
      rw [Finset.mulDiffCount_def]
      refine Finset.card_bij (fun y _ ↦ (x * y⁻¹, z * y⁻¹)) (fun y hy ↦ mem_filter.mpr
          ⟨mem_product.mpr ⟨(mem_filter.mp hy).2.1, (mem_filter.mp hy).2.2⟩, by simp⟩)
        (fun _ _ _ _ heq ↦ by injection heq with h1 _; exact inv_injective (mul_left_cancel h1)) ?_
      rintro ⟨a, b⟩ hp; rw [mem_filter, mem_product] at hp
      have hzx : z * x⁻¹ = b * a⁻¹ := by simpa [mul_inv_rev] using (congrArg (·⁻¹) hp.2).symm
      have hcalc : z * (a⁻¹ * x)⁻¹ = b := by
        rw [mul_inv_rev, inv_inv, ← mul_assoc, hzx, mul_assoc, inv_mul_cancel, mul_one]
      refine ⟨a⁻¹ * x, mem_filter.mpr ⟨mem_univ _, ?_, hcalc ▸ hp.1.2⟩, Prod.ext (by simp) hcalc⟩
      simpa [mul_assoc] using hp.1.1
    rw [hsum, hbij]; by_cases hxz : x = z
    · subst hxz; rw [mul_inv_cancel, Finset.mulDiffCount_self_one, hD.card,
        Matrix.one_apply_eq, mul_one]; dsimp [n]; norm_cast; omega
    · rw [hD.mulDiffCount_eq fun h ↦ hxz (mul_inv_eq_one.mp h), Matrix.one_apply_ne hxz,
        mul_zero, zero_add]
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hfactor : (n : ℚ) • (1 : Matrix G G ℚ) + (μ : ℚ) • Matrix.of (fun _ _ ↦ (1 : ℚ)) =
      (n : ℚ) • (1 + Matrix.replicateCol Unit (fun _ : G ↦ (μ : ℚ) / n) *
        Matrix.replicateRow Unit (fun _ : G ↦ (1 : ℚ))) := by
    ext x z; simp [Matrix.mul_apply, mul_add, mul_div_cancel₀ _ hn_ne]
  have hdet_eq : (M * M.transpose).det = (n : ℚ) ^ (v - 1) * (k : ℚ) ^ 2 := by
    rw [hMMT, hfactor, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow,
      hD.card_group]
    have hdot : (fun _ : G ↦ (1 : ℚ)) ⬝ᵥ (fun _ : G ↦ (μ : ℚ) / n) =
        (v : ℚ) * ((μ : ℚ) / n) := by simp [dotProduct, hD.card_group]
    rw [hdot, show (n : ℚ) ^ v = (n : ℚ) ^ (v - 1) * (n : ℚ) by
      rw [← pow_succ, Nat.sub_add_cancel hvpos], mul_assoc]; congr 1
    have hid : k * (k - 1) = μ * (v - 1) := hD.mul_sub_one_eq
    have hnat : n + v * μ = k * k := by
      have h1 : n + μ = k := Nat.sub_add_cancel hμ_le
      have h2 : v * μ = μ + μ * (v - 1) := by cases v <;> [omega; (simp; ring)]
      have h3 : k * k = k + k * (k - 1) := by cases k <;> [omega; (simp; ring)]
      omega
    have hrat : ((n + v * μ : ℕ) : ℚ) = ((k * k : ℕ) : ℚ) := congrArg Nat.cast hnat
    push_cast at hrat
    calc (n : ℚ) * (1 + (v : ℚ) * ((μ : ℚ) / n)) = (n : ℚ) + (v : ℚ) * (μ : ℚ) := by
          field_simp [hn_ne]
      _ = (k : ℚ) ^ 2 := by linarith [sq (k : ℚ)]
  have hdet2 : M.det ^ 2 = (n : ℚ) ^ (v - 1) * (k : ℚ) ^ 2 := by
    rw [sq]; nth_rw 2 [← Matrix.det_transpose M]; rw [← Matrix.det_mul, hdet_eq]
  rw [show (n : ℚ) ^ (v - 1) = ((n : ℚ) ^ (m - 1)) ^ 2 * (n : ℚ) by
    rw [show v - 1 = (m - 1) * 2 + 1 by omega, pow_succ, pow_mul]] at hdet2
  have hden : (n : ℚ) ^ (m - 1) * (k : ℚ) ≠ 0 := mul_ne_zero (pow_ne_zero _ hn_ne) hk_ne
  exact Rat.isSquare_natCast_iff.mp ⟨M.det / ((n : ℚ) ^ (m - 1) * (k : ℚ)), by
    field_simp [hden]; linear_combination -hdet2⟩

/-- Even-order Bruck–Ryser–Chowla squareness for additive difference sets. -/
theorem isSquare_sub_of_isDifferenceSet_of_even
    {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {v k μ : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k μ) (hv : Even v) :
    μ ≤ k ∧ IsSquare (k - μ) :=
  isSquare_sub_of_isMulDifferenceSet_of_even (Finset.isMulDifferenceSet_map_ofAdd_iff.mpr hD) hv

/-- Two-block PDF characterization (multiplicative). -/
theorem two_block_isMulPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 2 → ℕ} {l v : ℕ} {B : Fin 2 → Finset G}
    (hB : IsMulPDF k l B) (hv : Fintype.card G = v) :
    B 1 = Finset.univ \ B 0 ∧ v ≤ 2 * k 0 + l ∧ Even (2 * k 0 + l - v) ∧
      (B 0).IsMulDifferenceSet v (k 0) ((2 * k 0 + l - v) / 2) ∧
      (B 1).IsMulDifferenceSet v (k 1) ((2 * k 1 + l - v) / 2) := by
  have h1_eq : B 1 = Finset.univ \ B 0 := by
    ext x; simp only [mem_sdiff, mem_univ, true_and]
    refine ⟨fun hx1 hx0 ↦ Finset.disjoint_left.mp (hB.2.2.1 (by decide : (0 : Fin 2) ≠ 1)) hx0 hx1,
      fun hx0 ↦ ?_⟩
    have hx : x ∈ Finset.univ.biUnion B := by rw [hB.2.2.2]; exact mem_univ x
    rcases mem_biUnion.mp hx with ⟨i, -, hi⟩; fin_cases i <;> [exact absurd hi hx0; exact hi]
  have hk0_pos : 0 < k 0 := by rw [← hB.1.1 0, Finset.card_pos]; exact hB.2.1 0
  have hk1_pos : 0 < k 1 := by rw [← hB.1.1 1, Finset.card_pos]; exact hB.2.1 1
  have hsum : k 0 + k 1 = v := by
    have hs := hB.sum_eq_card; simp only [Fin.sum_univ_two] at hs; omega
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiff_id : ∀ g : G, g ≠ 1 → 2 * Finset.mulDiffCount (B 0) (B 0) g + v = 2 * k 0 + l := by
    intro g hg; have hpdf := hB.1.2 g hg; simp only [Fin.sum_univ_two] at hpdf
    have hcompl := mulDiffCount_compl_add (B 0) g; rw [← h1_eq, hv, hB.1.1 0] at hcompl; omega
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G); have hg₀_id := hdiff_id g₀ hg₀
  have hDS0 : (B 0).IsMulDifferenceSet v (k 0) ((2 * k 0 + l - v) / 2) :=
    ⟨hv, hB.1.1 0, fun g hg ↦ by have := hdiff_id g hg; omega⟩
  have hDS1 : (B 1).IsMulDifferenceSet v (k 1) ((2 * k 1 + l - v) / 2) := by
    have hC := isMulDifferenceSet_sdiff_univ hDS0
    rw [← h1_eq, show v - k 0 = k 1 by omega,
      show v + (2 * k 0 + l - v) / 2 - 2 * k 0 = (2 * k 1 + l - v) / 2 by omega] at hC; exact hC
  exact ⟨h1_eq, by omega, ⟨Finset.mulDiffCount (B 0) (B 0) g₀, by omega⟩, hDS0, hDS1⟩

/-- Two-block PDF characterization (additive). -/
theorem two_block_isPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 2 → ℕ} {l v : ℕ} {B : Fin 2 → Finset G} (hB : IsPDF k l B) (hv : Fintype.card G = v) :
    B 1 = Finset.univ \ B 0 ∧ v ≤ 2 * k 0 + l ∧ Even (2 * k 0 + l - v) ∧
      (B 0).IsDifferenceSet v (k 0) ((2 * k 0 + l - v) / 2) ∧
      (B 1).IsDifferenceSet v (k 1) ((2 * k 1 + l - v) / 2) := by
  obtain ⟨h1_eq, hv_le, heven, hDS0, hDS1⟩ := two_block_isMulPDF (isMulPDF_map_ofAdd_iff.mpr hB)
    ((Fintype.card_congr Multiplicative.ofAdd).symm.trans hv)
  have h1_add : B 1 = Finset.univ \ B 0 := by
    ext x; have hx := Finset.ext_iff.mp h1_eq (Multiplicative.ofAdd x)
    simpa [mem_map, mem_sdiff] using hx
  exact ⟨h1_add, hv_le, heven, Finset.isMulDifferenceSet_map_ofAdd_iff.mp hDS0,
    Finset.isMulDifferenceSet_map_ofAdd_iff.mp hDS1⟩

private lemma two_block_isMulHPDF_ordered {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 2 → ℕ} {l : ℕ} {B : Fin 2 → Finset G} (hB : IsMulHPDF k l B) (hk : k 0 ≤ k 1) :
    ∃ u : ℕ, IsMulHadamardDifferenceSet u (B 0) ∧
      Fintype.card G = 4 * u ^ 2 ∧ l = 2 * u ^ 2 ∧ B 1 = Finset.univ \ B 0 := by
  rcases two_block_isMulPDF hB.1 rfl with ⟨h1_eq, hv_le, ⟨r, hr⟩, hDS0, _⟩
  have hcard : Fintype.card G = 2 * l := hB.2
  have hsum : k 0 + k 1 = 2 * l := by
    have hs := hB.1.sum_eq_card; simp only [Fin.sum_univ_two] at hs; omega
  obtain ⟨hμ_le, u, hu_sq⟩ := isSquare_sub_of_isMulDifferenceSet_of_even hDS0 ⟨l, by omega⟩
  rw [← sq] at hu_sq
  have hk0_pos : 1 ≤ k 0 := by have := (hB.1.2.1 0).card_pos; rwa [hB.1.1.1 0] at this
  have hdiv : (2 * k 0 + l - Fintype.card G) / 2 = r := by omega
  have hl_eq : l = 2 * u ^ 2 := by omega
  have hu_pos : 0 < u := by nlinarith
  have hv_eq : Fintype.card G = 4 * u ^ 2 := by omega
  let μ : ℕ := (2 * k 0 + l - Fintype.card G) / 2
  have hμ_eq : μ = k 0 - u ^ 2 := by change (2 * k 0 + l - Fintype.card G) / 2 = k 0 - u ^ 2; omega
  have hid := hDS0.mul_sub_one_eq; change k 0 * (k 0 - 1) = μ * (Fintype.card G - 1) at hid
  rw [hμ_eq, hv_eq] at hid
  have hquad : ((k 0 : ℤ) - (2 * (u : ℤ) ^ 2 - (u : ℤ))) *
      ((k 0 : ℤ) - (2 * (u : ℤ) ^ 2 + (u : ℤ))) = 0 := by
    have hidz := congrArg (Nat.cast (R := ℤ)) hid
    push_cast [Nat.cast_sub hk0_pos, Nat.cast_sub (by omega : u ^ 2 ≤ k 0),
      Nat.cast_sub (by nlinarith : 1 ≤ 4 * u ^ 2)] at hidz; linear_combination hidz
  have hk0_val : k 0 = 2 * u ^ 2 - u := by
    rcases mul_eq_zero.mp hquad with hroot | hroot
    · have hcast : (k 0 : ℤ) = ((2 * u ^ 2 - u : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub (by nlinarith : u ≤ 2 * u ^ 2)]; linarith
      exact Int.ofNat.inj hcast
    · exfalso; have : (k 0 : ℤ) ≤ 2 * (u : ℤ) ^ 2 := by exact_mod_cast (by omega : k 0 ≤ 2 * u ^ 2)
      linarith
  have hDS0' : (B 0).IsMulDifferenceSet (Fintype.card G) (k 0) μ := hDS0
  rw [hv_eq, hk0_val, show μ = u ^ 2 - u by omega] at hDS0'
  exact ⟨u, ⟨hu_pos, hDS0'⟩, hv_eq, hl_eq, h1_eq⟩

/-- Two-block HPDF characterization (multiplicative). -/
theorem two_block_isMulHPDF {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : Fin 2 → ℕ} {l : ℕ} {B : Fin 2 → Finset G} (hB : IsMulHPDF k l B) :
    ∃ (u : ℕ) (D : Finset G), IsMulHadamardDifferenceSet u D ∧ Fintype.card G = 4 * u ^ 2 ∧
      l = 2 * u ^ 2 ∧ ((B 0 = D ∧ B 1 = Finset.univ \ D) ∨ (B 0 = Finset.univ \ D ∧ B 1 = D)) := by
  by_cases hk : k 0 ≤ k 1
  · obtain ⟨u, hD, hv, hl, h1⟩ := two_block_isMulHPDF_ordered hB hk
    exact ⟨u, B 0, hD, hv, hl, Or.inl ⟨rfl, h1⟩⟩
  · have hperm := (isMulHPDF_comp_equiv_iff (Equiv.swap (0 : Fin 2) 1)).mpr hB
    obtain ⟨u, hD, hv, hl, h1⟩ := two_block_isMulHPDF_ordered hperm (by simp; omega)
    exact ⟨u, B 1, hD, hv, hl, Or.inr ⟨h1, rfl⟩⟩

/-- Two-block HPDF characterization (additive). -/
theorem two_block_isHPDF {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {k : Fin 2 → ℕ} {l : ℕ} {B : Fin 2 → Finset G} (hB : IsHPDF k l B) :
    ∃ (u : ℕ) (D : Finset G), IsHadamardDifferenceSet u D ∧ Fintype.card G = 4 * u ^ 2 ∧
      l = 2 * u ^ 2 ∧ ((B 0 = D ∧ B 1 = Finset.univ \ D) ∨ (B 0 = Finset.univ \ D ∧ B 1 = D)) := by
  obtain ⟨u, DM, hDM, hv, hl, hcases⟩ := two_block_isMulHPDF (isMulHPDF_map_ofAdd_iff.mpr hB)
  let D : Finset G := DM.map Multiplicative.toAdd.toEmbedding
  have hDM_eq : D.map Multiplicative.ofAdd.toEmbedding = DM := by ext x; simp [D]
  have hsdiff : (Finset.univ \ D).map Multiplicative.ofAdd.toEmbedding = Finset.univ \ DM := by
    rw [← sdiff_univ_map_ofAdd, hDM_eq]
  refine ⟨u, D, isMulHadamardDifferenceSet_map_ofAdd_iff.mp (hDM_eq ▸ hDM),
    (Fintype.card_congr Multiplicative.ofAdd).trans hv, hl, ?_⟩
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact Or.inl
      ⟨Finset.map_injective _ (h0.trans hDM_eq.symm), Finset.map_injective _ (h1.trans hsdiff.symm)⟩
  · exact Or.inr
      ⟨Finset.map_injective _ (h0.trans hsdiff.symm), Finset.map_injective _ (h1.trans hDM_eq.symm)⟩

/-- Two-block `Finpartition` HPDF characterization (multiplicative). -/
theorem two_block_isMulHPDFOfSizes {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsMulHPDFOfSizes K l P) (hcard : #P.parts = 2) :
    ∃ (u : ℕ) (D : Finset G), IsMulHadamardDifferenceSet u D ∧ Fintype.card G = 4 * u ^ 2 ∧
      l = 2 * u ^ 2 ∧ P.parts = {D, Finset.univ \ D} ∧ K = {2 * u ^ 2 - u, 2 * u ^ 2 + u} := by
  obtain ⟨k', B', _, hB', himg⟩ := exists_isMulPDF_of_isMulPDFOfSizes hP.1
  let e : Fin 2 ≃ Fin #P.parts := finCongr hcard.symm; let B : Fin 2 → Finset G := B' ∘ e
  have hB : IsMulHPDF (k' ∘ e) l B := ⟨(isMulPDF_comp_equiv_iff e).mpr hB', hP.2⟩
  obtain ⟨u, D, hD, hv, hl, hcases⟩ := two_block_isMulHPDF hB
  have hparts : P.parts = {D, Finset.univ \ D} := by
    have himg2 : P.parts = Finset.univ.image B := by
      rw [← himg]; ext A; simp only [mem_image, mem_univ, true_and, B, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩, fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩⟩
    rw [himg2]; ext A; simp only [mem_image, mem_univ, true_and, Fin.exists_fin_two, mem_insert,
      mem_singleton]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, eq_comm, or_comm]
  have hne : D ≠ Finset.univ \ D := fun heq ↦ by
    have hpos : 0 < #D := by
      rw [hD.2.card]; have : u ≤ u ^ 2 := Nat.le_self_pow (by decide) u; have := hD.1; omega
    rcases Finset.card_pos.mp hpos with ⟨x, hx⟩; exact (mem_sdiff.mp (heq ▸ hx)).2 hx
  have hK : K = {2 * u ^ 2 - u, 2 * u ^ 2 + u} := by
    rw [← hP.1.1, hparts, Finset.insert_val_of_notMem (by simpa using hne), Finset.singleton_val]
    have hc : #(Finset.univ \ D) = 2 * u ^ 2 + u := by
      rw [card_sdiff_of_subset (subset_univ D), card_univ, hD.2.card_group, hD.2.card]
      have : u ≤ u ^ 2 := Nat.le_self_pow (by decide) u; have := hD.1; omega
    rw [Multiset.map_cons, Multiset.map_singleton, hD.2.card, hc]; rfl
  exact ⟨u, D, hD, hv, hl, hparts, hK⟩
/-- Two-block `Finpartition` HPDF characterization (additive). -/
theorem two_block_isHPDFOfSizes {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {K : Multiset ℕ} {l : ℕ} {P : Finpartition (Finset.univ : Finset G)}
    (hP : IsHPDFOfSizes K l P) (hcard : #P.parts = 2) :
    ∃ (u : ℕ) (D : Finset G), IsHadamardDifferenceSet u D ∧ Fintype.card G = 4 * u ^ 2 ∧
      l = 2 * u ^ 2 ∧ P.parts = {D, Finset.univ \ D} ∧ K = {2 * u ^ 2 - u, 2 * u ^ 2 + u} := by
  have hinj := Finset.map_injective (Multiplicative.ofAdd.toEmbedding : G ↪ _)
  obtain ⟨u, DM, hDM, hv, hl, hpartsM, hK⟩ := two_block_isMulHPDFOfSizes
    (isMulHPDFOfSizes_map_ofAdd_iff.mpr hP) (by
      rw [finpartitionMapEquiv_parts, Finset.card_image_of_injective _ hinj, hcard])
  let D : Finset G := DM.map Multiplicative.toAdd.toEmbedding
  have hDM_eq : D.map Multiplicative.ofAdd.toEmbedding = DM := by ext x; simp [D]
  have hsdiff : (Finset.univ \ D).map Multiplicative.ofAdd.toEmbedding = Finset.univ \ DM := by
    rw [← sdiff_univ_map_ofAdd, hDM_eq]
  have hparts : P.parts = {D, Finset.univ \ D} := by
    rw [finpartitionMapEquiv_parts] at hpartsM; ext A
    have hmem := Finset.ext_iff.mp hpartsM (A.map Multiplicative.ofAdd.toEmbedding)
    simp only [mem_image, mem_insert, mem_singleton] at hmem ⊢
    refine ⟨fun hA ↦ ?_, ?_⟩
    · rcases hmem.mp ⟨A, hA, rfl⟩ with h | h
      · exact Or.inl (hinj (h.trans hDM_eq.symm))
      · exact Or.inr (hinj (h.trans hsdiff.symm))
    · rintro (rfl | rfl)
      · obtain ⟨B, hB, hBeq⟩ := hmem.mpr (Or.inl hDM_eq); exact hinj hBeq ▸ hB
      · obtain ⟨B, hB, hBeq⟩ := hmem.mpr (Or.inr hsdiff); exact hinj hBeq ▸ hB
  exact ⟨u, D, isMulHadamardDifferenceSet_map_ofAdd_iff.mp (hDM_eq ▸ hDM),
    (Fintype.card_congr Multiplicative.ofAdd).trans hv, hl, hparts, hK⟩

end EvenOrderSquarenessAndTwoBlocks

section Benchmarks

/-- The singleton `{0} ⊆ ZMod 4` is an additive `(4, 1, 0)`-Hadamard difference set (`u = 1`). -/
theorem isHadamardDifferenceSet_singleton_zmod_four :
    IsHadamardDifferenceSet 1 ({0} : Finset (ZMod 4)) := by
  refine ⟨by decide, ?_⟩; rw [Finset.isDifferenceSet_iff, ZMod.card 4]; decide
/-- The pair `[{0}, univ \ {0}]` in `ZMod 4` is a `(4, [1, 3], 2)`-HPDF. -/
theorem isHPDF_zmod_four : IsHPDF ![1, 3] 2 ![({0} : Finset (ZMod 4)), Finset.univ \ {0}] := by
  simpa using
    isHPDF_pair_sdiff_univ_of_isHadamardDifferenceSet isHadamardDifferenceSet_singleton_zmod_four
/-- Multiplicative transport of the `(4, [1, 3], 2)`-HPDF in `Multiplicative (ZMod 4)`. -/
theorem isMulHPDF_multiplicative_zmod_four : IsMulHPDF ![1, 3] 2 (fun i ↦
    (![({0} : Finset (ZMod 4)), Finset.univ \ {0}] i).map Multiplicative.ofAdd.toEmbedding) :=
  isMulHPDF_map_ofAdd_iff.mpr isHPDF_zmod_four
/-- The `(4, [1, 3], 2)`-HPDF in `ZMod 4` as a `Finpartition` predicate `IsHPDFOfSizes`. -/
theorem isHPDFOfSizes_zmod_four : IsHPDFOfSizes {1, 3} 2 isHPDF_zmod_four.1.toFinpartition := by
  have h := isHPDF_zmod_four.isHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![1, 3] : Multiset ℕ) = {1, 3} by decide] at h
/-- The Menon `(16, 6, 2)`-Hadamard difference set in `ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2`. -/
def menonSixteenDiffSet : Finset (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
  {(1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1), (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1)}
/-- Definitional unfolding of `menonSixteenDiffSet`. -/
lemma menonSixteenDiffSet_def : menonSixteenDiffSet = ({(1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 0, 1),
    (0, 0, 1, 1), (1, 0, 1, 1), (0, 1, 1, 1)} : Finset (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) := rfl
/-- `menonSixteenDiffSet` is a `(16, 6, 2)`-Hadamard difference set (`u = 2`). -/
theorem isHadamardDifferenceSet_menonSixteenDiffSet :
    IsHadamardDifferenceSet 2 menonSixteenDiffSet := by
  refine ⟨by decide, ?_⟩; rw [Finset.isDifferenceSet_iff]; exact ⟨by simp [ZMod.card], by decide⟩
/-- The pair `[menonSixteenDiffSet, univ \ menonSixteenDiffSet]` is a `(16, [6, 10], 8)`-HPDF. -/
theorem isHPDF_menonSixteen :
    IsHPDF ![6, 10] 8 ![menonSixteenDiffSet, Finset.univ \ menonSixteenDiffSet] := by
  simpa using
    isHPDF_pair_sdiff_univ_of_isHadamardDifferenceSet isHadamardDifferenceSet_menonSixteenDiffSet
/-- Multiplicative transport of the `(16, [6, 10], 8)`-HPDF. -/
theorem isMulHPDF_multiplicative_menonSixteen : IsMulHPDF ![6, 10] 8 (fun i ↦
    (![menonSixteenDiffSet, Finset.univ \ menonSixteenDiffSet] i).map
      Multiplicative.ofAdd.toEmbedding) := isMulHPDF_map_ofAdd_iff.mpr isHPDF_menonSixteen
/-- The `(16, [6, 10], 8)`-HPDF as a `Finpartition` predicate `IsHPDFOfSizes`. -/
theorem isHPDFOfSizes_menonSixteen :
    IsHPDFOfSizes {6, 10} 8 isHPDF_menonSixteen.1.toFinpartition := by
  have h := isHPDF_menonSixteen.isHPDFOfSizes_toFinpartition
  rwa [show (List.ofFn ![6, 10] : Multiset ℕ) = {6, 10} by decide] at h

end Benchmarks

end Papers.arxiv_2307_09852
