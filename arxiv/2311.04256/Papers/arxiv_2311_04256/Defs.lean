module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng
   Cheng, Tongbin Yang, "Foundational theories of hesitant fuzzy sets and families of hesitant
   fuzzy sets", arXiv:2311.04256, https://arxiv.org/abs/2311.04256. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: Foundational theories of hesitant fuzzy sets and families of hesitant fuzzy sets
- Authors: Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- Source: arXiv:2311.04256 (v4), https://arxiv.org/abs/2311.04256
- Copyright: Copyright © 2023–2025 Shizhan Lu, Zeshui Xu, Zhu Fu, Longsheng Cheng, Tongbin Yang
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided as-is without warranties; see Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Adaptation is not endorsed by the original authors or licensors.
-/

public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Hesitant Fuzzy Sets

This module defines the core mathematical carriers and operations for `arXiv:2311.04256v4` inside
`namespace Papers.arxiv_2311_04256`:

- `FuzzySet U`: canonical alias for `_root_.FuzzySet.LFuzzySet unitInterval U`
  (Definitions 2.1–2.2).
- `HesitantFuzzyElement` and `HesitantFuzzySet U`: non-empty finite multisets in `[0, 1]` and
  mappings `U → HesitantFuzzyElement` (Definitions 2.3–2.4).
- `lowerBound`, `upperBound`, `union`, `inter`, `compl`: hesitant fuzzy bounds and operations
  (Definitions 2.5–2.7).
- `mean`, `descSeq`, `bestSubseq`, `bestSubmultiset`, `SeqLe`, `MultisetSeqLe`: arithmetic mean,
  descending sequence representation, and subsequence comparison symbols (Section 2.2).
- `SubsetP`, `SubsetA`, `SubsetM`, `SubsetS`, `SubsetT`, `SubsetN`, `SubsetSOT`, and their
  associated equivalence relations `EqP`, `EqA`, `EqM`, `EqS`, `EqN`
  (Definition 2.10).

## Source correspondence

- Definitions 2.1–2.2 (`A.tex:154-158`) → `FuzzySet`, `FuzzySet.Subset`, `FuzzySet.union`,
  `FuzzySet.inter`
- Definitions 2.3–2.7 (`A.tex:160-190`) → `HesitantFuzzyElement`, `HesitantFuzzySet`,
  `lowerBound`, `upperBound`, `union`, `inter`, `compl`
- Definition 2.10 (`\label{def2}`, `A.tex:254-269`) → `SubsetP`, `SubsetA`, `SubsetM`, `SubsetS`,
  `SubsetT`, `SubsetN`, `EqP`, `EqA`, `EqM`, `EqS`, `EqN`
- Symbols (1)–(2) (`A.tex:279-283`) → `SeqLe`, `MultisetSeqLe`, `bestSubseq`, `bestSubmultiset`
-/

public section

namespace Papers.arxiv_2311_04256

/-! ### Section 2.1: Canonical Fuzzy Sets -/

/-- A fuzzy set on a universe `U` (Definition 2.1): a mapping `U → [0, 1]`, realized as the
canonical `PaperLib` carrier `_root_.FuzzySet.LFuzzySet unitInterval U`. -/
abbrev FuzzySet (U : Type*) := _root_.FuzzySet.LFuzzySet unitInterval U

namespace FuzzySet

variable {U : Type*}

/-- Pointwise inclusion `F₁ ⊂ F₂` for fuzzy sets (Definition 2.2): `F₁(x) ≤ F₂(x)` for all
`x ∈ U`. -/
abbrev Subset (F₁ F₂ : FuzzySet U) : Prop := F₁ ≤ F₂

/-- Pointwise union `F₁ ∪ F₂` for fuzzy sets: `(F₁ ⊔ F₂)(x) = max (F₁ x) (F₂ x)`. -/
noncomputable abbrev union (F₁ F₂ : FuzzySet U) : FuzzySet U := F₁ ⊔ F₂

/-- Pointwise intersection `F₁ ∩ F₂` for fuzzy sets: `(F₁ ⊓ F₂)(x) = min (F₁ x) (F₂ x)`. -/
noncomputable abbrev inter (F₁ F₂ : FuzzySet U) : FuzzySet U := F₁ ⊓ F₂

theorem subset_def (F₁ F₂ : FuzzySet U) :
    FuzzySet.Subset F₁ F₂ ↔ ∀ x : U, (F₁ x : ℝ) ≤ (F₂ x : ℝ) :=
  Iff.rfl

theorem union_apply (F₁ F₂ : FuzzySet U) (x : U) :
    (FuzzySet.union F₁ F₂ x : ℝ) = max (F₁ x : ℝ) (F₂ x : ℝ) := rfl

theorem inter_apply (F₁ F₂ : FuzzySet U) (x : U) :
    (FuzzySet.inter F₁ F₂ x : ℝ) = min (F₁ x : ℝ) (F₂ x : ℝ) := rfl

end FuzzySet

/-! ### Section 2.1: Hesitant Fuzzy Elements and Sets -/

/-- A hesitant fuzzy element (Definition 2.3): a non-empty finite multiset of membership degrees
in `[0, 1]` (preserving multiplicity while abstracting from ordering, as specified in
Section 2.1). -/
@[ext]
structure HesitantFuzzyElement where
  /-- The finite multiset of membership degrees in `[0, 1]`. -/
  elems : Multiset ℝ
  /-- A hesitant fuzzy element is non-empty. -/
  nonempty : elems ≠ 0
  /-- Every membership degree lies in `[0, 1]`. -/
  mem_Icc : ∀ h ∈ elems, h ∈ Set.Icc (0 : ℝ) 1

/-- A hesitant fuzzy set on a universe `U` (Definition 2.4) assigns a hesitant fuzzy element to
each `x ∈ U`. -/
abbrev HesitantFuzzySet (U : Type*) := U → HesitantFuzzyElement

namespace HesitantFuzzyElement

/-- Construct a hesitant fuzzy element from a non-empty list of reals in `[0, 1]`. -/
@[expose] def ofList (l : List ℝ) (hne : l ≠ []) (hmem : ∀ h ∈ l, h ∈ Set.Icc (0 : ℝ) 1) :
    HesitantFuzzyElement where
  elems := Multiset.ofList l
  nonempty := by simp [hne]
  mem_Icc h hh := hmem h (Multiset.mem_coe.mp hh)

@[simp] theorem elems_ofList (l : List ℝ) (hne : l ≠ []) (hmem : ∀ h ∈ l, h ∈ Set.Icc (0 : ℝ) 1) :
    (ofList l hne hmem).elems = Multiset.ofList l := by rfl

/-- The cardinality (number of membership values, with multiplicity) of a hesitant fuzzy
element. -/
@[expose] def card (S : HesitantFuzzyElement) : ℕ := S.elems.card

theorem card_def (S : HesitantFuzzyElement) : S.card = S.elems.card := by rfl

/-- The cardinality of a hesitant fuzzy element is strictly positive. -/
@[simp] theorem card_pos (S : HesitantFuzzyElement) : 0 < S.card :=
  Multiset.card_pos.mpr S.nonempty

theorem card_ne_zero (S : HesitantFuzzyElement) : S.card ≠ 0 := S.card_pos.ne'

/-- Every membership degree of a hesitant fuzzy element is non-negative. -/
theorem nonneg (S : HesitantFuzzyElement) {h : ℝ} (hh : h ∈ S.elems) : 0 ≤ h :=
  (S.mem_Icc h hh).1

/-- Every membership degree of a hesitant fuzzy element is at most `1`. -/
theorem le_one (S : HesitantFuzzyElement) {h : ℝ} (hh : h ∈ S.elems) : h ≤ 1 :=
  (S.mem_Icc h hh).2

/-- The underlying duplicate-free support `Finset ℝ` of a hesitant fuzzy element is non-empty. -/
theorem toFinset_nonempty (S : HesitantFuzzyElement) : S.elems.toFinset.Nonempty := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero S.nonempty
  exact ⟨x, Multiset.mem_toFinset.mpr hx⟩

/-! ### Lower and Upper Bounds (Definition 2.5) -/

/-- The lower bound `S⁻ = inf S` of a hesitant fuzzy element `S`. -/
@[expose] noncomputable def lowerBound (S : HesitantFuzzyElement) : ℝ :=
  S.elems.toFinset.min' S.toFinset_nonempty

/-- The upper bound `S⁺ = sup S` of a hesitant fuzzy element `S`. -/
@[expose] noncomputable def upperBound (S : HesitantFuzzyElement) : ℝ :=
  S.elems.toFinset.max' S.toFinset_nonempty

theorem lowerBound_def (S : HesitantFuzzyElement) :
    S.lowerBound = S.elems.toFinset.min' S.toFinset_nonempty := by rfl

theorem upperBound_def (S : HesitantFuzzyElement) :
    S.upperBound = S.elems.toFinset.max' S.toFinset_nonempty := by rfl

/-- The lower bound of a hesitant fuzzy element belongs to its multiset of elements. -/
theorem lowerBound_mem (S : HesitantFuzzyElement) : S.lowerBound ∈ S.elems :=
  Multiset.mem_toFinset.mp (Finset.min'_mem _ _)

/-- The upper bound of a hesitant fuzzy element belongs to its multiset of elements. -/
theorem upperBound_mem (S : HesitantFuzzyElement) : S.upperBound ∈ S.elems :=
  Multiset.mem_toFinset.mp (Finset.max'_mem _ _)

/-- The lower bound of `S` is less than or equal to every element of `S`. -/
theorem lowerBound_le (S : HesitantFuzzyElement) {h : ℝ} (hh : h ∈ S.elems) :
    S.lowerBound ≤ h := Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hh)

/-- Every element of `S` is less than or equal to the upper bound of `S`. -/
theorem le_upperBound (S : HesitantFuzzyElement) {h : ℝ} (hh : h ∈ S.elems) :
    h ≤ S.upperBound := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hh)

/-- The lower bound of a hesitant fuzzy element is at most its upper bound. -/
theorem lowerBound_le_upperBound (S : HesitantFuzzyElement) :
    S.lowerBound ≤ S.upperBound := S.lowerBound_le S.upperBound_mem

/-- A real number `c` is at most `S.lowerBound` iff `c ≤ h` for all `h ∈ S.elems`. -/
theorem le_lowerBound_iff (S : HesitantFuzzyElement) {c : ℝ} :
    c ≤ S.lowerBound ↔ ∀ h ∈ S.elems, c ≤ h := by
  simp [lowerBound, Finset.le_min'_iff]

/-- The upper bound `S.upperBound` is at most `c` iff `h ≤ c` for all `h ∈ S.elems`. -/
theorem upperBound_le_iff (S : HesitantFuzzyElement) {c : ℝ} :
    S.upperBound ≤ c ↔ ∀ h ∈ S.elems, h ≤ c := by
  simp [upperBound, Finset.max'_le_iff]

/-- The lower bound of a hesitant fuzzy element lies in `[0, 1]`. -/
theorem lowerBound_mem_Icc (S : HesitantFuzzyElement) :
    S.lowerBound ∈ Set.Icc (0 : ℝ) 1 := S.mem_Icc _ S.lowerBound_mem

/-- The upper bound of a hesitant fuzzy element lies in `[0, 1]`. -/
theorem upperBound_mem_Icc (S : HesitantFuzzyElement) :
    S.upperBound ∈ Set.Icc (0 : ℝ) 1 := S.mem_Icc _ S.upperBound_mem

/-! ### Union, Intersection, and Complement (Definitions 2.6–2.7) -/

private lemma max_lowerBound_mem_filter (S₁ S₂ : HesitantFuzzyElement) :
    max S₁.lowerBound S₂.lowerBound ∈
      (S₁.elems + S₂.elems).filter (fun h ↦ max S₁.lowerBound S₂.lowerBound ≤ h) := by
  rw [Multiset.mem_filter]
  refine ⟨?_, le_rfl⟩
  rcases max_choice S₁.lowerBound S₂.lowerBound with h | h <;> rw [h]
  · exact Multiset.mem_add.mpr (Or.inl S₁.lowerBound_mem)
  · exact Multiset.mem_add.mpr (Or.inr S₂.lowerBound_mem)

private lemma max_upperBound_mem_filter (S₁ S₂ : HesitantFuzzyElement) :
    max S₁.upperBound S₂.upperBound ∈
      (S₁.elems + S₂.elems).filter (fun h ↦ max S₁.lowerBound S₂.lowerBound ≤ h) := by
  rw [Multiset.mem_filter]
  refine ⟨?_, max_le_max S₁.lowerBound_le_upperBound S₂.lowerBound_le_upperBound⟩
  rcases max_choice S₁.upperBound S₂.upperBound with h | h <;> rw [h]
  · exact Multiset.mem_add.mpr (Or.inl S₁.upperBound_mem)
  · exact Multiset.mem_add.mpr (Or.inr S₂.upperBound_mem)

private lemma min_upperBound_mem_filter (S₁ S₂ : HesitantFuzzyElement) :
    min S₁.upperBound S₂.upperBound ∈
      (S₁.elems + S₂.elems).filter (fun h ↦ h ≤ min S₁.upperBound S₂.upperBound) := by
  rw [Multiset.mem_filter]
  refine ⟨?_, le_rfl⟩
  rcases min_choice S₁.upperBound S₂.upperBound with h | h <;> rw [h]
  · exact Multiset.mem_add.mpr (Or.inl S₁.upperBound_mem)
  · exact Multiset.mem_add.mpr (Or.inr S₂.upperBound_mem)

private lemma min_lowerBound_mem_filter (S₁ S₂ : HesitantFuzzyElement) :
    min S₁.lowerBound S₂.lowerBound ∈
      (S₁.elems + S₂.elems).filter (fun h ↦ h ≤ min S₁.upperBound S₂.upperBound) := by
  rw [Multiset.mem_filter]
  refine ⟨?_, min_le_min S₁.lowerBound_le_upperBound S₂.lowerBound_le_upperBound⟩
  rcases min_choice S₁.lowerBound S₂.lowerBound with h | h <;> rw [h]
  · exact Multiset.mem_add.mpr (Or.inl S₁.lowerBound_mem)
  · exact Multiset.mem_add.mpr (Or.inr S₂.lowerBound_mem)

/-- Union of two hesitant fuzzy elements:
`S₁ ∪ S₂ = {h ∈ S₁ ⊔ S₂ : h ≥ max(S₁⁻, S₂⁻)}`. -/
@[expose] noncomputable def union (S₁ S₂ : HesitantFuzzyElement) : HesitantFuzzyElement where
  elems := (S₁.elems + S₂.elems).filter (fun h ↦ max S₁.lowerBound S₂.lowerBound ≤ h)
  nonempty := by
    intro h0
    have hmem := max_lowerBound_mem_filter S₁ S₂
    rw [h0] at hmem
    exact Multiset.notMem_zero _ hmem
  mem_Icc h hh := by
    rcases Multiset.mem_add.mp (Multiset.mem_of_mem_filter hh) with h₁ | h₂
    · exact S₁.mem_Icc h h₁
    · exact S₂.mem_Icc h h₂

/-- Union instance on `HesitantFuzzyElement`. -/
noncomputable instance instUnion : Union HesitantFuzzyElement := ⟨HesitantFuzzyElement.union⟩

theorem union_elems (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∪ S₂).elems =
      (S₁.elems + S₂.elems).filter (fun h ↦ max S₁.lowerBound S₂.lowerBound ≤ h) := by rfl

/-- Intersection of two hesitant fuzzy elements:
`S₁ ∩ S₂ = {h ∈ S₁ ⊔ S₂ : h ≤ min(S₁⁺, S₂⁺)}`. -/
@[expose] noncomputable def inter (S₁ S₂ : HesitantFuzzyElement) : HesitantFuzzyElement where
  elems := (S₁.elems + S₂.elems).filter (fun h ↦ h ≤ min S₁.upperBound S₂.upperBound)
  nonempty := by
    intro h0
    have hmem := min_upperBound_mem_filter S₁ S₂
    rw [h0] at hmem
    exact Multiset.notMem_zero _ hmem
  mem_Icc h hh := by
    rcases Multiset.mem_add.mp (Multiset.mem_of_mem_filter hh) with h₁ | h₂
    · exact S₁.mem_Icc h h₁
    · exact S₂.mem_Icc h h₂

/-- Intersection instance on `HesitantFuzzyElement`. -/
noncomputable instance instInter : Inter HesitantFuzzyElement := ⟨HesitantFuzzyElement.inter⟩

theorem inter_elems (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∩ S₂).elems =
      (S₁.elems + S₂.elems).filter (fun h ↦ h ≤ min S₁.upperBound S₂.upperBound) := by rfl

@[simp] theorem union_lowerBound (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∪ S₂).lowerBound = max S₁.lowerBound S₂.lowerBound := by
  apply le_antisymm
  · exact (S₁ ∪ S₂).lowerBound_le (max_lowerBound_mem_filter S₁ S₂)
  · rw [le_lowerBound_iff]
    exact fun _ hh ↦ (Multiset.mem_filter.mp hh).2

@[simp] theorem union_upperBound (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∪ S₂).upperBound = max S₁.upperBound S₂.upperBound := by
  apply le_antisymm
  · rw [upperBound_le_iff]
    intro h hh
    rcases Multiset.mem_add.mp (Multiset.mem_of_mem_filter hh) with h₁ | h₂
    · exact le_max_of_le_left (S₁.le_upperBound h₁)
    · exact le_max_of_le_right (S₂.le_upperBound h₂)
  · exact (S₁ ∪ S₂).le_upperBound (max_upperBound_mem_filter S₁ S₂)

@[simp] theorem inter_lowerBound (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∩ S₂).lowerBound = min S₁.lowerBound S₂.lowerBound := by
  apply le_antisymm
  · exact (S₁ ∩ S₂).lowerBound_le (min_lowerBound_mem_filter S₁ S₂)
  · rw [le_lowerBound_iff]
    intro h hh
    rcases Multiset.mem_add.mp (Multiset.mem_of_mem_filter hh) with h₁ | h₂
    · exact min_le_of_left_le (S₁.lowerBound_le h₁)
    · exact min_le_of_right_le (S₂.lowerBound_le h₂)

@[simp] theorem inter_upperBound (S₁ S₂ : HesitantFuzzyElement) :
    (S₁ ∩ S₂).upperBound = min S₁.upperBound S₂.upperBound := by
  apply le_antisymm
  · rw [upperBound_le_iff]
    exact fun _ hh ↦ (Multiset.mem_filter.mp hh).2
  · exact (S₁ ∩ S₂).le_upperBound (min_upperBound_mem_filter S₁ S₂)

/-- Complement of a hesitant fuzzy element: `Sᶜ = ⊔_{γ ∈ S} {1 - γ}`. -/
@[expose] def compl (S : HesitantFuzzyElement) : HesitantFuzzyElement where
  elems := S.elems.map (fun γ ↦ 1 - γ)
  nonempty := by simp [S.nonempty]
  mem_Icc h hh := by
    rcases Multiset.mem_map.mp hh with ⟨γ, hγ, rfl⟩
    have hIcc := S.mem_Icc γ hγ
    exact ⟨by linarith [hIcc.2], by linarith [hIcc.1]⟩

@[simp] theorem compl_elems (S : HesitantFuzzyElement) :
    S.compl.elems = S.elems.map (fun γ ↦ 1 - γ) := by rfl

@[simp] theorem compl_card (S : HesitantFuzzyElement) : S.compl.card = S.card := by simp [card]

@[simp] theorem compl_lowerBound (S : HesitantFuzzyElement) :
    S.compl.lowerBound = 1 - S.upperBound := by
  apply le_antisymm
  · exact S.compl.lowerBound_le (Multiset.mem_map.mpr ⟨S.upperBound, S.upperBound_mem, rfl⟩)
  · rw [le_lowerBound_iff]
    intro h hh
    rcases Multiset.mem_map.mp hh with ⟨γ, hγ, rfl⟩
    linarith [S.le_upperBound hγ]

@[simp] theorem compl_upperBound (S : HesitantFuzzyElement) :
    S.compl.upperBound = 1 - S.lowerBound := by
  apply le_antisymm
  · rw [upperBound_le_iff]
    intro h hh
    rcases Multiset.mem_map.mp hh with ⟨γ, hγ, rfl⟩
    linarith [S.lowerBound_le hγ]
  · exact S.compl.le_upperBound (Multiset.mem_map.mpr ⟨S.lowerBound, S.lowerBound_mem, rfl⟩)

/-! ### Mean, Descending Sequence, and Best `q`-Subsequence -/

/-- The arithmetic mean `mean[S] = (∑_{h ∈ S} h) / |S|` of a hesitant fuzzy element `S`. -/
@[expose] noncomputable def mean (S : HesitantFuzzyElement) : ℝ := S.elems.sum / (S.card : ℝ)

theorem mean_def (S : HesitantFuzzyElement) : S.mean = S.elems.sum / (S.card : ℝ) := by rfl

/-- The descending sequence representation `S.descSeq = (v₁ ≥ v₂ ≥ ⋯ ≥ v_k)` of a hesitant
fuzzy element `S`. -/
@[expose] noncomputable def descSeq (S : HesitantFuzzyElement) : List ℝ := S.elems.sort (· ≥ ·)

theorem descSeq_def (S : HesitantFuzzyElement) : S.descSeq = S.elems.sort (· ≥ ·) := by rfl

@[simp] theorem length_descSeq (S : HesitantFuzzyElement) : S.descSeq.length = S.card :=
  Multiset.length_sort _

@[simp] theorem ofList_descSeq (S : HesitantFuzzyElement) : Multiset.ofList S.descSeq = S.elems :=
  Multiset.sort_eq (r := (· ≥ ·)) S.elems

@[simp] theorem mem_descSeq (S : HesitantFuzzyElement) {x : ℝ} : x ∈ S.descSeq ↔ x ∈ S.elems :=
  Multiset.mem_sort (· ≥ ·)

@[simp] theorem sum_descSeq (S : HesitantFuzzyElement) : S.descSeq.sum = S.elems.sum := by
  rw [← S.ofList_descSeq, Multiset.sum_coe]

/-- The descending sequence of a hesitant fuzzy element is pairwise descending (`· ≥ ·`). -/
theorem descSeq_pairwise (S : HesitantFuzzyElement) : S.descSeq.Pairwise (· ≥ ·) :=
  S.elems.pairwise_sort (· ≥ ·)

/-- The descending sequence of a hesitant fuzzy element is antitone in the index. -/
theorem descSeq_antitone (S : HesitantFuzzyElement) {i j : ℕ} (hi : i < S.card)
    (hj : j < S.card) (hij : i ≤ j) :
    S.descSeq[j]'(by simp [hj]) ≤ S.descSeq[i]'(by simp [hi]) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp S.descSeq_pairwise) i j
      (by simp [hi]) (by simp [hj]) hlt

/-- The first (`0`-th) entry of `S.descSeq` equals the upper bound `S.upperBound`. -/
@[simp] theorem descSeq_zero (S : HesitantFuzzyElement) :
    S.descSeq[0]'(by simp) = S.upperBound := by
  apply le_antisymm
  · exact S.le_upperBound ((S.mem_descSeq).mp (List.getElem_mem (by simp)))
  · rw [upperBound_le_iff]
    intro h hh
    rw [← S.mem_descSeq, List.mem_iff_getElem] at hh
    rcases hh with ⟨i, hi, rfl⟩
    exact S.descSeq_antitone S.card_pos (by simpa using hi) (Nat.zero_le i)

/-- The last (`(S.card - 1)`-th) entry of `S.descSeq` equals the lower bound `S.lowerBound`. -/
@[simp] theorem descSeq_last (S : HesitantFuzzyElement) :
    S.descSeq[S.card - 1]'(by simp) = S.lowerBound := by
  have hlast : S.card - 1 < S.card := Nat.sub_lt S.card_pos Nat.one_pos
  apply le_antisymm
  · rw [le_lowerBound_iff]
    intro h hh
    rw [← S.mem_descSeq, List.mem_iff_getElem] at hh
    rcases hh with ⟨i, hi, rfl⟩
    have hi' : i < S.card := by simpa using hi
    exact S.descSeq_antitone hi' hlast (Nat.le_sub_one_of_lt hi')
  · exact S.lowerBound_le ((S.mem_descSeq).mp (List.getElem_mem (by simp)))

/-- Symbol (2): the best `q`-subsequence `S(q)` consisting of the `q` largest elements of `S`
in descending order. -/
@[expose] noncomputable def bestSubseq (S : HesitantFuzzyElement) (q : ℕ) : List ℝ :=
  S.descSeq.take q

/-- Symbol (2) as a multiset: the multiset of the `q` largest elements of `S`. -/
@[expose] noncomputable def bestSubmultiset (S : HesitantFuzzyElement) (q : ℕ) : Multiset ℝ :=
  Multiset.ofList (S.bestSubseq q)

@[simp] theorem length_bestSubseq (S : HesitantFuzzyElement) (q : ℕ) :
    (S.bestSubseq q).length = min q S.card := by simp [bestSubseq]

theorem length_bestSubseq_of_le (S : HesitantFuzzyElement) {q : ℕ} (hq : q ≤ S.card) :
    (S.bestSubseq q).length = q := by simp [bestSubseq, hq]

/-! ### Definition 2.10: Six Inclusion Relations on `HesitantFuzzyElement` -/

/-- Possible inclusion `S₁ ⊂_p S₂`: `S₁⁺ ≤ S₂⁺`. -/
@[expose] def SubsetP (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.upperBound ≤ S₂.upperBound

/-- Possible equivalence `S₁ =_p S₂`: `S₁ ⊂_p S₂` and `S₂ ⊂_p S₁`. -/
@[expose] def EqP (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.SubsetP S₂ ∧ S₂.SubsetP S₁

/-- Acceptable inclusion `S₁ ⊂_a S₂`: `S₁⁺ ≤ S₂⁺` and `S₁⁻ ≤ S₂⁻`. -/
@[expose] def SubsetA (S₁ S₂ : HesitantFuzzyElement) : Prop :=
  S₁.upperBound ≤ S₂.upperBound ∧ S₁.lowerBound ≤ S₂.lowerBound

/-- Acceptable equivalence `S₁ =_a S₂`: `S₁ ⊂_a S₂` and `S₂ ⊂_a S₁`. -/
@[expose] def EqA (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.SubsetA S₂ ∧ S₂.SubsetA S₁

/-- Mean-value inclusion `S₁ ⊂_m S₂`: `mean[S₁] ≤ mean[S₂]`. -/
@[expose] def SubsetM (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.mean ≤ S₂.mean

/-- Mean-value equivalence `S₁ =_m S₂`: `S₁ ⊂_m S₂` and `S₂ ⊂_m S₁`. -/
@[expose] def EqM (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.SubsetM S₂ ∧ S₂.SubsetM S₁

/-- Strongly credible inclusion `S₁ ⊂_s S₂`: `|S₂| ≤ |S₁|` and `v_i ≤ w_i` for `1 ≤ i ≤ |S₂|`,
where `v` and `w` are the descending sequences of `S₁` and `S₂`. -/
@[expose] def SubsetS (S₁ S₂ : HesitantFuzzyElement) : Prop :=
  S₂.card ≤ S₁.card ∧
    ∀ (i : ℕ) (hi : i < min S₁.card S₂.card),
      S₁.descSeq[i]'(by simp; omega) ≤ S₂.descSeq[i]'(by simp; omega)

/-- Strongly credible equivalence `S₁ =_s S₂`: `S₁ ⊂_s S₂` and `S₂ ⊂_s S₁`. -/
@[expose] def EqS (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.SubsetS S₂ ∧ S₂.SubsetS S₁

/-- Truncated strongly credible inclusion `S₁ ⊂_t S₂`: `|S₁| < |S₂|` and `v_i ≤ w_i` for
`1 ≤ i ≤ |S₁|`, where `v` and `w` are the descending sequences of `S₁` and `S₂`. -/
@[expose] def SubsetT (S₁ S₂ : HesitantFuzzyElement) : Prop :=
  S₁.card < S₂.card ∧
    ∀ (i : ℕ) (hi : i < min S₁.card S₂.card),
      S₁.descSeq[i]'(by simp; omega) ≤ S₂.descSeq[i]'(by simp; omega)

/-- Necessary inclusion `S₁ ⊂_n S₂`: `S₁⁺ ≤ S₂⁻`. -/
@[expose] def SubsetN (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.upperBound ≤ S₂.lowerBound

/-- Necessary equivalence `S₁ =_n S₂`: `S₁ ⊂_n S₂` and `S₂ ⊂_n S₁`. -/
@[expose] def EqN (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.SubsetN S₂ ∧ S₂.SubsetN S₁

/-- Disjunctive `s`-or-`t` inclusion `S₁ ⊂_{sot} S₂`: `S₁ ⊂_s S₂` or `S₁ ⊂_t S₂`. -/
@[expose] def SubsetSOT (S₁ S₂ : HesitantFuzzyElement) : Prop := S₁.SubsetS S₂ ∨ S₁.SubsetT S₂

theorem subsetP_def (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetP S₂ ↔ S₁.upperBound ≤ S₂.upperBound := Iff.rfl

theorem subsetA_def (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetA S₂ ↔ S₁.upperBound ≤ S₂.upperBound ∧ S₁.lowerBound ≤ S₂.lowerBound := Iff.rfl

theorem subsetM_def (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetM S₂ ↔ S₁.mean ≤ S₂.mean := Iff.rfl

theorem subsetS_def (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetS S₂ ↔
      S₂.card ≤ S₁.card ∧
        ∀ (i : ℕ) (hi : i < min S₁.card S₂.card),
          S₁.descSeq[i]'(by simp; omega) ≤ S₂.descSeq[i]'(by simp; omega) := Iff.rfl

theorem subsetS_iff (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetS S₂ ↔
      ∃ (hcard : S₂.card ≤ S₁.card),
        ∀ (i : ℕ) (hi : i < S₂.card),
          S₁.descSeq[i]'(by simp; omega) ≤ S₂.descSeq[i]'(by simp [hi]) := by
  constructor
  · rintro ⟨hcard, hle⟩
    exact ⟨hcard, fun i hi ↦ hle i (lt_min (lt_of_lt_of_le hi hcard) hi)⟩
  · rintro ⟨hcard, hle⟩
    exact ⟨hcard, fun i hi ↦ hle i (lt_of_lt_of_le hi (min_le_right _ _))⟩

theorem subsetT_def (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetT S₂ ↔
      S₁.card < S₂.card ∧
        ∀ (i : ℕ) (hi : i < min S₁.card S₂.card),
          S₁.descSeq[i]'(by simp; omega) ≤ S₂.descSeq[i]'(by simp; omega) := Iff.rfl

theorem subsetT_iff (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetT S₂ ↔
      ∃ (hcard : S₁.card < S₂.card),
        ∀ (i : ℕ) (hi : i < S₁.card),
          S₁.descSeq[i]'(by simp [hi]) ≤ S₂.descSeq[i]'(by simp; omega) := by
  constructor
  · rintro ⟨hcard, hle⟩
    exact ⟨hcard, fun i hi ↦ hle i (lt_min hi (lt_trans hi hcard))⟩
  · rintro ⟨hcard, hle⟩
    exact ⟨hcard, fun i hi ↦ hle i (lt_of_lt_of_le hi (min_le_left _ _))⟩

theorem subsetN_def (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetN S₂ ↔ S₁.upperBound ≤ S₂.lowerBound := Iff.rfl

theorem subsetSOT_def (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetSOT S₂ ↔ S₁.SubsetS S₂ ∨ S₁.SubsetT S₂ := Iff.rfl

/-- Characterization of `S₁ ⊂_{sot} S₂`: `S₁.descSeq[i] ≤ S₂.descSeq[i]` for all
`i < min(|S₁|, |S₂|)`. -/
theorem subsetSOT_iff (S₁ S₂ : HesitantFuzzyElement) :
    S₁.SubsetSOT S₂ ↔
      ∀ (i : ℕ) (hi : i < min S₁.card S₂.card),
        S₁.descSeq[i]'(by simp; omega) ≤ S₂.descSeq[i]'(by simp; omega) := by
  constructor
  · rintro (⟨_, hle⟩ | ⟨_, hle⟩) <;> exact hle
  · intro h
    rcases le_or_gt S₂.card S₁.card with hcard | hcard
    · exact Or.inl ⟨hcard, h⟩
    · exact Or.inr ⟨hcard, h⟩

end HesitantFuzzyElement

/-! ### Operations and Inclusion Relations on `HesitantFuzzySet U` -/

namespace HesitantFuzzySet

variable {U : Type*}

/-- Pointwise lower bound `H⁻(x) = inf H(x)` of a hesitant fuzzy set `H`. -/
@[expose] noncomputable def lowerBound (H : HesitantFuzzySet U) (x : U) : ℝ := (H x).lowerBound

/-- Pointwise upper bound `H⁺(x) = sup H(x)` of a hesitant fuzzy set `H`. -/
@[expose] noncomputable def upperBound (H : HesitantFuzzySet U) (x : U) : ℝ := (H x).upperBound

@[simp] theorem lowerBound_apply (H : HesitantFuzzySet U) (x : U) :
    H.lowerBound x = (H x).lowerBound := by rfl

@[simp] theorem upperBound_apply (H : HesitantFuzzySet U) (x : U) :
    H.upperBound x = (H x).upperBound := by rfl

/-- The fuzzy set `H⁺ : FuzzySet U` assigning `H.upperBound x ∈ [0, 1]` to each `x ∈ U`
(used in the proof of Theorem 2.31). -/
@[expose] noncomputable def upperFuzzySet (H : HesitantFuzzySet U) : FuzzySet U :=
  ⟨fun x ↦ ⟨(H x).upperBound, (H x).upperBound_mem_Icc⟩⟩

/-- The fuzzy set `H⁻ : FuzzySet U` assigning `H.lowerBound x ∈ [0, 1]` to each `x ∈ U`
(used in the proof of Theorem 2.31). -/
@[expose] noncomputable def lowerFuzzySet (H : HesitantFuzzySet U) : FuzzySet U :=
  ⟨fun x ↦ ⟨(H x).lowerBound, (H x).lowerBound_mem_Icc⟩⟩

@[simp] theorem upperFuzzySet_apply (H : HesitantFuzzySet U) (x : U) :
    (H.upperFuzzySet x : ℝ) = (H x).upperBound := rfl

@[simp] theorem lowerFuzzySet_apply (H : HesitantFuzzySet U) (x : U) :
    (H.lowerFuzzySet x : ℝ) = (H x).lowerBound := rfl

/-- Pointwise union of two hesitant fuzzy sets on `U`. -/
@[expose] noncomputable def union (H₁ H₂ : HesitantFuzzySet U) : HesitantFuzzySet U :=
  fun x ↦ H₁ x ∪ H₂ x

/-- Pointwise intersection of two hesitant fuzzy sets on `U`. -/
@[expose] noncomputable def inter (H₁ H₂ : HesitantFuzzySet U) : HesitantFuzzySet U :=
  fun x ↦ H₁ x ∩ H₂ x

end HesitantFuzzySet

/-- Scoped union instance on `HesitantFuzzySet U`. -/
noncomputable scoped instance HesitantFuzzySet.instUnion {U : Type*} :
    Union (HesitantFuzzySet U) := ⟨HesitantFuzzySet.union⟩

/-- Scoped intersection instance on `HesitantFuzzySet U`. -/
noncomputable scoped instance HesitantFuzzySet.instInter {U : Type*} :
    Inter (HesitantFuzzySet U) := ⟨HesitantFuzzySet.inter⟩

namespace HesitantFuzzySet

variable {U : Type*}

@[simp] theorem union_apply (H₁ H₂ : HesitantFuzzySet U) (x : U) :
    (H₁ ∪ H₂) x = H₁ x ∪ H₂ x := by rfl

@[simp] theorem inter_apply (H₁ H₂ : HesitantFuzzySet U) (x : U) :
    (H₁ ∩ H₂) x = H₁ x ∩ H₂ x := by rfl

/-- Pointwise complement `Hᶜ` of a hesitant fuzzy set `H` on `U`. -/
@[expose] def compl (H : HesitantFuzzySet U) : HesitantFuzzySet U := fun x ↦ (H x).compl

@[simp] theorem compl_apply (H : HesitantFuzzySet U) (x : U) : H.compl x = (H x).compl := by rfl

/-- Possible inclusion `H₁ ⊂_p H₂`: `H₁(x) ⊂_p H₂(x)` for all `x ∈ U`. -/
@[expose] def SubsetP (H₁ H₂ : HesitantFuzzySet U) : Prop := ∀ x : U, (H₁ x).SubsetP (H₂ x)

/-- Possible equivalence `H₁ =_p H₂`: `H₁ ⊂_p H₂` and `H₂ ⊂_p H₁`. -/
@[expose] def EqP (H₁ H₂ : HesitantFuzzySet U) : Prop := H₁.SubsetP H₂ ∧ H₂.SubsetP H₁

/-- Acceptable inclusion `H₁ ⊂_a H₂`: `H₁(x) ⊂_a H₂(x)` for all `x ∈ U`. -/
@[expose] def SubsetA (H₁ H₂ : HesitantFuzzySet U) : Prop := ∀ x : U, (H₁ x).SubsetA (H₂ x)

/-- Acceptable equivalence `H₁ =_a H₂`: `H₁ ⊂_a H₂` and `H₂ ⊂_a H₁`. -/
@[expose] def EqA (H₁ H₂ : HesitantFuzzySet U) : Prop := H₁.SubsetA H₂ ∧ H₂.SubsetA H₁

/-- Mean-value inclusion `H₁ ⊂_m H₂`: `H₁(x) ⊂_m H₂(x)` for all `x ∈ U`. -/
@[expose] def SubsetM (H₁ H₂ : HesitantFuzzySet U) : Prop := ∀ x : U, (H₁ x).SubsetM (H₂ x)

/-- Mean-value equivalence `H₁ =_m H₂`: `H₁ ⊂_m H₂` and `H₂ ⊂_m H₁`. -/
@[expose] def EqM (H₁ H₂ : HesitantFuzzySet U) : Prop := H₁.SubsetM H₂ ∧ H₂.SubsetM H₁

/-- Strongly credible inclusion `H₁ ⊂_s H₂`: `H₁(x) ⊂_s H₂(x)` for all `x ∈ U`. -/
@[expose] def SubsetS (H₁ H₂ : HesitantFuzzySet U) : Prop := ∀ x : U, (H₁ x).SubsetS (H₂ x)

/-- Strongly credible equivalence `H₁ =_s H₂`: `H₁ ⊂_s H₂` and `H₂ ⊂_s H₁`. -/
@[expose] def EqS (H₁ H₂ : HesitantFuzzySet U) : Prop := H₁.SubsetS H₂ ∧ H₂.SubsetS H₁

/-- Truncated strongly credible inclusion `H₁ ⊂_t H₂`: `H₁(x) ⊂_t H₂(x)` for all `x ∈ U`. -/
@[expose] def SubsetT (H₁ H₂ : HesitantFuzzySet U) : Prop := ∀ x : U, (H₁ x).SubsetT (H₂ x)

/-- Necessary inclusion `H₁ ⊂_n H₂`: `H₁(x) ⊂_n H₂(x)` for all `x ∈ U`. -/
@[expose] def SubsetN (H₁ H₂ : HesitantFuzzySet U) : Prop := ∀ x : U, (H₁ x).SubsetN (H₂ x)

/-- Necessary equivalence `H₁ =_n H₂`: `H₁ ⊂_n H₂` and `H₂ ⊂_n H₁`. -/
@[expose] def EqN (H₁ H₂ : HesitantFuzzySet U) : Prop := H₁.SubsetN H₂ ∧ H₂.SubsetN H₁

/-- Pointwise disjunctive `s`-or-`t` inclusion `H₁ ⊂_{sot} H₂`: `H₁(x) ⊂_s H₂(x)` or
`H₁(x) ⊂_t H₂(x)` for all `x ∈ U`. -/
@[expose] def SubsetSOT (H₁ H₂ : HesitantFuzzySet U) : Prop := ∀ x : U, (H₁ x).SubsetSOT (H₂ x)

end HesitantFuzzySet

/-! ### Symbols (1)–(2): Sequence Domination -/

/-- Symbol (1) `W ≼ W'`: two equal-length sequences satisfy `W[i] ≤ W'[i]` at every index. -/
@[expose] def SeqLe (W W' : List ℝ) : Prop :=
  W.length = W'.length ∧
    ∀ (i : ℕ) (hi : i < min W.length W'.length), W[i]'(by omega) ≤ W'[i]'(by omega)

/-- Symbol (1) on multisets: `s₁ ≼ s₂` compares their descending sorted sequences. -/
@[expose] def MultisetSeqLe (s₁ s₂ : Multiset ℝ) : Prop :=
  SeqLe (s₁.sort (· ≥ ·)) (s₂.sort (· ≥ ·))

end Papers.arxiv_2311_04256
