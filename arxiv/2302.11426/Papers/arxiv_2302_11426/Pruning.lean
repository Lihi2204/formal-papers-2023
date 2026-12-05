module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tai Dinh, Philippe Fournier-Viger, Huynh
   Van Hong, "Mining compact high utility sequential patterns", arXiv:2302.11426,
   https://arxiv.org/abs/2302.11426. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11426.Utilities
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

/-!
# Concatenation, Utility Upper Bounds, Pruning Theorems, and Closure Properties

This module formalizes Definitions 19–22 and Theorems 1–3 from Section 3 of
Tai Dinh, Philippe Fournier-Viger, and Huynh Van Hong,
*Mining compact high utility sequential patterns* (`arXiv:2302.11426`, `main.tex:375-445`),
together with the LQS-tree reachability and maximal-closure representation theorems.

## Main definitions

* `Pattern.iExtend`, `Pattern.sExtend`, `IsOneStepExt`, `IsProperDescendant`, `IsDescendant` —
  I-Extension, S-Extension, and LQS-tree descendant relations (Definition 19, `main.tex:375-384`).
* `swu` — sequence-weighted utilization `SWU(t)` (Definition 20, `main.tex:387-393`).
* `peuAtEnding`, `peuInSeq`, `peu` — prefix extension utility `PEU(t)`
  (Definition 21, `main.tex:402-419`).
* `rsuInSeq`, `rsu` — parent-relative reduced sequence utility `RSU(t₀, t)`
  (Definition 22, `main.tex:421-435`).
* `maxSeqLength` — maximum q-sequence length across a dataset.

## Main results

* `swu_antitone` — Theorem 1 (, `main.tex:396-399`): sequence weighted
  downward closure property (`t₁ ≤ t₂ → SWU(t₂) ≤ SWU(t₁)`).
* `dbMaxUtil_le_swu`, `not_isHUSP_of_swu_lt`, `not_isCHUSP_of_swu_lt` — SWU pruning soundness.
* `dbMaxUtil_le_peu_of_isProperDescendant`, `not_isHUSP_of_peu_lt`, `not_isCHUSP_of_peu_lt` —
  Theorem 2 (PEU part, `main.tex:436-439`, repaired to proper LQS-tree descendants).
* `dbMaxUtil_le_rsu_of_isDescendant`, `not_isHUSP_of_rsu_lt`, `not_isCHUSP_of_rsu_lt` —
  Theorem 2 (RSU part, `main.tex:436-439`, repaired to parent-relative LQS-tree descendants).
* `not_isFHUSP_of_support_lt`, `not_isCHUSP_of_support_lt` — Theorem 3
  (, `main.tex:441-445`): minimum support-based pruning (MSP).
* `exists_singleton_isDescendant` — every pattern is reachable in the LQS-tree from a 1-item root.
* `exists_isCHUSP_ge_of_isFHUSP` — maximal closure property of CHUSPs among FHUSPs.
-/

public section

namespace Papers.arxiv_2302_11426

/-! ### Concatenation (I-Extension and S-Extension) and LQS-tree structure (Definition 19) -/

section Concatenation

variable {ι : Type*} [LinearOrder ι]

/-- Append an item strictly larger than `X.lastItem` to a strictly sorted itemset `X`. -/
@[expose]
def Itemset.appendMax (X : Itemset ι) (i : ι) (hi : X.lastItem < i) : Itemset ι where
  items := X.items ++ [i]
  nonempty := by simp
  sorted := by
    rw [List.pairwise_append]
    refine ⟨X.sorted, List.pairwise_singleton _ i, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.mp hy]
    exact lt_of_le_of_lt (X.le_lastItem_of_mem hx) hi

@[simp]
theorem Itemset.appendMax_items (X : Itemset ι) (i : ι) (hi : X.lastItem < i) :
    (X.appendMax i hi).items = X.items ++ [i] :=
  rfl

theorem Itemset.length_appendMax (X : Itemset ι) (i : ι) (hi : X.lastItem < i) :
    (X.appendMax i hi).length = X.length + 1 := by
  rw [Itemset.length_eq_items_length, Itemset.length_eq_items_length, Itemset.appendMax_items]
  simp

theorem Itemset.lastItem_appendMax (X : Itemset ι) (i : ι) (hi : X.lastItem < i) :
    (X.appendMax i hi).lastItem = i := by
  rw [Itemset.lastItem_eq_getLast]
  simp [Itemset.appendMax]

theorem Itemset.lt_appendMax (X : Itemset ι) (i : ι) (hi : X.lastItem < i) :
    X < X.appendMax i hi := by
  refine lt_of_le_of_ne (List.sublist_append_left X.items [i]) fun hEq ↦ ?_
  have hlen := congrArg Itemset.length hEq
  rw [Itemset.length_appendMax] at hlen
  omega

/-- Definition 19 (`main.tex:375-384`): canonical I-Extension inserting an item `i > t.lastItem`
into the last itemset of pattern `t`. -/
@[expose]
def Pattern.iExtend (t : Pattern ι) (i : ι) (hi : t.lastItem < i) : Pattern ι where
  itemsets := t.itemsets.dropLast ++ [t.lastItemset.appendMax i hi]
  nonempty := by simp

/-- Definition 19 (`main.tex:375-384`): S-Extension appending a new 1-itemset `[i]` at the end
of pattern `t`. -/
@[expose]
def Pattern.sExtend (t : Pattern ι) (i : ι) : Pattern ι where
  itemsets := t.itemsets ++ [Itemset.singleton i]
  nonempty := by simp

theorem Pattern.itemsets_eq_dropLast_append (t : Pattern ι) :
    t.itemsets = t.itemsets.dropLast ++ [t.lastItemset] :=
  (List.dropLast_append_getLast t.nonempty).symm

theorem Pattern.size_iExtend (t : Pattern ι) (i : ι) (hi : t.lastItem < i) :
    (t.iExtend i hi).size = t.size := by
  have hpos : 0 < t.itemsets.length := t.size_pos
  rw [Pattern.size_eq_itemsets_length, Pattern.size_eq_itemsets_length]
  simp only [Pattern.iExtend, List.length_append, List.length_dropLast, List.length_singleton]
  omega

theorem Pattern.size_sExtend (t : Pattern ι) (i : ι) :
    (t.sExtend i).size = t.size + 1 := by
  rw [Pattern.size_eq_itemsets_length, Pattern.size_eq_itemsets_length]
  simp [Pattern.sExtend]

theorem Pattern.length_iExtend (t : Pattern ι) (i : ι) (hi : t.lastItem < i) :
    (t.iExtend i hi).length = t.length + 1 := by
  rw [Pattern.length_eq_sum, Pattern.length_eq_sum]
  conv_rhs => rw [t.itemsets_eq_dropLast_append]
  have hlen := Itemset.length_appendMax t.lastItemset i hi
  simp only [Pattern.iExtend, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton]
  omega

theorem Pattern.length_sExtend (t : Pattern ι) (i : ι) :
    (t.sExtend i).length = t.length + 1 := by
  rw [Pattern.length_eq_sum, Pattern.length_eq_sum]
  simp [Pattern.sExtend]

theorem Pattern.lastItemset_iExtend (t : Pattern ι) (i : ι) (hi : t.lastItem < i) :
    (t.iExtend i hi).lastItemset = t.lastItemset.appendMax i hi := by
  rw [Pattern.lastItemset_eq_getLast]
  simp [Pattern.iExtend]

theorem Pattern.lastItem_iExtend (t : Pattern ι) (i : ι) (hi : t.lastItem < i) :
    (t.iExtend i hi).lastItem = i := by
  rw [Pattern.lastItem_eq_lastItemset, Pattern.lastItemset_iExtend]
  exact Itemset.lastItem_appendMax t.lastItemset i hi

theorem Pattern.lastItemset_sExtend (t : Pattern ι) (i : ι) :
    (t.sExtend i).lastItemset = Itemset.singleton i := by
  rw [Pattern.lastItemset_eq_getLast]
  simp [Pattern.sExtend]

theorem Pattern.lastItem_sExtend (t : Pattern ι) (i : ι) :
    (t.sExtend i).lastItem = i := by
  rw [Pattern.lastItem_eq_lastItemset, Pattern.lastItemset_sExtend, Itemset.singleton_lastItem]

/-- Indexing an I-Extended pattern at any non-final position returns the original itemset. -/
theorem Pattern.getElem_iExtend_of_lt (t : Pattern ι) (i : ι) (hi : t.lastItem < i)
    {k : ℕ} (hk : k < t.size - 1) :
    (t.iExtend i hi).itemsets[k]'(by
      change k < (t.iExtend i hi).size; rw [t.size_iExtend]; omega) =
      t.itemsets[k]'(by change k < t.size; omega) := by
  have hdl : k < t.itemsets.dropLast.length := by rw [List.length_dropLast]; exact hk
  simp only [Pattern.iExtend, List.getElem_append_left hdl, List.getElem_dropLast]

/-- Indexing an I-Extended pattern at its final position returns `t.lastItemset.appendMax i hi`. -/
theorem Pattern.getElem_iExtend_last (t : Pattern ι) (i : ι) (hi : t.lastItem < i) :
    (t.iExtend i hi).itemsets[t.size - 1]'(by
      change t.size - 1 < (t.iExtend i hi).size
      rw [t.size_iExtend]
      exact Nat.sub_lt t.size_pos Nat.one_pos) =
      t.lastItemset.appendMax i hi := by
  have hge : t.itemsets.dropLast.length ≤ t.size - 1 := by
    rw [List.length_dropLast]; exact le_rfl
  simp only [Pattern.iExtend, List.getElem_append_right hge, List.length_dropLast,
    List.getElem_singleton]

/-- Indexing an S-Extended pattern at any prefix position returns the original itemset. -/
theorem Pattern.getElem_sExtend_of_lt (t : Pattern ι) (i : ι) {k : ℕ} (hk : k < t.size) :
    (t.sExtend i).itemsets[k]'(by
      change k < (t.sExtend i).size; rw [t.size_sExtend]; exact Nat.lt_succ_of_lt hk) =
      t.itemsets[k]'hk := by
  simp only [Pattern.sExtend, List.getElem_append_left hk]

/-- Indexing an S-Extended pattern at its final position returns `Itemset.singleton i`. -/
theorem Pattern.getElem_sExtend_last (t : Pattern ι) (i : ι) :
    (t.sExtend i).itemsets[t.size]'(by
      change t.size < (t.sExtend i).size; rw [t.size_sExtend]; exact Nat.lt_succ_self _) =
      Itemset.singleton i := by
  simp only [Pattern.sExtend, t.size_eq_itemsets_length, List.getElem_append_right le_rfl,
    Nat.sub_self, List.getElem_singleton]

theorem Pattern.lt_iExtend (t : Pattern ι) (i : ι) (hi : t.lastItem < i) :
    t < t.iExtend i hi := by
  refine lt_of_le_of_ne ?_ fun hEq ↦ ?_
  · rw [Pattern.le_iff_exists_embedding]
    refine ⟨fun k ↦ Fin.cast (t.size_iExtend i hi).symm k, fun _ _ hab ↦ hab, fun k ↦ ?_⟩
    change t.itemsets[k.val]'k.isLt ≤
      (t.iExtend i hi).itemsets[k.val]'(by
        change k.val < (t.iExtend i hi).size; rw [t.size_iExtend]; exact k.isLt)
    by_cases hlast : k.val < t.size - 1
    · exact le_of_eq (Pattern.getElem_iExtend_of_lt t i hi hlast).symm
    · have hkeq : k.val = t.size - 1 := by have := k.isLt; omega
      have hget0 : t.itemsets[k.val]'k.isLt = t.lastItemset := by
        rw [Pattern.lastItemset_eq_getElem]
        congr 1
      have hget1 : (t.iExtend i hi).itemsets[k.val]'(by
          change k.val < (t.iExtend i hi).size; rw [t.size_iExtend]; exact k.isLt) =
          t.lastItemset.appendMax i hi := by
        simpa [hkeq] using Pattern.getElem_iExtend_last t i hi
      rw [hget0, hget1]
      exact (Itemset.lt_appendMax t.lastItemset i hi).le
  · have hlen := congrArg Pattern.length hEq
    rw [Pattern.length_iExtend] at hlen
    omega

theorem Pattern.lt_sExtend (t : Pattern ι) (i : ι) : t < t.sExtend i := by
  refine lt_of_le_of_ne ?_ fun hEq ↦ ?_
  · rw [Pattern.le_iff_exists_embedding]
    refine ⟨fun k ↦ ⟨k.val, by rw [Pattern.size_sExtend]; exact Nat.lt_succ_of_lt k.isLt⟩,
      fun _ _ hab ↦ hab, fun k ↦ ?_⟩
    change t.itemsets[k.val]'k.isLt ≤
      (t.sExtend i).itemsets[k.val]'(by
        change k.val < (t.sExtend i).size; rw [t.size_sExtend]; exact Nat.lt_succ_of_lt k.isLt)
    rw [Pattern.getElem_sExtend_of_lt t i k.isLt]
  · have hlen := congrArg Pattern.length hEq
    rw [Pattern.length_sExtend] at hlen
    omega

/-- One step of canonical LQS-tree extension: either a canonical I-Extension or an S-Extension
(`main.tex:375-384`). -/
def IsOneStepExt (t t' : Pattern ι) : Prop :=
  (∃ (i : ι) (hi : t.lastItem < i), t' = t.iExtend i hi) ∨ (∃ i : ι, t' = t.sExtend i)

/-- Proper descendant relation in the LQS-tree (`≥ 1` canonical I-Extensions or S-Extensions). -/
def IsProperDescendant (t t' : Pattern ι) : Prop :=
  Relation.TransGen IsOneStepExt t t'

/-- Reflexive-transitive descendant relation in the LQS-tree (`≥ 0` canonical extensions). -/
def IsDescendant (t t' : Pattern ι) : Prop :=
  Relation.ReflTransGen IsOneStepExt t t'

/-- Characterization of `IsOneStepExt`. -/
theorem isOneStepExt_iff {t t' : Pattern ι} :
    IsOneStepExt t t' ↔
      (∃ (i : ι) (hi : t.lastItem < i), t' = t.iExtend i hi) ∨ (∃ i : ι, t' = t.sExtend i) :=
  Iff.rfl

theorem isOneStepExt_lt {t t' : Pattern ι} (h : IsOneStepExt t t') : t < t' := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
  · exact t.lt_iExtend i hi
  · exact t.lt_sExtend i

theorem length_of_isOneStepExt {t t' : Pattern ι} (h : IsOneStepExt t t') :
    t'.length = t.length + 1 := by
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
  · exact t.length_iExtend i hi
  · exact t.length_sExtend i

theorem isProperDescendant_lt {t t' : Pattern ι} (h : IsProperDescendant t t') : t < t' := by
  induction h with
  | single hstep => exact isOneStepExt_lt hstep
  | tail _ hstep ih => exact lt_trans ih (isOneStepExt_lt hstep)

theorem isDescendant_le {t t' : Pattern ι} (h : IsDescendant t t') : t ≤ t' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (isOneStepExt_lt hstep).le

theorem isProperDescendant_of_isProperDescendant_of_isDescendant {t₀ t t' : Pattern ι}
    (h1 : IsProperDescendant t₀ t) (h2 : IsDescendant t t') :
    IsProperDescendant t₀ t' := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact Relation.TransGen.tail ih hstep

theorem isDescendant_refl (t : Pattern ι) : IsDescendant t t :=
  Relation.ReflTransGen.refl

theorem isDescendant_of_isOneStepExt {t t' : Pattern ι} (h : IsOneStepExt t t') :
    IsDescendant t t' :=
  Relation.ReflTransGen.single h

theorem isProperDescendant_of_isOneStepExt {t t' : Pattern ι} (h : IsOneStepExt t t') :
    IsProperDescendant t t' :=
  Relation.TransGen.single h

theorem isDescendant_trans {t₁ t₂ t₃ : Pattern ι}
    (h12 : IsDescendant t₁ t₂) (h23 : IsDescendant t₂ t₃) : IsDescendant t₁ t₃ :=
  Relation.ReflTransGen.trans h12 h23

theorem isDescendant_of_isProperDescendant {t t' : Pattern ι} (h : IsProperDescendant t t') :
    IsDescendant t t' :=
  Relation.TransGen.to_reflTransGen h

theorem isProperDescendant_head {t c : Pattern ι} (h : IsProperDescendant t c) :
    ∃ t₁ : Pattern ι, IsOneStepExt t t₁ ∧ (t₁ = c ∨ IsProperDescendant t₁ c) := by
  induction h using Relation.TransGen.head_induction_on with
  | single hstep => exact ⟨c, hstep, Or.inl rfl⟩
  | head hstep hrest _ => exact ⟨_, hstep, Or.inr hrest⟩

theorem isDescendant_head {t c : Pattern ι} (h : IsDescendant t c) :
    t = c ∨ ∃ t₁ : Pattern ι, IsOneStepExt t t₁ ∧ IsDescendant t₁ c :=
  Relation.ReflTransGen.cases_head h

/-- Every 1-item pattern equals `Pattern.singleton t.firstItem`. -/
theorem Pattern.eq_singleton_of_length_eq_one {t : Pattern ι} (h : t.length = 1) :
    t = Pattern.singleton t.firstItem := by
  rcases t with ⟨itemsets, hne⟩
  cases itemsets with
  | nil => exact False.elim (hne rfl)
  | cons X xs =>
    cases xs with
    | nil =>
      rcases X with ⟨items, hXne, hXsort⟩
      cases items with
      | nil => exact False.elim (hXne rfl)
      | cons a as =>
        cases as with
        | nil =>
          apply Pattern.ext
          rw [Pattern.singleton_itemsets, Pattern.firstItem_eq_head]
          simp only [List.head_cons, Itemset.firstItem_eq_head]
          congr 1
        | cons b bs =>
          rw [Pattern.length_eq_sum] at h
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            Itemset.length_eq_items_length, List.length_cons] at h
          omega
    | cons Y ys =>
      have hX := X.length_pos
      have hY := Y.length_pos
      rw [Pattern.length_eq_sum] at h
      simp only [List.map_cons, List.sum_cons] at h
      omega

/-- Every pattern of length `> 1` has a canonical parent in the LQS-tree. -/
theorem exists_isOneStepExt_of_one_lt_length {t : Pattern ι} (h : 1 < t.length) :
    ∃ t₀ : Pattern ι, IsOneStepExt t₀ t := by
  by_cases hlast : 1 < t.lastItemset.length
  · have hdl_ne : t.lastItemset.items.dropLast ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_dropLast, List.length_nil] at hlen
      change 1 < t.lastItemset.items.length at hlast
      omega
    let X₀ : Itemset ι :=
      ⟨t.lastItemset.items.dropLast, hdl_ne, t.lastItemset.sorted.sublist (List.dropLast_sublist _)⟩
    let t₀ : Pattern ι := ⟨t.itemsets.dropLast ++ [X₀], by simp⟩
    have hlast_t₀ : t₀.lastItemset = X₀ := by
      rw [Pattern.lastItemset_eq_getLast]
      simp [t₀]
    have hlt : t₀.lastItem < t.lastItem := by
      change t₀.lastItemset.lastItem < t.lastItem
      rw [hlast_t₀]
      have hmem : X₀.lastItem ∈ X₀.items := X₀.lastItem_mem
      have hsplit : t.lastItemset.items = X₀.items ++ [t.lastItem] :=
        (List.dropLast_append_getLast t.lastItemset.nonempty).symm
      have hpw := t.lastItemset.sorted
      rw [hsplit, List.pairwise_append] at hpw
      exact hpw.2.2 X₀.lastItem hmem t.lastItem (List.mem_singleton_self _)
    refine ⟨t₀, Or.inl ⟨t.lastItem, hlt, ?_⟩⟩
    apply Pattern.ext
    have hdl_t₀ : t₀.itemsets.dropLast = t.itemsets.dropLast := by
      simp [t₀]
    have hlast_eq : t₀.lastItemset.appendMax t.lastItem hlt = t.lastItemset := by
      apply Itemset.ext
      change t₀.lastItemset.items ++ [t.lastItem] = t.lastItemset.items
      rw [hlast_t₀]
      exact List.dropLast_append_getLast t.lastItemset.nonempty
    simp only [Pattern.iExtend, hdl_t₀, hlast_eq]
    exact t.itemsets_eq_dropLast_append
  · have hlen1 : t.lastItemset.length = 1 := by
      have := t.lastItemset.length_pos
      omega
    have hdl_ne : t.itemsets.dropLast ≠ [] := by
      intro hnil
      have h1 := t.itemsets_eq_dropLast_append
      rw [hnil, List.nil_append] at h1
      have hlen : t.length = t.lastItemset.length := by
        rw [Pattern.length_eq_sum, h1]
        simp
      omega
    let t₀ : Pattern ι := ⟨t.itemsets.dropLast, hdl_ne⟩
    have hlast_sing : t.lastItemset = Itemset.singleton t.lastItem := by
      rcases hX : t.lastItemset with ⟨items, hXne, hXsort⟩
      cases items with
      | nil => exact False.elim (hXne rfl)
      | cons a as =>
        cases as with
        | nil =>
          apply Itemset.ext
          rw [Itemset.singleton_items, Pattern.lastItem_eq_lastItemset, hX,
            Itemset.lastItem_eq_getLast]
          simp
        | cons b bs =>
          rw [hX, Itemset.length_eq_items_length] at hlen1
          simp at hlen1
    refine ⟨t₀, Or.inr ⟨t.lastItem, ?_⟩⟩
    apply Pattern.ext
    simp only [Pattern.sExtend, t₀, ← hlast_sing]
    exact t.itemsets_eq_dropLast_append

/-- Every pattern `t` is reachable in the LQS-tree from a 1-item singleton root. -/
theorem exists_singleton_isDescendant (t : Pattern ι) :
    ∃ i : ι, IsDescendant (Pattern.singleton i) t := by
  have hstrong : ∀ n : ℕ, ∀ t : Pattern ι, t.length = n →
      ∃ i : ι, IsDescendant (Pattern.singleton i) t := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht
      have hpos : 0 < t.length := t.length_pos
      by_cases h1 : t.length = 1
      · refine ⟨t.firstItem, ?_⟩
        rw [← Pattern.eq_singleton_of_length_eq_one h1]
        exact Relation.ReflTransGen.refl
      · have hgt : 1 < t.length := by omega
        rcases exists_isOneStepExt_of_one_lt_length hgt with ⟨t₀, hstep⟩
        have hlen0 : t₀.length < n := by
          have := length_of_isOneStepExt hstep
          omega
        rcases ih t₀.length hlen0 t₀ rfl with ⟨i, hdesc⟩
        exact ⟨i, Relation.ReflTransGen.tail hdesc hstep⟩
  exact hstrong t.length t rfl

end Concatenation

/-! ### SWU and Theorem 1 (Sequence Weighted Downward Closure, `main.tex:387-400`) -/

section SWU

variable {σ ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fintype σ]

/-- Definition 20 (`main.tex:387-393`): sequence-weighted utilization `SWU(t)` of pattern `t`
in `SDB`, summing `u(s)` over all q-sequences `s ∈ SDB` containing `t`. -/
@[expose]
def swu (db : SeqDB σ ι R) (t : Pattern ι) : R :=
  ∑ sid ∈ sidSet db t, qSeqUtil db.profit (db.seq sid)

/-- Theorem 1 (, `main.tex:396-399`): Sequence weighted downward closure
property — if `t₂` contains `t₁` (`t₁ ≤ t₂`), then `SWU(t₂) ≤ SWU(t₁)`. -/
theorem swu_antitone (db : SeqDB σ ι R) {t₁ t₂ : Pattern ι} (h : t₁ ≤ t₂) :
    swu db t₂ ≤ swu db t₁ :=
  Finset.sum_le_sum_of_subset_of_nonneg (sidSet_antitone db h) fun sid _ _ ↦
    qSeqUtil_nonneg db.profit_pos (db.seq sid)

/-- Utility upper bound: `u_max(t) ≤ SWU(t)` for every pattern `t`. -/
theorem dbMaxUtil_le_swu (db : SeqDB σ ι R) (t : Pattern ι) :
    dbMaxUtil db t ≤ swu db t := by
  rw [dbMaxUtil_eq_sum_sidSet]
  exact Finset.sum_le_sum fun sid _ ↦ seqMaxUtil_le_qSeqUtil db.profit_pos t (db.seq sid)

/-- SWU pruning soundness (`main.tex:400`): if `SWU(t₁) < minUtil`, then no super-sequence `t₂`
of `t₁` (including `t₁` itself) can be a HUSP. -/
theorem not_isHUSP_of_swu_lt {db : SeqDB σ ι R} {minUtil : R} {t₁ t₂ : Pattern ι}
    (h : t₁ ≤ t₂) (hswu : swu db t₁ < minUtil) : ¬ IsHUSP db minUtil t₂ := by
  intro hhusp
  have hle : minUtil ≤ swu db t₁ :=
    le_trans (isHUSP_iff.mp hhusp) (le_trans (dbMaxUtil_le_swu db t₂) (swu_antitone db h))
  exact not_lt_of_ge hle hswu

/-- SWU pruning soundness for CHUSPs. -/
theorem not_isCHUSP_of_swu_lt {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ} {t₁ t₂ : Pattern ι}
    (h : t₁ ≤ t₂) (hswu : swu db t₁ < minUtil) : ¬ IsCHUSP db minUtil minSup t₂ :=
  fun hc ↦ not_isHUSP_of_swu_lt h hswu (isFHUSP_iff.mp (isCHUSP_iff.mp hc).1).1

end SWU

/-! ### Occurrence prefix decomposition for I-Extension and S-Extension -/

section PrefixDecomp

variable {ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R]

/-- Restricting a q-itemset `X` to `T.appendMax i hi` adds `qItemsetItemUtil p X i` to the
utility of restricting `X` to `T`. -/
theorem qItemsetUtil_restrict_appendMax (p : ι → R) (X : QItemset ι R) (T : Itemset ι)
    (i : ι) (hi : T.lastItem < i) (hT : T ≤ X.toItemset)
    (hTi : T.appendMax i hi ≤ X.toItemset) :
    qItemsetUtil p (restrictQItemset X (T.appendMax i hi) hTi) =
      qItemsetUtil p (restrictQItemset X T hT) + qItemsetItemUtil p X i := by
  have hdisj : ∀ x ∈ X.items, ¬ (x.item ∈ T.items ∧ x.item = i) := by
    intro x _ ⟨hxT, hxi⟩
    have hle := T.le_lastItem_of_mem hxT
    rw [hxi] at hle
    exact not_lt_of_ge hle hi
  have hmem_or : ∀ x : QItem ι R,
      (x.item ∈ (T.appendMax i hi).items) ↔ (x.item ∈ T.items ∨ x.item = i) := by
    intro x
    simp [Itemset.appendMax]
  have hsum : ∀ l : List (QItem ι R),
      (∀ x ∈ l, ¬ (x.item ∈ T.items ∧ x.item = i)) →
      ((l.filter (fun x ↦ decide (x.item ∈ (T.appendMax i hi).items))).map (qItemUtil p)).sum =
        ((l.filter (fun x ↦ decide (x.item ∈ T.items))).map (qItemUtil p)).sum +
          ((l.filter (fun x ↦ decide (x.item = i))).map (qItemUtil p)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hxs : ∀ y ∈ xs, ¬ (y.item ∈ T.items ∧ y.item = i) :=
        fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      have hx0 := hl x List.mem_cons_self
      have hih := ih hxs
      simp only [List.filter_cons]
      by_cases hxT : x.item ∈ T.items
      · have hxi : x.item ≠ i := fun h ↦ hx0 ⟨hxT, h⟩
        have hxTi : x.item ∈ (T.appendMax i hi).items := (hmem_or x).mpr (Or.inl hxT)
        simp only [hxTi, hxT, hxi, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
          List.map_cons, List.sum_cons, hih, add_assoc]
      · by_cases hxi : x.item = i
        · have hxTi : x.item ∈ (T.appendMax i hi).items := (hmem_or x).mpr (Or.inr hxi)
          have h1 : decide (x.item ∈ (T.appendMax i hi).items) = true := decide_eq_true hxTi
          have h2 : decide (x.item ∈ T.items) = false := decide_eq_false hxT
          have h3 : decide (x.item = i) = true := decide_eq_true hxi
          simp only [h1, h2, h3, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons, hih]
          rw [add_left_comm]
        · have hxTi : x.item ∉ (T.appendMax i hi).items := by
            rw [hmem_or]; tauto
          simp only [hxTi, hxT, hxi, decide_false, Bool.false_eq_true, ↓reduceIte, hih]
  exact hsum X.items hdisj

/-- Decomposing an occurrence of `t.iExtend i hi` into its prefix occurrence of `t` with the
same transaction indices and added utility `qItemsetItemUtil p s.itemsets[endingTid] i`. -/
theorem occurrence_iExtend_decomp (p : ι → R) {t : Pattern ι} {s : QSeq ι R}
    {i : ι} {hi : t.lastItem < i} (occ' : Occurrence (t.iExtend i hi) s) :
    ∃ occ : Occurrence t s,
      occ.tids = occ'.tids ∧
      occ.endingTid = occ'.endingTid ∧
      i ∈ (s.itemsets[occ'.endingTid]).toItemset.items ∧
      occ'.util p = occ.util p + qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i := by
  have hsz : (t.iExtend i hi).size = t.size := t.size_iExtend i hi
  have hlen : occ'.tids.length = t.size := occ'.length_eq.trans hsz
  have hsub : ∀ k : Fin t.size,
      t.itemsets[k] ≤ (s.itemsets[occ'.tids[k.val]'(by rw [hlen]; exact k.isLt)]).toItemset := by
    intro k
    have hk' : k.val < (t.iExtend i hi).size := by rw [hsz]; exact k.isLt
    have h1 := occ'.subset ⟨k.val, hk'⟩
    have hle : t.itemsets[k.val]'k.isLt ≤ (t.iExtend i hi).itemsets[k.val]'hk' := by
      by_cases hlast : k.val < t.size - 1
      · exact le_of_eq (Pattern.getElem_iExtend_of_lt t i hi hlast).symm
      · have hkeq : k.val = t.size - 1 := by have := k.isLt; omega
        have hget0 : t.itemsets[k.val]'k.isLt = t.lastItemset := by
          rw [Pattern.lastItemset_eq_getElem]
          congr 1
        have hget1 : (t.iExtend i hi).itemsets[k.val]'hk' = t.lastItemset.appendMax i hi := by
          simpa [hkeq] using Pattern.getElem_iExtend_last t i hi
        rw [hget0, hget1]
        exact (Itemset.lt_appendMax t.lastItemset i hi).le
    exact hle.trans h1
  let occ : Occurrence t s := ⟨occ'.tids, hlen, occ'.strictMono, hsub⟩
  have hend : occ.endingTid = occ'.endingTid := rfl
  have hlast_idx : t.size - 1 < (t.iExtend i hi).size := by
    rw [hsz]; exact Nat.sub_lt t.size_pos Nat.one_pos
  have hlast_get : (t.iExtend i hi).itemsets[t.size - 1]'hlast_idx =
      t.lastItemset.appendMax i hi :=
    Pattern.getElem_iExtend_last t i hi
  have hlast_sub : t.lastItemset.appendMax i hi ≤ (s.itemsets[occ'.endingTid]).toItemset := by
    have h1 := occ'.subset ⟨t.size - 1, hlast_idx⟩
    have htid_eq : occ'.tidAt ⟨t.size - 1, hlast_idx⟩ = occ'.endingTid := by
      rw [occ'.endingTid_eq_tidAt, Occurrence.tidAt_eq_getElem, Occurrence.tidAt_eq_getElem]
      simp [hsz]
    change (t.iExtend i hi).itemsets[t.size - 1]'hlast_idx ≤
      (s.itemsets[occ'.tidAt ⟨t.size - 1, hlast_idx⟩]).toItemset at h1
    rwa [hlast_get, htid_eq] at h1
  have himem : i ∈ (s.itemsets[occ'.endingTid]).toItemset.items :=
    (Itemset.le_iff_subset.mp hlast_sub) i (by simp [Itemset.appendMax])
  refine ⟨occ, rfl, hend, himem, ?_⟩
  rw [occ'.util_eq_sum, occ.util_eq_sum]
  let f : Fin t.size → R := fun k ↦
    qItemsetUtil p
      (restrictQItemset (s.itemsets[occ'.tidAt (Fin.cast hsz.symm k)])
        ((t.iExtend i hi).itemsets[Fin.cast hsz.symm k])
        (occ'.subset (Fin.cast hsz.symm k)))
  have hequiv : ∑ k : Fin (t.iExtend i hi).size,
      qItemsetUtil p (restrictQItemset (s.itemsets[occ'.tidAt k]) ((t.iExtend i hi).itemsets[k])
        (occ'.subset k)) = ∑ k : Fin t.size, f k := by
    refine Fintype.sum_equiv (Fin.castOrderIso hsz).toEquiv _ _ fun k ↦ ?_
    rfl
  rw [hequiv]
  let lastK : Fin t.size := ⟨t.size - 1, Nat.sub_lt t.size_pos Nat.one_pos⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastK),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ lastK)]
  have hrest : ∑ k ∈ Finset.univ.erase lastK, f k =
      ∑ k ∈ Finset.univ.erase lastK,
        qItemsetUtil p
          (restrictQItemset (s.itemsets[occ.tidAt k]) (t.itemsets[k]) (occ.subset k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k.val ≠ t.size - 1 := fun hEq ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hEq)
    have hlt_k : k.val < t.size - 1 := by have := k.isLt; omega
    have htid_eq : occ'.tidAt (Fin.cast hsz.symm k) = occ.tidAt k := rfl
    have hget : (t.iExtend i hi).itemsets[Fin.cast hsz.symm k] = t.itemsets[k] :=
      Pattern.getElem_iExtend_of_lt t i hi hlt_k
    dsimp only [f]
    congr 1
    apply QItemset.ext
    simp [htid_eq, hget]
  rw [hrest]
  have hlast_tid : occ.tidAt lastK = occ'.endingTid := by
    rw [← hend, occ.endingTid_eq_tidAt]
  have hlast_tid' : occ'.tidAt (Fin.cast hsz.symm lastK) = occ'.endingTid := hlast_tid
  have hlast_t : t.itemsets[lastK] = t.lastItemset :=
    t.lastItemset_eq_getElem.symm
  have hlast_term :
      f lastK =
      qItemsetUtil p (restrictQItemset (s.itemsets[occ.tidAt lastK]) (t.itemsets[lastK])
        (occ.subset lastK)) + qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i := by
    have hT0 : t.lastItemset ≤ (s.itemsets[occ'.endingTid]).toItemset := by
      have h0 := occ.subset lastK
      change t.itemsets[lastK] ≤ (s.itemsets[occ.tidAt lastK]).toItemset at h0
      rwa [hlast_t, hlast_tid] at h0
    have hget' : (t.iExtend i hi).itemsets[Fin.cast hsz.symm lastK] =
        t.lastItemset.appendMax i hi := hlast_get
    have h1 : restrictQItemset (s.itemsets[occ'.tidAt (Fin.cast hsz.symm lastK)])
        ((t.iExtend i hi).itemsets[Fin.cast hsz.symm lastK])
        (occ'.subset (Fin.cast hsz.symm lastK)) =
        restrictQItemset (s.itemsets[occ'.endingTid]) (t.lastItemset.appendMax i hi) hlast_sub := by
      apply QItemset.ext
      simp [hlast_tid', hget']
    have h2 :
        restrictQItemset (s.itemsets[occ.tidAt lastK]) (t.itemsets[lastK]) (occ.subset lastK) =
          restrictQItemset (s.itemsets[occ'.endingTid]) t.lastItemset hT0 := by
      apply QItemset.ext
      simp [hlast_tid, hlast_t]
    dsimp only [f]
    calc
      qItemsetUtil p
          (restrictQItemset (s.itemsets[occ'.tidAt (Fin.cast hsz.symm lastK)])
            ((t.iExtend i hi).itemsets[Fin.cast hsz.symm lastK])
            (occ'.subset (Fin.cast hsz.symm lastK)))
        = qItemsetUtil p
            (restrictQItemset (s.itemsets[occ'.endingTid]) (t.lastItemset.appendMax i hi)
              hlast_sub) := congrArg (qItemsetUtil p) h1
      _ = qItemsetUtil p (restrictQItemset (s.itemsets[occ'.endingTid]) t.lastItemset hT0) +
            qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i :=
          qItemsetUtil_restrict_appendMax p (s.itemsets[occ'.endingTid]) t.lastItemset i hi hT0
            hlast_sub
      _ = qItemsetUtil p
            (restrictQItemset (s.itemsets[occ.tidAt lastK]) (t.itemsets[lastK])
              (occ.subset lastK)) +
            qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i := by
          rw [congrArg (qItemsetUtil p) h2]
  rw [hlast_term, add_right_comm]

/-- Decomposing an occurrence of `t.sExtend i` into its prefix occurrence of `t` ending at a
strictly earlier transaction index plus `qItemsetItemUtil p s.itemsets[endingTid] i`. -/
theorem occurrence_sExtend_decomp (p : ι → R) {t : Pattern ι} {s : QSeq ι R} {i : ι}
    (occ' : Occurrence (t.sExtend i) s) :
    ∃ occ : Occurrence t s,
      occ.tids = occ'.tids.dropLast ∧
      occ.endingTid < occ'.endingTid ∧
      i ∈ (s.itemsets[occ'.endingTid]).toItemset.items ∧
      occ'.util p = occ.util p + qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i := by
  have hsz : (t.sExtend i).size = t.size + 1 := t.size_sExtend i
  have hlen : occ'.tids.dropLast.length = t.size := by
    rw [List.length_dropLast, occ'.length_eq, hsz]
    omega
  have hsub : ∀ k : Fin t.size,
      t.itemsets[k] ≤
        (s.itemsets[occ'.tids.dropLast[k.val]'(by rw [hlen]; exact k.isLt)]).toItemset := by
    intro k
    have hk' : k.val < (t.sExtend i).size := by rw [hsz]; exact Nat.lt_succ_of_lt k.isLt
    have h1 := occ'.subset ⟨k.val, hk'⟩
    have hget : (t.sExtend i).itemsets[k.val]'hk' = t.itemsets[k.val]'k.isLt :=
      Pattern.getElem_sExtend_of_lt t i k.isLt
    have hdl : occ'.tids.dropLast[k.val]'(by rw [hlen]; exact k.isLt) =
        occ'.tids[k.val]'(by rw [occ'.length_eq]; exact hk') :=
      List.getElem_dropLast _
    have h1' : t.itemsets[k.val]'k.isLt ≤
        (s.itemsets[occ'.tids[k.val]'(by rw [occ'.length_eq]; exact hk')]).toItemset :=
      le_trans (le_of_eq hget.symm) h1
    have hEqS : (s.itemsets[occ'.tids.dropLast[k.val]'(by rw [hlen]; exact k.isLt)]).toItemset =
        (s.itemsets[occ'.tids[k.val]'(by rw [occ'.length_eq]; exact hk')]).toItemset :=
      congrArg (fun j : Fin s.size ↦ (s.itemsets[j]).toItemset) hdl
    exact le_trans h1' (le_of_eq hEqS.symm)
  let occ : Occurrence t s :=
    ⟨occ'.tids.dropLast, hlen, occ'.strictMono.sublist (List.dropLast_sublist _), hsub⟩
  have hlt_tid : occ.endingTid < occ'.endingTid := by
    rw [occ.endingTid_eq_tidAt, occ'.endingTid_eq_tidAt,
      Occurrence.tidAt_eq_getElem, Occurrence.tidAt_eq_getElem]
    have h1 :
        occ.tids[t.size - 1]'(by rw [occ.length_eq]; exact Nat.sub_lt t.size_pos Nat.one_pos) =
          occ'.tids[t.size - 1]'(by rw [occ'.length_eq, hsz]; omega) :=
      List.getElem_dropLast _
    have hsub_eq : (t.sExtend i).size - 1 = t.size := by rw [hsz]; omega
    have h2 : occ'.tids[(t.sExtend i).size - 1]'(by
        rw [occ'.length_eq]; exact Nat.sub_lt (t.sExtend i).size_pos Nat.one_pos) =
        occ'.tids[t.size]'(by rw [occ'.length_eq, hsz]; omega) := by
      simp [hsub_eq]
    rw [h1, h2]
    exact List.pairwise_iff_getElem.mp occ'.strictMono (t.size - 1) t.size
      (by rw [occ'.length_eq, hsz]; omega) (by rw [occ'.length_eq, hsz]; omega)
      (Nat.sub_lt t.size_pos Nat.one_pos)
  have hlast_idx : t.size < (t.sExtend i).size := by rw [hsz]; exact Nat.lt_succ_self _
  have hlast_get : (t.sExtend i).itemsets[t.size]'hlast_idx = Itemset.singleton i :=
    Pattern.getElem_sExtend_last t i
  have hlast_tid : occ'.tidAt ⟨t.size, hlast_idx⟩ = occ'.endingTid := by
    rw [occ'.endingTid_eq_tidAt, Occurrence.tidAt_eq_getElem, Occurrence.tidAt_eq_getElem]
    have hsub_eq : (t.sExtend i).size - 1 = t.size := by rw [hsz]; omega
    simp [hsub_eq]
  have hlast_sub : Itemset.singleton i ≤ (s.itemsets[occ'.endingTid]).toItemset := by
    have h1 := occ'.subset ⟨t.size, hlast_idx⟩
    change (t.sExtend i).itemsets[t.size]'hlast_idx ≤
      (s.itemsets[occ'.tidAt ⟨t.size, hlast_idx⟩]).toItemset at h1
    rwa [hlast_get, hlast_tid] at h1
  have himem : i ∈ (s.itemsets[occ'.endingTid]).toItemset.items :=
    (Itemset.le_iff_subset.mp hlast_sub) i (by simp)
  refine ⟨occ, rfl, hlt_tid, himem, ?_⟩
  rw [occ'.util_eq_sum, occ.util_eq_sum]
  let g : Fin (t.size + 1) → R := fun k ↦
    qItemsetUtil p
      (restrictQItemset (s.itemsets[occ'.tidAt (Fin.cast hsz.symm k)])
        ((t.sExtend i).itemsets[Fin.cast hsz.symm k])
        (occ'.subset (Fin.cast hsz.symm k)))
  have hcast : ∑ k : Fin (t.sExtend i).size,
      qItemsetUtil p (restrictQItemset (s.itemsets[occ'.tidAt k]) ((t.sExtend i).itemsets[k])
        (occ'.subset k)) = ∑ k : Fin (t.size + 1), g k := by
    refine Fintype.sum_equiv (Fin.castOrderIso hsz).toEquiv _ _ fun k ↦ ?_
    rfl
  rw [hcast, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htid_eq : occ'.tidAt (Fin.cast hsz.symm k.castSucc) = occ.tidAt k := by
      rw [Occurrence.tidAt_eq_getElem, Occurrence.tidAt_eq_getElem]
      exact (List.getElem_dropLast _).symm
    have hget : (t.sExtend i).itemsets[Fin.cast hsz.symm k.castSucc] = t.itemsets[k] :=
      Pattern.getElem_sExtend_of_lt t i k.isLt
    dsimp only [g]
    congr 1
    apply QItemset.ext
    simp [htid_eq, hget]
  · have hlast_eq : Fin.cast hsz.symm (Fin.last t.size) = ⟨t.size, hlast_idx⟩ := rfl
    have h1 : restrictQItemset (s.itemsets[occ'.tidAt (Fin.cast hsz.symm (Fin.last t.size))])
        ((t.sExtend i).itemsets[Fin.cast hsz.symm (Fin.last t.size)])
        (occ'.subset (Fin.cast hsz.symm (Fin.last t.size))) =
        restrictQItemset (s.itemsets[occ'.endingTid]) (Itemset.singleton i) hlast_sub := by
      apply QItemset.ext
      simp only [restrictQItemset_items, hlast_eq, hlast_tid]
      change (s.itemsets[occ'.endingTid]).items.filter
        (fun x ↦ decide (x.item ∈ ((t.sExtend i).itemsets[t.size]'hlast_idx).items)) =
        (s.itemsets[occ'.endingTid]).items.filter
          (fun x ↦ decide (x.item ∈ (Itemset.singleton i).items))
      rw [hlast_get]
    dsimp only [g]
    exact (congrArg (qItemsetUtil p) h1).trans
      (qItemsetUtil_restrictQItemset_singleton p _ i hlast_sub)

variable [IsStrictOrderedRing R]

/-- Combined single-step decomposition: any one-step LQS-tree extension `t → t'` decomposes an
occurrence `occ'` of `t'` into a prefix occurrence `occ` of `t` plus a positive increment `δ`
whose sum with `remUtil` at `occ'` is bounded by `remUtil` at `occ`. -/
theorem occurrence_oneStepExt_decomp {p : ι → R} (hp : ∀ i, 0 < p i)
    {t t' : Pattern ι} {s : QSeq ι R} (hstep : IsOneStepExt t t') (occ' : Occurrence t' s) :
    ∃ (occ : Occurrence t s) (δ : R),
      0 < δ ∧
      occ'.util p = occ.util p + δ ∧
      δ + remUtil p s occ'.endingTid t'.lastItem ≤ remUtil p s occ.endingTid t.lastItem := by
  rcases hstep with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
  · rcases occurrence_iExtend_decomp p occ' with ⟨occ, _, hend, himem, hutil⟩
    refine ⟨occ, qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i,
      qItemsetItemUtil_pos_of_mem hp himem, hutil, ?_⟩
    rw [Pattern.lastItem_iExtend]
    exact qItemsetItemUtil_add_remUtil_le hp s (Or.inr ⟨hend, hi⟩) himem
  · rcases occurrence_sExtend_decomp p occ' with ⟨occ, _, hlt, himem, hutil⟩
    refine ⟨occ, qItemsetItemUtil p (s.itemsets[occ'.endingTid]) i,
      qItemsetItemUtil_pos_of_mem hp himem, hutil, ?_⟩
    rw [Pattern.lastItem_sExtend]
    exact qItemsetItemUtil_add_remUtil_le hp s (Or.inl hlt) himem

/-- Transitive prefix decomposition for any proper LQS-tree descendant `t'` of `t`. -/
theorem occurrence_properDescendant_decomp {p : ι → R} (hp : ∀ i, 0 < p i)
    {t t' : Pattern ι} {s : QSeq ι R} (hdesc : IsProperDescendant t t')
    (occ' : Occurrence t' s) :
    ∃ (occ : Occurrence t s) (δ : R),
      0 < δ ∧
      occ'.util p = occ.util p + δ ∧
      δ + remUtil p s occ'.endingTid t'.lastItem ≤ remUtil p s occ.endingTid t.lastItem := by
  induction hdesc with
  | single hstep => exact occurrence_oneStepExt_decomp hp hstep occ'
  | tail _ hstep ih =>
    rcases occurrence_oneStepExt_decomp hp hstep occ' with ⟨occ₁, δ₂, hδ₂, hutil₂, hrem₂⟩
    rcases ih occ₁ with ⟨occ, δ₁, hδ₁, hutil₁, hrem₁⟩
    refine ⟨occ, δ₁ + δ₂, add_pos hδ₁ hδ₂, ?_, ?_⟩
    · rw [hutil₂, hutil₁, add_assoc]
    · calc
        (δ₁ + δ₂) + remUtil p s occ'.endingTid _
          = δ₁ + (δ₂ + remUtil p s occ'.endingTid _) := by rw [add_assoc]
        _ ≤ δ₁ + remUtil p s occ₁.endingTid _ := add_le_add_right hrem₂ δ₁
        _ ≤ remUtil p s occ.endingTid t.lastItem := hrem₁

end PrefixDecomp

/-! ### PEU, RSU, and Theorem 2 (Pruning Strategy by PEU and RSU, `main.tex:402-439`) -/

section PEU_RSU

variable {σ ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R]

/-- Definition 21 (`main.tex:409-412`): `PEU(t, i_{tid}, s)` at an ending transaction `tid`. -/
@[expose]
def peuAtEnding (p : ι → R) (t : Pattern ι) (s : QSeq ι R) (tid : Fin s.size) : R :=
  if 0 < remUtil p s tid t.lastItem then
    endingMaxUtil p t s tid + remUtil p s tid t.lastItem
  else 0

/-- Definition 21 (`main.tex:406`): `PEU(t, s) = max { PEU(t, i_k, s) : i_k ending q-item }`. -/
@[expose]
def peuInSeq (p : ι → R) (t : Pattern ι) (s : QSeq ι R) : R :=
  maxOrZero ((endingTids t s).image (fun tid ↦ peuAtEnding p t s tid))

/-- Definition 21 (`main.tex:416`): dataset-level `PEU(t) = ∑_{s contains t} PEU(t, s)`. -/
@[expose]
def peu [Fintype σ] (db : SeqDB σ ι R) (t : Pattern ι) : R :=
  ∑ sid ∈ sidSet db t, peuInSeq db.profit t (db.seq sid)

/-- Definition 22 (`main.tex:421-429`, parent-relative HUS-Span formulation):
`RSU(t₀, t, s) = PEU(t₀, s)` if `s` contains `t`, and `0` otherwise. -/
@[expose]
def rsuInSeq (p : ι → R) (t₀ t : Pattern ι) (s : QSeq ι R) : R :=
  if s.ContainsPattern t then peuInSeq p t₀ s else 0

/-- Definition 22 (`main.tex:430-433`): dataset-level `RSU(t₀, t) = ∑_{s contains t} PEU(t₀, s)`. -/
@[expose]
def rsu [Fintype σ] (db : SeqDB σ ι R) (t₀ t : Pattern ι) : R :=
  ∑ sid ∈ sidSet db t, peuInSeq db.profit t₀ (db.seq sid)

theorem rsu_eq_sum_rsuInSeq [Fintype σ] (db : SeqDB σ ι R) (t₀ t : Pattern ι) :
    rsu db t₀ t = ∑ sid : σ, rsuInSeq db.profit t₀ t (db.seq sid) := by
  unfold rsu rsuInSeq
  symm
  rw [← Finset.sum_filter]
  rfl

variable [IsStrictOrderedRing R]

theorem peuAtEnding_nonneg {p : ι → R} (hp : ∀ i, 0 < p i) (t : Pattern ι)
    (s : QSeq ι R) (tid : Fin s.size) : 0 ≤ peuAtEnding p t s tid := by
  unfold peuAtEnding
  split_ifs
  · exact add_nonneg (endingMaxUtil_nonneg hp t s tid) (remUtil_nonneg hp s tid t.lastItem)
  · exact le_rfl

theorem peuInSeq_nonneg {p : ι → R} (hp : ∀ i, 0 < p i) (t : Pattern ι) (s : QSeq ι R) :
    0 ≤ peuInSeq p t s :=
  maxOrZero_nonneg fun r hr ↦ by
    rcases Finset.mem_image.mp hr with ⟨tid, _, rfl⟩
    exact peuAtEnding_nonneg hp t s tid

/-- Sequence-level PEU upper bound: for any proper LQS-tree descendant `t'` of `t`,
`u_max(t', s) ≤ PEU(t, s)`. -/
theorem seqMaxUtil_le_peuInSeq_of_isProperDescendant {p : ι → R} (hp : ∀ i, 0 < p i)
    {t t' : Pattern ι} (hdesc : IsProperDescendant t t') (s : QSeq ι R) :
    seqMaxUtil p t' s ≤ peuInSeq p t s := by
  refine seqMaxUtil_le (peuInSeq_nonneg hp t s) fun occ' ↦ ?_
  rcases occurrence_properDescendant_decomp hp hdesc occ' with ⟨occ, δ, hδ, hutil, hrem⟩
  have hrem_nn : 0 ≤ remUtil p s occ'.endingTid t'.lastItem :=
    remUtil_nonneg hp s occ'.endingTid t'.lastItem
  have hδ_le : δ ≤ remUtil p s occ.endingTid t.lastItem :=
    le_trans (le_add_of_nonneg_right hrem_nn) hrem
  have hrem_pos : 0 < remUtil p s occ.endingTid t.lastItem := lt_of_lt_of_le hδ hδ_le
  have hpeu_at : peuAtEnding p t s occ.endingTid =
      endingMaxUtil p t s occ.endingTid + remUtil p s occ.endingTid t.lastItem := by
    unfold peuAtEnding
    simp [hrem_pos]
  calc
    occ'.util p = occ.util p + δ := hutil
    _ ≤ endingMaxUtil p t s occ.endingTid + remUtil p s occ.endingTid t.lastItem :=
        add_le_add (util_le_endingMaxUtil p occ) hδ_le
    _ = peuAtEnding p t s occ.endingTid := hpeu_at.symm
    _ ≤ peuInSeq p t s :=
        le_maxOrZero (Finset.mem_image.mpr ⟨occ.endingTid, mem_endingTids.mpr ⟨occ, rfl⟩, rfl⟩)

/-- Repaired PEU upper bound (Definition 21 `main.tex:418` and Theorem 2 `main.tex:436-439`):
for every proper LQS-tree descendant `t'` of `t`, `u_max(t') ≤ PEU(t)`. -/
theorem dbMaxUtil_le_peu_of_isProperDescendant [Fintype σ] (db : SeqDB σ ι R)
    {t t' : Pattern ι} (hdesc : IsProperDescendant t t') :
    dbMaxUtil db t' ≤ peu db t := by
  rw [dbMaxUtil_eq_sum_sidSet]
  have hsub : sidSet db t' ⊆ sidSet db t := sidSet_antitone db (isProperDescendant_lt hdesc).le
  calc
    ∑ sid ∈ sidSet db t', seqMaxUtil db.profit t' (db.seq sid)
      ≤ ∑ sid ∈ sidSet db t', peuInSeq db.profit t (db.seq sid) :=
        Finset.sum_le_sum fun sid _ ↦
          seqMaxUtil_le_peuInSeq_of_isProperDescendant db.profit_pos hdesc (db.seq sid)
    _ ≤ ∑ sid ∈ sidSet db t, peuInSeq db.profit t (db.seq sid) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun sid _ _ ↦
          peuInSeq_nonneg db.profit_pos t (db.seq sid)

/-- Theorem 2 (PEU pruning strategy, `main.tex:436-439`, repaired to proper descendants):
if `PEU(t) < minUtil`, no proper LQS-tree descendant `t'` of `t` is a HUSP. -/
theorem not_isHUSP_of_peu_lt [Fintype σ] {db : SeqDB σ ι R} {minUtil : R}
    {t t' : Pattern ι} (hpeu : peu db t < minUtil) (hdesc : IsProperDescendant t t') :
    ¬ IsHUSP db minUtil t' := by
  intro hhusp
  exact not_lt_of_ge
    (le_trans (isHUSP_iff.mp hhusp) (dbMaxUtil_le_peu_of_isProperDescendant db hdesc)) hpeu

/-- Theorem 2 (PEU pruning strategy for CHUSPs): if `PEU(t) < minUtil`, no proper LQS-tree
descendant `t'` of `t` is a CHUSP. -/
theorem not_isCHUSP_of_peu_lt [Fintype σ] {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t t' : Pattern ι} (hpeu : peu db t < minUtil) (hdesc : IsProperDescendant t t') :
    ¬ IsCHUSP db minUtil minSup t' :=
  fun hc ↦ not_isHUSP_of_peu_lt hpeu hdesc (isFHUSP_iff.mp (isCHUSP_iff.mp hc).1).1

/-- Sequence-level RSU upper bound: if `t` is a proper descendant of `t₀` and `t'` is any
descendant of `t` (including `t` itself), then `u_max(t', s) ≤ RSU(t₀, t, s)`. -/
theorem seqMaxUtil_le_rsuInSeq_of_isDescendant {p : ι → R} (hp : ∀ i, 0 < p i)
    {t₀ t t' : Pattern ι} (h0 : IsProperDescendant t₀ t) (h1 : IsDescendant t t')
    (s : QSeq ι R) : seqMaxUtil p t' s ≤ rsuInSeq p t₀ t s := by
  unfold rsuInSeq
  by_cases hcont : s.ContainsPattern t
  · simp only [hcont, ↓reduceIte]
    exact seqMaxUtil_le_peuInSeq_of_isProperDescendant hp
      (isProperDescendant_of_isProperDescendant_of_isDescendant h0 h1) s
  · simp only [hcont, ↓reduceIte]
    have hnot : ¬ s.ContainsPattern t' := fun hc' ↦
      hcont (QSeq.containsPattern_iff.mpr
        (le_trans (isDescendant_le h1) (QSeq.containsPattern_iff.mp hc')))
    rw [seqMaxUtil_eq_zero_of_not_contains p hnot]

/-- Repaired RSU upper bound (Definition 22 `main.tex:434` and Theorem 2 `main.tex:436-439`):
if `t` is a proper LQS-tree descendant of parent `t₀` and `t'` is `t` or any descendant of `t`,
then `u_max(t') ≤ RSU(t₀, t)`. -/
theorem dbMaxUtil_le_rsu_of_isDescendant [Fintype σ] (db : SeqDB σ ι R)
    {t₀ t t' : Pattern ι} (h0 : IsProperDescendant t₀ t) (h1 : IsDescendant t t') :
    dbMaxUtil db t' ≤ rsu db t₀ t := by
  rw [dbMaxUtil_eq_sum_sidSet]
  have hsub : sidSet db t' ⊆ sidSet db t := sidSet_antitone db (isDescendant_le h1)
  have hdesc0 : IsProperDescendant t₀ t' :=
    isProperDescendant_of_isProperDescendant_of_isDescendant h0 h1
  calc
    ∑ sid ∈ sidSet db t', seqMaxUtil db.profit t' (db.seq sid)
      ≤ ∑ sid ∈ sidSet db t', peuInSeq db.profit t₀ (db.seq sid) :=
        Finset.sum_le_sum fun sid _ ↦
          seqMaxUtil_le_peuInSeq_of_isProperDescendant db.profit_pos hdesc0 (db.seq sid)
    _ ≤ ∑ sid ∈ sidSet db t, peuInSeq db.profit t₀ (db.seq sid) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun sid _ _ ↦
          peuInSeq_nonneg db.profit_pos t₀ (db.seq sid)

/-- Theorem 2 (RSU pruning strategy, `main.tex:436-439`): if `RSU(t₀, t) < minUtil`, then
neither `t` nor any of its LQS-tree descendants `t'` is a HUSP. -/
theorem not_isHUSP_of_rsu_lt [Fintype σ] {db : SeqDB σ ι R} {minUtil : R}
    {t₀ t t' : Pattern ι} (h0 : IsProperDescendant t₀ t)
    (hrsu : rsu db t₀ t < minUtil) (h1 : IsDescendant t t') :
    ¬ IsHUSP db minUtil t' := by
  intro hhusp
  exact not_lt_of_ge
    (le_trans (isHUSP_iff.mp hhusp) (dbMaxUtil_le_rsu_of_isDescendant db h0 h1)) hrsu

/-- Theorem 2 (RSU pruning strategy for CHUSPs): if `RSU(t₀, t) < minUtil`, then neither `t`
nor any of its LQS-tree descendants `t'` is a CHUSP. -/
theorem not_isCHUSP_of_rsu_lt [Fintype σ] {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t₀ t t' : Pattern ι} (h0 : IsProperDescendant t₀ t)
    (hrsu : rsu db t₀ t < minUtil) (h1 : IsDescendant t t') :
    ¬ IsCHUSP db minUtil minSup t' :=
  fun hc ↦ not_isHUSP_of_rsu_lt h0 hrsu h1 (isFHUSP_iff.mp (isCHUSP_iff.mp hc).1).1

end PEU_RSU

/-! ### Theorem 3 (MSP: Minimum Support-Based Pruning, `main.tex:441-445`) -/

section MSP

variable {σ ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R] [Fintype σ]

/-- Downward closure of FHUSPs under support: if `supp(t) < minSup`, then no super-sequence `t'`
of `t` (including `t` and all its descendants) is a FHUSP. -/
theorem not_isFHUSP_of_support_lt {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t t' : Pattern ι} (hsupp : support db t < minSup) (hle : t ≤ t') :
    ¬ IsFHUSP db minUtil minSup t' := by
  intro hfh
  have hle' : support db t' ≤ support db t := support_antitone db hle
  exact not_lt_of_ge (le_trans (isFHUSP_iff.mp hfh).2 hle') hsupp

/-- Theorem 3 (, `main.tex:441-445`): Minimum support-based pruning (MSP) —
if `supp(t) < minSup`, then `t` and all super-sequences `t'` (in particular all descendants of
`t`) are not CHUSPs. -/
theorem not_isCHUSP_of_support_lt {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t t' : Pattern ι} (hsupp : support db t < minSup) (hle : t ≤ t') :
    ¬ IsCHUSP db minUtil minSup t' :=
  fun hc ↦ not_isFHUSP_of_support_lt hsupp hle (isCHUSP_iff.mp hc).1

/-- Direct LQS-tree descendant corollary of Theorem 3. -/
theorem not_isCHUSP_of_support_lt_descendant {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t t' : Pattern ι} (hsupp : support db t < minSup) (hdesc : IsDescendant t t') :
    ¬ IsCHUSP db minUtil minSup t' :=
  not_isCHUSP_of_support_lt hsupp (isDescendant_le hdesc)

end MSP

/-! ### Compact representation and maximal closure properties (`main.tex:80, 92, 320-326`) -/

section Closure

variable {σ ι R : Type*} [LinearOrder ι] [Zero R] [LT R] [Fintype σ]

/-- Maximum q-sequence length across all sequences in `db` (`0` if `σ` is empty). -/
@[expose]
def maxSeqLength (db : SeqDB σ ι R) : ℕ :=
  maxOrZero (Finset.univ.image fun sid ↦ (db.seq sid).length)

theorem length_le_maxSeqLength_of_contains (db : SeqDB σ ι R) {t : Pattern ι} {sid : σ}
    (h : (db.seq sid).ContainsPattern t) : t.length ≤ maxSeqLength db := by
  have hle1 : t.length ≤ (db.seq sid).toPattern.length :=
    Pattern.length_le_of_le (QSeq.containsPattern_iff.mp h)
  rw [QSeq.toPattern_length] at hle1
  exact le_trans hle1 (le_maxOrZero (Finset.mem_image.mpr ⟨sid, Finset.mem_univ sid, rfl⟩))

theorem length_le_maxSeqLength_of_support_pos (db : SeqDB σ ι R) {t : Pattern ι}
    (hsupp : 0 < support db t) : t.length ≤ maxSeqLength db := by
  rcases Finset.card_pos.mp hsupp with ⟨sid, hsid⟩
  exact length_le_maxSeqLength_of_contains db (mem_sidSet.mp hsid)

end Closure

section ClosureTheorems

variable {σ ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R] [Fintype σ]

/-- Every CHUSP is a FHUSP. -/
theorem isFHUSP_of_isCHUSP {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ} {t : Pattern ι}
    (h : IsCHUSP db minUtil minSup t) : IsFHUSP db minUtil minSup t :=
  (isCHUSP_iff.mp h).1

/-- Every FHUSP is a HUSP. -/
theorem isHUSP_of_isFHUSP {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ} {t : Pattern ι}
    (h : IsFHUSP db minUtil minSup t) : IsHUSP db minUtil t :=
  (isFHUSP_iff.mp h).1

/-- Maximal closure theorem (compact representation of FHUSPs by CHUSPs, `main.tex:80, 92`):
every FHUSP `t` with positive support is contained in a CHUSP `t*` having the exact same
support. -/
theorem exists_isCHUSP_ge_of_isFHUSP {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t : Pattern ι} (hfh : IsFHUSP db minUtil minSup t) (hsupp : 0 < support db t) :
    ∃ t' : Pattern ι,
      IsCHUSP db minUtil minSup t' ∧ t ≤ t' ∧ support db t' = support db t := by
  have haux : ∀ k : ℕ, ∀ p : Pattern ι,
      IsFHUSP db minUtil minSup p → 0 < support db p → maxSeqLength db - p.length = k →
      ∃ t' : Pattern ι,
        IsCHUSP db minUtil minSup t' ∧ p ≤ t' ∧ support db t' = support db p := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hps hgap
      by_cases hclosed : IsCHUSP db minUtil minSup p
      · exact ⟨p, hclosed, le_rfl, rfl⟩
      · rw [isCHUSP_iff] at hclosed
        push Not at hclosed
        rcases hclosed hp with ⟨q, hqfh, hpq, hqsupp⟩
        have hqs : 0 < support db q := hqsupp ▸ hps
        have hlen_p : p.length ≤ maxSeqLength db := length_le_maxSeqLength_of_support_pos db hps
        have hlen_q : q.length ≤ maxSeqLength db := length_le_maxSeqLength_of_support_pos db hqs
        have hlt_len : p.length < q.length := Pattern.length_lt_of_lt hpq
        have hlt_k : maxSeqLength db - q.length < k := by omega
        rcases ih (maxSeqLength db - q.length) hlt_k q hqfh hqs rfl with
          ⟨t', ht'c, hqt', ht'supp⟩
        exact ⟨t', ht'c, le_trans hpq.le hqt', ht'supp.trans hqsupp.symm⟩
  exact haux (maxSeqLength db - t.length) t hfh hsupp rfl

/-- Equal-support antichain property: two comparable CHUSPs with the same support must be equal. -/
theorem eq_of_isCHUSP_of_le_of_support_eq {db : SeqDB σ ι R} {minUtil : R} {minSup : ℕ}
    {t₁ t₂ : Pattern ι} (h1 : IsCHUSP db minUtil minSup t₁) (h2 : IsCHUSP db minUtil minSup t₂)
    (hle : t₁ ≤ t₂) (hsupp : support db t₁ = support db t₂) : t₁ = t₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exact False.elim ((isCHUSP_iff.mp h1).2 t₂ (isCHUSP_iff.mp h2).1 hlt hsupp)

end ClosureTheorems

end Papers.arxiv_2302_11426
