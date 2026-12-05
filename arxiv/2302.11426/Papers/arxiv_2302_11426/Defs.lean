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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sublists

/-!
# Core Definitions for Closed Frequent High Utility Sequential Pattern Mining

This module formalizes the foundational objects, sequence orders, utilities, utility matrices,
and remaining utilities from Section 3 of Tai Dinh, Philippe Fournier-Viger, and Huynh Van Hong,
*Mining compact high utility sequential patterns* (`arXiv:2302.11426`, `main.tex:112-256`).

## Main definitions

* `QItem`, `Itemset`, `QItemset`, `Pattern`, `QSeq`, `SeqDB` — quantitative items, itemsets,
  patterns, q-sequences, and sequence datasets with positive internal and external utilities.
* `QSeq.size`, `QSeq.length`, `QSeq.IsKSeq` — size and length of q-sequences (Definition 1).
* `QItemset.Contains`, `QSeq.IsSubseq`, `QSeq.IsNonStrictSubseq` — q-itemset containment and
  q-subsequence relations (Definitions 2–3).
* `qItemUtil`, `qItemsetUtil`, `qSeqUtil`, `utilityMatrix`, `remUtil`, `remUtilityMatrix` —
  utilities, remaining utilities, and their matrices (Definitions 4–7).
* `QSeq.Matches`, `QSeq.ContainsPattern` — sequence matching (Definition 8) and containment.

## Implementation notes

In Definition 3 (`main.tex:176-179`), the compiled text prints non-strict indices
`1 ≤ j₁ ≤ ... ≤ jₙ ≤ n'`, whereas every worked example (Examples 6–8, Tables 5–6) and the
utility upper bounds require strictly increasing transaction indices `j₁ < ... < jₙ`.
`QSeq.IsSubseq` and `Pattern` ordering use strict monotonicity; `QSeq.IsNonStrictSubseq` records
the literal non-strict relation for the counterexample in `Examples.lean`.
-/

public section

namespace Papers.arxiv_2302_11426

/-! ### Helper lemmas on strictly sorted lists and finite sums -/

/-- For strictly increasing lists, sublist containment coincides with elementwise inclusion. -/
theorem sublist_of_pairwise_lt_of_subset {α : Type*} [LinearOrder α]
    {a b : List α} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (hsub : ∀ x ∈ a, x ∈ b) : a.Sublist b := by
  induction a generalizing b with
  | nil => exact List.nil_sublist b
  | cons x xs ih =>
    induction b with
    | nil =>
      exact False.elim (List.not_mem_nil (hsub x List.mem_cons_self))
    | cons y ys ihb =>
      rw [List.pairwise_cons] at ha hb
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · have hx : x ∈ y :: ys := hsub x List.mem_cons_self
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact False.elim (lt_irrefl _ hxy)
        · exact False.elim (lt_asymm hxy (hb.1 x hmem))
      · refine List.Sublist.cons_cons x (ih ha.2 hb.2 fun z hz ↦ ?_)
        have hmem : z ∈ x :: ys := hsub z (List.mem_cons_of_mem x hz)
        rcases List.mem_cons.mp hmem with rfl | hzys
        · exact False.elim (lt_irrefl _ (ha.1 z hz))
        · exact hzys
      · refine List.Sublist.cons y (ihb hb.2 fun z hz ↦ ?_)
        have hmem : z ∈ y :: ys := hsub z hz
        rcases List.mem_cons.mp hmem with rfl | hzys
        · rcases List.mem_cons.mp hz with rfl | hzs
          · exact False.elim (lt_irrefl _ hyx)
          · exact False.elim (lt_asymm hyx (ha.1 z hzs))
        · exact hzys

/-- Antisymmetry of `List.Sublist`. -/
theorem eq_of_sublist_antisymm {α : Type*}
    {a b : List α} (hab : a.Sublist b) (hba : b.Sublist a) : a = b :=
  hab.eq_of_length (le_antisymm hab.length_le hba.length_le)

private theorem strictMono_fin_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ k : Fin n, f k = k := by
  cases n with
  | zero => intro k; exact Fin.elim0 k
  | succ m =>
    have hle : ∀ k : Fin (m + 1), k.val ≤ (f k).val := by
      intro k
      induction k using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have hlt : (f i.castSucc).val < (f i.succ).val := hf (Fin.castSucc_lt_succ)
        simp only [Fin.val_castSucc] at ih
        simp only [Fin.val_succ]
        omega
    have hge : ∀ k : Fin (m + 1), (f k).val ≤ k.val := by
      intro k
      induction k using Fin.reverseInduction with
      | last => exact Nat.le_of_lt_succ (f (Fin.last m)).isLt
      | cast i ih =>
        have hlt : (f i.castSucc).val < (f i.succ).val := hf (Fin.castSucc_lt_succ)
        simp only [Fin.val_succ] at ih
        simp only [Fin.val_castSucc]
        omega
    intro k
    exact Fin.ext (le_antisymm (hge k) (hle k))

/-- Sum of `l.map f` rewritten as a `Fin l.length`-indexed `Finset` sum. -/
theorem list_map_sum_eq_fin_sum {α R : Type*} [AddCommMonoid R]
    (l : List α) (f : α → R) :
    (l.map f).sum = ∑ k : Fin l.length, f l[k] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

/-- Sum of `(List.finRange n).map f` equals `∑ k : Fin n, f k`. -/
theorem list_finRange_map_sum {R : Type*} [AddCommMonoid R]
    (n : ℕ) (f : Fin n → R) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  rw [list_map_sum_eq_fin_sum]
  refine Fintype.sum_equiv (Fin.castOrderIso (List.length_finRange)).toEquiv _ _ fun k ↦ ?_
  simp

private theorem sublist_iff_exists_strictMono_index {α : Type*} {a b : List α} :
    a.Sublist b ↔
      ∃ f : Fin a.length → Fin b.length,
        StrictMono f ∧ ∀ k : Fin a.length, a[k] = b[f k] := by
  constructor
  · intro h
    induction h with
    | slnil =>
      exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
    | @cons l₁ l₂ x _ ih =>
      rcases ih with ⟨f, hf, heq⟩
      refine ⟨fun k ↦ (f k).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hf hij), fun k ↦ ?_⟩
      simpa using heq k
    | @cons_cons l₁ l₂ x _ ih =>
      rcases ih with ⟨f, hf, heq⟩
      refine ⟨Fin.cases 0 (fun k ↦ (f k).succ), ?_, ?_⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact False.elim (lt_irrefl _ hij)
          | succ j' => exact Fin.succ_pos (f j')
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact False.elim (Nat.not_lt_zero _ hij)
          | succ j' =>
            exact Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp hij))
      · intro k
        cases k using Fin.cases with
        | zero => rfl
        | succ k' => simpa using heq k'
  · rintro ⟨f, hf, heq⟩
    induction a generalizing b with
    | nil => exact List.nil_sublist b
    | cons x xs ih =>
      induction b with
      | nil => exact False.elim (Nat.not_lt_zero _ (f ⟨0, Nat.succ_pos _⟩).isLt)
      | cons y ys ihb =>
        by_cases h0 : (f ⟨0, Nat.succ_pos _⟩).val = 0
        · have hxy : x = y := by
            have h := heq ⟨0, Nat.succ_pos _⟩
            have h0' : (f ⟨0, Nat.succ_pos _⟩).val = 0 := h0
            change x = (y :: ys)[(f ⟨0, Nat.succ_pos _⟩).val]'(f ⟨0, Nat.succ_pos _⟩).isLt at h
            simp only [h0', List.getElem_cons_zero] at h
            exact h
          subst hxy
          have hpos : ∀ k : Fin xs.length, 0 < (f k.succ).val := fun k ↦ by
            have hlt : (f ⟨0, Nat.succ_pos _⟩).val < (f k.succ).val :=
              hf (show (⟨0, Nat.succ_pos _⟩ : Fin (x :: xs).length) < k.succ from Fin.succ_pos k)
            omega
          have hlt_ys : ∀ k : Fin xs.length, (f k.succ).val - 1 < ys.length := fun k ↦ by
            have h1 : (f k.succ).val < ys.length + 1 := by simp
            have h2 := hpos k
            omega
          refine List.Sublist.cons_cons x
            (ih (b := ys) (fun k ↦ ⟨(f k.succ).val - 1, hlt_ys k⟩) ?_ ?_)
          · intro i j hij
            have hlt : (f i.succ).val < (f j.succ).val := hf (Fin.succ_lt_succ_iff.mpr hij)
            have hi := hpos i
            have hj := hpos j
            change (f i.succ).val - 1 < (f j.succ).val - 1
            omega
          · intro k
            have h := heq k.succ
            have hk := hpos k
            rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, hm⟩
            have h1 : (x :: ys)[(f k.succ).val]'(f k.succ).isLt =
                ys[(f k.succ).val - 1]'(hlt_ys k) := by
              simp only [hm, Nat.succ_sub_one, List.getElem_cons_succ]
            change xs[k.val]'k.isLt = (x :: ys)[(f k.succ).val]'(f k.succ).isLt at h
            exact h.trans h1
        · have hpos : ∀ k : Fin (x :: xs).length, 0 < (f k).val := fun k ↦ by
            by_cases hk : k.val = 0
            · have hk0 : k = ⟨0, Nat.succ_pos _⟩ := Fin.ext hk
              rw [hk0]; omega
            · have hlt : (f ⟨0, Nat.succ_pos _⟩).val < (f k).val :=
                hf (show (⟨0, Nat.succ_pos _⟩ : Fin (x :: xs).length) < k by
                  change 0 < k.val; omega)
              omega
          have hlt_ys : ∀ k : Fin (x :: xs).length, (f k).val - 1 < ys.length := fun k ↦ by
            have h1 : (f k).val < ys.length + 1 := by simp
            have h2 := hpos k
            omega
          refine List.Sublist.cons y
            (ihb (fun k ↦ ⟨(f k).val - 1, hlt_ys k⟩) ?_ ?_)
          · intro i j hij
            have hlt : (f i).val < (f j).val := hf hij
            have hi := hpos i
            have hj := hpos j
            change (f i).val - 1 < (f j).val - 1
            omega
          · intro k
            have h := heq k
            have hk := hpos k
            rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨m, hm⟩
            have h1 : (y :: ys)[(f k).val]'(f k).isLt = ys[(f k).val - 1]'(hlt_ys k) := by
              simp only [hm, Nat.succ_sub_one, List.getElem_cons_succ]
            change (x :: xs)[k.val]'k.isLt = (y :: ys)[(f k).val]'(f k).isLt at h
            exact h.trans h1

/-! ### Core quantitative sequence carriers (Section 3, `main.tex:113`) -/

/-- A quantitative item `(i, q)` with item `item` and positive internal utility `qty`
(`main.tex:113`). -/
@[ext]
structure QItem (ι R : Type*) [Zero R] [LT R] where
  /-- The underlying item identifier. -/
  item : ι
  /-- The internal utility (quantity purchased). -/
  qty : R
  /-- Positivity of the internal utility. -/
  qty_pos : 0 < qty

instance QItem.instDecidableEq {ι R : Type*} [Zero R] [LT R] [DecidableEq ι] [DecidableEq R] :
    DecidableEq (QItem ι R) := fun a b ↦
  if h1 : a.item = b.item then
    if h2 : a.qty = b.qty then
      isTrue (QItem.ext h1 h2)
    else
      isFalse (fun h ↦ h2 (congrArg QItem.qty h))
  else
    isFalse (fun h ↦ h1 (congrArg QItem.item h))

/-- A nonempty itemset (without quantities), stored in strictly ascending lexicographical order
(`main.tex:113, 255`). -/
@[ext]
structure Itemset (ι : Type*) [LinearOrder ι] where
  /-- The strictly sorted list of distinct items in this itemset. -/
  items : List ι
  /-- Every itemset contains at least one item. -/
  nonempty : items ≠ []
  /-- Items are strictly ordered by the lexicographical order `<`. -/
  sorted : items.Pairwise (· < ·)

instance Itemset.instDecidableEq {ι : Type*} [LinearOrder ι] : DecidableEq (Itemset ι) :=
  fun a b ↦
    if h : a.items = b.items then isTrue (Itemset.ext h)
    else isFalse (fun hab ↦ h (congrArg Itemset.items hab))

/-- Singleton itemset containing a single item `i`. -/
@[expose]
def Itemset.singleton {ι : Type*} [LinearOrder ι] (i : ι) : Itemset ι where
  items := [i]
  nonempty := List.cons_ne_nil i []
  sorted := List.pairwise_singleton _ i

/-- The number of items in an itemset. -/
@[expose]
def Itemset.length {ι : Type*} [LinearOrder ι] (X : Itemset ι) : ℕ :=
  X.items.length

/-- The largest (last) item in a nonempty strictly sorted itemset. -/
@[expose]
def Itemset.lastItem {ι : Type*} [LinearOrder ι] (X : Itemset ι) : ι :=
  X.items.getLast X.nonempty

/-- The smallest (first) item in a nonempty strictly sorted itemset. -/
@[expose]
def Itemset.firstItem {ι : Type*} [LinearOrder ι] (X : Itemset ι) : ι :=
  X.items.head X.nonempty

@[simp]
theorem Itemset.singleton_items {ι : Type*} [LinearOrder ι] (i : ι) :
    (Itemset.singleton i).items = [i] :=
  rfl

@[simp]
theorem Itemset.singleton_length {ι : Type*} [LinearOrder ι] (i : ι) :
    (Itemset.singleton i).length = 1 :=
  rfl

@[simp]
theorem Itemset.singleton_lastItem {ι : Type*} [LinearOrder ι] (i : ι) :
    (Itemset.singleton i).lastItem = i :=
  rfl

@[simp]
theorem Itemset.singleton_firstItem {ι : Type*} [LinearOrder ι] (i : ι) :
    (Itemset.singleton i).firstItem = i :=
  rfl

theorem Itemset.length_eq_items_length {ι : Type*} [LinearOrder ι] (X : Itemset ι) :
    X.length = X.items.length :=
  rfl

theorem Itemset.lastItem_eq_getLast {ι : Type*} [LinearOrder ι] (X : Itemset ι) :
    X.lastItem = X.items.getLast X.nonempty :=
  rfl

theorem Itemset.firstItem_eq_head {ι : Type*} [LinearOrder ι] (X : Itemset ι) :
    X.firstItem = X.items.head X.nonempty :=
  rfl

theorem Itemset.length_pos {ι : Type*} [LinearOrder ι] (X : Itemset ι) : 0 < X.length :=
  List.length_pos_of_ne_nil X.nonempty

theorem Itemset.lastItem_mem {ι : Type*} [LinearOrder ι] (X : Itemset ι) :
    X.lastItem ∈ X.items :=
  List.getLast_mem X.nonempty

theorem Itemset.le_lastItem_of_mem {ι : Type*} [LinearOrder ι] {X : Itemset ι} {i : ι}
    (hi : i ∈ X.items) : i ≤ X.lastItem := by
  rcases List.mem_iff_getElem.mp hi with ⟨k, hk, rfl⟩
  have hlen : 0 < X.items.length := X.length_pos
  have hlast : X.lastItem = X.items[X.items.length - 1]'(Nat.sub_lt hlen Nat.one_pos) :=
    List.getLast_eq_getElem X.nonempty
  rw [hlast]
  by_cases hkeq : k = X.items.length - 1
  · subst hkeq; exact le_rfl
  · exact le_of_lt (List.pairwise_iff_getElem.mp X.sorted k (X.items.length - 1) hk
      (Nat.sub_lt hlen Nat.one_pos) (by omega))

theorem Itemset.sublist_iff_subset {ι : Type*} [LinearOrder ι] {A B : Itemset ι} :
    A.items.Sublist B.items ↔ ∀ i ∈ A.items, i ∈ B.items :=
  ⟨fun h _ hi ↦ h.subset hi, fun h ↦ sublist_of_pairwise_lt_of_subset A.sorted B.sorted h⟩

instance Itemset.instPartialOrder {ι : Type*} [LinearOrder ι] : PartialOrder (Itemset ι) where
  le A B := A.items.Sublist B.items
  le_refl A := List.Sublist.refl A.items
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm A B h1 h2 :=
    Itemset.ext (h1.eq_of_length (le_antisymm h1.length_le h2.length_le))

theorem Itemset.le_iff_sublist {ι : Type*} [LinearOrder ι] {A B : Itemset ι} :
    A ≤ B ↔ A.items.Sublist B.items :=
  Iff.rfl

theorem Itemset.le_iff_subset {ι : Type*} [LinearOrder ι] {A B : Itemset ι} :
    A ≤ B ↔ ∀ i ∈ A.items, i ∈ B.items :=
  Itemset.sublist_iff_subset

instance Itemset.instDecidableLE {ι : Type*} [LinearOrder ι] :
    DecidableRel (· ≤ · : Itemset ι → Itemset ι → Prop) := fun A B ↦
  decidable_of_iff (∀ i ∈ A.items, i ∈ B.items) Itemset.le_iff_subset.symm

theorem Itemset.length_le_of_le {ι : Type*} [LinearOrder ι] {A B : Itemset ι} (h : A ≤ B) :
    A.length ≤ B.length :=
  h.length_le

theorem Itemset.length_lt_of_lt {ι : Type*} [LinearOrder ι] {A B : Itemset ι} (h : A < B) :
    A.length < B.length := by
  have hle : A.items.length ≤ B.items.length := h.le.length_le
  by_contra hge
  have heq : A.items.length = B.items.length := by
    change ¬ A.items.length < B.items.length at hge
    omega
  exact h.ne (Itemset.ext (h.le.eq_of_length heq))

/-- A quantitative itemset (q-itemset), consisting of one or more q-items strictly sorted by
item identifier (`main.tex:113`). -/
@[ext]
structure QItemset (ι R : Type*) [LinearOrder ι] [Zero R] [LT R] where
  /-- The strictly sorted list of q-items in this q-itemset. -/
  items : List (QItem ι R)
  /-- Every q-itemset contains at least one q-item. -/
  nonempty : items ≠ []
  /-- Items are strictly ordered by the lexicographical order `<`. -/
  sorted : items.Pairwise (fun a b ↦ a.item < b.item)

instance QItemset.instDecidableEq {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] [DecidableEq R] :
    DecidableEq (QItemset ι R) := fun a b ↦
  if h : a.items = b.items then isTrue (QItemset.ext h)
  else isFalse (fun hab ↦ h (congrArg QItemset.items hab))

/-- The underlying itemset of a q-itemset obtained by forgetting quantities. -/
@[expose]
def QItemset.toItemset {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (X : QItemset ι R) : Itemset ι where
  items := X.items.map QItem.item
  nonempty := by simpa using X.nonempty
  sorted := List.pairwise_map.mpr X.sorted

@[simp]
theorem QItemset.toItemset_items {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (X : QItemset ι R) : X.toItemset.items = X.items.map QItem.item :=
  rfl

/-- Definition 2 (`main.tex:170-173`): q-itemset containment `X_a ⊆ X_b`. -/
def QItemset.Contains {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (Xb Xa : QItemset ι R) : Prop :=
  Xa.items.Sublist Xb.items

/-- Characterization of `QItemset.Contains` as sublist inclusion of sorted q-item lists. -/
theorem QItemset.contains_iff {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {Xa Xb : QItemset ι R} :
    Xb.Contains Xa ↔ Xa.items.Sublist Xb.items :=
  Iff.rfl

/-- Exact equivalence between `QItemset.Contains` and the paper's index formulation with
strictly increasing indices (`main.tex:172`). -/
theorem QItemset.contains_iff_exists_strictMono_index {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {Xa Xb : QItemset ι R} :
    Xb.Contains Xa ↔
      ∃ f : Fin Xa.items.length → Fin Xb.items.length,
        StrictMono f ∧
          ∀ k : Fin Xa.items.length,
            Xa.items[k].item = Xb.items[f k].item ∧ Xa.items[k].qty = Xb.items[f k].qty := by
  unfold QItemset.Contains
  rw [sublist_iff_exists_strictMono_index]
  constructor
  · rintro ⟨f, hf, heq⟩
    exact ⟨f, hf, fun k ↦ ⟨congrArg QItem.item (heq k), congrArg QItem.qty (heq k)⟩⟩
  · rintro ⟨f, hf, heq⟩
    exact ⟨f, hf, fun k ↦ QItem.ext (heq k).1 (heq k).2⟩

/-- Because q-itemsets are strictly sorted by item, non-strict index monotonicity in Definition 2
(`1 ≤ j₁ ≤ ... ≤ jₘ ≤ m'`, `main.tex:172`) is equivalent to strict monotonicity. -/
theorem QItemset.contains_iff_exists_mono_index {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {Xa Xb : QItemset ι R} :
    Xb.Contains Xa ↔
      ∃ f : Fin Xa.items.length → Fin Xb.items.length,
        Monotone f ∧
          ∀ k : Fin Xa.items.length,
            Xa.items[k].item = Xb.items[f k].item ∧ Xa.items[k].qty = Xb.items[f k].qty := by
  rw [QItemset.contains_iff_exists_strictMono_index]
  constructor
  · rintro ⟨f, hf, heq⟩
    exact ⟨f, hf.monotone, heq⟩
  · rintro ⟨f, hf, heq⟩
    refine ⟨f, fun i j hij ↦ ?_, heq⟩
    have hlt_a : Xa.items[i].item < Xa.items[j].item :=
      List.pairwise_iff_getElem.mp Xa.sorted i.val j.val i.isLt j.isLt hij
    have hle : f i ≤ f j := hf (le_of_lt hij)
    rcases eq_or_lt_of_le hle with hfeq | hflt
    · have h1 := (heq i).1
      have h2 := (heq j).1
      have h3 : Xb.items[f i].item = Xb.items[f j].item :=
        congrArg (fun idx ↦ Xb.items[idx].item) hfeq
      have hEq : Xa.items[i].item = Xa.items[j].item := h1.trans (h3.trans h2.symm)
      exact False.elim (lt_irrefl _ (hEq ▸ hlt_a))
    · exact hflt

/-- A nonempty sequential pattern `t = ⟨T₁ T₂ ... Tₘ⟩` of itemsets (`main.tex:255`). -/
@[ext]
structure Pattern (ι : Type*) [LinearOrder ι] where
  /-- The nonempty ordered list of itemsets forming this pattern. -/
  itemsets : List (Itemset ι)
  /-- Every pattern contains at least one itemset. -/
  nonempty : itemsets ≠ []

instance Pattern.instDecidableEq {ι : Type*} [LinearOrder ι] : DecidableEq (Pattern ι) :=
  fun a b ↦
    if h : a.itemsets = b.itemsets then isTrue (Pattern.ext h)
    else isFalse (fun hab ↦ h (congrArg Pattern.itemsets hab))

/-- Singleton 1-item pattern `⟨(i)⟩`. -/
@[expose]
def Pattern.singleton {ι : Type*} [LinearOrder ι] (i : ι) : Pattern ι where
  itemsets := [Itemset.singleton i]
  nonempty := List.cons_ne_nil _ []

/-- Number of itemsets in a pattern (`main.tex:167`). -/
@[expose]
def Pattern.size {ι : Type*} [LinearOrder ι] (t : Pattern ι) : ℕ :=
  t.itemsets.length

/-- Total number of items in a pattern (`main.tex:167`). -/
@[expose]
def Pattern.length {ι : Type*} [LinearOrder ι] (t : Pattern ι) : ℕ :=
  (t.itemsets.map Itemset.length).sum

theorem Pattern.size_pos {ι : Type*} [LinearOrder ι] (t : Pattern ι) : 0 < t.size :=
  List.length_pos_of_ne_nil t.nonempty

theorem Pattern.length_pos {ι : Type*} [LinearOrder ι] (t : Pattern ι) : 0 < t.length := by
  cases h : t.itemsets with
  | nil => exact False.elim (t.nonempty h)
  | cons X xs =>
    change 0 < (t.itemsets.map Itemset.length).sum
    rw [h]
    simp only [List.map_cons, List.sum_cons]
    have := X.length_pos
    omega

/-- The last itemset of a nonempty pattern. -/
@[expose]
def Pattern.lastItemset {ι : Type*} [LinearOrder ι] (t : Pattern ι) : Itemset ι :=
  t.itemsets.getLast t.nonempty

/-- The last (largest) item in the last itemset of a nonempty pattern. -/
@[expose]
def Pattern.lastItem {ι : Type*} [LinearOrder ι] (t : Pattern ι) : ι :=
  t.lastItemset.lastItem

/-- The first (smallest) item in the first itemset of a nonempty pattern. -/
@[expose]
def Pattern.firstItem {ι : Type*} [LinearOrder ι] (t : Pattern ι) : ι :=
  (t.itemsets.head t.nonempty).firstItem

@[simp]
theorem Pattern.singleton_itemsets {ι : Type*} [LinearOrder ι] (i : ι) :
    (Pattern.singleton i).itemsets = [Itemset.singleton i] :=
  rfl

@[simp]
theorem Pattern.singleton_size {ι : Type*} [LinearOrder ι] (i : ι) :
    (Pattern.singleton i).size = 1 :=
  rfl

@[simp]
theorem Pattern.singleton_length {ι : Type*} [LinearOrder ι] (i : ι) :
    (Pattern.singleton i).length = 1 :=
  rfl

@[simp]
theorem Pattern.singleton_lastItemset {ι : Type*} [LinearOrder ι] (i : ι) :
    (Pattern.singleton i).lastItemset = Itemset.singleton i :=
  rfl

@[simp]
theorem Pattern.singleton_lastItem {ι : Type*} [LinearOrder ι] (i : ι) :
    (Pattern.singleton i).lastItem = i :=
  rfl

@[simp]
theorem Pattern.singleton_firstItem {ι : Type*} [LinearOrder ι] (i : ι) :
    (Pattern.singleton i).firstItem = i :=
  rfl

theorem Pattern.size_eq_itemsets_length {ι : Type*} [LinearOrder ι] (t : Pattern ι) :
    t.size = t.itemsets.length :=
  rfl

theorem Pattern.length_eq_sum {ι : Type*} [LinearOrder ι] (t : Pattern ι) :
    t.length = (t.itemsets.map Itemset.length).sum :=
  rfl

theorem Pattern.lastItemset_eq_getLast {ι : Type*} [LinearOrder ι] (t : Pattern ι) :
    t.lastItemset = t.itemsets.getLast t.nonempty :=
  rfl

theorem Pattern.lastItemset_eq_getElem {ι : Type*} [LinearOrder ι] (t : Pattern ι) :
    t.lastItemset = t.itemsets[t.size - 1]'(Nat.sub_lt t.size_pos Nat.one_pos) :=
  List.getLast_eq_getElem t.nonempty

theorem Pattern.lastItem_eq_lastItemset {ι : Type*} [LinearOrder ι] (t : Pattern ι) :
    t.lastItem = t.lastItemset.lastItem :=
  rfl

theorem Pattern.firstItem_eq_head {ι : Type*} [LinearOrder ι] (t : Pattern ι) :
    t.firstItem = (t.itemsets.head t.nonempty).firstItem :=
  rfl

/-- Pattern subsequence containment: `t₁` is a subsequence of `t₂` (`t₁ ⊆ t₂`) iff there exist
strictly increasing indices embedding each itemset of `t₁` into an itemset of `t₂`. -/
def Pattern.IsSubseq {ι : Type*} [LinearOrder ι] (t₁ t₂ : Pattern ι) : Prop :=
  ∃ f : Fin t₁.size → Fin t₂.size,
    StrictMono f ∧ ∀ k : Fin t₁.size, t₁.itemsets[k] ≤ t₂.itemsets[f k]

theorem Pattern.isSubseq_refl {ι : Type*} [LinearOrder ι] (t : Pattern ι) : t.IsSubseq t :=
  ⟨id, strictMono_id, fun _ ↦ le_rfl⟩

theorem Pattern.isSubseq_trans {ι : Type*} [LinearOrder ι] {t₁ t₂ t₃ : Pattern ι}
    (h12 : t₁.IsSubseq t₂) (h23 : t₂.IsSubseq t₃) : t₁.IsSubseq t₃ := by
  rcases h12 with ⟨f, hf, hsub1⟩
  rcases h23 with ⟨g, hg, hsub2⟩
  exact ⟨g ∘ f, hg.comp hf, fun k ↦ (hsub1 k).trans (hsub2 (f k))⟩

theorem Pattern.isSubseq_antisymm {ι : Type*} [LinearOrder ι] {t₁ t₂ : Pattern ι}
    (h12 : t₁.IsSubseq t₂) (h21 : t₂.IsSubseq t₁) : t₁ = t₂ := by
  rcases h12 with ⟨f, hf, hsub1⟩
  rcases h21 with ⟨g, hg, hsub2⟩
  have hle1 : t₁.size ≤ t₂.size := by
    simpa using Fintype.card_le_of_injective f hf.injective
  have hle2 : t₂.size ≤ t₁.size := by
    simpa using Fintype.card_le_of_injective g hg.injective
  have hsz : t₁.size = t₂.size := le_antisymm hle1 hle2
  apply Pattern.ext
  apply List.ext_getElem hsz
  intro i hi1 hi2
  have hf_id : (f ⟨i, hi1⟩).val = i := by
    have hcast : StrictMono (fun k : Fin t₁.size ↦ Fin.cast hsz.symm (f k)) :=
      fun _ _ hab ↦ hf hab
    simpa using congrArg Fin.val (strictMono_fin_id hcast ⟨i, hi1⟩)
  have hg_id : (g ⟨i, hi2⟩).val = i := by
    have hcast : StrictMono (fun k : Fin t₂.size ↦ Fin.cast hsz (g k)) :=
      fun _ _ hab ↦ hg hab
    simpa using congrArg Fin.val (strictMono_fin_id hcast ⟨i, hi2⟩)
  have h1 : t₁.itemsets[i]'hi1 ≤ t₂.itemsets[i]'hi2 := by
    have h := hsub1 ⟨i, hi1⟩
    have hget : t₂.itemsets[f ⟨i, hi1⟩] = t₂.itemsets[i]'hi2 := by simp [hf_id]
    rwa [hget] at h
  have h2 : t₂.itemsets[i]'hi2 ≤ t₁.itemsets[i]'hi1 := by
    have h := hsub2 ⟨i, hi2⟩
    have hget : t₁.itemsets[g ⟨i, hi2⟩] = t₁.itemsets[i]'hi1 := by simp [hg_id]
    rwa [hget] at h
  exact le_antisymm h1 h2

instance Pattern.instPartialOrder {ι : Type*} [LinearOrder ι] : PartialOrder (Pattern ι) where
  le := Pattern.IsSubseq
  le_refl := Pattern.isSubseq_refl
  le_trans _ _ _ := Pattern.isSubseq_trans
  le_antisymm _ _ := Pattern.isSubseq_antisymm

theorem Pattern.le_iff_isSubseq {ι : Type*} [LinearOrder ι] {t₁ t₂ : Pattern ι} :
    t₁ ≤ t₂ ↔ t₁.IsSubseq t₂ :=
  Iff.rfl

/-- Index-embedding characterization of pattern subsequence order `t₁ ≤ t₂`. -/
theorem Pattern.le_iff_exists_embedding {ι : Type*} [LinearOrder ι] {t₁ t₂ : Pattern ι} :
    t₁ ≤ t₂ ↔
      ∃ f : Fin t₁.size → Fin t₂.size,
        StrictMono f ∧ ∀ k : Fin t₁.size, t₁.itemsets[k] ≤ t₂.itemsets[f k] :=
  Iff.rfl

theorem Pattern.size_le_of_le {ι : Type*} [LinearOrder ι] {t₁ t₂ : Pattern ι} (h : t₁ ≤ t₂) :
    t₁.size ≤ t₂.size := by
  rcases h with ⟨f, hf, _⟩
  simpa using Fintype.card_le_of_injective f hf.injective

theorem Pattern.length_le_of_le {ι : Type*} [LinearOrder ι] {t₁ t₂ : Pattern ι} (h : t₁ ≤ t₂) :
    t₁.length ≤ t₂.length := by
  rcases h with ⟨f, hf, hsub⟩
  change (t₁.itemsets.map Itemset.length).sum ≤ (t₂.itemsets.map Itemset.length).sum
  rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
  calc
    ∑ k : Fin t₁.size, (t₁.itemsets[k]).length
      ≤ ∑ k : Fin t₁.size, (t₂.itemsets[f k]).length :=
        Finset.sum_le_sum fun k _ ↦ Itemset.length_le_of_le (hsub k)
    _ = ∑ j ∈ Finset.univ.image f, (t₂.itemsets[j]).length := by
        rw [Finset.sum_image (fun _ _ _ _ hab ↦ hf.injective hab)]
    _ ≤ ∑ j : Fin t₂.size, (t₂.itemsets[j]).length :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

theorem Pattern.length_lt_of_lt {ι : Type*} [LinearOrder ι] {t₁ t₂ : Pattern ι} (h : t₁ < t₂) :
    t₁.length < t₂.length := by
  rcases h.le with ⟨f, hf, hsub⟩
  have hsz : t₁.size ≤ t₂.size := Pattern.size_le_of_le h.le
  change (t₁.itemsets.map Itemset.length).sum < (t₂.itemsets.map Itemset.length).sum
  rw [list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
  by_cases heq_sz : t₁.size = t₂.size
  · have hval : ∀ k : Fin t₁.size, (f k).val = k.val := fun k ↦ by
      have hcast : StrictMono (fun i : Fin t₁.size ↦ Fin.cast heq_sz.symm (f i)) :=
        fun _ _ hab ↦ hf hab
      simpa using congrArg Fin.val (strictMono_fin_id hcast k)
    have hex : ∃ k : Fin t₁.size, t₁.itemsets[k] < t₂.itemsets[f k] := by
      by_contra hall
      push Not at hall
      apply h.ne
      apply Pattern.ext
      apply List.ext_getElem heq_sz
      intro i hi1 hi2
      have hle := hsub ⟨i, hi1⟩
      have hnotlt := hall ⟨i, hi1⟩
      have heq_it : t₁.itemsets[i]'hi1 = t₂.itemsets[f ⟨i, hi1⟩] := by
        rcases eq_or_lt_of_le hle with hEq | hLt
        · exact hEq
        · exact False.elim (hnotlt hLt)
      have hget : t₂.itemsets[f ⟨i, hi1⟩] = t₂.itemsets[i]'hi2 := by simp [hval ⟨i, hi1⟩]
      exact heq_it.trans hget
    rcases hex with ⟨k₀, hk₀⟩
    calc
      ∑ k : Fin t₁.size, (t₁.itemsets[k]).length
        < ∑ k : Fin t₁.size, (t₂.itemsets[f k]).length :=
          Finset.sum_lt_sum (fun k _ ↦ Itemset.length_le_of_le (hsub k))
            ⟨k₀, Finset.mem_univ k₀, Itemset.length_lt_of_lt hk₀⟩
      _ = ∑ j ∈ Finset.univ.image f, (t₂.itemsets[j]).length := by
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ hf.injective hab)]
      _ ≤ ∑ j : Fin t₂.size, (t₂.itemsets[j]).length :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  · have hlt_sz : t₁.size < t₂.size := by omega
    have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin t₂.size)).card := by
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      exact hlt_sz
    have hssub : Finset.univ.image f ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ by
        rw [heq] at hcard; exact lt_irrefl _ hcard⟩
    rcases Finset.exists_of_ssubset hssub with ⟨j₀, _, hj₀_not⟩
    have hpos : 0 < (t₂.itemsets[j₀]).length := (t₂.itemsets[j₀]).length_pos
    have hlt_univ : ∑ j ∈ Finset.univ.image f, (t₂.itemsets[j]).length <
        ∑ j : Fin t₂.size, (t₂.itemsets[j]).length := by
      have h1 : ∑ j ∈ Finset.univ.image f, (t₂.itemsets[j]).length + (t₂.itemsets[j₀]).length =
          ∑ j ∈ insert j₀ (Finset.univ.image f), (t₂.itemsets[j]).length := by
        rw [Finset.sum_insert hj₀_not, add_comm]
      have h2 : ∑ j ∈ insert j₀ (Finset.univ.image f), (t₂.itemsets[j]).length ≤
          ∑ j : Fin t₂.size, (t₂.itemsets[j]).length :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega
    calc
      ∑ k : Fin t₁.size, (t₁.itemsets[k]).length
        ≤ ∑ k : Fin t₁.size, (t₂.itemsets[f k]).length :=
          Finset.sum_le_sum fun k _ ↦ Itemset.length_le_of_le (hsub k)
      _ = ∑ j ∈ Finset.univ.image f, (t₂.itemsets[j]).length := by
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ hf.injective hab)]
      _ < ∑ j : Fin t₂.size, (t₂.itemsets[j]).length := hlt_univ

/-- A quantitative sequence (q-sequence) `s = ⟨I₁ I₂ ... Iₗ⟩` (`main.tex:113`). -/
@[ext]
structure QSeq (ι R : Type*) [LinearOrder ι] [Zero R] [LT R] where
  /-- The nonempty ordered list of q-itemsets (transactions) in this q-sequence. -/
  itemsets : List (QItemset ι R)
  /-- Every q-sequence contains at least one q-itemset. -/
  nonempty : itemsets ≠ []

instance QSeq.instDecidableEq {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] [DecidableEq R] :
    DecidableEq (QSeq ι R) := fun a b ↦
  if h : a.itemsets = b.itemsets then isTrue (QSeq.ext h)
  else isFalse (fun hab ↦ h (congrArg QSeq.itemsets hab))

/-- Definition 1 (`main.tex:166-168`): the size of a q-sequence (number of q-itemsets). -/
@[expose]
def QSeq.size {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] (s : QSeq ι R) : ℕ :=
  s.itemsets.length

/-- Definition 1 (`main.tex:166-168`): the length of a q-sequence (total number of q-items). -/
@[expose]
def QSeq.length {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] (s : QSeq ι R) : ℕ :=
  (s.itemsets.map (fun X ↦ X.items.length)).sum

/-- Definition 1 (`main.tex:167`): `s` is a `k`-q-sequence iff `s.length = k`. -/
def QSeq.IsKSeq {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] (s : QSeq ι R) (k : ℕ) : Prop :=
  s.length = k

theorem QSeq.size_pos {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] (s : QSeq ι R) :
    0 < s.size :=
  List.length_pos_of_ne_nil s.nonempty

theorem QSeq.size_eq_itemsets_length {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) : s.size = s.itemsets.length :=
  rfl

/-- The underlying pattern of a q-sequence obtained by forgetting quantities. -/
@[expose]
def QSeq.toPattern {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] (s : QSeq ι R) : Pattern ι where
  itemsets := s.itemsets.map QItemset.toItemset
  nonempty := by simpa using s.nonempty

@[simp]
theorem QSeq.toPattern_itemsets {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) : s.toPattern.itemsets = s.itemsets.map QItemset.toItemset :=
  rfl

theorem QSeq.toPattern_size {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] (s : QSeq ι R) :
    s.toPattern.size = s.size :=
  List.length_map _

theorem QSeq.toPattern_length {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] (s : QSeq ι R) :
    s.toPattern.length = s.length := by
  simp only [QSeq.toPattern, Pattern.length, QSeq.length, List.map_map]
  congr 1
  refine List.map_congr_left fun X _ ↦ ?_
  simp [QItemset.toItemset, Itemset.length]

/-- Definition 3 (`main.tex:176-179`, strict transaction indices): q-subsequence relation
`A ⊆ B`. -/
def QSeq.IsSubseq {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] (A B : QSeq ι R) : Prop :=
  ∃ f : Fin A.size → Fin B.size,
    StrictMono f ∧ ∀ k : Fin A.size, (B.itemsets[f k]).Contains (A.itemsets[k])

/-- Index-embedding characterization of `QSeq.IsSubseq`. -/
theorem QSeq.isSubseq_iff {ι R : Type*} [LinearOrder ι] [Zero R] [LT R] {A B : QSeq ι R} :
    A.IsSubseq B ↔
      ∃ f : Fin A.size → Fin B.size,
        StrictMono f ∧ ∀ k : Fin A.size, (B.itemsets[f k]).Contains (A.itemsets[k]) :=
  Iff.rfl

/-- Literal non-strict version of Definition 3 (`main.tex:178`, `1 ≤ j₁ ≤ ... ≤ jₙ ≤ n'`),
retained solely to formalize the counterexample in `Examples.lean`. -/
def QSeq.IsNonStrictSubseq {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (A B : QSeq ι R) : Prop :=
  ∃ f : Fin A.size → Fin B.size,
    Monotone f ∧ ∀ k : Fin A.size, (B.itemsets[f k]).Contains (A.itemsets[k])

theorem QSeq.isNonStrictSubseq_iff {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {A B : QSeq ι R} :
    A.IsNonStrictSubseq B ↔
      ∃ f : Fin A.size → Fin B.size,
        Monotone f ∧ ∀ k : Fin A.size, (B.itemsets[f k]).Contains (A.itemsets[k]) :=
  Iff.rfl

/-- Definition 8 (`main.tex:253-256`): a q-sequence `s` matches a pattern `t` (`t ~ s`) iff
they have the same itemset structure ignoring quantities. -/
def QSeq.Matches {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) (t : Pattern ι) : Prop :=
  s.toPattern = t

theorem QSeq.matches_iff {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {s : QSeq ι R} {t : Pattern ι} :
    s.Matches t ↔
      ∃ h : s.size = t.size,
        ∀ k : Fin s.size,
          (s.itemsets[k]).toItemset =
            t.itemsets[k.val]'(by change k.val < t.size; rw [← h]; exact k.isLt) := by
  unfold QSeq.Matches
  constructor
  · intro h
    have hsz : s.size = t.size := by
      simpa [QSeq.toPattern_size] using congrArg Pattern.size h
    refine ⟨hsz, fun k ↦ ?_⟩
    have hget : s.itemsets.map QItemset.toItemset = t.itemsets :=
      congrArg Pattern.itemsets h
    have hidx : (s.itemsets.map QItemset.toItemset)[k.val]'(by simpa [QSeq.size] using k.isLt) =
        t.itemsets[k.val]'(by change k.val < t.size; rw [← hsz]; exact k.isLt) := by
      simp [hget]
    simpa using hidx
  · rintro ⟨hsz, hk⟩
    apply Pattern.ext
    apply List.ext_getElem (by simpa [QSeq.toPattern, QSeq.size, Pattern.size] using hsz)
    intro i hi1 hi2
    have hi : i < s.size := by simpa [QSeq.toPattern, QSeq.size] using hi1
    simpa [QSeq.toPattern] using hk ⟨i, hi⟩

/-- A q-sequence `s` contains pattern `t` iff `t ≤ s.toPattern`. -/
def QSeq.ContainsPattern {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) (t : Pattern ι) : Prop :=
  t ≤ s.toPattern

/-- Characterization of `QSeq.ContainsPattern` in terms of `Pattern` order. -/
theorem QSeq.containsPattern_iff {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    {s : QSeq ι R} {t : Pattern ι} :
    s.ContainsPattern t ↔ t ≤ s.toPattern :=
  Iff.rfl

/-- A quantitative sequence dataset `SDB` indexed by unique sequence identifiers `σ`, together
with positive external utility weights (`main.tex:113`). -/
@[ext]
structure SeqDB (σ ι R : Type*) [LinearOrder ι] [Zero R] [LT R] where
  /-- The q-sequence associated with each sequence identifier `sid`. -/
  seq : σ → QSeq ι R
  /-- External utility (unit profit) assigned to each item. -/
  profit : ι → R
  /-- Positivity of external utilities. -/
  profit_pos : ∀ i, 0 < profit i

/-! ### Utilities, utility matrices, and remaining utilities (Definitions 4–7) -/

/-- Definition 4 (`main.tex:183`): utility of a q-item `u(i, q) = p(i) * q`. -/
@[expose]
def qItemUtil {ι R : Type*} [Semiring R] [LT R] (p : ι → R) (x : QItem ι R) : R :=
  p x.item * x.qty

theorem qItemUtil_pos {ι R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : ι → R} (hp : ∀ i, 0 < p i) (x : QItem ι R) :
    0 < qItemUtil p x :=
  mul_pos (hp x.item) x.qty_pos

theorem qItemUtil_nonneg {ι R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p : ι → R} (hp : ∀ i, 0 < p i) (x : QItem ι R) :
    0 ≤ qItemUtil p x :=
  le_of_lt (qItemUtil_pos hp x)

/-- Definition 4 (`main.tex:183`): utility of a q-itemset `u(X) = ∑ u(iₖ, qₖ)`. -/
@[expose]
def qItemsetUtil {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (X : QItemset ι R) : R :=
  (X.items.map (qItemUtil p)).sum

theorem qItemsetUtil_eq_sum {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (X : QItemset ι R) :
    qItemsetUtil p X = (X.items.map (qItemUtil p)).sum :=
  rfl

/-- Definition 4 (`main.tex:183`): utility of a q-sequence `u(s) = ∑ u(Xⱼ)`. -/
@[expose]
def qSeqUtil {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (s : QSeq ι R) : R :=
  (s.itemsets.map (qItemsetUtil p)).sum

theorem qSeqUtil_eq_sum {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (s : QSeq ι R) :
    qSeqUtil p s = (s.itemsets.map (qItemsetUtil p)).sum :=
  rfl

/-- Utility contribution of item `i` in q-itemset `X` (`u(i, q)` if `(i, q) ∈ X`, else `0`). -/
@[expose]
def qItemsetItemUtil {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (X : QItemset ι R) (i : ι) : R :=
  ((X.items.filter (fun x ↦ decide (x.item = i))).map (qItemUtil p)).sum

theorem qItemsetItemUtil_eq_sum {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (X : QItemset ι R) (i : ι) :
    qItemsetItemUtil p X i =
      ((X.items.filter (fun x ↦ decide (x.item = i))).map (qItemUtil p)).sum :=
  rfl

theorem qItemsetItemUtil_eq_zero_of_not_mem {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    {p : ι → R} {X : QItemset ι R} {i : ι} (hi : i ∉ X.toItemset.items) :
    qItemsetItemUtil p X i = 0 := by
  have hfilt : X.items.filter (fun y ↦ decide (y.item = i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp only [decide_eq_true_eq]
    intro hxi
    exact hi (List.mem_map.mpr ⟨x, hx, hxi⟩)
  simp [qItemsetItemUtil, hfilt]

theorem qItemsetItemUtil_eq_of_mem {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    {p : ι → R} {X : QItemset ι R} {x : QItem ι R} (hx : x ∈ X.items) :
    qItemsetItemUtil p X x.item = qItemUtil p x := by
  have huniq : ∀ y ∈ X.items, y.item = x.item → y = x := by
    have hnodup : (X.items.map QItem.item).Nodup :=
      (List.pairwise_map.mpr X.sorted).imp ne_of_lt
    intro y hy hyx
    rcases List.mem_iff_getElem.mp hx with ⟨kx, hkx, rfl⟩
    rcases List.mem_iff_getElem.mp hy with ⟨ky, hky, rfl⟩
    have hk : ky = kx := by
      have h1 := List.nodup_iff_injective_getElem.mp hnodup
      have h2 : (X.items.map QItem.item)[ky]'(by simpa using hky) =
          (X.items.map QItem.item)[kx]'(by simpa using hkx) := by simpa using hyx
      have := h1 (a₁ := ⟨ky, by simpa using hky⟩) (a₂ := ⟨kx, by simpa using hkx⟩) h2
      simpa using this
    subst hk; rfl
  have hnodup_X : X.items.Nodup :=
    X.sorted.imp fun {a b} (h : a.item < b.item) (hEq : a = b) ↦
      lt_irrefl b.item (by rw [hEq] at h; exact h)
  have hfnodup : (X.items.filter (fun y ↦ decide (y.item = x.item))).Nodup :=
    hnodup_X.filter _
  have hmem : ∀ y, y ∈ X.items.filter (fun y ↦ decide (y.item = x.item)) ↔ y = x := by
    intro y
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hy, hyx⟩ ↦ huniq y hy hyx, fun h ↦ by subst h; exact ⟨hx, rfl⟩⟩
  have hfilt : X.items.filter (fun y ↦ decide (y.item = x.item)) = [x] := by
    cases hf : X.items.filter (fun y ↦ decide (y.item = x.item)) with
    | nil =>
      have := (hmem x).mpr rfl
      rw [hf] at this
      exact False.elim (List.not_mem_nil this)
    | cons a as =>
      have ha : a = x := (hmem a).mp (by rw [hf]; exact List.mem_cons_self)
      subst ha
      cases as with
      | nil => rfl
      | cons b bs =>
        have hb : b = a := (hmem b).mp (by rw [hf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        subst hb
        rw [hf, List.nodup_cons] at hfnodup
        exact False.elim (hfnodup.1 List.mem_cons_self)
  simp [qItemsetItemUtil, hfilt]

/-- Insert an item into a strictly sorted list without duplicates. -/
@[expose]
def insertSorted {ι : Type*} [LinearOrder ι] (x : ι) : List ι → List ι
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then y :: ys
    else y :: insertSorted x ys

/-- Membership characterization for `insertSorted`. -/
theorem mem_insertSorted {ι : Type*} [LinearOrder ι] {x z : ι} {l : List ι} :
    z ∈ insertSorted x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split_ifs with h1 h2
    · simp
    · subst h2; simp
    · simp only [List.mem_cons, ih]
      tauto

/-- Strict sorting preservation for `insertSorted`. -/
theorem pairwise_insertSorted {ι : Type*} [LinearOrder ι] {x : ι} {l : List ι}
    (hl : l.Pairwise (· < ·)) : (insertSorted x l).Pairwise (· < ·) := by
  induction l with
  | nil => exact List.pairwise_singleton _ x
  | cons y ys ih =>
    unfold insertSorted
    rw [List.pairwise_cons] at hl
    split_ifs with h1 h2
    · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hz with rfl | hzys
      · exact h1
      · exact lt_trans h1 (hl.1 z hzys)
    · exact List.pairwise_cons.mpr hl
    · have hyx : y < x := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih hl.2⟩
      rcases mem_insertSorted.mp hz with rfl | hzys
      · exact hyx
      · exact hl.1 z hzys

/-- Strictly sorted list of distinct items occurring in a q-sequence `s`. -/
@[expose]
def QSeq.distinctItems {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) : List ι :=
  (s.itemsets.flatMap (fun X ↦ X.toItemset.items)).foldr insertSorted []

theorem QSeq.mem_distinctItems {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) (i : ι) :
    i ∈ s.distinctItems ↔ ∃ X ∈ s.itemsets, i ∈ X.toItemset.items := by
  unfold QSeq.distinctItems
  have hfold : ∀ l : List ι, i ∈ l.foldr insertSorted [] ↔ i ∈ l := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp [mem_insertSorted, ih]
  rw [hfold, List.mem_flatMap]

theorem QSeq.distinctItems_pairwise {ι R : Type*} [LinearOrder ι] [Zero R] [LT R]
    (s : QSeq ι R) : s.distinctItems.Pairwise (· < ·) := by
  unfold QSeq.distinctItems
  have hfold : ∀ l : List ι, (l.foldr insertSorted []).Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a as ih => exact pairwise_insertSorted ih
  exact hfold _

/-- Definition 5 (`main.tex:190-193`): the `m × n` utility matrix of `s`, where rows index the
distinct items in `s` (sorted by `<`) and columns index transactions `0 ≤ j < s.size`. -/
@[expose]
def utilityMatrix {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (s : QSeq ι R) :
    Matrix (Fin s.distinctItems.length) (Fin s.size) R :=
  Matrix.of fun k j ↦ qItemsetItemUtil p (s.itemsets[j]) (s.distinctItems[k])

theorem sum_utilityMatrix_col {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (s : QSeq ι R) (j : Fin s.size) :
    ∑ k : Fin s.distinctItems.length, utilityMatrix p s k j =
      qItemsetUtil p (s.itemsets[j]) := by
  have hsub : ∀ x ∈ (s.itemsets[j]).items, x.item ∈ s.distinctItems := fun x hx ↦
    (s.mem_distinctItems x.item).mpr ⟨s.itemsets[j], List.getElem_mem j.isLt,
      List.mem_map.mpr ⟨x, hx, rfl⟩⟩
  have h1 : ∑ k : Fin s.distinctItems.length, utilityMatrix p s k j =
      (s.distinctItems.map (qItemsetItemUtil p (s.itemsets[j]))).sum := by
    rw [list_map_sum_eq_fin_sum]
    rfl
  rw [h1]
  have h2 : ∀ l : List ι,
      (l.map (qItemsetItemUtil p (s.itemsets[j]))).sum =
      ((l.filter (fun i ↦ decide (i ∈ (s.itemsets[j]).toItemset.items))).map
        (qItemsetItemUtil p (s.itemsets[j]))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases ha : a ∈ (s.itemsets[j]).toItemset.items
      · simp only [ha, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, ih]
      · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte,
          qItemsetItemUtil_eq_zero_of_not_mem ha, zero_add, ih]
  rw [h2 s.distinctItems]
  have hfilt_eq :
      s.distinctItems.filter (fun i ↦ decide (i ∈ (s.itemsets[j]).toItemset.items)) =
        (s.itemsets[j]).toItemset.items := by
    have hp1 :
        (s.distinctItems.filter (fun i ↦ decide (i ∈ (s.itemsets[j]).toItemset.items))).Pairwise
          (· < ·) := s.distinctItems_pairwise.filter _
    have hp2 : (s.itemsets[j]).toItemset.items.Pairwise (· < ·) := (s.itemsets[j]).toItemset.sorted
    refine eq_of_sublist_antisymm
      (sublist_of_pairwise_lt_of_subset hp1 hp2 fun i hi ↦ ?_)
      (sublist_of_pairwise_lt_of_subset hp2 hp1 fun i hi ↦ ?_)
    · exact decide_eq_true_eq.mp (List.mem_filter.mp hi).2
    · rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
      exact List.mem_filter.mpr ⟨hsub x hx, decide_eq_true_eq.mpr hi⟩
  rw [hfilt_eq]
  change (((s.itemsets[j]).items.map QItem.item).map (qItemsetItemUtil p (s.itemsets[j]))).sum =
    ((s.itemsets[j]).items.map (qItemUtil p)).sum
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun x hx ↦ qItemsetItemUtil_eq_of_mem hx

theorem sum_utilityMatrix {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (s : QSeq ι R) :
    ∑ k : Fin s.distinctItems.length, ∑ j : Fin s.size, utilityMatrix p s k j =
      qSeqUtil p s := by
  rw [Finset.sum_comm (f := fun k j ↦ utilityMatrix p s k j)]
  simp_rw [sum_utilityMatrix_col]
  exact (list_map_sum_eq_fin_sum s.itemsets (qItemsetUtil p)).symm

/-- Definition 6 (`main.tex:242-245`): remaining utility `ru(i_{tid}, s)` of item `i` at
transaction `tid` in `s`, equal to the sum of utilities of all q-items strictly following
`(tid, i)` in lexicographical `(tid, item)` order. -/
@[expose]
def remUtil {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (s : QSeq ι R) (tid : Fin s.size) (i : ι) : R :=
  (((s.itemsets[tid]).items.filter (fun x ↦ decide (i < x.item))).map (qItemUtil p)).sum +
    ((s.itemsets.drop (tid.val + 1)).map (qItemsetUtil p)).sum

/-- Definition 7 (`main.tex:247-251`): the `m × n` remaining utility matrix of `s`. Entry `(k, j)`
stores `ru(i_k, s)` at transaction `j` if `i_k` occurs in transaction `j`, and `0` otherwise. -/
@[expose]
def remUtilityMatrix {ι R : Type*} [LinearOrder ι] [Semiring R] [LT R]
    (p : ι → R) (s : QSeq ι R) :
    Matrix (Fin s.distinctItems.length) (Fin s.size) R :=
  Matrix.of fun k j ↦
    if s.distinctItems[k] ∈ (s.itemsets[j]).toItemset.items then
      remUtil p s j (s.distinctItems[k])
    else 0

section OrderedUtilities

variable {ι R : Type*} [LinearOrder ι] [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]

theorem qItemsetUtil_pos {p : ι → R} (hp : ∀ i, 0 < p i) (X : QItemset ι R) :
    0 < qItemsetUtil p X := by
  cases h : X.items with
  | nil => exact False.elim (X.nonempty h)
  | cons x xs =>
    change 0 < (X.items.map (qItemUtil p)).sum
    rw [h, List.map_cons, List.sum_cons]
    have hx : 0 < qItemUtil p x := qItemUtil_pos hp x
    have hxs : 0 ≤ (xs.map (qItemUtil p)).sum :=
      List.sum_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨y, _, rfl⟩
        exact qItemUtil_nonneg hp y
    exact add_pos_of_pos_of_nonneg hx hxs

theorem qItemsetUtil_nonneg {p : ι → R} (hp : ∀ i, 0 < p i) (X : QItemset ι R) :
    0 ≤ qItemsetUtil p X :=
  le_of_lt (qItemsetUtil_pos hp X)

theorem qSeqUtil_pos {p : ι → R} (hp : ∀ i, 0 < p i) (s : QSeq ι R) :
    0 < qSeqUtil p s := by
  cases h : s.itemsets with
  | nil => exact False.elim (s.nonempty h)
  | cons X xs =>
    change 0 < (s.itemsets.map (qItemsetUtil p)).sum
    rw [h, List.map_cons, List.sum_cons]
    have hX : 0 < qItemsetUtil p X := qItemsetUtil_pos hp X
    have hxs : 0 ≤ (xs.map (qItemsetUtil p)).sum :=
      List.sum_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨Y, _, rfl⟩
        exact qItemsetUtil_nonneg hp Y
    exact add_pos_of_pos_of_nonneg hX hxs

theorem qSeqUtil_nonneg {p : ι → R} (hp : ∀ i, 0 < p i) (s : QSeq ι R) :
    0 ≤ qSeqUtil p s :=
  le_of_lt (qSeqUtil_pos hp s)

theorem qItemsetItemUtil_nonneg {p : ι → R} (hp : ∀ i, 0 < p i) (X : QItemset ι R) (i : ι) :
    0 ≤ qItemsetItemUtil p X i :=
  List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    exact qItemUtil_nonneg hp x

theorem qItemsetItemUtil_pos_of_mem {p : ι → R} (hp : ∀ i, 0 < p i) {X : QItemset ι R} {i : ι}
    (hi : i ∈ X.toItemset.items) : 0 < qItemsetItemUtil p X i := by
  rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩
  rw [qItemsetItemUtil_eq_of_mem hx]
  exact qItemUtil_pos hp x

theorem remUtil_nonneg {p : ι → R} (hp : ∀ i, 0 < p i) (s : QSeq ι R)
    (tid : Fin s.size) (i : ι) : 0 ≤ remUtil p s tid i := by
  unfold remUtil
  refine add_nonneg (List.sum_nonneg fun r hr ↦ ?_) (List.sum_nonneg fun r hr ↦ ?_)
  · rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    exact qItemUtil_nonneg hp x
  · rcases List.mem_map.mp hr with ⟨X, _, rfl⟩
    exact qItemsetUtil_nonneg hp X

omit [LinearOrder ι] in
/-- Filtering a q-item list never increases its total utility when unit profits are positive. -/
theorem sum_filter_le_sum {p : ι → R} (hp : ∀ i, 0 < p i)
    (q : QItem ι R → Bool) (l : List (QItem ι R)) :
    ((l.filter q).map (qItemUtil p)).sum ≤ (l.map (qItemUtil p)).sum := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases q z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_add_of_nonneg_of_le (qItemUtil_nonneg hp z) ih
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]
      exact add_le_add_right ih _

private theorem sum_filter_gt_le_of_lt {p : ι → R} (hp : ∀ i, 0 < p i)
    {a b : ι} (hab : a < b) (l : List (QItem ι R)) :
    ((l.filter (fun x ↦ decide (b < x.item))).map (qItemUtil p)).sum ≤
      ((l.filter (fun x ↦ decide (a < x.item))).map (qItemUtil p)).sum := by
  induction l with
  | nil => simp
  | cons z zs ihz =>
    simp only [List.filter_cons, decide_eq_true_eq]
    by_cases hbz : b < z.item
    · have haz : a < z.item := lt_trans hab hbz
      simp only [hbz, haz, ↓reduceIte, List.map_cons, List.sum_cons]
      exact add_le_add_right ihz _
    · simp only [hbz, ↓reduceIte]
      by_cases haz : a < z.item
      · simp only [haz, ↓reduceIte, List.map_cons, List.sum_cons]
        exact le_add_of_nonneg_of_le (qItemUtil_nonneg hp z) ihz
      · simp only [haz, ↓reduceIte]
        exact ihz

private theorem sum_filter_gt_step {p : ι → R} (hp : ∀ i, 0 < p i)
    {l : List (QItem ι R)} (hl : l.Pairwise (fun x y ↦ x.item < y.item))
    {a b : ι} (hab : a < b) {xb : QItem ι R} (hxb : xb ∈ l) (hitem : xb.item = b) :
    qItemUtil p xb + ((l.filter (fun x ↦ decide (b < x.item))).map (qItemUtil p)).sum ≤
      ((l.filter (fun x ↦ decide (a < x.item))).map (qItemUtil p)).sum := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hxb)
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hxb with rfl | hy
    · have ha : a < xb.item := hitem ▸ hab
      have hb : ¬ (b < xb.item) := by rw [hitem]; exact lt_irrefl _
      simp only [List.filter_cons, decide_eq_true_eq, ha, hb, ↓reduceIte,
        List.map_cons, List.sum_cons]
      exact add_le_add_right (sum_filter_gt_le_of_lt hp hab ys) _
    · have hstep := ih hl.2 hy
      have hyb : y.item < b := hitem ▸ hl.1 xb hy
      have hnb : ¬ (b < y.item) := not_lt_of_ge (le_of_lt hyb)
      simp only [List.filter_cons, decide_eq_true_eq, hnb, ↓reduceIte]
      by_cases hay : a < y.item
      · simp only [hay, ↓reduceIte, List.map_cons, List.sum_cons]
        exact le_add_of_nonneg_of_le (qItemUtil_nonneg hp y) hstep
      · simp only [hay, ↓reduceIte]
        exact hstep

private theorem item_add_filter_gt_le_listSum {p : ι → R} (hp : ∀ i, 0 < p i)
    {l : List (QItem ι R)} (hl : l.Pairwise (fun x y ↦ x.item < y.item))
    {xb : QItem ι R} (hxb : xb ∈ l) :
    qItemUtil p xb + ((l.filter (fun x ↦ decide (xb.item < x.item))).map (qItemUtil p)).sum ≤
      (l.map (qItemUtil p)).sum := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hxb)
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hxb with rfl | hy
    · simp only [List.filter_cons, decide_eq_true_eq, lt_irrefl, ↓reduceIte,
        List.map_cons, List.sum_cons]
      exact add_le_add_right (sum_filter_le_sum hp _ ys) _
    · have hstep := ih hl.2 hy
      have hlt : y.item < xb.item := hl.1 xb hy
      have hnot : ¬ (xb.item < y.item) := not_lt_of_ge (le_of_lt hlt)
      simp only [List.filter_cons, decide_eq_true_eq, hnot, ↓reduceIte,
        List.map_cons, List.sum_cons]
      exact le_add_of_nonneg_of_le (qItemUtil_nonneg hp y) hstep

/-- Fundamental remaining-utility step inequality: whenever `(tid₁, i₁) < (tid₂, i₂)`
lexicographically and `i₂` occurs in `s.itemsets[tid₂]`, the utility of `i₂` at `tid₂` plus
its remaining utility is bounded above by `remUtil p s tid₁ i₁`. -/
theorem qItemsetItemUtil_add_remUtil_le {p : ι → R} (hp : ∀ i, 0 < p i) (s : QSeq ι R)
    {tid₁ tid₂ : Fin s.size} {i₁ i₂ : ι}
    (hlex : tid₁ < tid₂ ∨ (tid₁ = tid₂ ∧ i₁ < i₂))
    (hmem : i₂ ∈ (s.itemsets[tid₂]).toItemset.items) :
    qItemsetItemUtil p (s.itemsets[tid₂]) i₂ + remUtil p s tid₂ i₂ ≤ remUtil p s tid₁ i₁ := by
  rcases List.mem_map.mp hmem with ⟨x₂, hx₂, rfl⟩
  rw [qItemsetItemUtil_eq_of_mem hx₂]
  rcases hlex with htid | ⟨rfl, hi⟩
  · unfold remUtil
    have h1 : qItemUtil p x₂ +
        (((s.itemsets[tid₂]).items.filter (fun x ↦ decide (x₂.item < x.item))).map
          (qItemUtil p)).sum ≤ qItemsetUtil p (s.itemsets[tid₂]) :=
      item_add_filter_gt_le_listSum hp (s.itemsets[tid₂]).sorted hx₂
    have hdrop : s.itemsets.drop (tid₁.val + 1) =
        (s.itemsets.drop (tid₁.val + 1)).take (tid₂.val - (tid₁.val + 1)) ++
          s.itemsets[tid₂] :: s.itemsets.drop (tid₂.val + 1) := by
      have hle : tid₁.val + 1 ≤ tid₂.val := Nat.succ_le_of_lt htid
      have hlt : tid₂.val < s.itemsets.length := tid₂.isLt
      have hsplit : s.itemsets.drop (tid₁.val + 1) =
          (s.itemsets.drop (tid₁.val + 1)).take (tid₂.val - (tid₁.val + 1)) ++
            s.itemsets.drop tid₂.val := by
        have h := (List.take_append_drop (tid₂.val - (tid₁.val + 1))
          (s.itemsets.drop (tid₁.val + 1))).symm
        rwa [List.drop_drop, Nat.add_sub_cancel' hle] at h
      calc
        s.itemsets.drop (tid₁.val + 1)
          = (s.itemsets.drop (tid₁.val + 1)).take (tid₂.val - (tid₁.val + 1)) ++
              s.itemsets.drop tid₂.val := hsplit
        _ = (s.itemsets.drop (tid₁.val + 1)).take (tid₂.val - (tid₁.val + 1)) ++
              s.itemsets[tid₂] :: s.itemsets.drop (tid₂.val + 1) := by
            rw [List.drop_eq_getElem_cons hlt]; rfl
    have htail : qItemsetUtil p (s.itemsets[tid₂]) +
        ((s.itemsets.drop (tid₂.val + 1)).map (qItemsetUtil p)).sum ≤
        ((s.itemsets.drop (tid₁.val + 1)).map (qItemsetUtil p)).sum := by
      rw [hdrop, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have hpre : 0 ≤ (((s.itemsets.drop (tid₁.val + 1)).take (tid₂.val - (tid₁.val + 1))).map
          (qItemsetUtil p)).sum :=
        List.sum_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨X, _, rfl⟩
          exact qItemsetUtil_nonneg hp X
      exact le_add_of_nonneg_left hpre
    have hfil : 0 ≤ (((s.itemsets[tid₁]).items.filter (fun x ↦ decide (i₁ < x.item))).map
        (qItemUtil p)).sum :=
      List.sum_nonneg fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
        exact qItemUtil_nonneg hp x
    calc
      qItemUtil p x₂ +
          ((((s.itemsets[tid₂]).items.filter (fun x ↦ decide (x₂.item < x.item))).map
            (qItemUtil p)).sum +
            ((s.itemsets.drop (tid₂.val + 1)).map (qItemsetUtil p)).sum)
        = (qItemUtil p x₂ +
            (((s.itemsets[tid₂]).items.filter (fun x ↦ decide (x₂.item < x.item))).map
              (qItemUtil p)).sum) +
            ((s.itemsets.drop (tid₂.val + 1)).map (qItemsetUtil p)).sum := by rw [add_assoc]
      _ ≤ qItemsetUtil p (s.itemsets[tid₂]) +
            ((s.itemsets.drop (tid₂.val + 1)).map (qItemsetUtil p)).sum :=
          add_le_add_left h1 _
      _ ≤ ((s.itemsets.drop (tid₁.val + 1)).map (qItemsetUtil p)).sum := htail
      _ ≤ (((s.itemsets[tid₁]).items.filter (fun x ↦ decide (i₁ < x.item))).map (qItemUtil p)).sum +
            ((s.itemsets.drop (tid₁.val + 1)).map (qItemsetUtil p)).sum :=
          le_add_of_nonneg_left hfil
  · unfold remUtil
    have hstep := sum_filter_gt_step hp (s.itemsets[tid₁]).sorted hi hx₂ rfl
    rw [← add_assoc]
    exact add_le_add_left hstep _

end OrderedUtilities

end Papers.arxiv_2302_11426
