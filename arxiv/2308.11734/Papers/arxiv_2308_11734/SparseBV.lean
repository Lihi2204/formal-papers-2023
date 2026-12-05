module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Fernando Afra Brito, Marcelo Keese
   Albertini, Bruno Augusto Nassif Travençolo, Gonzalo Navarro, "Dynamic Compact Data Structure
   for Temporal Reachability with Unsorted Contact Insertions", arXiv:2308.11734,
   https://arxiv.org/abs/2308.11734. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2308_11734.BitVectorSpec

/-!
# Sparse Dynamic B+-Tree Bit-Vector: Core Representation, Height Bound, and Node Merge/Split

This module defines the Prezza (2017) balanced dynamic bit-vector B+-tree with sparse leaves
(Brito et al., `arXiv:2308.11734`, Sections 2.2 and 3.3), proves its logarithmic height bound,
and implements the shared `mergeOrSplitM` node balancing primitive used by both single-bit
deletion (`SparseBVUpdate`) and Algorithm 4 `join` (`SplitJoin`).

## Main definitions

- `sparseLeafToBits`, `LeafValid`, `insertSorted`, `splitSparseLeaf`: sparse leaf encoding and
  leaf-level operations.
- `SubtreeMeta`, `SparseBVTree`, `SparseBVTree.toBits`, `SparseBVTree.zeroLeafM`: B+-tree
  structure with cached `(num, ones)` child metadata and `O(1)` sparse zero-leaf creation.
- `SparseBVTree.Occupied`, `SparseBVTree.RootValid`: B+-tree balance, metadata, and occupancy
  invariants (`⌈m/2⌉ ≤ deg ≤ m`, `⌈l/2⌉ ≤ ones ≤ l` on non-roots).
- `SparseBVTree.MergeSplitRes`, `SparseBVTree.mergeOrSplitM`: merging or evenly splitting two
  same-height nodes while preserving occupancy and bit-vector concatenation.

## Main results

- `SparseBVTree.RootValid.height_le_log`: `t.height ≤ Nat.log 2 t.oneCount + 1`.
- `SparseBVTree.mergeOrSplitM_occupied_spec`, `mergeOrSplitM_time_le`: exact semantics,
  invariant preservation, and `O(m + l)` time bound for `mergeOrSplitM`.
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

/-! ### Sparse Leaf Representation and Lemmas -/

/-- Convert a sparse leaf `(len, ones)` into its explicit `List Bool` bit-vector of length `len`,
with `1`-bits at 1-based positions occurring in `ones`. -/
@[expose] def sparseLeafToBits (len : ℕ) (ones : List ℕ) : List Bool :=
  (List.range len).map fun idx => decide ((idx + 1) ∈ ones)

/-- Validity of a sparse leaf `(len, ones)` with capacity `l`: strictly increasing 1-based
positions inside `[1, len]` and at most `l` ones. -/
@[expose] def LeafValid (l len : ℕ) (ones : List ℕ) : Prop :=
  ones.Pairwise (· < ·) ∧ (∀ p ∈ ones, 1 ≤ p ∧ p ≤ len) ∧ ones.length ≤ l

/-- Two strictly increasing lists of natural numbers with the same membership are equal. -/
theorem eq_of_pairwise_lt_of_mem_iff {xs ys : List ℕ}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y rest =>
      have : y ∈ ([] : List ℕ) := (hmem y).mpr List.mem_cons_self
      simp at this
  | cons x xs ih =>
    cases ys with
    | nil =>
      have : x ∈ ([] : List ℕ) := (hmem x).mp List.mem_cons_self
      simp at this
    | cons y ys =>
      rw [List.pairwise_cons] at hx hy
      have hx_in : x ∈ y :: ys := (hmem x).mp List.mem_cons_self
      have hy_in : y ∈ x :: xs := (hmem y).mpr List.mem_cons_self
      have hxy : x = y := by
        rw [List.mem_cons] at hx_in hy_in
        rcases hx_in with rfl | hx'
        · rfl
        · rcases hy_in with rfl | hy'
          · rfl
          · have h1 := hy.1 x hx'
            have h2 := hx.1 y hy'
            omega
      subst hxy
      congr 1
      apply ih hx.2 hy.2
      intro a
      constructor
      · intro ha
        have hlt := hx.1 a ha
        have hmem' : a ∈ x :: ys := (hmem a).mp (List.mem_cons_of_mem _ ha)
        rw [List.mem_cons] at hmem'
        rcases hmem' with rfl | h'
        · omega
        · exact h'
      · intro ha
        have hlt := hy.1 a ha
        have hmem' : a ∈ x :: xs := (hmem a).mpr (List.mem_cons_of_mem _ ha)
        rw [List.mem_cons] at hmem'
        rcases hmem' with rfl | h'
        · omega
        · exact h'

@[simp]
theorem sparseLeafToBits_length (len : ℕ) (ones : List ℕ) :
    (sparseLeafToBits len ones).length = len := by
  simp [sparseLeafToBits]

@[simp]
theorem sparseLeafToBits_nil (len : ℕ) :
    sparseLeafToBits len [] = List.replicate len false := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [sparseLeafToBits]

theorem bvAccess_sparseLeafToBits (len : ℕ) (ones : List ℕ) (i : ℕ) :
    bvAccess (sparseLeafToBits len ones) i =
      if 1 ≤ i ∧ i ≤ len then decide (i ∈ ones) else false := by
  by_cases hi : 1 ≤ i ∧ i ≤ len
  · rw [bvAccess_eq_getElem hi.1 (by simp only [sparseLeafToBits_length]; exact hi.2)]
    simp only [sparseLeafToBits, List.getElem_map, List.getElem_range, hi, and_self, ↓reduceIte]
    have hsub : i - 1 + 1 = i := by omega
    rw [hsub]
  · rcases eq_or_ne i 0 with rfl | hne
    · simp
    · rw [bvAccess_of_gt (by simp only [sparseLeafToBits_length]; omega)]
      simp [hi]

theorem bvOnes_sparseLeafToBits {l len : ℕ} {ones : List ℕ} (hv : LeafValid l len ones) :
    bvOnes (sparseLeafToBits len ones) = ones := by
  apply eq_of_pairwise_lt_of_mem_iff (bvOnes_pairwise_lt _) hv.1
  intro p
  rw [mem_bvOnes_iff, bvAccess_sparseLeafToBits]
  constructor
  · intro h
    by_cases hp : 1 ≤ p ∧ p ≤ len
    · simp only [hp, and_self, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · simp [hp] at h
  · intro hp
    have hb := hv.2.1 p hp
    simp [hb, hp]

theorem bvOneCount_sparseLeafToBits {l len : ℕ} {ones : List ℕ} (hv : LeafValid l len ones) :
    bvOneCount (sparseLeafToBits len ones) = ones.length := by
  rw [← bvOnes_length, bvOnes_sparseLeafToBits hv]

theorem bvSelect1_sparseLeafToBits {l len : ℕ} {ones : List ℕ} (hv : LeafValid l len ones)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ ones.length) :
    bvSelect1 (sparseLeafToBits len ones) j = ones[j - 1]'(by omega) := by
  have hc : j ≤ bvOneCount (sparseLeafToBits len ones) := by
    rw [bvOneCount_sparseLeafToBits hv]; exact hj2
  rw [bvSelect1_eq_getElem hj1 hc]
  simp only [bvOnes_sparseLeafToBits hv]

theorem bvRank1_sparseLeafToBits {l len : ℕ} {ones : List ℕ} (hv : LeafValid l len ones) (i : ℕ) :
    bvRank1 (sparseLeafToBits len ones) i = (ones.filter (· ≤ i)).length := by
  have htake : (sparseLeafToBits len ones).take i =
      sparseLeafToBits (min len i) (ones.filter (· ≤ i)) := by
    apply List.ext_getElem
    · simp only [List.length_take, sparseLeafToBits_length]; exact Nat.min_comm i len
    · intro idx h1 h2
      simp only [List.getElem_take, sparseLeafToBits, List.getElem_map, List.getElem_range,
        List.mem_filter, decide_eq_true_eq]
      simp only [List.length_take, sparseLeafToBits_length] at h1
      have hle : idx + 1 ≤ i := by omega
      simp [hle]
  have hvf : LeafValid l (min len i) (ones.filter (· ≤ i)) := by
    refine ⟨hv.1.filter _, ?_, (List.length_filter_le _ _).trans hv.2.2⟩
    intro p hp
    rw [List.mem_filter, decide_eq_true_eq] at hp
    have hb := hv.2.1 p hp.1
    omega
  rw [bvRank1_eq_bvOneCount_take, htake]
  exact bvOneCount_sparseLeafToBits hvf

theorem sparseLeafToBits_append {len₁ len₂ : ℕ} {ones₁ ones₂ : List ℕ}
    (h1 : ∀ p ∈ ones₁, 1 ≤ p ∧ p ≤ len₁) (h2 : ∀ p ∈ ones₂, 1 ≤ p ∧ p ≤ len₂) :
    sparseLeafToBits len₁ ones₁ ++ sparseLeafToBits len₂ ones₂ =
      sparseLeafToBits (len₁ + len₂) (ones₁ ++ ones₂.map (· + len₁)) := by
  apply List.ext_getElem
  · simp
  · intro idx hl hr
    simp only [List.length_append, sparseLeafToBits_length] at hl
    by_cases hlt : idx < len₁
    · rw [List.getElem_append_left (by simp only [sparseLeafToBits_length]; exact hlt)]
      simp only [sparseLeafToBits, List.getElem_map, List.getElem_range, List.mem_append,
        List.mem_map]
      congr 1
      apply propext
      constructor
      · intro hm; exact Or.inl hm
      · rintro (hm | ⟨q, hq, heq⟩)
        · exact hm
        · have := h2 q hq; omega
    · rw [List.getElem_append_right (by simp only [sparseLeafToBits_length]; omega)]
      simp only [sparseLeafToBits, List.getElem_map, List.getElem_range, List.mem_append,
        List.mem_map, List.length_map, List.length_range]
      congr 1
      apply propext
      constructor
      · intro hm
        exact Or.inr ⟨idx - len₁ + 1, hm, by omega⟩
      · rintro (hm | ⟨q, hq, heq⟩)
        · have := h1 _ hm; omega
        · have : q = idx - len₁ + 1 := by omega
          rwa [← this]

/-- Insert `p` into a strictly sorted list `ones` (idempotent if already present). -/
@[expose] def insertSorted : List ℕ → ℕ → List ℕ
  | [], p => [p]
  | x :: xs, p =>
    if p < x then p :: x :: xs
    else if p = x then x :: xs
    else x :: insertSorted xs p

theorem mem_insertSorted {ones : List ℕ} {p q : ℕ} :
    q ∈ insertSorted ones p ↔ q = p ∨ q ∈ ones := by
  induction ones with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    unfold insertSorted
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · subst h2; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

theorem pairwise_insertSorted {ones : List ℕ} (hs : ones.Pairwise (· < ·)) (p : ℕ) :
    (insertSorted ones p).Pairwise (· < ·) := by
  induction ones with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    unfold insertSorted
    split_ifs with h1 h2
    · rw [List.pairwise_cons]
      refine ⟨fun a ha => ?_, List.pairwise_cons.mpr hs⟩
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact h1
      · exact h1.trans (hs.1 a ha')
    · exact List.pairwise_cons.mpr hs
    · rw [List.pairwise_cons]
      refine ⟨fun a ha => ?_, ih hs.2⟩
      rw [mem_insertSorted] at ha
      rcases ha with rfl | ha'
      · omega
      · exact hs.1 a ha'

theorem length_insertSorted_le (ones : List ℕ) (p : ℕ) :
    (insertSorted ones p).length ≤ ones.length + 1 := by
  induction ones with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    unfold insertSorted
    split_ifs
    · simp
    · simp
    · simp only [List.length_cons]; omega

theorem length_insertSorted_ge (ones : List ℕ) (p : ℕ) :
    ones.length ≤ (insertSorted ones p).length := by
  induction ones with
  | nil => simp [insertSorted]
  | cons x xs ih =>
    unfold insertSorted
    split_ifs
    · simp
    · simp
    · simp only [List.length_cons]; omega

theorem sparseLeafToBits_insertSorted {len p : ℕ} {ones : List ℕ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ len) :
    sparseLeafToBits len (insertSorted ones p) = bvUpdate (sparseLeafToBits len ones) p true := by
  apply List.ext_getElem
  · simp [bvLength_bvUpdate]
  · intro idx h1 h2
    have h1' : idx + 1 ≤ (sparseLeafToBits len (insertSorted ones p)).length := by omega
    have h2' : idx + 1 ≤ (bvUpdate (sparseLeafToBits len ones) p true).length := by omega
    have ha1 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h1'
    have ha2 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h2'
    simp only [Nat.add_sub_cancel] at ha1 ha2
    rw [← ha1, ← ha2]
    by_cases heq : idx + 1 = p
    · rw [heq, bvAccess_sparseLeafToBits,
        bvAccess_bvUpdate_self hp1 (by simp only [sparseLeafToBits_length]; exact hp2)]
      simp [hp1, hp2, mem_insertSorted]
    · rw [bvAccess_bvUpdate_ne heq, bvAccess_sparseLeafToBits, bvAccess_sparseLeafToBits]
      simp only [sparseLeafToBits_length] at h1
      have hb : 1 ≤ idx + 1 ∧ idx + 1 ≤ len := ⟨by omega, by omega⟩
      simp only [hb, and_self, ↓reduceIte, mem_insertSorted, heq, false_or]

theorem sparseLeafToBits_erase {len p : ℕ} {ones : List ℕ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ len) :
    sparseLeafToBits len (ones.filter (· ≠ p)) = bvUpdate (sparseLeafToBits len ones) p false := by
  apply List.ext_getElem
  · simp [bvLength_bvUpdate]
  · intro idx h1 h2
    have h1' : idx + 1 ≤ (sparseLeafToBits len (ones.filter (· ≠ p))).length := by omega
    have h2' : idx + 1 ≤ (bvUpdate (sparseLeafToBits len ones) p false).length := by omega
    have ha1 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h1'
    have ha2 := bvAccess_eq_getElem (by omega : 1 ≤ idx + 1) h2'
    simp only [Nat.add_sub_cancel] at ha1 ha2
    rw [← ha1, ← ha2]
    by_cases heq : idx + 1 = p
    · rw [heq, bvAccess_sparseLeafToBits,
        bvAccess_bvUpdate_self hp1 (by simp only [sparseLeafToBits_length]; exact hp2)]
      simp [hp1, hp2]
    · rw [bvAccess_bvUpdate_ne heq, bvAccess_sparseLeafToBits, bvAccess_sparseLeafToBits]
      simp only [sparseLeafToBits_length] at h1
      have hb : 1 ≤ idx + 1 ∧ idx + 1 ≤ len := ⟨by omega, by omega⟩
      simp only [hb, and_self, ↓reduceIte, List.mem_filter, decide_eq_true_eq, ne_eq, heq,
        not_false_eq_true, and_true]

/-- Split a valid sparse leaf of `ones` at index `mid` (`1 ≤ mid < ones.length`) into two sparse
leaves whose bit-vectors concatenate to the original bit-vector. -/
@[expose] def splitSparseLeaf (len : ℕ) (ones : List ℕ) (mid : ℕ) :
    (ℕ × List ℕ) × (ℕ × List ℕ) :=
  let cut := ones.getD (mid - 1) 0
  let leftOnes := ones.take mid
  let rightOnes := (ones.drop mid).map (· - cut)
  ((cut, leftOnes), (len - cut, rightOnes))

private theorem map_sub_add_eq_self (xs : List ℕ) (c : ℕ) (h : ∀ x ∈ xs, c ≤ x) :
    (xs.map (· - c)).map (· + c) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx := h x List.mem_cons_self
    simp only [List.map_cons]
    congr 1
    · omega
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem splitSparseLeaf_spec {len mid : ℕ} {ones : List ℕ}
    (hs : ones.Pairwise (· < ·)) (hb : ∀ p ∈ ones, 1 ≤ p ∧ p ≤ len)
    (hm1 : 1 ≤ mid) (hm2 : mid < ones.length) :
    let ((len₁, ones₁), (len₂, ones₂)) := splitSparseLeaf len ones mid
    ones₁.Pairwise (· < ·) ∧ (∀ p ∈ ones₁, 1 ≤ p ∧ p ≤ len₁) ∧ ones₁.length = mid ∧
    ones₂.Pairwise (· < ·) ∧ (∀ p ∈ ones₂, 1 ≤ p ∧ p ≤ len₂) ∧
      ones₂.length = ones.length - mid ∧
    sparseLeafToBits len₁ ones₁ ++ sparseLeafToBits len₂ ones₂ = sparseLeafToBits len ones := by
  dsimp only [splitSparseLeaf]
  have hcut_eq : ones.getD (mid - 1) 0 = ones[mid - 1]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : mid - 1 < ones.length)]
  set cut := ones.getD (mid - 1) 0
  have hcut_mem : cut ∈ ones := by rw [hcut_eq]; exact List.getElem_mem _
  have hcut_b := hb cut hcut_mem
  have hleft_pw : (ones.take mid).Pairwise (· < ·) := hs.take
  have hleft_b : ∀ p ∈ ones.take mid, 1 ≤ p ∧ p ≤ cut := by
    intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨k, hk, rfl⟩
    simp only [List.length_take] at hk
    rw [List.getElem_take]
    have h1 := (hb _ (List.getElem_mem (by omega : k < ones.length))).1
    refine ⟨h1, ?_⟩
    rw [hcut_eq]
    by_cases hlt : k < mid - 1
    · exact (List.pairwise_iff_getElem.mp hs k (mid - 1) (by omega) (by omega) hlt).le
    · have : k = mid - 1 := by omega
      subst this; exact le_rfl
  have hdrop_gt : ∀ p ∈ ones.drop mid, cut < p := by
    intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨k, hk, rfl⟩
    simp only [List.length_drop] at hk
    rw [List.getElem_drop, hcut_eq]
    exact List.pairwise_iff_getElem.mp hs (mid - 1) (mid + k) (by omega) (by omega) (by omega)
  have hright_pw : ((ones.drop mid).map (· - cut)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hs.drop
    intro a b ha hb' hab
    have ha_gt := hdrop_gt a ha
    have hb_gt := hdrop_gt b hb'
    omega
  have hright_b : ∀ p ∈ (ones.drop mid).map (· - cut), 1 ≤ p ∧ p ≤ len - cut := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    have hq_gt := hdrop_gt q hq
    have hq_b := hb q (List.mem_of_mem_drop hq)
    omega
  have hcat : sparseLeafToBits cut (ones.take mid) ++
      sparseLeafToBits (len - cut) ((ones.drop mid).map (· - cut)) =
      sparseLeafToBits len ones := by
    rw [sparseLeafToBits_append hleft_b hright_b]
    have hlen : cut + (len - cut) = len := by omega
    rw [hlen]
    have hones : ones.take mid ++ ((ones.drop mid).map (· - cut)).map (· + cut) = ones := by
      rw [map_sub_add_eq_self (ones.drop mid) cut (fun q hq => (hdrop_gt q hq).le),
        List.take_append_drop]
    rw [hones]
  refine ⟨hleft_pw, hleft_b, by simp; omega, hright_pw, hright_b, by simp, hcat⟩

/-! ### Balanced Dynamic B+-Tree Structure and Invariants -/

/-- Metadata summarizing a child subtree in a Prezza dynamic bit-vector B+-tree (`fig:dynamicbv`):
total bit length `num` and total number of `1`-bits `ones`. -/
@[ext]
structure SubtreeMeta where
  /-- Total number of bits stored in the subtree. -/
  num : ℕ
  /-- Total number of `1`-bits stored in the subtree. -/
  ones : ℕ
  deriving DecidableEq, Repr

/-- A balanced dynamic B+-tree representing a bit-vector with sparse leaves (Prezza 2017;
Brito et al. `arXiv:2308.11734`, Sections 2.2 and 3.3). -/
inductive SparseBVTree where
  /-- A sparse leaf of bit-length `len` storing strictly increasing 1-based `1`-positions. -/
  | leaf (len : ℕ) (ones : List ℕ) : SparseBVTree
  /-- An internal node storing child subtrees annotated with `(num, ones)` metadata. -/
  | node (entries : List (SubtreeMeta × SparseBVTree)) : SparseBVTree
  deriving Repr

namespace SparseBVTree

/-- A child entry in an internal node of `SparseBVTree`. -/
abbrev Entry := SubtreeMeta × SparseBVTree

/-- Termination helper: every entry child has strictly smaller `sizeOf` than its parent node. -/
theorem sizeOf_child_lt {e : Entry} {es : List Entry} (he : e ∈ es) :
    sizeOf e.2 < sizeOf (node es) := by
  have h1 : sizeOf e < sizeOf es := List.sizeOf_lt_of_mem he
  have h2 : sizeOf e.2 < sizeOf e := by cases e; simp; omega
  have h3 : sizeOf es < sizeOf (node es) := by simp
  omega

/-- Cached bit-length of an entry's child subtree. -/
@[expose] def Entry.num (e : Entry) : ℕ := e.1.num

/-- Cached `1`-bit count of an entry's child subtree. -/
@[expose] def Entry.ones (e : Entry) : ℕ := e.1.ones

/-- Child subtree stored in an entry. -/
@[expose] def Entry.child (e : Entry) : SparseBVTree := e.2

/-- Total bit-length of a `SparseBVTree`, computed from the root's immediate metadata. -/
@[expose] def bitLen : SparseBVTree → ℕ
  | leaf len _ => len
  | node entries => (entries.map (·.1.num)).sum

/-- Total number of `1`-bits of a `SparseBVTree`, computed from the root's immediate metadata. -/
@[expose] def oneCount : SparseBVTree → ℕ
  | leaf _ ones => ones.length
  | node entries => (entries.map (·.1.ones)).sum

/-- Height of a `SparseBVTree` (a leaf has height `1`). -/
@[expose] def height : SparseBVTree → ℕ
  | leaf _ _ => 1
  | node entries => heightList entries + 1
where
  /-- Maximum child height among entries. -/
  heightList : List Entry → ℕ
    | [] => 0
    | e :: rest => max e.2.height (heightList rest)

/-- Construct an internal child entry by caching the child's `bitLen` and `oneCount`. -/
@[expose] def mkEntry (t : SparseBVTree) : Entry :=
  (⟨t.bitLen, t.oneCount⟩, t)

/-- Semantic bit-vector represented by a `SparseBVTree`. -/
@[expose] def toBits : SparseBVTree → List Bool
  | leaf len ones => sparseLeafToBits len ones
  | node entries => toBitsList entries
where
  /-- Concatenated bit-vectors of a list of entries. -/
  toBitsList : List Entry → List Bool
    | [] => []
    | e :: rest => e.2.toBits ++ toBitsList rest

/-- Construct a zero-filled sparse tree of arbitrary bit-length `len` in `O(1)` time
(Lemma `lemma:unsetrangecost`, `main.tex:625,727`). -/
@[expose] def zeroLeaf (len : ℕ) : SparseBVTree :=
  leaf len []

/-- Timed construction of a zero-filled sparse tree in `1` tick (`O(1)`). -/
@[expose] def zeroLeafM (len : ℕ) : TimeM ℕ SparseBVTree :=
  ⟨zeroLeaf len, 1⟩

@[simp]
theorem toBits_leaf (len : ℕ) (ones : List ℕ) :
    (leaf len ones).toBits = sparseLeafToBits len ones := rfl

@[simp]
theorem toBits_zeroLeaf (len : ℕ) :
    (zeroLeaf len).toBits = List.replicate len false :=
  sparseLeafToBits_nil len

theorem toBits_node (es : List Entry) : (node es).toBits = toBits.toBitsList es := rfl

theorem mkEntry_num (t : SparseBVTree) : (mkEntry t).1.num = t.bitLen := rfl

theorem mkEntry_ones (t : SparseBVTree) : (mkEntry t).1.ones = t.oneCount := rfl

theorem mkEntry_snd (t : SparseBVTree) : (mkEntry t).2 = t := rfl

theorem bitLen_zeroLeaf (len : ℕ) : (zeroLeaf len).bitLen = len := rfl

theorem oneCount_zeroLeaf (len : ℕ) : (zeroLeaf len).oneCount = 0 := rfl

theorem height_zeroLeaf (len : ℕ) : (zeroLeaf len).height = 1 := rfl

theorem height_node (es : List Entry) : (node es).height = height.heightList es + 1 := rfl

theorem leafValid_iff (l len : ℕ) (ones : List ℕ) :
    LeafValid l len ones ↔
      ones.Pairwise (· < ·) ∧ (∀ p ∈ ones, 1 ≤ p ∧ p ≤ len) ∧ ones.length ≤ l := Iff.rfl

@[simp]
theorem toBitsList_nil : toBits.toBitsList [] = [] := rfl

@[simp]
theorem toBitsList_cons (e : Entry) (rest : List Entry) :
    toBits.toBitsList (e :: rest) = e.2.toBits ++ toBits.toBitsList rest := rfl

theorem toBitsList_append (es₁ es₂ : List Entry) :
    toBits.toBitsList (es₁ ++ es₂) = toBits.toBitsList es₁ ++ toBits.toBitsList es₂ := by
  induction es₁ with
  | nil => rfl
  | cons e rest ih => simp [ih, List.append_assoc]

@[simp]
theorem bitLen_leaf (len : ℕ) (ones : List ℕ) : (leaf len ones).bitLen = len := rfl

@[simp]
theorem oneCount_leaf (len : ℕ) (ones : List ℕ) : (leaf len ones).oneCount = ones.length := rfl

@[simp]
theorem height_leaf (len : ℕ) (ones : List ℕ) : (leaf len ones).height = 1 := rfl

theorem height_pos (t : SparseBVTree) : 1 ≤ t.height := by
  cases t <;> simp [height]

theorem heightList_eq_of_const {es : List Entry} {h : ℕ} (hne : es ≠ [])
    (hall : ∀ e ∈ es, e.2.height = h) :
    height.heightList es = h := by
  induction es with
  | nil => contradiction
  | cons e rest ih =>
    have he : e.2.height = h := hall e List.mem_cons_self
    cases rest with
    | nil => simp [height.heightList, he]
    | cons e' rest' =>
      have hr : height.heightList (e' :: rest') = h :=
        ih (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rw [height.heightList, he, hr, max_self]

theorem height_node_of_const {es : List Entry} {h : ℕ} (hne : es ≠ [])
    (hall : ∀ e ∈ es, e.2.height = h) :
    (node es).height = h + 1 := by
  simp [height, heightList_eq_of_const hne hall]

/-- Non-root B+-tree occupancy, metadata, leaf-validity, and balance invariant. -/
@[expose] def Occupied (m l : ℕ) : SparseBVTree → Prop
  | leaf len ones => LeafValid l len ones ∧ (l + 1) / 2 ≤ ones.length
  | node entries =>
    (m + 1) / 2 ≤ entries.length ∧ entries.length ≤ m ∧
    (∀ e ∈ entries, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.2.height = e₂.2.height)
termination_by t => t
decreasing_by exact sizeOf_child_lt ‹_›

/-- Root B+-tree invariant: a root leaf holds `0..l` ones; a root internal node has `2..m`
`Occupied` children of equal height with valid cached metadata. -/
@[expose] def RootValid (m l : ℕ) : SparseBVTree → Prop
  | leaf len ones => LeafValid l len ones
  | node entries =>
    2 ≤ entries.length ∧ entries.length ≤ m ∧
    (∀ e ∈ entries, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
    (∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.2.height = e₂.2.height)

theorem occupied_leaf_iff (m l len : ℕ) (ones : List ℕ) :
    Occupied m l (leaf len ones) ↔ LeafValid l len ones ∧ (l + 1) / 2 ≤ ones.length := by
  rw [Occupied]

theorem occupied_node_iff (m l : ℕ) (entries : List Entry) :
    Occupied m l (node entries) ↔
      (m + 1) / 2 ≤ entries.length ∧ entries.length ≤ m ∧
      (∀ e ∈ entries, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
      (∀ e₁ ∈ entries, ∀ e₂ ∈ entries, e₁.2.height = e₂.2.height) := by
  rw [Occupied]

theorem Occupied.rootValid {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree} (h : Occupied m l t) :
    RootValid m l t := by
  cases t with
  | leaf len ones =>
    rw [occupied_leaf_iff] at h
    exact h.1
  | node entries =>
    rw [occupied_node_iff] at h
    exact ⟨by omega, h.2.1, h.2.2.1, h.2.2.2⟩

theorem rootValid_zeroLeaf (m l len : ℕ) : RootValid m l (zeroLeaf len) :=
  ⟨List.Pairwise.nil, by simp, by simp⟩

theorem RootValid.node_ne_nil {m l : ℕ} {es : List Entry} (h : RootValid m l (node es)) :
    es ≠ [] := by
  intro h0; subst h0; exact absurd h.1 (by decide)

theorem RootValid.node_tail_ne_nil {m l : ℕ} {e : Entry} {rest : List Entry}
    (h : RootValid m l (node (e :: rest))) : rest ≠ [] := by
  intro h0; subst h0; have := h.1; simp at this

theorem RootValid.node_dropLast_ne_nil {m l : ℕ} {es : List Entry}
    (h : RootValid m l (node es)) : es.dropLast ≠ [] := by
  intro h0
  have hlen : es.dropLast.length = es.length - 1 := List.length_dropLast
  rw [h0] at hlen
  have := h.1; simp at hlen; omega

theorem RootValid.node_head_height {m l : ℕ} {e : Entry} {rest : List Entry}
    (h : RootValid m l (node (e :: rest))) :
    (node (e :: rest)).height = e.2.height + 1 :=
  height_node_of_const (List.cons_ne_nil _ _)
    (fun x hx => h.2.2.2 x hx e List.mem_cons_self)

theorem Occupied.toBits_length {m l : ℕ} {t : SparseBVTree} (h : Occupied m l t) :
    t.toBits.length = t.bitLen := by
  match t with
  | leaf len ones => simp
  | node entries =>
    rw [occupied_node_iff] at h
    simp only [toBits, bitLen]
    have hrec : ∀ es : List Entry, (∀ e ∈ es, e ∈ entries) →
        (toBits.toBitsList es).length = (es.map (·.1.num)).sum := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons e rest ih =>
        intro hsub
        have he_mem : e ∈ entries := hsub e List.mem_cons_self
        have he := h.2.2.1 e he_mem
        have h1 : e.2.toBits.length = e.2.bitLen := he.1.toBits_length
        have h2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        simp only [toBitsList_cons, List.length_append, List.map_cons, List.sum_cons]
        omega
    exact hrec entries (fun _ he => he)
termination_by t
decreasing_by exact sizeOf_child_lt he_mem

theorem Occupied.bvOneCount_toBits {m l : ℕ} {t : SparseBVTree} (h : Occupied m l t) :
    bvOneCount t.toBits = t.oneCount := by
  match t with
  | leaf len ones =>
    rw [occupied_leaf_iff] at h
    exact bvOneCount_sparseLeafToBits h.1
  | node entries =>
    rw [occupied_node_iff] at h
    simp only [toBits, oneCount]
    have hrec : ∀ es : List Entry, (∀ e ∈ es, e ∈ entries) →
        bvOneCount (toBits.toBitsList es) = (es.map (·.1.ones)).sum := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons e rest ih =>
        intro hsub
        have he_mem : e ∈ entries := hsub e List.mem_cons_self
        have he := h.2.2.1 e he_mem
        have h1 : bvOneCount e.2.toBits = e.2.oneCount := he.1.bvOneCount_toBits
        have h2 := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        simp only [toBitsList_cons, bvOneCount_append, List.map_cons, List.sum_cons]
        omega
    exact hrec entries (fun _ he => he)
termination_by t
decreasing_by exact sizeOf_child_lt he_mem

theorem RootValid.toBits_length {m l : ℕ} {t : SparseBVTree} (h : RootValid m l t) :
    t.toBits.length = t.bitLen := by
  cases t with
  | leaf len ones => simp
  | node entries =>
    simp only [toBits, bitLen]
    have hrec : ∀ es : List Entry,
        (∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen) →
        (toBits.toBitsList es).length = (es.map (·.1.num)).sum := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons e rest ih =>
        intro hall
        have he := hall e List.mem_cons_self
        have h1 := he.1.toBits_length
        have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        simp only [toBitsList_cons, List.length_append, List.map_cons, List.sum_cons]
        omega
    exact hrec entries (fun e he => ⟨(h.2.2.1 e he).1, (h.2.2.1 e he).2.1⟩)

theorem RootValid.bvOneCount_toBits {m l : ℕ} {t : SparseBVTree} (h : RootValid m l t) :
    bvOneCount t.toBits = t.oneCount := by
  cases t with
  | leaf len ones => exact bvOneCount_sparseLeafToBits h
  | node entries =>
    simp only [toBits, oneCount]
    have hrec : ∀ es : List Entry,
        (∀ e ∈ es, Occupied m l e.2 ∧ e.1.ones = e.2.oneCount) →
        bvOneCount (toBits.toBitsList es) = (es.map (·.1.ones)).sum := by
      intro es
      induction es with
      | nil => intro _; rfl
      | cons e rest ih =>
        intro hall
        have he := hall e List.mem_cons_self
        have h1 := he.1.bvOneCount_toBits
        have h2 := ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        simp only [toBitsList_cons, bvOneCount_append, List.map_cons, List.sum_cons]
        omega
    exact hrec entries (fun e he => ⟨(h.2.2.1 e he).1, (h.2.2.1 e he).2.2⟩)

theorem RootValid.child_height {m l : ℕ} {es : List Entry} (h : RootValid m l (node es))
    {e : Entry} (he : e ∈ es) : e.2.height + 1 = (node es).height := by
  have hne : es ≠ [] := by intro h0; subst h0; simp [RootValid] at h
  have hall : ∀ x ∈ es, x.2.height = e.2.height := fun x hx => h.2.2.2 x hx e he
  rw [height_node_of_const hne hall]

/-! ### Logarithmic Height Bound -/

private theorem length_mul_le_sum {xs : List ℕ} {c : ℕ} (h : ∀ x ∈ xs, c ≤ x) :
    xs.length * c ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Every `Occupied` subtree of height `h` contains at least `⌈l/2⌉ * ⌈m/2⌉^(h - 1)` ones. -/
theorem Occupied.mul_pow_le_oneCount {m l : ℕ} (hm : 3 ≤ m) {t : SparseBVTree}
    (h : Occupied m l t) :
    ((l + 1) / 2) * ((m + 1) / 2) ^ (t.height - 1) ≤ t.oneCount := by
  match t with
  | leaf len ones =>
    rw [occupied_leaf_iff] at h
    simp only [height_leaf, Nat.sub_self, Nat.pow_zero, Nat.mul_one, oneCount_leaf]
    exact h.2
  | node [] =>
    rw [occupied_node_iff] at h
    simp at h; omega
  | node (e₀ :: rest) =>
    rw [occupied_node_iff] at h
    have hne : e₀ :: rest ≠ [] := List.cons_ne_nil _ _
    have hconst : ∀ e ∈ e₀ :: rest, e.2.height = e₀.2.height :=
      fun e he => h.2.2.2 e he e₀ List.mem_cons_self
    have hht : (node (e₀ :: rest)).height = e₀.2.height + 1 := height_node_of_const hne hconst
    rw [hht, Nat.add_sub_cancel]
    have hch_ge : ∀ e ∈ e₀ :: rest,
        ((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1) ≤ e.1.ones := by
      intro e he
      have ho := (h.2.2.1 e he).1
      rw [(h.2.2.1 e he).2.2, ← hconst e he]
      exact ho.mul_pow_le_oneCount hm
    have hsum : (e₀ :: rest).length * (((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1)) ≤
        ((e₀ :: rest).map (·.1.ones)).sum := by
      have hs := length_mul_le_sum (xs := (e₀ :: rest).map (·.1.ones))
        (c := ((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1))
        (by intro v hv; rw [List.mem_map] at hv; rcases hv with ⟨e, he, rfl⟩; exact hch_ge e he)
      simpa [List.length_map] using hs
    have hpow : e₀.2.height = (e₀.2.height - 1) + 1 := by
      have := height_pos e₀.2; omega
    calc ((l + 1) / 2) * ((m + 1) / 2) ^ e₀.2.height
        = ((m + 1) / 2) * (((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1)) := by
          conv_lhs => rw [hpow, Nat.pow_succ]
          rw [Nat.mul_comm (((m + 1) / 2) ^ (e₀.2.height - 1)), ← Nat.mul_assoc,
            Nat.mul_comm ((l + 1) / 2), Nat.mul_assoc]
      _ ≤ (e₀ :: rest).length * (((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1)) :=
          Nat.mul_le_mul_right _ h.1
      _ ≤ (node (e₀ :: rest)).oneCount := hsum
termination_by t
decreasing_by exact sizeOf_child_lt he

/-- A well-formed root of height `≥ 2` holds at least `2 ^ (height - 1)` ones. -/
theorem RootValid.two_pow_le_oneCount {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : SparseBVTree} (h : RootValid m l t) (h2 : 2 ≤ t.height) :
    2 ^ (t.height - 1) ≤ t.oneCount := by
  cases t with
  | leaf len ones => simp at h2
  | node entries =>
    have hne : entries ≠ [] := by intro h0; subst h0; simp [RootValid] at h
    obtain ⟨e₀, rest, rfl⟩ : ∃ e₀ rest, entries = e₀ :: rest := List.exists_cons_of_ne_nil hne
    have hconst : ∀ e ∈ e₀ :: rest, e.2.height = e₀.2.height :=
      fun e he => h.2.2.2 e he e₀ List.mem_cons_self
    have hht : (node (e₀ :: rest)).height = e₀.2.height + 1 := height_node_of_const hne hconst
    rw [hht, Nat.add_sub_cancel]
    have hch_ge : ∀ e ∈ e₀ :: rest,
        ((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1) ≤ e.1.ones := by
      intro e he
      have ho := (h.2.2.1 e he).1
      rw [(h.2.2.1 e he).2.2, ← hconst e he]
      exact ho.mul_pow_le_oneCount hm
    have hsum : (e₀ :: rest).length * (((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1)) ≤
        ((e₀ :: rest).map (·.1.ones)).sum := by
      have hs := length_mul_le_sum (xs := (e₀ :: rest).map (·.1.ones))
        (c := ((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1))
        (by intro v hv; rw [List.mem_map] at hv; rcases hv with ⟨e, he, rfl⟩; exact hch_ge e he)
      simpa [List.length_map] using hs
    have hpow : e₀.2.height = (e₀.2.height - 1) + 1 := by
      have := height_pos e₀.2; omega
    have hbase : 2 ^ (e₀.2.height - 1) ≤ ((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1) := by
      have h1 : 1 ≤ (l + 1) / 2 := by omega
      have h2' : 2 ≤ (m + 1) / 2 := by omega
      calc 2 ^ (e₀.2.height - 1) = 1 * 2 ^ (e₀.2.height - 1) := (Nat.one_mul _).symm
        _ ≤ ((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1) :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2' _)
    calc 2 ^ e₀.2.height
        = 2 * 2 ^ (e₀.2.height - 1) := by
          conv_lhs => rw [hpow, Nat.pow_succ, Nat.mul_comm]
      _ ≤ (e₀ :: rest).length * (((l + 1) / 2) * ((m + 1) / 2) ^ (e₀.2.height - 1)) :=
          Nat.mul_le_mul h.1 hbase
      _ ≤ (node (e₀ :: rest)).oneCount := hsum

/-- Logarithmic height bound: a well-formed sparse dynamic bit-vector tree with at most `τ` ones
has height at most `Nat.log 2 τ + 1`. -/
theorem RootValid.height_le_log {m l τ : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t : SparseBVTree} (h : RootValid m l t) (hτ : t.oneCount ≤ τ) :
    t.height ≤ Nat.log 2 τ + 1 := by
  rcases Nat.lt_or_ge t.height 2 with h1 | h2
  · omega
  · have hpow : 2 ^ (t.height - 1) ≤ τ := (h.two_pow_le_oneCount hm hl h2).trans hτ
    have hlog := Nat.le_log_of_pow_le (by omega : 1 < 2) hpow
    omega

/-! ### Shared Node Merge-or-Split Primitive (`mergeOrSplitM`) -/

/-- Result of merging or splitting two same-height nodes: either a single node of the same height,
or two evenly balanced `Occupied` nodes of the same height. -/
inductive MergeSplitRes where
  /-- Merged into one node of the same height. -/
  | single (t : SparseBVTree) : MergeSplitRes
  /-- Split evenly into two balanced nodes of the same height. -/
  | split (left right : SparseBVTree) : MergeSplitRes
  deriving Repr

/-- Merge two same-height `SparseBVTree`s if their combined entries fit within capacity (`l` for
leaves, `m` for internal nodes); otherwise split them evenly into two `Occupied` nodes. -/
@[expose] def mergeOrSplitM (m l : ℕ) : SparseBVTree → SparseBVTree → TimeM ℕ MergeSplitRes
  | leaf len₁ ones₁, leaf len₂ ones₂ =>
    let combined := ones₁ ++ ones₂.map (· + len₁)
    let totalLen := len₁ + len₂
    let cost := ones₁.length + ones₂.length + 1
    if combined.length ≤ l then
      ⟨.single (leaf totalLen combined), cost⟩
    else
      let mid := combined.length / 2
      let ((l₁, o₁), (l₂, o₂)) := splitSparseLeaf totalLen combined mid
      ⟨.split (leaf l₁ o₁) (leaf l₂ o₂), cost + combined.length⟩
  | node es₁, node es₂ =>
    let combined := es₁ ++ es₂
    let cost := es₁.length + es₂.length + 1
    if combined.length ≤ m then
      ⟨.single (node combined), cost⟩
    else
      let mid := combined.length / 2
      ⟨.split (node (combined.take mid)) (node (combined.drop mid)), cost + combined.length⟩
  | t₁, _ => ⟨.single t₁, 1⟩

private theorem combined_leaf_valid {len₁ len₂ : ℕ} {ones₁ ones₂ : List ℕ}
    (hs₁ : ones₁.Pairwise (· < ·)) (hb₁ : ∀ p ∈ ones₁, 1 ≤ p ∧ p ≤ len₁)
    (hs₂ : ones₂.Pairwise (· < ·)) (hb₂ : ∀ p ∈ ones₂, 1 ≤ p ∧ p ≤ len₂) :
    (ones₁ ++ ones₂.map (· + len₁)).Pairwise (· < ·) ∧
    (∀ p ∈ ones₁ ++ ones₂.map (· + len₁), 1 ≤ p ∧ p ≤ len₁ + len₂) := by
  constructor
  · rw [List.pairwise_append]
    refine ⟨hs₁, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hs₂.imp fun {a b} hab => by omega
    · intro a ha b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨q, hq, rfl⟩
      have ha' := hb₁ a ha
      have hq' := hb₂ q hq
      omega
  · intro p hp
    rw [List.mem_append, List.mem_map] at hp
    rcases hp with h | ⟨q, hq, rfl⟩
    · have := hb₁ p h; omega
    · have := hb₂ q hq; omega

/-- Complete specification of `mergeOrSplitM` for two same-height nodes whose entry counts sum
to at least `⌈l/2⌉` (leaves) or `⌈m/2⌉` (internal nodes) and individually respect capacity. -/
theorem mergeOrSplitM_occupied_spec {m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {t₁ t₂ : SparseBVTree} (hh : t₁.height = t₂.height)
    (h₁ : match t₁ with
      | leaf len ones => LeafValid l len ones
      | node es => es.length ≤ m ∧
          (∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
          (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.2.height = e₂.2.height) ∧ es ≠ [])
    (h₂ : match t₂ with
      | leaf len ones => LeafValid l len ones
      | node es => es.length ≤ m ∧
          (∀ e ∈ es, Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount) ∧
          (∀ e₁ ∈ es, ∀ e₂ ∈ es, e₁.2.height = e₂.2.height) ∧ es ≠ [])
    (hmin : match t₁, t₂ with
      | leaf _ o₁, leaf _ o₂ => (l + 1) / 2 ≤ o₁.length + o₂.length
      | node es₁, node es₂ => (m + 1) / 2 ≤ es₁.length + es₂.length
      | _, _ => True) :
    match (mergeOrSplitM m l t₁ t₂).ret with
    | .single t =>
      Occupied m l t ∧ t.height = t₁.height ∧ t.toBits = t₁.toBits ++ t₂.toBits
    | .split lNode rNode =>
      Occupied m l lNode ∧ Occupied m l rNode ∧
      lNode.height = t₁.height ∧ rNode.height = t₁.height ∧
      lNode.toBits ++ rNode.toBits = t₁.toBits ++ t₂.toBits := by
  match t₁, t₂ with
  | leaf len₁ ones₁, leaf len₂ ones₂ =>
    dsimp only [mergeOrSplitM]
    have hcomb := combined_leaf_valid h₁.1 h₁.2.1 h₂.1 h₂.2.1
    set combined := ones₁ ++ ones₂.map (· + len₁)
    have hclen : combined.length = ones₁.length + ones₂.length := by simp [combined]
    have hbits : sparseLeafToBits (len₁ + len₂) combined =
        sparseLeafToBits len₁ ones₁ ++ sparseLeafToBits len₂ ones₂ :=
      (sparseLeafToBits_append h₁.2.1 h₂.2.1).symm
    by_cases hfit : combined.length ≤ l
    · simp only [hfit, ↓reduceIte]
      rw [occupied_leaf_iff]
      exact ⟨⟨⟨hcomb.1, hcomb.2, hfit⟩, by rw [hclen]; exact hmin⟩, rfl, hbits⟩
    · simp only [hfit, ↓reduceIte]
      have hmid1 : 1 ≤ combined.length / 2 := by omega
      have hmid2 : combined.length / 2 < combined.length := by omega
      have hsp := splitSparseLeaf_spec hcomb.1 hcomb.2 hmid1 hmid2
      have hlen_le : combined.length ≤ 2 * l := by
        have := h₁.2.2; have := h₂.2.2; omega
      cases hsp_eq : splitSparseLeaf (len₁ + len₂) combined (combined.length / 2) with
      | mk p₁ p₂ =>
        cases p₁ with
        | mk l₁ o₁ =>
          cases p₂ with
          | mk l₂ o₂ =>
            rw [hsp_eq] at hsp
            rcases hsp with ⟨lpw, lb, llen, rpw, rb, rlen, hcat⟩
            dsimp only [LeafValid] at lpw lb llen rpw rb rlen hcat ⊢
            rw [occupied_leaf_iff, occupied_leaf_iff]
            refine ⟨⟨⟨lpw, lb, by omega⟩, by omega⟩, ⟨⟨rpw, rb, by omega⟩, by omega⟩,
              rfl, rfl, hcat.trans hbits⟩
  | leaf _ _, node es₂ =>
    exfalso
    have hne := h₂.2.2.2
    obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
    have hht : (node es₂).height = e₀.2.height + 1 :=
      height_node_of_const hne
        (fun x hx => h₂.2.2.1 x hx e₀ (by rw [he₀]; exact List.mem_cons_self))
    have := height_pos e₀.2
    simp only [height_leaf] at hh; omega
  | node es₁, leaf _ _ =>
    exfalso
    have hne := h₁.2.2.2
    obtain ⟨e₀, _, he₀⟩ := List.exists_cons_of_ne_nil hne
    have hht : (node es₁).height = e₀.2.height + 1 :=
      height_node_of_const hne
        (fun x hx => h₁.2.2.1 x hx e₀ (by rw [he₀]; exact List.mem_cons_self))
    have := height_pos e₀.2
    simp only [height_leaf] at hh; omega
  | node es₁, node es₂ =>
    dsimp only [mergeOrSplitM]
    obtain ⟨e₁, _, he₁⟩ := List.exists_cons_of_ne_nil h₁.2.2.2
    obtain ⟨e₂, _, he₂⟩ := List.exists_cons_of_ne_nil h₂.2.2.2
    have hht₁ : (node es₁).height = e₁.2.height + 1 :=
      height_node_of_const h₁.2.2.2
        (fun x hx => h₁.2.2.1 x hx e₁ (by rw [he₁]; exact List.mem_cons_self))
    have hht₂ : (node es₂).height = e₂.2.height + 1 :=
      height_node_of_const h₂.2.2.2
        (fun x hx => h₂.2.2.1 x hx e₂ (by rw [he₂]; exact List.mem_cons_self))
    have heq_ch : e₁.2.height = e₂.2.height := by omega
    have hall_ch : ∀ e ∈ es₁ ++ es₂,
        Occupied m l e.2 ∧ e.1.num = e.2.bitLen ∧ e.1.ones = e.2.oneCount := by
      intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · exact h₁.2.1 e he
      · exact h₂.2.1 e he
    have hall_ht : ∀ e ∈ es₁ ++ es₂, e.2.height = e₁.2.height := by
      intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · exact h₁.2.2.1 e he e₁ (by rw [he₁]; exact List.mem_cons_self)
      · exact (h₂.2.2.1 e he e₂ (by rw [he₂]; exact List.mem_cons_self)).trans heq_ch.symm
    by_cases hfit : (es₁ ++ es₂).length ≤ m
    · simp only [hfit, ↓reduceIte]
      have hne : es₁ ++ es₂ ≠ [] := by simp [h₁.2.2.2]
      rw [occupied_node_iff]
      refine ⟨⟨by simp only [List.length_append]; exact hmin, hfit, hall_ch,
        fun a ha b hb => (hall_ht a ha).trans (hall_ht b hb).symm⟩,
        by rw [height_node_of_const hne hall_ht, hht₁],
        toBitsList_append es₁ es₂⟩
    · simp only [hfit, ↓reduceIte]
      set combined := es₁ ++ es₂
      set mid := combined.length / 2
      have hclen : combined.length = es₁.length + es₂.length := List.length_append
      have hle2m : combined.length ≤ 2 * m := by have := h₁.1; have := h₂.1; omega
      have hneL : combined.take mid ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_take, List.length_nil] at this
        omega
      have hneR : combined.drop mid ≠ [] := by
        intro h0
        have := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at this
        omega
      have hhtL : (node (combined.take mid)).height = e₁.2.height + 1 :=
        height_node_of_const hneL (fun e he => hall_ht e (List.mem_of_mem_take he))
      have hhtR : (node (combined.drop mid)).height = e₁.2.height + 1 :=
        height_node_of_const hneR (fun e he => hall_ht e (List.mem_of_mem_drop he))
      rw [occupied_node_iff, occupied_node_iff]
      refine ⟨⟨by simp; omega, by simp; omega,
        fun e he => hall_ch e (List.mem_of_mem_take he),
        fun a ha b hb => (hall_ht a (List.mem_of_mem_take ha)).trans
          (hall_ht b (List.mem_of_mem_take hb)).symm⟩,
        ⟨by simp; omega, by simp; omega,
        fun e he => hall_ch e (List.mem_of_mem_drop he),
        fun a ha b hb => (hall_ht a (List.mem_of_mem_drop ha)).trans
          (hall_ht b (List.mem_of_mem_drop hb)).symm⟩,
        by rw [hhtL, hht₁], by rw [hhtR, hht₁], ?_⟩
      change toBits.toBitsList (combined.take mid) ++ toBits.toBitsList (combined.drop mid) =
        toBits.toBitsList es₁ ++ toBits.toBitsList es₂
      rw [← toBitsList_append, List.take_append_drop, toBitsList_append]

theorem mergeOrSplitM_leaf_leaf_ret (m l len₁ len₂ : ℕ) (o₁ o₂ : List ℕ) :
    (mergeOrSplitM m l (leaf len₁ o₁) (leaf len₂ o₂)).ret =
      let combined := o₁ ++ o₂.map (· + len₁)
      if combined.length ≤ l then
        .single (leaf (len₁ + len₂) combined)
      else
        let mid := combined.length / 2
        let ((l₁, a₁), (l₂, a₂)) := splitSparseLeaf (len₁ + len₂) combined mid
        .split (leaf l₁ a₁) (leaf l₂ a₂) := by
  unfold mergeOrSplitM; dsimp only; split_ifs <;> rfl

theorem mergeOrSplitM_node_node_ret (m l : ℕ) (es₁ es₂ : List Entry) :
    (mergeOrSplitM m l (node es₁) (node es₂)).ret =
      let combined := es₁ ++ es₂
      if combined.length ≤ m then
        .single (node combined)
      else
        let mid := combined.length / 2
        .split (node (combined.take mid)) (node (combined.drop mid)) := by
  unfold mergeOrSplitM; dsimp only; split_ifs <;> rfl

/-- Time bound for `mergeOrSplitM` on two nodes within capacity `m`, `l`. -/
theorem mergeOrSplitM_time_le {m l : ℕ} {t₁ t₂ : SparseBVTree}
    (hc₁ : match t₁ with | leaf _ os => os.length ≤ l | node es => es.length ≤ m)
    (hc₂ : match t₂ with | leaf _ os => os.length ≤ l | node es => es.length ≤ m) :
    (mergeOrSplitM m l t₁ t₂).time ≤ 4 * (m + l) + 1 := by
  cases t₁ with
  | leaf len₁ o₁ =>
    cases t₂ with
    | leaf len₂ o₂ =>
      dsimp only [mergeOrSplitM]
      split_ifs <;> simp at hc₁ hc₂ ⊢ <;> omega
    | node es₂ => simp [mergeOrSplitM]
  | node es₁ =>
    cases t₂ with
    | leaf len₂ o₂ => simp [mergeOrSplitM]
    | node es₂ =>
      dsimp only [mergeOrSplitM]
      split_ifs <;> simp at hc₁ hc₂ ⊢ <;> omega

end SparseBVTree

end Papers.arxiv_2308_11734
