module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Vitaly Aksenov, Alena
   Martsenyuk, "Parallel-batched Interpolation Search Tree", arXiv:2306.13785,
   https://arxiv.org/abs/2306.13785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Papers.arxiv_2306_13785.Primitives
public import Papers.arxiv_2306_13785.WorkSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Interpolation Search Tree (IST): Structure, Sequential Operations, and Ideal Balance

This module formalizes Section 3 (Definitions 3, 4, and 5) of Kokorin, Aksenov, and Martsenyuk,
*Parallel-batched Interpolation Search Tree* (`arXiv:2306.13785`):

- **Definitions 3 and 4** (`main.tex:225-242`, `main.tex:372`, `main.tex:684`, `main.tex:708`):
  leaf and non-leaf Interpolation Search Trees (`IST`) storing sorted `Rep` keys with logical
  existence flags `Exists`, child ISTs `C[0..k]`, and maintained subtree counters
  `storedSize` (`Size`), `initSize` (`Init_Subtree_Size`), and `modCnt` (`Mod_Cnt`).
- **Ordering invariants** (`main.tex:257-263`) and `elemRank`-based child routing.
- **Sections 3.3–3.4** (`main.tex:312-375`): sequential `seqContains` and parametric sequential
  search work `seqSearchWork`.
- **Definition 5** (`main.tex:385-410`): ideally balanced IST `IsIdealIST` with the in-bounds
  `k = ⌊√n⌋ - 1` indexing (matching Section 7.3, `main.tex:778-797`), the `O(log log n)` height
  theorem `IsIdealIST.height_le`, and the counterexamples `ideal_definition_literal_index_oob` and
  `ideal_definition_literal_index_oob_16` recording the off-by-one when `k ∣ n` in `main.tex:395`.
-/

namespace Papers.arxiv_2306_13785

public section

/-! ### Core IST Data Structure (Definitions 3 and 4) -/

/-- An Interpolation Search Tree (IST) with keys of type `K` (Definitions 3 & 4,
`main.tex:225-242`), augmented with `Exists` flags (`main.tex:372`), maintained live subtree size
`storedSize` (`main.tex:708`), and rebuilding counters `initSize` and `modCnt` (`main.tex:684`).

A non-leaf node `node first rest s i m` stores `k = rest.length` representative keys
`Rep[j] = (rest[j]).1` with existence flags `Exists[j] = (rest[j]).2.1`, and `k + 1` child ISTs
`C[0] = first` and `C[j + 1] = (rest[j]).2.2`. -/
inductive IST (K : Type*) : Type _ where
  | leaf (entries : List (K × Bool)) (storedSize initSize modCnt : ℕ)
  | node (first : IST K) (rest : List (K × Bool × IST K))
      (storedSize initSize modCnt : ℕ)

/-- Stored live key count (`v.Size`, `main.tex:708`). -/
@[expose] def IST.storedSize {K : Type*} : IST K → ℕ
  | .leaf _ s _ _ => s
  | .node _ _ s _ _ => s

/-- Initial subtree size at node creation (`v.Init_Subtree_Size`, `main.tex:684`). -/
@[expose] def IST.initSize {K : Type*} : IST K → ℕ
  | .leaf _ _ i _ => i
  | .node _ _ _ i _ => i

/-- Modification counter since node creation (`v.Mod_Cnt`, `main.tex:684`). -/
@[expose] def IST.modCnt {K : Type*} : IST K → ℕ
  | .leaf _ _ _ m => m
  | .node _ _ _ _ m => m

/-- Representative `(key, exists)` entries stored directly in the root node. -/
@[expose] def IST.repEntries {K : Type*} : IST K → List (K × Bool)
  | .leaf entries _ _ _ => entries
  | .node _ rest _ _ _ => rest.map fun e ↦ (e.1, e.2.1)

/-- Representative keys `v.Rep` stored directly in the root node. -/
@[expose] def IST.repKeys {K : Type*} (t : IST K) : List K :=
  t.repEntries.map Prod.fst

/-- Existence flags `v.Exists` stored directly in the root node. -/
@[expose] def IST.repExists {K : Type*} (t : IST K) : List Bool :=
  t.repEntries.map Prod.snd

/-- Child ISTs `C[0], ..., C[k]` of a node (empty for a leaf). -/
@[expose] def IST.children {K : Type*} : IST K → List (IST K)
  | .leaf _ _ _ _ => []
  | .node first rest _ _ _ => first :: rest.map fun e ↦ e.2.2

/-- In-order list of all physically present keys in an IST (including logically removed keys). -/
def IST.physKeys {K : Type*} : IST K → List K
  | .leaf entries _ _ _ => entries.map Prod.fst
  | .node first rest _ _ _ => first.physKeys ++ go rest
where
  go : List (K × Bool × IST K) → List K
    | [] => []
    | (k, _, c) :: tl => k :: c.physKeys ++ go tl

/-- In-order list of all logically present (`Exists = true`) keys in an IST. -/
def IST.liveKeys {K : Type*} : IST K → List K
  | .leaf entries _ _ _ => (entries.filter Prod.snd).map Prod.fst
  | .node first rest _ _ _ => first.liveKeys ++ go rest
where
  go : List (K × Bool × IST K) → List K
    | [] => []
    | (k, b, c) :: tl => (if b then [k] else []) ++ c.liveKeys ++ go tl

/-- Number of physically stored keys in an IST. -/
@[expose] def IST.physSize {K : Type*} (t : IST K) : ℕ :=
  t.physKeys.length

/-- Number of logically present (`Exists = true`) keys in an IST. -/
@[expose] def IST.liveSize {K : Type*} (t : IST K) : ℕ :=
  t.liveKeys.length

/-- Logical finite set of keys stored in an IST. -/
@[expose] def IST.liveSet {K : Type*} [DecidableEq K] (t : IST K) : Finset K :=
  t.liveKeys.toFinset

/-- Stored live size of a leaf node. -/
@[simp] theorem IST.storedSize_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).storedSize = s := rfl

/-- Stored live size of a non-leaf node. -/
@[simp] theorem IST.storedSize_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) : (IST.node first rest s i m).storedSize = s := rfl

/-- Initial subtree size of a leaf node. -/
@[simp] theorem IST.initSize_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).initSize = i := rfl

/-- Initial subtree size of a non-leaf node. -/
@[simp] theorem IST.initSize_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) : (IST.node first rest s i m).initSize = i := rfl

/-- Modification count of a leaf node. -/
@[simp] theorem IST.modCnt_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).modCnt = m := rfl

/-- Modification count of a non-leaf node. -/
@[simp] theorem IST.modCnt_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) : (IST.node first rest s i m).modCnt = m := rfl

/-- Representative entries of a leaf node. -/
@[simp] theorem IST.repEntries_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).repEntries = entries := rfl

/-- Representative entries of a non-leaf node. -/
@[simp] theorem IST.repEntries_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) : (IST.node first rest s i m).repEntries = rest.map fun e ↦ (e.1, e.2.1) := rfl

/-- Representative keys of a leaf node. -/
@[simp] theorem IST.repKeys_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).repKeys = entries.map Prod.fst := rfl

/-- Representative keys of a non-leaf node. -/
@[simp] theorem IST.repKeys_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) : (IST.node first rest s i m).repKeys = rest.map Prod.fst := by
  simp [IST.repKeys, IST.repEntries, List.map_map, Function.comp_def]

/-- Children of a leaf node are empty. -/
@[simp] theorem IST.children_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).children = [] := rfl

/-- Children of a non-leaf node are `first :: rest.map (fun e ↦ e.2.2)`. -/
@[simp] theorem IST.children_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) : (IST.node first rest s i m).children = first :: rest.map fun e ↦ e.2.2 := rfl

/-- Physical size equals the length of `physKeys`. -/
theorem IST.physSize_eq_length_physKeys {K : Type*} (t : IST K) :
    t.physSize = t.physKeys.length := rfl

/-- Live size equals the length of `liveKeys`. -/
theorem IST.liveSize_eq_length_liveKeys {K : Type*} (t : IST K) :
    t.liveSize = t.liveKeys.length := rfl

/-- Physical size of a leaf node equals `entries.length`. -/
@[simp] theorem IST.physSize_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).physSize = entries.length := by
  simp [IST.physSize, IST.physKeys]

/-- Live size of a leaf node equals `(entries.filter Prod.snd).length`. -/
@[simp] theorem IST.liveSize_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.liveSize (.leaf entries s i m)) = (entries.filter Prod.snd).length := by
  simp [IST.liveSize, IST.liveKeys]

/-- `liveSet` equals `liveKeys.toFinset`. -/
theorem IST.liveSet_eq_toFinset {K : Type*} [DecidableEq K] (t : IST K) :
    t.liveSet = t.liveKeys.toFinset := rfl

/-- Height of an IST (`0` for a leaf, `1 + max_i height(C_i)` for a non-leaf). -/
def IST.height {K : Type*} : IST K → ℕ
  | .leaf _ _ _ _ => 0
  | .node first rest _ _ _ => 1 + max first.height (go rest)
where
  go : List (K × Bool × IST K) → ℕ
    | [] => 0
    | (_, _, c) :: tl => max c.height (go tl)

/-- Sum of `modCnt` over all nodes in an IST (potential function for amortized rebuilding). -/
def IST.potential {K : Type*} : IST K → ℕ
  | .leaf _ _ _ m => m
  | .node first rest _ _ m => m + first.potential + go rest
where
  go : List (K × Bool × IST K) → ℕ
    | [] => 0
    | (_, _, c) :: tl => c.potential + go tl

/-- Predicate asserting that every physically stored key in `t` has `Exists = true`. -/
inductive IST.AllLive {K : Type*} : IST K → Prop where
  | leaf {entries s i m} : (∀ e ∈ entries, e.2 = true) → AllLive (.leaf entries s i m)
  | node {first rest s i m} : AllLive first →
      (∀ e ∈ rest, e.2.1 = true) → (∀ e ∈ rest, AllLive e.2.2) →
      AllLive (.node first rest s i m)

/-- Predicate asserting that `v.storedSize = v.liveSize` holds at every node of `t`. -/
inductive IST.SizeMatches {K : Type*} : IST K → Prop where
  | leaf {entries s i m} : s = (IST.leaf entries s i m).liveSize →
      SizeMatches (.leaf entries s i m)
  | node {first rest s i m} : s = (IST.node first rest s i m).liveSize →
      SizeMatches first → (∀ e ∈ rest, SizeMatches e.2.2) →
      SizeMatches (.node first rest s i m)

/-- Predicate asserting that every non-leaf node has at least one representative key (`k ≥ 1`). -/
inductive IST.NonEmptyRep {K : Type*} : IST K → Prop where
  | leaf {entries s i m} : NonEmptyRep (.leaf entries s i m)
  | node {first rest s i m} : rest ≠ [] → NonEmptyRep first →
      (∀ e ∈ rest, NonEmptyRep e.2.2) → NonEmptyRep (.node first rest s i m)

/-- Structural size bound for child trees inside a non-leaf node. -/
theorem sizeOf_child_lt_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) {e : K × Bool × IST K} (he : e ∈ rest) :
    sizeOf e.2.2 < sizeOf (IST.node first rest s i m) := by
  have h1 : sizeOf e < sizeOf rest := List.sizeOf_lt_of_mem he
  have h2 : sizeOf e.2.2 < sizeOf e := by
    rcases e with ⟨k, b, c⟩
    simp only [Prod.mk.sizeOf_spec]
    omega
  simp only [IST.node.sizeOf_spec]
  omega

/-- Structural size bound for `first` inside a non-leaf node. -/
theorem sizeOf_first_lt_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) :
    sizeOf first < sizeOf (IST.node first rest s i m) := by
  simp only [IST.node.sizeOf_spec]
  omega

/-- Custom structural induction principle on `IST K`. -/
theorem IST.induction {K : Type*} {P : IST K → Prop}
    (hleaf : ∀ entries s i m, P (.leaf entries s i m))
    (hnode : ∀ first rest s i m, P first → (∀ e ∈ rest, P e.2.2) →
      P (.node first rest s i m)) :
    ∀ t : IST K, P t := by
  intro t
  induction hsz : sizeOf t using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    cases t with
    | leaf entries s i m => exact hleaf entries s i m
    | node first rest s i m =>
      refine hnode first rest s i m ?_ ?_
      · exact ih _ (hsz ▸ sizeOf_first_lt_node first rest s i m) first rfl
      · intro e he
        exact ih _ (hsz ▸ sizeOf_child_lt_node first rest s i m he) e.2.2 rfl

private theorem physKeys_go_eq_flatMap {K : Type*} (rest : List (K × Bool × IST K)) :
    IST.physKeys.go rest = rest.flatMap fun e ↦ e.1 :: e.2.2.physKeys := by
  induction rest with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, b, c⟩
    simp [IST.physKeys.go, ih]

/-- Equation lemma for `IST.physKeys` at a leaf. -/
theorem IST.physKeys_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).physKeys = entries.map Prod.fst := by
  unfold IST.physKeys; rfl

/-- Equation lemma for `IST.physKeys` at a non-leaf node. -/
theorem IST.physKeys_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) :
    (IST.node first rest s i m).physKeys =
      first.physKeys ++ rest.flatMap fun e ↦ e.1 :: e.2.2.physKeys := by
  simp [IST.physKeys, physKeys_go_eq_flatMap]

private theorem liveKeys_go_eq_flatMap {K : Type*} (rest : List (K × Bool × IST K)) :
    IST.liveKeys.go rest =
      rest.flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys := by
  induction rest with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, b, c⟩
    simp [IST.liveKeys.go, ih]

/-- Equation lemma for `IST.liveKeys` at a leaf. -/
theorem IST.liveKeys_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).liveKeys = (entries.filter Prod.snd).map Prod.fst := by
  unfold IST.liveKeys; rfl

/-- Equation lemma for `IST.liveKeys` at a non-leaf node. -/
theorem IST.liveKeys_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) :
    (IST.node first rest s i m).liveKeys =
      first.liveKeys ++
        rest.flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys := by
  simp [IST.liveKeys, liveKeys_go_eq_flatMap]

/-- Equation lemma for `IST.height` at a leaf. -/
theorem IST.height_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.leaf entries s i m).height = 0 := by
  unfold IST.height; rfl

private theorem height_go_le {K : Type*} (rest : List (K × Bool × IST K)) (B : ℕ) :
    IST.height.go rest ≤ B ↔ ∀ e ∈ rest, e.2.2.height ≤ B := by
  induction rest with
  | nil => simp [IST.height.go]
  | cons hd tl ih =>
    rcases hd with ⟨k, b, c⟩
    simp [IST.height.go, max_le_iff, ih]

/-- Every child of a non-leaf node has height strictly less than the node's height. -/
theorem IST.height_child_lt {K : Type*} {t c : IST K} (hc : c ∈ t.children) :
    c.height < t.height := by
  cases t with
  | leaf _ _ _ _ => simp [IST.children] at hc
  | node first rest s i m =>
    simp only [IST.children, List.mem_cons, List.mem_map] at hc
    simp only [IST.height]
    rcases hc with rfl | ⟨e, he, rfl⟩
    · omega
    · have hle : e.2.2.height ≤ IST.height.go rest :=
        (height_go_le rest _).mp le_rfl e he
      omega

/-- Height bound for a non-leaf node from uniform child height bounds. -/
theorem IST.height_node_le {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m B : ℕ) (hf : first.height ≤ B) (hr : ∀ e ∈ rest, e.2.2.height ≤ B) :
    (IST.node first rest s i m).height ≤ B + 1 := by
  simp only [IST.height]
  have hgo : IST.height.go rest ≤ B := (height_go_le rest B).mpr hr
  omega

/-- Equation lemma for `IST.potential` at a leaf. -/
theorem IST.potential_leaf {K : Type*} (entries : List (K × Bool)) (s i m : ℕ) :
    (IST.potential (.leaf entries s i m)) = m := by
  unfold IST.potential; rfl

private theorem potential_go_eq_sum {K : Type*} (rest : List (K × Bool × IST K)) :
    IST.potential.go rest = (rest.map fun e ↦ e.2.2.potential).sum := by
  induction rest with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, b, c⟩
    simp [IST.potential.go, ih]

/-- Equation lemma for `IST.potential` at a non-leaf node. -/
theorem IST.potential_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) :
    (IST.node first rest s i m).potential =
      m + first.potential + (rest.map fun e ↦ e.2.2.potential).sum := by
  simp [IST.potential, potential_go_eq_sum]

/-- Logically live keys always form a sublist of physically stored keys. -/
theorem IST.liveKeys_sublist_physKeys {K : Type*} (t : IST K) :
    t.liveKeys.Sublist t.physKeys := by
  induction t using IST.induction with
  | hleaf entries s i m =>
    rw [IST.liveKeys_leaf, IST.physKeys_leaf]
    exact (List.filter_sublist).map Prod.fst
  | hnode first rest s i m ihf ihr =>
    rw [IST.liveKeys_node, IST.physKeys_node]
    refine ihf.append ?_
    induction rest with
    | nil => exact List.Sublist.slnil
    | cons hd tl ihtl =>
      rcases hd with ⟨k, b, c⟩
      simp only [List.flatMap_cons]
      have hc : c.liveKeys.Sublist c.physKeys := ihr (k, b, c) List.mem_cons_self
      have htl : (tl.flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys).Sublist
          (tl.flatMap fun e ↦ e.1 :: e.2.2.physKeys) :=
        ihtl fun e he ↦ ihr e (List.mem_cons_of_mem _ he)
      cases b with
      | true =>
        simpa using (List.Sublist.cons_cons k hc).append htl
      | false =>
        simpa using (List.Sublist.cons k hc).append htl

/-- Logically live key count never exceeds physically stored key count. -/
theorem IST.liveSize_le_physSize {K : Type*} (t : IST K) : t.liveSize ≤ t.physSize :=
  t.liveKeys_sublist_physKeys.length_le

/-- When every physically stored key is live, `liveKeys = physKeys`. -/
theorem IST.liveKeys_eq_physKeys_of_allLive {K : Type*} {t : IST K} (h : t.AllLive) :
    t.liveKeys = t.physKeys := by
  induction t using IST.induction with
  | hleaf entries s i m =>
    cases h with
    | leaf he =>
      rw [IST.liveKeys_leaf, IST.physKeys_leaf]
      rw [List.filter_eq_self.mpr he]
  | hnode first rest s i m ihf ihr =>
    cases h with
    | node hf hrb hrc =>
      rw [IST.liveKeys_node, IST.physKeys_node, ihf hf]
      congr 1
      induction rest with
      | nil => rfl
      | cons hd tl ihtl =>
        rcases hd with ⟨k, b, c⟩
        have hhd_b : b = true := hrb (k, b, c) List.mem_cons_self
        have hhd_c : c.AllLive := hrc (k, b, c) List.mem_cons_self
        have htl := ihtl (fun e he ↦ ihr e (List.mem_cons_of_mem _ he))
          (fun e he ↦ hrb e (List.mem_cons_of_mem _ he))
          (fun e he ↦ hrc e (List.mem_cons_of_mem _ he))
        simp [hhd_b, ihr (k, b, c) List.mem_cons_self hhd_c, htl]

/-- Representative keys of a node form a sublist of its physical keys. -/
theorem IST.repKeys_sublist_physKeys {K : Type*} (t : IST K) :
    t.repKeys.Sublist t.physKeys := by
  cases t with
  | leaf entries s i m =>
    simp [IST.repKeys, IST.repEntries, IST.physKeys_leaf]
  | node first rest s i m =>
    rw [IST.physKeys_node]
    simp only [IST.repKeys, IST.repEntries, List.map_map]
    refine List.Sublist.trans ?_ (List.sublist_append_right _ _)
    induction rest with
    | nil => exact List.Sublist.slnil
    | cons hd tl ih =>
      rcases hd with ⟨k, b, c⟩
      simp only [List.map_cons, Function.comp_apply, List.flatMap_cons, List.cons_append]
      exact List.Sublist.cons_cons k (List.Sublist.trans ih (List.sublist_append_right _ _))

/-- `SizeMatches` yields `t.storedSize = t.liveSize`. -/
theorem IST.SizeMatches.storedSize_eq {K : Type*} {t : IST K} (h : t.SizeMatches) :
    t.storedSize = t.liveSize := by
  cases h with
  | leaf hs => exact hs
  | node hs _ _ => exact hs

/-- `physSize` of a non-leaf node equals the sum of child physical sizes plus `rest.length`. -/
theorem IST.physSize_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) :
    (IST.node first rest s i m).physSize =
      first.physSize + rest.length + (rest.map fun e ↦ e.2.2.physSize).sum := by
  simp only [IST.physSize, IST.physKeys_node, List.length_append]
  suffices h : (rest.flatMap fun e ↦ e.1 :: e.2.2.physKeys).length =
      rest.length + (rest.map fun e ↦ e.2.2.physKeys.length).sum by omega
  induction rest with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, b, c⟩
    simp only [List.flatMap_cons, List.cons_append, List.length_cons, List.length_append,
      List.map_cons, List.sum_cons]
    omega

/-- `liveSize` of a non-leaf node equals the sum of live reps and child live sizes. -/
theorem IST.liveSize_node {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m : ℕ) :
    (IST.node first rest s i m).liveSize =
      first.liveSize + (rest.countP fun e ↦ e.2.1) +
        (rest.map fun e ↦ e.2.2.liveSize).sum := by
  simp only [IST.liveSize, IST.liveKeys_node, List.length_append]
  suffices h : (rest.flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys).length =
      (rest.countP fun e ↦ e.2.1) + (rest.map fun e ↦ e.2.2.liveKeys.length).sum by omega
  induction rest with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, b, c⟩
    cases b <;>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
        List.countP_cons, ↓reduceIte, Bool.false_eq_true, List.length_cons, List.length_nil] <;>
      omega

/-! ### Valid ISTs and Ordering Properties (`main.tex:257-263`) -/

/-- A valid IST has strictly increasing physical keys, accurate `storedSize` counters, and
non-empty `Rep` arrays at every non-leaf node. -/
structure IsValidIST {K : Type*} [LinearOrder K] (t : IST K) : Prop where
  pairwise_physKeys : t.physKeys.Pairwise (· < ·)
  sizeMatches : t.SizeMatches
  nonEmptyRep : t.NonEmptyRep

/-- Live keys of a valid IST are strictly sorted. -/
theorem IsValidIST.pairwise_liveKeys {K : Type*} [LinearOrder K] {t : IST K}
    (hv : IsValidIST t) : t.liveKeys.Pairwise (· < ·) :=
  hv.pairwise_physKeys.sublist t.liveKeys_sublist_physKeys

/-- Representative keys of a valid IST are strictly sorted. -/
theorem IsValidIST.pairwise_repKeys {K : Type*} [LinearOrder K] {t : IST K}
    (hv : IsValidIST t) : t.repKeys.Pairwise (· < ·) :=
  hv.pairwise_physKeys.sublist t.repKeys_sublist_physKeys

/-- Membership in `t.liveSet` is equivalent to membership in `t.liveKeys`. -/
theorem IST.mem_liveSet {K : Type*} [DecidableEq K] (t : IST K) (x : K) :
    x ∈ t.liveSet ↔ x ∈ t.liveKeys :=
  List.mem_toFinset

/-- For a valid IST, `t.liveSet.card = t.liveSize`. -/
theorem IsValidIST.card_liveSet {K : Type*} [LinearOrder K] {t : IST K} (hv : IsValidIST t) :
    t.liveSet.card = t.liveSize := by
  simpa [IST.liveSet, IST.liveSize] using
    List.toFinset_card_of_nodup (nodup_of_pairwise_lt hv.pairwise_liveKeys)

private theorem flatMap_rest_split {K : Type*} (rest : List (K × Bool × IST K))
    {j : ℕ} (hj : j < rest.length) :
    (rest.flatMap fun e ↦ e.1 :: e.2.2.physKeys) =
      ((rest.take j).flatMap fun e ↦ e.1 :: e.2.2.physKeys) ++
        (rest[j].1 :: rest[j].2.2.physKeys) ++
        ((rest.drop (j + 1)).flatMap fun e ↦ e.1 :: e.2.2.physKeys) := by
  have hsplit : rest = rest.take j ++ rest[j] :: rest.drop (j + 1) := by
    have h1 : rest.drop j = rest[j] :: rest.drop (j + 1) := List.drop_eq_getElem_cons hj
    calc rest = rest.take j ++ rest.drop j := (List.take_append_drop j rest).symm
      _ = rest.take j ++ rest[j] :: rest.drop (j + 1) := by rw [h1]
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons]
  simp only [List.append_assoc]

private theorem flatMap_live_split {K : Type*} (rest : List (K × Bool × IST K))
    {j : ℕ} (hj : j < rest.length) :
    (rest.flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys) =
      ((rest.take j).flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys) ++
        ((if rest[j].2.1 then [rest[j].1] else []) ++ rest[j].2.2.liveKeys) ++
        ((rest.drop (j + 1)).flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys) := by
  have hsplit : rest = rest.take j ++ rest[j] :: rest.drop (j + 1) := by
    have h1 : rest.drop j = rest[j] :: rest.drop (j + 1) := List.drop_eq_getElem_cons hj
    calc rest = rest.take j ++ rest.drop j := (List.take_append_drop j rest).symm
      _ = rest.take j ++ rest[j] :: rest.drop (j + 1) := by rw [h1]
  conv_lhs => rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons]
  simp only [List.append_assoc]

/-- Every child of a valid IST is a valid IST. -/
theorem IsValidIST.child_valid {K : Type*} [LinearOrder K] {t c : IST K}
    (hv : IsValidIST t) (hc : c ∈ t.children) : IsValidIST c := by
  cases t with
  | leaf _ _ _ _ => simp [IST.children] at hc
  | node first rest s i m =>
    cases hsm : hv.sizeMatches with
    | node _ hsmf hsmr =>
      cases hne : hv.nonEmptyRep with
      | node _ hnef hner =>
        simp only [IST.children, List.mem_cons, List.mem_map] at hc
        have hpw := hv.pairwise_physKeys
        rw [IST.physKeys_node, List.pairwise_append] at hpw
        rcases hc with rfl | ⟨e, he, rfl⟩
        · exact ⟨hpw.1, hsmf, hnef⟩
        · rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
          have hpw_rest := hpw.2.1
          rw [flatMap_rest_split rest hj, List.pairwise_append, List.pairwise_append] at hpw_rest
          have hpw_c : rest[j].2.2.physKeys.Pairwise (· < ·) :=
            (List.pairwise_cons.mp hpw_rest.1.2.1).2
          exact ⟨hpw_c, hsmr _ he, hner _ he⟩

/-- Ordering property 1 (`main.tex:260`): every key in `C[0]` is strictly less than `Rep[0]`. -/
theorem IsValidIST.first_lt_rep0 {K : Type*} [LinearOrder K]
    {first : IST K} {rest : List (K × Bool × IST K)} {s i m : ℕ}
    (hv : IsValidIST (.node first rest s i m))
    (h0 : 0 < rest.length) {x : K} (hx : x ∈ first.physKeys) :
    x < rest[0].1 := by
  have hpw := hv.pairwise_physKeys
  rw [IST.physKeys_node, List.pairwise_append] at hpw
  have hmem : rest[0].1 ∈ rest.flatMap fun e ↦ e.1 :: e.2.2.physKeys := by
    rw [List.mem_flatMap]
    exact ⟨rest[0], List.getElem_mem h0, List.mem_cons_self⟩
  exact hpw.2.2 x hx _ hmem

/-- Ordering property 2 (`main.tex:261`): for `0 ≤ j` with `j + 1 < k`, every key in `C[j + 1]`
lies strictly between `Rep[j]` and `Rep[j + 1]`. -/
theorem IsValidIST.child_between_rep {K : Type*} [LinearOrder K]
    {first : IST K} {rest : List (K × Bool × IST K)} {s i m : ℕ}
    (hv : IsValidIST (.node first rest s i m))
    {j : ℕ} (hj : j + 1 < rest.length) {x : K} (hx : x ∈ rest[j].2.2.physKeys) :
    rest[j].1 < x ∧ x < rest[j + 1].1 := by
  have hpw := hv.pairwise_physKeys
  rw [IST.physKeys_node, List.pairwise_append] at hpw
  have hpw_rest := hpw.2.1
  rw [flatMap_rest_split rest (by omega : j < rest.length),
    List.pairwise_append, List.pairwise_append] at hpw_rest
  have hlt1 : rest[j].1 < x := (List.pairwise_cons.mp hpw_rest.1.2.1).1 x hx
  have hmem_next : rest[j + 1].1 ∈
      (rest.drop (j + 1)).flatMap fun e ↦ e.1 :: e.2.2.physKeys := by
    rw [List.mem_flatMap]
    refine ⟨rest[j + 1], ?_, List.mem_cons_self⟩
    have h0 : 0 < (rest.drop (j + 1)).length := by rw [List.length_drop]; omega
    have hget : (rest.drop (j + 1))[0]'h0 = rest[j + 1] := by
      simp [List.getElem_drop]
    rw [← hget]
    exact List.getElem_mem h0
  have hlt2 : x < rest[j + 1].1 :=
    hpw_rest.2.2 x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) _ hmem_next
  exact ⟨hlt1, hlt2⟩

/-- Ordering property 3 (`main.tex:262`): every key in `C[j + 1]` is strictly greater than
`Rep[j]` (in particular, every key in `C[k]` is strictly greater than `Rep[k - 1]`). -/
theorem IsValidIST.child_gt_rep {K : Type*} [LinearOrder K]
    {first : IST K} {rest : List (K × Bool × IST K)} {s i m : ℕ}
    (hv : IsValidIST (.node first rest s i m))
    {j : ℕ} (hj : j < rest.length) {x : K} (hx : x ∈ rest[j].2.2.physKeys) :
    rest[j].1 < x := by
  have hpw := hv.pairwise_physKeys
  rw [IST.physKeys_node, List.pairwise_append] at hpw
  have hpw_rest := hpw.2.1
  rw [flatMap_rest_split rest hj, List.pairwise_append, List.pairwise_append] at hpw_rest
  exact (List.pairwise_cons.mp hpw_rest.1.2.1).1 x hx

/-- Child lookup helper: `childAt first rest r` returns `C[r]` (clamped to `C[0]` if out of
bounds). -/
def childAt {K : Type*} (first : IST K) (rest : List (K × Bool × IST K)) (r : ℕ) : IST K :=
  match r with
  | 0 => first
  | j + 1 =>
    if h : j < rest.length then rest[j].2.2 else first

/-- Equation lemma for `childAt` at index `0`. -/
theorem childAt_zero {K : Type*} (first : IST K) (rest : List (K × Bool × IST K)) :
    childAt first rest 0 = first := by
  unfold childAt; rfl

/-- Equation lemma for `childAt` at a successor index. -/
theorem childAt_succ {K : Type*} (first : IST K) (rest : List (K × Bool × IST K)) (j : ℕ) :
    childAt first rest (j + 1) = if h : j < rest.length then rest[j].2.2 else first := by
  unfold childAt; rfl

/-- In-bounds successor evaluation of `childAt`. -/
theorem childAt_succ_of_lt {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    {j : ℕ} (h : j < rest.length) :
    childAt first rest (j + 1) = rest[j].2.2 := by
  simp [childAt, h]

/-- `childAt` always returns an element of `(IST.node first rest s i m).children`. -/
theorem childAt_mem_children {K : Type*} (first : IST K) (rest : List (K × Bool × IST K))
    (s i m r : ℕ) :
    childAt first rest r ∈ (IST.node first rest s i m).children := by
  cases r with
  | zero => simp [childAt, IST.children]
  | succ j =>
    simp only [childAt, IST.children, List.mem_cons, List.mem_map]
    split_ifs with h
    · exact Or.inr ⟨rest[j], List.getElem_mem h, rfl⟩
    · exact Or.inl rfl

/-- Exact routing characterization for membership in `liveKeys` of a valid non-leaf node via
`r = elemRank (rest.map Prod.fst) x` (`main.tex:320-330`). -/
theorem IsValidIST.mem_liveKeys_node_iff {K : Type*} [LinearOrder K]
    {first : IST K} {rest : List (K × Bool × IST K)} {s i m : ℕ}
    (hv : IsValidIST (.node first rest s i m)) (x : K) :
    let rep := rest.map Prod.fst
    let r := elemRank rep x
    x ∈ (IST.node first rest s i m).liveKeys ↔
      if hr : 0 < r ∧ r ≤ rest.length ∧ rest[r - 1]?.map Prod.fst = some x then
        (rest[r - 1]'(by omega)).2.1 = true
      else
        x ∈ (childAt first rest r).liveKeys := by
  intro rep r
  have hrep_pw : rep.Pairwise (· < ·) := by
    have h1 := hv.pairwise_repKeys
    simp only [IST.repKeys, IST.repEntries, List.map_map] at h1
    exact h1
  have hrep_len : rep.length = rest.length := List.length_map _
  have hr_le : r ≤ rest.length := by
    rw [← hrep_len]; exact elemRank_le_length rep x
  rcases elemRank_partition hrep_pw x with ⟨hle, hgt⟩
  have hpw := hv.pairwise_physKeys
  rw [IST.physKeys_node, List.pairwise_append] at hpw
  have hsub_first : first.liveKeys.Sublist first.physKeys := first.liveKeys_sublist_physKeys
  have hsub_child : ∀ {j} (hj : j < rest.length),
      rest[j].2.2.liveKeys.Sublist rest[j].2.2.physKeys :=
    fun {j} hj ↦ rest[j].2.2.liveKeys_sublist_physKeys
  have hrep_get : ∀ (j : ℕ) (hj : j < rest.length), rep[j]'(by omega) = rest[j].1 :=
    fun j hj ↦ List.getElem_map _
  have hlt_left : ∀ {j} (hj : j < rest.length),
      ∀ y ∈ (rest.take j).flatMap (fun e ↦ e.1 :: e.2.2.physKeys), y < rest[j].1 := by
    intro j hj y hy
    have hpw_r := hpw.2.1
    rw [flatMap_rest_split rest hj, List.pairwise_append, List.pairwise_append] at hpw_r
    exact hpw_r.1.2.2 y hy _ List.mem_cons_self
  have hgt_right : ∀ {j} (hj : j < rest.length),
      ∀ y ∈ (rest.drop (j + 1)).flatMap (fun e ↦ e.1 :: e.2.2.physKeys), rest[j].1 < y := by
    intro j hj y hy
    have hpw_r := hpw.2.1
    rw [flatMap_rest_split rest hj, List.pairwise_append, List.pairwise_append] at hpw_r
    exact hpw_r.2.2 _ (List.mem_append_right _ List.mem_cons_self) y hy
  have hfirst_lt_all : ∀ y ∈ first.physKeys,
      ∀ z ∈ rest.flatMap (fun e ↦ e.1 :: e.2.2.physKeys), y < z := hpw.2.2
  have hlive_rest_sub : ∀ (l : List (K × Bool × IST K)),
      (l.flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys).Sublist
        (l.flatMap fun e ↦ e.1 :: e.2.2.physKeys) := by
    intro l
    induction l with
    | nil => exact List.Sublist.slnil
    | cons hd tl ihtl =>
      rcases hd with ⟨k, b, c⟩
      cases b with
      | true => simpa using (List.Sublist.cons_cons k c.liveKeys_sublist_physKeys).append ihtl
      | false => simpa using (List.Sublist.cons k c.liveKeys_sublist_physKeys).append ihtl
  split_ifs with hr
  · rcases hr with ⟨hr_pos, _, hsome⟩
    have hj : r - 1 < rest.length := by omega
    have hxeq : rest[r - 1].1 = x := by
      simp only [List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hsome
      exact hsome
    rw [IST.liveKeys_node, List.mem_append, flatMap_live_split rest hj]
    simp only [List.mem_append]
    have hx_not_first : x ∉ first.liveKeys := by
      intro hx
      have hxp := hsub_first.subset hx
      have hmem : x ∈ rest.flatMap fun e ↦ e.1 :: e.2.2.physKeys := by
        rw [List.mem_flatMap]
        refine ⟨rest[r - 1], List.getElem_mem hj, ?_⟩
        rw [← hxeq]; exact List.mem_cons_self
      exact lt_irrefl x (hfirst_lt_all x hxp x hmem)
    have hx_not_left :
        x ∉ (rest.take (r - 1)).flatMap
          fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys := by
      intro hx
      have hxp := (hlive_rest_sub _).subset hx
      have hlt := hlt_left hj x hxp
      rw [hxeq] at hlt
      exact lt_irrefl x hlt
    have hx_not_child : x ∉ rest[r - 1].2.2.liveKeys := by
      intro hx
      have hxp := (hsub_child hj).subset hx
      have hgt' := hv.child_gt_rep hj hxp
      rw [hxeq] at hgt'
      exact lt_irrefl x hgt'
    have hx_not_right :
        x ∉ (rest.drop (r - 1 + 1)).flatMap
          fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys := by
      intro hx
      have hxp := (hlive_rest_sub _).subset hx
      have hgt' := hgt_right hj x hxp
      rw [hxeq] at hgt'
      exact lt_irrefl x hgt'
    cases hb : (rest[r - 1]'hj).2.1 <;>
      simp [hxeq, hx_not_first, hx_not_left, hx_not_child, hx_not_right]
  · cases hr_eq : r with
    | zero =>
      simp only [childAt]
      rw [IST.liveKeys_node, List.mem_append]
      have hx_not_rest :
          x ∉ rest.flatMap fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys := by
        intro hx
        have hxp := (hlive_rest_sub _).subset hx
        have hne_nil : rest ≠ [] := by
          cases hv.nonEmptyRep with
          | node hne _ _ => exact hne
        have h0 : 0 < rest.length := List.length_pos_of_ne_nil hne_nil
        have hrep0_gt : x < rest[0].1 := by
          have hmem_drop : rep[0]'(by omega) ∈ rep.drop r := by
            rw [hr_eq, List.drop_zero]
            exact List.getElem_mem (by omega)
          simpa [hrep_get 0 h0] using hgt _ hmem_drop
        rw [flatMap_rest_split rest h0] at hxp
        simp only [List.take_zero, List.flatMap_nil, List.nil_append, List.mem_append,
          List.mem_cons] at hxp
        rcases hxp with (rfl | hxc) | hxr
        · exact lt_irrefl _ hrep0_gt
        · exact lt_irrefl _ (lt_trans hrep0_gt (hv.child_gt_rep h0 hxc))
        · exact lt_irrefl _ (lt_trans hrep0_gt (hgt_right h0 x hxr))
      simp [hx_not_rest]
    | succ j =>
      have hj : j < rest.length := by omega
      have hrepj_le : rest[j].1 ≤ x := by
        have hmem_take : rep[j]'(by omega) ∈ rep.take r := by
          have hj_take : j < (rep.take r).length := by rw [List.length_take]; omega
          have hget : (rep.take r)[j]'hj_take = rep[j]'(by omega) := List.getElem_take
          rw [← hget]
          exact List.getElem_mem hj_take
        simpa [hrep_get j hj] using hle _ hmem_take
      have hrepj_ne : rest[j].1 ≠ x := by
        intro heq
        apply hr
        refine ⟨by omega, hr_le, ?_⟩
        simp [hr_eq, List.getElem?_eq_getElem hj, heq]
      have hrepj_lt : rest[j].1 < x := lt_of_le_of_ne hrepj_le hrepj_ne
      simp only [childAt, hj, ↓reduceDIte]
      rw [IST.liveKeys_node, List.mem_append, flatMap_live_split rest hj]
      simp only [List.mem_append]
      have hx_not_first : x ∉ first.liveKeys := by
        intro hx
        have hxp := hsub_first.subset hx
        have hmem : rest[j].1 ∈ rest.flatMap fun e ↦ e.1 :: e.2.2.physKeys := by
          rw [List.mem_flatMap]
          exact ⟨rest[j], List.getElem_mem hj, List.mem_cons_self⟩
        exact lt_irrefl x (lt_trans (hfirst_lt_all x hxp _ hmem) hrepj_lt)
      have hx_not_left :
          x ∉ (rest.take j).flatMap
            fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys := by
        intro hx
        have hxp := (hlive_rest_sub _).subset hx
        exact lt_irrefl x (lt_trans (hlt_left hj x hxp) hrepj_lt)
      have hx_not_repj : x ∉ (if rest[j].2.1 then [rest[j].1] else []) := by
        cases rest[j].2.1 <;> simp [Ne.symm hrepj_ne]
      have hx_not_right :
          x ∉ (rest.drop (j + 1)).flatMap
            fun e ↦ (if e.2.1 then [e.1] else []) ++ e.2.2.liveKeys := by
        intro hx
        have hxp := (hlive_rest_sub _).subset hx
        by_cases hj1 : j + 1 < rest.length
        · have hrepj1_gt : x < rest[j + 1].1 := by
            have hmem_drop : rep[j + 1]'(by omega) ∈ rep.drop r := by
              have h0 : 0 < (rep.drop r).length := by rw [List.length_drop]; omega
              have hget : (rep.drop r)[0]'h0 = rep[j + 1]'(by omega) := by
                rw [List.getElem_drop]
                congr 1
              rw [← hget]
              exact List.getElem_mem h0
            simpa [hrep_get (j + 1) hj1] using hgt _ hmem_drop
          have hdrop_split :
              (rest.drop (j + 1)).flatMap (fun e ↦ e.1 :: e.2.2.physKeys) =
                (rest[j + 1].1 :: rest[j + 1].2.2.physKeys) ++
                  ((rest.drop (j + 2)).flatMap fun e ↦ e.1 :: e.2.2.physKeys) := by
            rw [List.drop_eq_getElem_cons hj1, List.flatMap_cons]
          rw [hdrop_split, List.mem_append, List.mem_cons] at hxp
          rcases hxp with (rfl | hxc) | hxr
          · exact lt_irrefl _ hrepj1_gt
          · exact lt_irrefl _ (lt_trans hrepj1_gt (hv.child_gt_rep hj1 hxc))
          · exact lt_irrefl _ (lt_trans hrepj1_gt (hgt_right hj1 x hxr))
        · have hdrop_nil : rest.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp [hdrop_nil] at hxp
      simp [hx_not_first, hx_not_left, hx_not_repj, hx_not_right]

/-! ### Sequential Operations & Parametric Search Work (Sections 3.3 and 3.4) -/

/-- Sequential `IST.Contains(key)` (`main.tex:336-347`, honoring `Exists` flags from
`main.tex:372`). -/
def seqContains {K : Type*} [LinearOrder K] (t : IST K) (x : K) : Bool :=
  match t with
  | .leaf entries _ _ _ =>
    let r := elemRank (entries.map Prod.fst) x
    if h : 0 < r ∧ r ≤ entries.length then
      let e := entries[r - 1]'(by omega)
      decide (e.1 = x) && e.2
    else
      false
  | .node first rest _ _ _ =>
    let r := elemRank (rest.map Prod.fst) x
    if h : 0 < r ∧ r ≤ rest.length then
      let e := rest[r - 1]'(by omega)
      if e.1 = x then e.2.1 else seqContains e.2.2 x
    else
      seqContains first x
termination_by sizeOf t
decreasing_by
  · exact sizeOf_child_lt_node first rest _ _ _ (List.getElem_mem (by omega))
  · exact sizeOf_first_lt_node first rest _ _ _

/-- Equation lemma for `seqContains` at a leaf. -/
theorem seqContains_leaf {K : Type*} [LinearOrder K] (entries : List (K × Bool)) (s i m : ℕ)
    (x : K) :
    seqContains (.leaf entries s i m) x =
      let r := elemRank (entries.map Prod.fst) x
      if h : 0 < r ∧ r ≤ entries.length then
        let e := entries[r - 1]'(by omega)
        decide (e.1 = x) && e.2
      else
        false := by
  unfold seqContains; rfl

/-- Equation lemma for `seqContains` at a non-leaf node. -/
theorem seqContains_node {K : Type*} [LinearOrder K] (first : IST K)
    (rest : List (K × Bool × IST K)) (s i m : ℕ) (x : K) :
    seqContains (.node first rest s i m) x =
      let r := elemRank (rest.map Prod.fst) x
      if h : 0 < r ∧ r ≤ rest.length then
        let e := rest[r - 1]'(by omega)
        if e.1 = x then e.2.1 else seqContains e.2.2 x
      else
        seqContains first x := by
  conv_lhs => unfold seqContains

/-- Correctness of `seqContains`: on any valid IST, it decides membership in `liveKeys`. -/
theorem seqContains_eq_decide_mem {K : Type*} [LinearOrder K] {t : IST K}
    (hv : IsValidIST t) (x : K) :
    seqContains t x = decide (x ∈ t.liveKeys) := by
  induction t using IST.induction with
  | hleaf entries s i m =>
    unfold seqContains
    dsimp only
    have hpw : (entries.map Prod.fst).Pairwise (· < ·) := by
      simpa [IST.physKeys_leaf] using hv.pairwise_physKeys
    set keys := entries.map Prod.fst
    set r := elemRank keys x
    have hr_le : r ≤ entries.length := by
      have h1 := elemRank_le_length keys x
      simpa [keys] using h1
    rcases elemRank_partition hpw x with ⟨hle, hgt⟩
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, IST.liveKeys_leaf, List.mem_map, List.mem_filter]
    split_ifs with h
    · have hj : r - 1 < entries.length := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨heq, hb⟩
        exact ⟨entries[r - 1]'hj, ⟨List.getElem_mem hj, hb⟩, heq⟩
      · rintro ⟨e, ⟨he_mem, hb⟩, hxe⟩
        rcases List.mem_iff_getElem.mp he_mem with ⟨j, hj', rfl⟩
        have hidx : j = r - 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt'
          · have hlt_val : entries[j].1 < entries[r - 1].1 := by
              have h1 := getElem_lt_getElem_of_pairwise_lt hpw
                (by simp [keys]; omega) (by simp [keys]; omega) hlt
              simpa [keys] using h1
            have hle_val : entries[r - 1].1 ≤ x := by
              have hmem_t : keys[r - 1]'(by simp [keys]; omega) ∈ keys.take r := by
                have ht : r - 1 < (keys.take r).length := by
                  rw [List.length_take]; simp [keys]; omega
                have hg : (keys.take r)[r - 1]'ht = keys[r - 1]'(by simp [keys]; omega) :=
                  List.getElem_take
                rw [← hg]; exact List.getElem_mem ht
              simpa [keys] using hle _ hmem_t
            rw [hxe] at hlt_val
            exact lt_irrefl _ (lt_of_lt_of_le hlt_val hle_val)
          · have hmem_d : keys[j]'(by simp [keys]; omega) ∈ keys.drop r := by
              have hd : j - r < (keys.drop r).length := by
                rw [List.length_drop]; simp [keys]; omega
              have hg : (keys.drop r)[j - r]'hd = keys[j]'(by simp [keys]; omega) := by
                rw [List.getElem_drop]; congr 1; omega
              rw [← hg]; exact List.getElem_mem hd
            have hlt_x := hgt _ hmem_d
            simp [keys, hxe] at hlt_x
        have hget_eq : entries[r - 1]'hj = entries[j]'hj' := by congr 1; exact hidx.symm
        rw [hget_eq]
        exact ⟨hxe, hb⟩
    · have hr0 : r = 0 := by
        change ¬ (0 < r ∧ r ≤ entries.length) at h
        omega
      simp only [false_iff, not_exists, not_and]
      rintro e ⟨he_mem, _⟩ hxe
      have hx_mem : x ∈ keys := List.mem_map.mpr ⟨e, he_mem, hxe⟩
      have hdrop : keys.drop r = keys := by rw [hr0, List.drop_zero]
      exact lt_irrefl x (hgt x (hdrop.symm ▸ hx_mem))
  | hnode first rest s i m ihf ihr =>
    set r := elemRank (rest.map Prod.fst) x
    have hroute := hv.mem_liveKeys_node_iff x
    dsimp only at hroute
    change x ∈ (IST.node first rest s i m).liveKeys ↔
      if hr : 0 < r ∧ r ≤ rest.length ∧ rest[r - 1]?.map Prod.fst = some x then
        (rest[r - 1]'(by omega)).2.1 = true
      else
        x ∈ (childAt first rest r).liveKeys at hroute
    conv_lhs => unfold seqContains
    dsimp only
    change (if h : 0 < r ∧ r ≤ rest.length then
        let e := rest[r - 1]'(by omega)
        if e.1 = x then e.2.1 else seqContains e.2.2 x
      else seqContains first x) = decide (x ∈ (IST.node first rest s i m).liveKeys)
    have hr_le : r ≤ rest.length := by
      have h1 := elemRank_le_length (rest.map Prod.fst) x
      simpa [r] using h1
    by_cases h : 0 < r ∧ r ≤ rest.length
    · simp only [h.1, h.2, and_self, ↓reduceDIte]
      have hj : r - 1 < rest.length := by omega
      by_cases hxeq : (rest[r - 1]'hj).1 = x
      · simp only [hxeq, ↓reduceIte]
        simp only [h.1, h.2, List.getElem?_eq_getElem hj, Option.map_some, hxeq,
          and_self, ↓reduceDIte] at hroute
        simp only [hroute]
        cases (rest[r - 1]'hj).2.1 <;> rfl
      · simp only [hxeq, ↓reduceIte]
        simp only [h.1, h.2, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq,
          hxeq, and_false, ↓reduceDIte] at hroute
        have hchild_eq : childAt first rest r = (rest[r - 1]'hj).2.2 := by
          obtain ⟨j, hjr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          have hj' : j < rest.length := by omega
          simp only [hjr, childAt, hj', ↓reduceDIte]
          congr 2
        rw [hchild_eq] at hroute
        rw [ihr _ (List.getElem_mem hj) (hv.child_valid (by
          simp only [IST.children, List.mem_cons, List.mem_map]
          exact Or.inr ⟨rest[r - 1]'hj, List.getElem_mem hj, rfl⟩))]
        simp only [hroute]
    · simp only [h, ↓reduceDIte]
      have hr0 : r = 0 := by omega
      simp only [hr0, Nat.lt_irrefl, false_and, ↓reduceDIte, childAt] at hroute
      rw [ihf (hv.child_valid (by simp [IST.children]))]
      simp only [hroute]

/-- Sequential search work along the root-to-key search path in `t`, parameterized by a per-node
local lookup cost `nodeCost : List K → K → ℕ` (e.g., interpolation + linear scan, exponential
scan, or binary search). -/
def seqSearchWork {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (t : IST K) (x : K) : ℕ :=
  match t with
  | .leaf entries _ _ _ =>
    nodeCost (entries.map Prod.fst) x + 1
  | .node first rest _ _ _ =>
    let r := elemRank (rest.map Prod.fst) x
    let c := nodeCost (rest.map Prod.fst) x + 1
    if h : 0 < r ∧ r ≤ rest.length then
      let e := rest[r - 1]'(by omega)
      if e.1 = x then c else c + seqSearchWork nodeCost e.2.2 x
    else
      c + seqSearchWork nodeCost first x
termination_by sizeOf t
decreasing_by
  · exact sizeOf_child_lt_node first rest _ _ _ (List.getElem_mem (by omega))
  · exact sizeOf_first_lt_node first rest _ _ _

/-- Equation lemma for `seqSearchWork` at a leaf. -/
theorem seqSearchWork_leaf {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (entries : List (K × Bool)) (s i m : ℕ) (x : K) :
    seqSearchWork nodeCost (.leaf entries s i m) x = nodeCost (entries.map Prod.fst) x + 1 := by
  unfold seqSearchWork; rfl

/-- Equation lemma for `seqSearchWork` at a non-leaf node. -/
theorem seqSearchWork_node {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (first : IST K) (rest : List (K × Bool × IST K)) (s i m : ℕ) (x : K) :
    seqSearchWork nodeCost (.node first rest s i m) x =
      let r := elemRank (rest.map Prod.fst) x
      let c := nodeCost (rest.map Prod.fst) x + 1
      if h : 0 < r ∧ r ≤ rest.length then
        let e := rest[r - 1]'(by omega)
        if e.1 = x then c else c + seqSearchWork nodeCost e.2.2 x
      else
        c + seqSearchWork nodeCost first x := by
  conv_lhs => unfold seqSearchWork

/-- `seqSearchWork` is always at least `1`. -/
theorem seqSearchWork_pos {K : Type*} [LinearOrder K] (nodeCost : List K → K → ℕ)
    (t : IST K) (x : K) : 1 ≤ seqSearchWork nodeCost t x := by
  cases t with
  | leaf entries s i m =>
    unfold seqSearchWork; omega
  | node first rest s i m =>
    conv_rhs => unfold seqSearchWork
    dsimp only
    split_ifs <;> omega

/-- Worst-case search work bound when `nodeCost rep x ≤ B` at every node (`main.tex:451`). -/
theorem seqSearchWork_le_of_nodeCost_le {K : Type*} [LinearOrder K]
    (nodeCost : List K → K → ℕ) (B : ℕ) {t : IST K} (x : K)
    (hB : ∀ rep, rep.length ≤ t.physSize → nodeCost rep x ≤ B) :
    seqSearchWork nodeCost t x ≤ (t.height + 1) * (B + 1) := by
  induction t using IST.induction with
  | hleaf entries s i m =>
    unfold seqSearchWork
    have hlen : (entries.map Prod.fst).length ≤ (IST.leaf entries s i m).physSize := by
      simp [IST.physSize, IST.physKeys_leaf]
    have hc := hB _ hlen
    simp only [IST.height_leaf]
    omega
  | hnode first rest s i m ihf ihr =>
    conv_lhs => unfold seqSearchWork
    dsimp only
    have hrep_le : (rest.map Prod.fst).length ≤ (IST.node first rest s i m).physSize := by
      have h1 := (IST.node first rest s i m).repKeys_sublist_physKeys.length_le
      simpa [IST.repKeys, IST.repEntries, List.map_map, IST.physSize] using h1
    have hc := hB _ hrep_le
    split_ifs with h hxeq
    · nlinarith
    · have hj : elemRank (rest.map Prod.fst) x - 1 < rest.length := by omega
      set e := rest[elemRank (rest.map Prod.fst) x - 1]'hj
      have he_mem : e ∈ rest := List.getElem_mem hj
      have hc_le : e.2.2.physSize ≤ (IST.node first rest s i m).physSize := by
        rw [IST.physSize_node]
        have hsum : e.2.2.physSize ≤ (rest.map fun e' ↦ e'.2.2.physSize).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨e, he_mem, rfl⟩)
        omega
      have ih_e := ihr e he_mem (fun rep hr ↦ hB rep (le_trans hr hc_le))
      have hh : e.2.2.height < (IST.node first rest s i m).height :=
        IST.height_child_lt (by
          simp only [IST.children, List.mem_cons, List.mem_map]
          exact Or.inr ⟨e, he_mem, rfl⟩)
      have hmul : (e.2.2.height + 1) * (B + 1) ≤ (IST.node first rest s i m).height * (B + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · have hf_le : first.physSize ≤ (IST.node first rest s i m).physSize := by
        rw [IST.physSize_node]; omega
      have ih_f := ihf (fun rep hr ↦ hB rep (le_trans hr hf_le))
      have hh : first.height < (IST.node first rest s i m).height :=
        IST.height_child_lt (by simp [IST.children])
      have hmul : (first.height + 1) * (B + 1) ≤ (IST.node first rest s i m).height * (B + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith

/-! ### Ideally Balanced IST (Definition 5, `main.tex:385-410`) and `O(log log n)` Height -/

/-- Counterexample showing that the literal formula `Rep[i] = x_{(i + 1) * ⌊n / k⌋}` in
Definition 5 (`main.tex:395`) goes out of bounds (`= n`) at `i = k - 1` whenever `k ∣ n`
(for example `n = 16, k = 4`). Section 7.3 (`main.tex:778-797`) avoids this by choosing
`k = ⌊√n⌋ - 1` and placing `Rep[i] = x_{(i + 1) * k}` with `k² < n`. -/
theorem ideal_definition_literal_index_oob {n k : ℕ} (hk : 0 < k) (hdvd : k ∣ n) :
    ((k - 1) + 1) * (n / k) = n := by
  have hk1 : (k - 1) + 1 = k := by omega
  rw [hk1]
  exact Nat.mul_div_cancel' hdvd

/-- Concrete witness for `ideal_definition_literal_index_oob` at `n = 16, k = 4`. -/
theorem ideal_definition_literal_index_oob_16 : ((4 - 1) + 1) * (16 / 4) = 16 := rfl

/-- Definition 5 (`main.tex:385-399`) with the in-bounds spacing `k = ⌊√n⌋ - 1`,
`Rep[i] = x_{(i + 1) * k}` from Section 7.3 (`main.tex:778-797`).
Requires `3 ≤ H` so every non-leaf has `n ≥ 4`, hence `k = ⌊√n⌋ - 1 ≥ 1` and `k² < n`. -/
inductive IsIdealIST {K : Type*} [LinearOrder K] (H : ℕ) : IST K → Prop where
  | leaf {entries s i m} :
      IsValidIST (.leaf entries s i m) →
      (IST.leaf entries s i m).AllLive →
      s ≤ H → i = s → m = 0 →
      IsIdealIST H (.leaf entries s i m)
  | node {first rest s i m} :
      IsValidIST (.node first rest s i m) →
      (IST.node first rest s i m).AllLive →
      H < s → i = s → m = 0 →
      rest.length = Nat.sqrt s - 1 →
      first.liveSize = Nat.sqrt s - 1 →
      (∀ j (hj : j + 1 < rest.length), (rest[j]'(by omega)).2.2.liveSize = Nat.sqrt s - 2) →
      (∀ j (hj : j < rest.length),
        ∃ hidx : (j + 1) * (Nat.sqrt s - 1) < (IST.node first rest s i m).physKeys.length,
          (rest[j]'hj).1 = (IST.node first rest s i m).physKeys[(j + 1) * (Nat.sqrt s - 1)]'hidx) →
      IsIdealIST H first →
      (∀ e ∈ rest, IsIdealIST H e.2.2) →
      IsIdealIST H (.node first rest s i m)

/-- Every ideally balanced IST is valid. -/
theorem IsIdealIST.valid {K : Type*} [LinearOrder K] {H : ℕ} {t : IST K}
    (hi : IsIdealIST H t) : IsValidIST t := by
  cases hi with
  | leaf hv _ _ _ _ => exact hv
  | node hv _ _ _ _ _ _ _ _ _ _ => exact hv

/-- Every ideally balanced IST has all keys live (`Exists = true`). -/
theorem IsIdealIST.allLive {K : Type*} [LinearOrder K] {H : ℕ} {t : IST K}
    (hi : IsIdealIST H t) : t.AllLive := by
  cases hi with
  | leaf _ hall _ _ _ => exact hall
  | node _ hall _ _ _ _ _ _ _ _ _ => exact hall

/-- In an ideally balanced IST, `initSize = liveSize`. -/
theorem IsIdealIST.initSize_eq {K : Type*} [LinearOrder K] {H : ℕ} {t : IST K}
    (hi : IsIdealIST H t) : t.initSize = t.liveSize := by
  cases hi with
  | leaf hv _ _ his _ => exact his.trans hv.sizeMatches.storedSize_eq
  | node hv _ _ his _ _ _ _ _ _ _ => exact his.trans hv.sizeMatches.storedSize_eq

/-- In an ideally balanced IST, `modCnt = 0`. -/
theorem IsIdealIST.modCnt_eq_zero {K : Type*} [LinearOrder K] {H : ℕ} {t : IST K}
    (hi : IsIdealIST H t) : t.modCnt = 0 := by
  cases hi with
  | leaf _ _ _ _ hm => exact hm
  | node _ _ _ _ hm _ _ _ _ _ _ => exact hm

/-- Exact child size bound for an ideally balanced IST (`3 ≤ H`). -/
theorem IsIdealIST.child_liveSize_exact {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {t : IST K} (hi : IsIdealIST H t) {c : IST K} (hc : c ∈ t.children) :
    c.liveSize ≤ max (Nat.sqrt t.liveSize - 1)
      (t.liveSize - (Nat.sqrt t.liveSize - 1) ^ 2 - 1) := by
  cases hi with
  | @leaf entries s i m _ _ _ _ _ => simp [IST.children] at hc
  | @node first rest s i m hv hall hs_gt _ _ hlen hfirst hmid _ _ _ =>
    have hs_eq : s = (IST.node first rest s i m).liveSize := hv.sizeMatches.storedSize_eq
    set n := (IST.node first rest s i m).liveSize
    have hn_ge : 4 ≤ n := by omega
    set r := Nat.sqrt n
    have hr_ge : 2 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hr1 : 1 ≤ r := by omega
    have hlen' : rest.length = r - 1 := by simpa [hs_eq, r] using hlen
    have hfirst' : first.liveSize = r - 1 := by simpa [hs_eq, r] using hfirst
    simp only [IST.children, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨e, he, rfl⟩
    · omega
    · rcases List.mem_iff_getElem.mp he with ⟨j, hj, rfl⟩
      by_cases hj1 : j + 1 < rest.length
      · have hmj := hmid j hj1; rw [hs_eq] at hmj; omega
      · have hjeq : j = rest.length - 1 := by omega
        have htot := IST.liveSize_node first rest s i m
        cases hall with
        | node _ hr_live _ =>
          have hcount : (rest.countP fun e ↦ e.2.1) = rest.length := by
            rw [List.countP_eq_length]; intro e he'; exact hr_live e he'
          have hsum_init : (rest.map fun e ↦ e.2.2.liveSize).sum =
              ((rest.take j).map fun e ↦ e.2.2.liveSize).sum +
                (rest[j]'hj).2.2.liveSize := by
            have hsp : rest = rest.take j ++ [rest[j]'hj] := by
              have hd : rest.drop j = [rest[j]'hj] := by
                rw [List.drop_eq_getElem_cons hj, List.drop_eq_nil_of_le (by omega)]
              calc rest = rest.take j ++ rest.drop j := (List.take_append_drop j rest).symm
                _ = rest.take j ++ [rest[j]'hj] := by rw [hd]
            calc (rest.map fun e ↦ e.2.2.liveSize).sum
                = ((rest.take j ++ [rest[j]'hj]).map fun e ↦ e.2.2.liveSize).sum := by rw [← hsp]
              _ = ((rest.take j).map fun e ↦ e.2.2.liveSize).sum +
                    (rest[j]'hj).2.2.liveSize := by
                  rw [List.map_append, List.sum_append]
                  simp
          have hsum_take : ((rest.take j).map fun e ↦ e.2.2.liveSize).sum = j * (r - 2) := by
            have hconst : ∀ y ∈ (rest.take j).map (fun e ↦ e.2.2.liveSize), y = r - 2 := by
              intro y hy
              rcases List.mem_map.mp hy with ⟨e', he', rfl⟩
              rcases List.mem_iff_getElem.mp he' with ⟨p, hp, rfl⟩
              have hp' : p < j := by rw [List.length_take] at hp; omega
              rw [List.getElem_take]
              simpa [hs_eq, r] using hmid p (by omega)
            have h1 := List.sum_eq_length_nsmul
              ((rest.take j).map fun e ↦ e.2.2.liveSize) (r - 2) hconst
            simp only [List.length_map, List.length_take, smul_eq_mul] at h1
            rw [Nat.min_eq_left (by omega)] at h1
            exact h1
          have hkj : j = r - 2 := by omega
          have hcalc : first.liveSize + rest.length + j * (r - 2) = (r - 1) ^ 2 + 1 := by
            rw [hfirst', hlen', hkj]
            zify [hr_ge, hr1]
            ring
          omega

/-- Child size bound for an ideally balanced IST (`3 ≤ H`): every child has size at most
`4 * Nat.sqrt t.liveSize` and strictly less than `t.liveSize`. -/
theorem IsIdealIST.child_liveSize_le {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {t : IST K} (hi : IsIdealIST H t) {c : IST K} (hc : c ∈ t.children) :
    c.liveSize ≤ 4 * Nat.sqrt t.liveSize ∧ c.liveSize < t.liveSize := by
  have hex := hi.child_liveSize_exact hH hc
  cases hi with
  | @leaf entries s i m _ _ _ _ _ => simp [IST.children] at hc
  | @node first rest s i m hv _ hs_gt _ _ _ _ _ _ _ _ =>
    have hs_eq : s = (IST.node first rest s i m).liveSize := hv.sizeMatches.storedSize_eq
    set n := (IST.node first rest s i m).liveSize
    have hn_ge : 4 ≤ n := by omega
    set r := Nat.sqrt n
    have hr_ge : 2 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hr1 : 1 ≤ r := by omega
    have hr_sq : r * r ≤ n := Nat.sqrt_le n
    have hn_lt : n < (r + 1) * (r + 1) := Nat.lt_succ_sqrt n
    have h4r : n - (r - 1) ^ 2 - 1 ≤ 4 * r := by
      have hid : (r - 1) ^ 2 + 4 * r = (r + 1) * (r + 1) := by
        zify [hr1]; ring
      omega
    have hpos : 1 ≤ (r - 1) ^ 2 := by
      have : 1 ≤ r - 1 := by omega
      nlinarith
    have hr_lt_n : r - 1 < n := by
      have : r ≤ r * r := Nat.le_mul_self r
      omega
    have h1 : max (r - 1) (n - (r - 1) ^ 2 - 1) ≤ 4 * r := by omega
    have h2 : max (r - 1) (n - (r - 1) ^ 2 - 1) < n := by omega
    exact ⟨le_trans hex h1, lt_of_le_of_lt hex h2⟩

private theorem ideal_height_step {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {B B' h : ℕ}
    (hstep : ∀ m, 4 ≤ m → m ≤ B →
      max (Nat.sqrt m - 1) (m - (Nat.sqrt m - 1) ^ 2 - 1) ≤ B')
    (hsub : ∀ u : IST K, IsIdealIST H u → u.liveSize ≤ B' → u.height ≤ h) :
    ∀ u : IST K, IsIdealIST H u → u.liveSize ≤ B → u.height ≤ h + 1 := by
  intro u hiu huB
  cases hiu with
  | @leaf entries s i m _ _ _ _ _ => simp [IST.height_leaf]
  | @node first rest s i m hv hall hs_gt his hm hlen hfirst hmid hrep hif hir =>
    have hs_eq : s = (IST.node first rest s i m).liveSize := hv.sizeMatches.storedSize_eq
    have h4 : 4 ≤ (IST.node first rest s i m).liveSize := by omega
    have hhi := IsIdealIST.node hv hall hs_gt his hm hlen hfirst hmid hrep hif hir
    refine IST.height_node_le first rest s i m h ?_ ?_
    · exact hsub first hif (le_trans (hhi.child_liveSize_exact hH (by simp [IST.children]))
        (hstep _ h4 huB))
    · intro e he
      exact hsub e.2.2 (hir e he) (le_trans (hhi.child_liveSize_exact hH (by
        simp only [IST.children, List.mem_cons, List.mem_map]
        exact Or.inr ⟨e, he, rfl⟩)) (hstep _ h4 huB))

private theorem nat_sqrt_eq_of_bounds {m r : ℕ} (h1 : r * r ≤ m) (h2 : m < (r + 1) * (r + 1)) :
    Nat.sqrt m = r := by
  have hlo : r ≤ Nat.sqrt m := Nat.le_sqrt.mpr h1
  have hhi : Nat.sqrt m < r + 1 := Nat.sqrt_lt'.mpr (by simpa [sq] using h2)
  omega

private theorem ideal_height_aux {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H) :
    ∀ (d : ℕ) (t : IST K), IsIdealIST H t →
      t.liveSize < 2 ^ (4 + 2 ^ d) → t.height ≤ d + 5 := by
  intro d
  induction d with
  | zero =>
    have h0 : ∀ u : IST K, IsIdealIST H u → u.liveSize ≤ 3 → u.height ≤ 0 := by
      intro u hiu hu
      cases hiu with
      | @leaf entries s i m _ _ _ _ _ => simp [IST.height_leaf]
      | @node first rest s i m hv _ hs_gt _ _ _ _ _ _ _ _ =>
        have hs_eq : s = (IST.node first rest s i m).liveSize := hv.sizeMatches.storedSize_eq
        omega
    have h1 := ideal_height_step hH (B := 4) (B' := 3) (h := 0) (fun m hm1 hm2 ↦ by
      have hr : Nat.sqrt m = 2 := nat_sqrt_eq_of_bounds (by omega) (by omega)
      rw [hr]; omega) h0
    have h2 := ideal_height_step hH (B := 6) (B' := 4) (h := 1) (fun m hm1 hm2 ↦ by
      have hr : Nat.sqrt m = 2 := nat_sqrt_eq_of_bounds (by omega) (by omega)
      rw [hr]; omega) h1
    have h3 := ideal_height_step hH (B := 10) (B' := 6) (h := 2) (fun m hm1 hm2 ↦ by
      by_cases hm8 : m ≤ 8
      · have hr : Nat.sqrt m = 2 := nat_sqrt_eq_of_bounds (by omega) (by omega)
        rw [hr]; omega
      · have hr : Nat.sqrt m = 3 := nat_sqrt_eq_of_bounds (by omega) (by omega)
        rw [hr]; omega) h2
    have h4 := ideal_height_step hH (B := 14) (B' := 10) (h := 3) (fun m hm1 hm2 ↦ by
      by_cases hm8 : m ≤ 8
      · have hr : Nat.sqrt m = 2 := nat_sqrt_eq_of_bounds (by omega) (by omega)
        rw [hr]; omega
      · have hr : Nat.sqrt m = 3 := nat_sqrt_eq_of_bounds (by omega) (by omega)
        rw [hr]; omega) h3
    have h5 := ideal_height_step hH (B := 31) (B' := 14) (h := 4) (fun m hm1 hm2 ↦ by
      by_cases hm8 : m ≤ 8
      · have hr : Nat.sqrt m = 2 := nat_sqrt_eq_of_bounds (by omega) (by omega)
        rw [hr]; omega
      · by_cases hm15 : m ≤ 15
        · have hr : Nat.sqrt m = 3 := nat_sqrt_eq_of_bounds (by omega) (by omega)
          rw [hr]; omega
        · by_cases hm24 : m ≤ 24
          · have hr : Nat.sqrt m = 4 := nat_sqrt_eq_of_bounds (by omega) (by omega)
            rw [hr]; omega
          · have hr : Nat.sqrt m = 5 := nat_sqrt_eq_of_bounds (by omega) (by omega)
            rw [hr]; omega) h4
    intro t hi hlt
    exact h5 t hi (by omega)
  | succ d ih =>
    intro t hi hlt
    cases hi with
    | @leaf entries s i m _ _ _ _ _ => simp [IST.height_leaf]
    | @node first rest s i m hv hall hs_gt his hm hlen hfirst hmid hrep hif hir =>
      have hhi := IsIdealIST.node hv hall hs_gt his hm hlen hfirst hmid hrep hif hir
      have hsqrt_lt : Nat.sqrt (IST.node first rest s i m).liveSize < 2 ^ (2 + 2 ^ d) := by
        by_contra hge
        have h1 : 2 ^ (2 + 2 ^ d) ≤ Nat.sqrt (IST.node first rest s i m).liveSize := by omega
        have h2 : 2 ^ (2 + 2 ^ d) * 2 ^ (2 + 2 ^ d) ≤ (IST.node first rest s i m).liveSize :=
          le_trans (Nat.mul_le_mul h1 h1) (Nat.sqrt_le _)
        have hexp : 2 ^ (2 + 2 ^ d) * 2 ^ (2 + 2 ^ d) = 2 ^ (4 + 2 ^ (d + 1)) := by
          rw [← pow_add]; congr 1; ring
        omega
      have h4sqrt_lt : 4 * Nat.sqrt (IST.node first rest s i m).liveSize < 2 ^ (4 + 2 ^ d) := by
        have h1 : 4 * 2 ^ (2 + 2 ^ d) = 2 ^ (4 + 2 ^ d) := by
          have : (4 : ℕ) = 2 ^ 2 := rfl
          rw [this, ← pow_add]; congr 1; omega
        omega
      refine IST.height_node_le first rest s i m (d + 5) ?_ ?_
      · exact ih first hif (lt_of_le_of_lt (hhi.child_liveSize_le hH (by simp [IST.children])).1
          h4sqrt_lt)
      · intro e he
        exact ih e.2.2 (hir e he) (lt_of_le_of_lt (hhi.child_liveSize_le hH (by
          simp only [IST.children, List.mem_cons, List.mem_map]
          exact Or.inr ⟨e, he, rfl⟩)).1 h4sqrt_lt)

/-- `O(log log n)` height bound for an ideally balanced IST (`main.tex:410`). -/
theorem IsIdealIST.height_le {K : Type*} [LinearOrder K] {H : ℕ} (hH : 3 ≤ H)
    {t : IST K} (hi : IsIdealIST H t) :
    t.height ≤ Nat.clog 2 (Nat.clog 2 (t.liveSize + 2) + 1) + 5 := by
  set d := Nat.clog 2 (Nat.clog 2 (t.liveSize + 2) + 1)
  have h1 : Nat.clog 2 (t.liveSize + 2) + 1 ≤ 2 ^ d := Nat.le_pow_clog (by omega) _
  have h2 : t.liveSize + 2 ≤ 2 ^ (Nat.clog 2 (t.liveSize + 2)) := Nat.le_pow_clog (by omega) _
  have h3 : 2 ^ (Nat.clog 2 (t.liveSize + 2)) ≤ 2 ^ (4 + 2 ^ d) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact ideal_height_aux hH d t hi (by omega)

end

end Papers.arxiv_2306_13785
