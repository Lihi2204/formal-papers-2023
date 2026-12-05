module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz and Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v1),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.String.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation

/-!
# Algebraic Theory of Filesystems: Core Definitions and Elementary Properties

Foundational definitions and elementary lemmas of the Algebraic Theory of Filesystems from
`arXiv:2302.09666v1`: forest namespaces, node values and filesystems, single-node commands and
sequences, execution order, canonical sets and sequences, initial segments, refluence, conflicts,
and synchronization mergers.

## Main declarations

* `Papers.arxiv_2302_09666.ForestNamespace`, `Papers.arxiv_2302_09666.parentIter`,
  `Papers.arxiv_2302_09666.depth`, `Papers.arxiv_2302_09666.IsProperAncestor`,
  `Papers.arxiv_2302_09666.IsAncestor`, `Papers.arxiv_2302_09666.PathNode`
* `Papers.arxiv_2302_09666.ValType`, `Papers.arxiv_2302_09666.NodeVal`,
  `Papers.arxiv_2302_09666.HasTreeProperty`, `Papers.arxiv_2302_09666.Filesystem`
* `Papers.arxiv_2302_09666.Cmd`, `Papers.arxiv_2302_09666.execCmd`,
  `Papers.arxiv_2302_09666.execSeq`, `Papers.arxiv_2302_09666.SemEquiv`,
  `Papers.arxiv_2302_09666.SemLe`
* `Papers.arxiv_2302_09666.ExecOrder`, `Papers.arxiv_2302_09666.IsCanonicalSet`,
  `Papers.arxiv_2302_09666.IsCanonicalSeq`, `Papers.arxiv_2302_09666.IsInitialSegment`,
  `Papers.arxiv_2302_09666.AreRefluent`, `Papers.arxiv_2302_09666.AreJointlyRefluent`,
  `Papers.arxiv_2302_09666.InConflict`, `Papers.arxiv_2302_09666.IsConflictFree`,
  `Papers.arxiv_2302_09666.IsMerger`, `Papers.arxiv_2302_09666.Claim1Cond`

## Source correspondence

* `\label{sec:defs}`, `\label{subsec:filesystem}` (Section 2.1): `ForestNamespace`, `parentIter`,
  `depth`, `IsProperAncestor`, `IsAncestor`, `Comparable`, `Independent`, `parentGraph`,
  `isAcyclic_parentGraph`, `PathNode`, `ValType`, `NodeVal`, `HasTreeProperty`, `IsBroken`,
  `Filesystem`.
* `\label{def:commands}` (Section 2.2, Definition 1): `Cmd`, `rmdir`, `mkdir`, `edit`,
  `Cmd.Applicable`, `Cmd.Breaks`, `Cmd.apply`, `execCmd`, `execSeq`, `SeqApplicable`,
  `IsNonBreaking`, `IsBreaking`, `SemEquiv`, `SemLe`, `semEquiv_create_file_then_dir`,
  `semLe_create_file_then_delete`, `not_semEquiv_create_file_then_delete`, `Cmd.inv`, `seqInv`,
  `execSeq_append_seqInv_of_seqApplicable`, `isNonBreaking_seqInv_iff`.
* `\label{def:exec-order}` (Section 2.3, Definition 2): `Cmd.IsNull`, `Cmd.IsStructural`,
  `Cmd.IsConstructor`, `Cmd.IsDestructor`, `Cmd.IsEdit`, `IsDestructorPair`, `IsConstructorPair`,
  `ExecOrder`, `ExecPath`, `ExecChain`, `execOrder_inv_iff`.
* `\label{def:canonical}` (Section 2.4, Definition 3): `semEquiv_pair_of_not_parent_child`,
  `execOrder_of_isNonBreaking_pair_parent_child`, `semLe_pair_same_node`, `HonorsExecOrder`,
  `IsExecConnected`, `IsCanonicalSet`, `IsCanonicalSeq`, `SetApplicable`.
* `\label{def:iseg}` (Definition 4): `IsInitialSegment`; `\label{subsec:refluent}` (Section 2.5):
  `AreRefluent`, `AreJointlyRefluent`; `\label{def:merger}` (Definition 6): `IsMerger`;
  `\label{def:conflict}` (Definition 7): `InConflict`, `IsConflictFree`; `\label{claim:1}`
  (Section 5, Claim 1 condition): `Claim1Cond`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### 1. Forest Namespace -/

/-- A forest-like namespace is a node type whose `parent` map reaches `none` in finite steps. -/
class ForestNamespace (N : Type*) where
  /-- The parent of a node, or `none` if the node is a root. -/
  parent : N → Option N
  /-- Every node reaches a root (`none`) after finitely many applications of `parent`. -/
  exists_parentIter_eq_none :
    ∀ n : N, ∃ k : ℕ, Nat.iterate (fun o ↦ o.bind parent) k (some n) = none

section ForestNamespaceLemmas

variable {N : Type*} [ForestNamespace N]

/-- Iterated parent lookup: `parentIter k n` applies `parent` `k` times starting from `n`. -/
def parentIter : ℕ → N → Option N
  | 0, n => some n
  | k + 1, n => (parentIter k n).bind ForestNamespace.parent

@[simp]
theorem parentIter_zero (n : N) : parentIter 0 n = some n := by unfold parentIter; rfl

@[simp]
theorem parentIter_succ (k : ℕ) (n : N) :
    parentIter (k + 1) n = (parentIter k n).bind ForestNamespace.parent := by
  conv_lhs => unfold parentIter

theorem parentIter_one (n : N) : parentIter 1 n = ForestNamespace.parent n := by simp

theorem parentIter_add (j k : ℕ) (n : N) :
    parentIter (j + k) n = (parentIter j n).bind (parentIter k) := by
  induction k with
  | zero => rw [Nat.add_zero]; cases parentIter j n <;> rfl
  | succ k ih => rw [← Nat.add_assoc, parentIter_succ, ih]; cases parentIter j n <;> rfl

theorem parentIter_succ_apply (k : ℕ) (n : N) :
    parentIter (k + 1) n = (ForestNamespace.parent n).bind (parentIter k) := by
  rw [Nat.add_comm, parentIter_add, parentIter_one]

theorem parentIter_succ_of_parent_eq_some {n p : N} (h : ForestNamespace.parent n = some p)
    (k : ℕ) : parentIter (k + 1) n = parentIter k p := by
  rw [parentIter_succ_apply, h, Option.bind_some]

theorem parentIter_eq_none_of_le {j k : ℕ} {n : N} (h : parentIter j n = none) (hjk : j ≤ k) :
    parentIter k n = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; rw [parentIter_add, h, Option.bind_none]

private lemma parentIter_eq_iterate (k : ℕ) (n : N) : parentIter k n =
    Nat.iterate (fun o : Option N ↦ o.bind ForestNamespace.parent) k (some n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', parentIter_succ, ih]

theorem exists_parentIter_succ_eq_none (n : N) : ∃ k : ℕ, parentIter (k + 1) n = none := by
  obtain ⟨k, hk⟩ := ForestNamespace.exists_parentIter_eq_none n
  rw [← parentIter_eq_iterate] at hk
  cases k with
  | zero => simp at hk
  | succ k => exact ⟨k, hk⟩

/-- The depth of a node `n`, defined as the least `k` with `parentIter (k + 1) n = none`. -/
noncomputable def depth (n : N) : ℕ :=
  @Nat.find (fun k ↦ parentIter (k + 1) n = none) (Classical.decPred _)
    (exists_parentIter_succ_eq_none n)

theorem parentIter_depth_add_one_eq_none (n : N) : parentIter (depth n + 1) n = none :=
  @Nat.find_spec (fun k ↦ parentIter (k + 1) n = none) (Classical.decPred _)
    (exists_parentIter_succ_eq_none n)

theorem parentIter_eq_none_of_gt_depth {k : ℕ} {n : N} (hk : depth n < k) :
    parentIter k n = none :=
  parentIter_eq_none_of_le (parentIter_depth_add_one_eq_none n) hk

theorem parentIter_ne_none_of_le_depth {k : ℕ} {n : N} (hk : k ≤ depth n) :
    parentIter k n ≠ none := by
  cases k with
  | zero => simp
  | succ k =>
    exact @Nat.find_min (fun m ↦ parentIter (m + 1) n = none) (Classical.decPred _)
      (exists_parentIter_succ_eq_none n) k hk

theorem depth_eq_iff {n : N} {d : ℕ} :
    depth n = d ↔ parentIter d n ≠ none ∧ parentIter (d + 1) n = none := by
  refine ⟨?_, fun ⟨hne, heq⟩ ↦ le_antisymm ?_ ?_⟩
  · rintro rfl; exact ⟨parentIter_ne_none_of_le_depth le_rfl, parentIter_depth_add_one_eq_none n⟩
  · exact @Nat.find_min' (fun m ↦ parentIter (m + 1) n = none) (Classical.decPred _)
      (exists_parentIter_succ_eq_none n) d heq
  · by_contra hlt; exact hne (parentIter_eq_none_of_gt_depth (Nat.lt_of_not_ge hlt))

theorem depth_eq_zero_of_parent_eq_none {n : N} (h : ForestNamespace.parent n = none) :
    depth n = 0 := by
  rw [depth_eq_iff]; simp [h]

theorem depth_of_parent_eq_some {n p : N} (h : ForestNamespace.parent n = some p) :
    depth n = depth p + 1 := by
  rw [depth_eq_iff, parentIter_succ_of_parent_eq_some h, parentIter_succ_of_parent_eq_some h]
  exact ⟨parentIter_ne_none_of_le_depth le_rfl, parentIter_depth_add_one_eq_none p⟩

theorem depth_eq_add_of_parentIter_eq_some {k : ℕ} {n m : N} (h : parentIter k n = some m) :
    depth n = depth m + k := by
  induction k generalizing n with
  | zero => simp only [parentIter_zero, Option.some.injEq] at h; subst h; omega
  | succ k ih =>
    rw [parentIter_succ_apply] at h
    cases hp : ForestNamespace.parent n with
    | none => simp [hp] at h
    | some p =>
      rw [hp, Option.bind_some] at h
      have := ih h; have := depth_of_parent_eq_some hp; omega

theorem eq_of_parentIter_eq_some_of_parentIter_eq_some {i j : ℕ} {n m : N}
    (hi : parentIter i n = some m) (hj : parentIter j n = some m) : i = j :=
  Nat.add_left_cancel ((depth_eq_add_of_parentIter_eq_some hi).symm.trans
    (depth_eq_add_of_parentIter_eq_some hj))

/-- Strict ancestor relation ($m \prec n$): `m` is reached from `n` in `i ≥ 1` parent steps. -/
def IsProperAncestor (m n : N) : Prop := ∃ i ≥ 1, parentIter i n = some m

theorem isProperAncestor_iff {m n : N} :
    IsProperAncestor m n ↔ ∃ i ≥ 1, parentIter i n = some m := Iff.rfl

/-- Reflexive ancestor relation ($m \preceq n$): `m` is reached from `n` in `i ≥ 0` parent steps. -/
def IsAncestor (m n : N) : Prop := ∃ i : ℕ, parentIter i n = some m

theorem isAncestor_iff {m n : N} :
    IsAncestor m n ↔ ∃ i : ℕ, parentIter i n = some m := Iff.rfl

@[simp]
theorem isAncestor_refl (n : N) : IsAncestor n n := ⟨0, rfl⟩

theorem isAncestor_of_isProperAncestor {m n : N} (h : IsProperAncestor m n) : IsAncestor m n :=
  let ⟨i, _, hi⟩ := h; ⟨i, hi⟩

theorem isAncestor_trans {a b c : N} (hab : IsAncestor a b) (hbc : IsAncestor b c) :
    IsAncestor a c := by
  rcases hab with ⟨i, hi⟩; rcases hbc with ⟨j, hj⟩
  exact ⟨j + i, by rw [parentIter_add, hj, Option.bind_some, hi]⟩

theorem depth_lt_of_isProperAncestor {m n : N} (h : IsProperAncestor m n) : depth m < depth n := by
  rcases h with ⟨i, hi, hiter⟩; have hd := depth_eq_add_of_parentIter_eq_some hiter; omega

theorem depth_le_of_isAncestor {m n : N} (h : IsAncestor m n) : depth m ≤ depth n := by
  rcases h with ⟨i, hiter⟩; have hd := depth_eq_add_of_parentIter_eq_some hiter; omega

theorem isAncestor_antisymm {m n : N} (hmn : IsAncestor m n) (hnm : IsAncestor n m) : m = n := by
  rcases hmn with ⟨i, hi⟩
  have hle := depth_le_of_isAncestor hnm; have hd := depth_eq_add_of_parentIter_eq_some hi
  have hi0 : i = 0 := by omega
  subst hi0; simpa using hi.symm

theorem isProperAncestor_irrefl (n : N) : ¬ IsProperAncestor n n :=
  fun h ↦ Nat.lt_irrefl (depth n) (depth_lt_of_isProperAncestor h)

theorem isProperAncestor_asymm {m n : N} (h : IsProperAncestor m n) : ¬ IsProperAncestor n m :=
  fun h' ↦ Nat.lt_asymm (depth_lt_of_isProperAncestor h) (depth_lt_of_isProperAncestor h')

theorem isProperAncestor_of_isProperAncestor_of_isAncestor {a b c : N}
    (hab : IsProperAncestor a b) (hbc : IsAncestor b c) : IsProperAncestor a c := by
  rcases hab with ⟨i, hi, hab'⟩; rcases hbc with ⟨j, hbc'⟩
  exact ⟨j + i, by omega, by rw [parentIter_add, hbc', Option.bind_some, hab']⟩

theorem isProperAncestor_of_isAncestor_of_isProperAncestor {a b c : N}
    (hab : IsAncestor a b) (hbc : IsProperAncestor b c) : IsProperAncestor a c := by
  rcases hab with ⟨i, hab'⟩; rcases hbc with ⟨j, hj, hbc'⟩
  exact ⟨j + i, by omega, by rw [parentIter_add, hbc', Option.bind_some, hab']⟩

theorem isProperAncestor_trans {a b c : N}
    (hab : IsProperAncestor a b) (hbc : IsProperAncestor b c) : IsProperAncestor a c :=
  isProperAncestor_of_isProperAncestor_of_isAncestor hab (isAncestor_of_isProperAncestor hbc)

theorem isAncestor_iff_isProperAncestor_or_eq {m n : N} :
    IsAncestor m n ↔ IsProperAncestor m n ∨ m = n := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · cases i with
    | zero => exact Or.inr (by simpa using hi.symm)
    | succ i => exact Or.inl ⟨i + 1, Nat.zero_lt_succ i, hi⟩
  · rintro (⟨i, _, hi⟩ | rfl); exacts [⟨i, hi⟩, isAncestor_refl m]

theorem isProperAncestor_iff_isAncestor_and_ne {m n : N} :
    IsProperAncestor m n ↔ IsAncestor m n ∧ m ≠ n := by
  rw [isAncestor_iff_isProperAncestor_or_eq]
  refine ⟨fun h ↦ ⟨Or.inl h, fun heq ↦ isProperAncestor_irrefl m (heq ▸ h)⟩, ?_⟩
  rintro ⟨h | rfl, hne⟩; exacts [h, absurd rfl hne]

theorem isProperAncestor_of_parent_eq_some {n p : N} (h : ForestNamespace.parent n = some p) :
    IsProperAncestor p n := ⟨1, le_rfl, by simpa using h⟩

theorem parent_ne_self (n : N) : ForestNamespace.parent n ≠ some n :=
  fun h ↦ isProperAncestor_irrefl n (isProperAncestor_of_parent_eq_some h)

theorem isProperAncestor_iff_exists_parent {m n : N} :
    IsProperAncestor m n ↔ ∃ p, ForestNamespace.parent n = some p ∧ IsAncestor m p := by
  refine ⟨fun ⟨i, hi, hiter⟩ ↦ ?_, fun ⟨p, hp, k, hk⟩ ↦
    ⟨k + 1, Nat.zero_lt_succ k, by rw [parentIter_succ_of_parent_eq_some hp, hk]⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 1 k, parentIter_succ_apply] at hiter
  cases hp : ForestNamespace.parent n with
  | none => simp [hp] at hiter
  | some p => rw [hp, Option.bind_some] at hiter; exact ⟨p, rfl, k, hiter⟩

theorem isAncestor_parent_of_isProperAncestor {m n p : N}
    (hmn : IsProperAncestor m n) (hp : ForestNamespace.parent n = some p) : IsAncestor m p := by
  rcases isProperAncestor_iff_exists_parent.mp hmn with ⟨p', hp', hmp'⟩
  rw [hp] at hp'; cases hp'; exact hmp'

theorem isProperAncestor_iff_parent_or_exists {m n : N} :
    IsProperAncestor m n ↔ ForestNamespace.parent n = some m ∨
      ∃ p, ForestNamespace.parent n = some p ∧ IsProperAncestor m p := by
  rw [isProperAncestor_iff_exists_parent]
  refine ⟨fun ⟨p, hp, hmp⟩ ↦ ?_, ?_⟩
  · rcases isAncestor_iff_isProperAncestor_or_eq.mp hmp with hmp | rfl
    exacts [Or.inr ⟨p, hp, hmp⟩, Or.inl hp]
  · rintro (hp | ⟨p, hp, hmp⟩)
    exacts [⟨m, hp, isAncestor_refl m⟩, ⟨p, hp, isAncestor_of_isProperAncestor hmp⟩]

theorem isProperAncestor_iff_exists_child {m n : N} :
    IsProperAncestor m n ↔ ∃ c, ForestNamespace.parent c = some m ∧ IsAncestor c n := by
  refine ⟨fun ⟨i, hi, hiter⟩ ↦ ?_, fun ⟨c, hc, k, hk⟩ ↦
    ⟨k + 1, Nat.zero_lt_succ k, by rw [parentIter_succ, hk, Option.bind_some, hc]⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 1 k, parentIter_succ] at hiter
  cases hc : parentIter k n with
  | none => simp [hc] at hiter
  | some c => rw [hc, Option.bind_some] at hiter; exact ⟨c, hiter, k, hc⟩

/-- Ancestor linearity: any two ancestors of the same node `n` are comparable under `IsAncestor`. -/
theorem isAncestor_or_isAncestor_of_isAncestor {a b n : N}
    (ha : IsAncestor a n) (hb : IsAncestor b n) : IsAncestor a b ∨ IsAncestor b a := by
  rcases ha with ⟨i, hi⟩; rcases hb with ⟨j, hj⟩; rcases le_total i j with hij | hji
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [parentIter_add, hi, Option.bind_some] at hj; exact Or.inr ⟨d, hj⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
    rw [parentIter_add, hj, Option.bind_some] at hi; exact Or.inl ⟨d, hi⟩

/-- Two nodes `m` and `n` are comparable if one is an ancestor of the other. -/
def Comparable (m n : N) : Prop := IsAncestor m n ∨ IsAncestor n m

theorem comparable_iff {m n : N} : Comparable m n ↔ IsAncestor m n ∨ IsAncestor n m := Iff.rfl

/-- Two nodes `m` and `n` are independent (uncomparable) if neither is an ancestor of the other. -/
def Independent (m n : N) : Prop := ¬ Comparable m n

theorem independent_iff {m n : N} : Independent m n ↔ ¬ Comparable m n := Iff.rfl

theorem comparable_symm {m n : N} : Comparable m n ↔ Comparable n m := Or.comm

theorem independent_symm {m n : N} : Independent m n ↔ Independent n m :=
  not_congr comparable_symm

theorem comparable_iff_isProperAncestor_or_eq_or_isProperAncestor {m n : N} :
    Comparable m n ↔ IsProperAncestor m n ∨ m = n ∨ IsProperAncestor n m := by
  rw [Comparable, isAncestor_iff_isProperAncestor_or_eq, isAncestor_iff_isProperAncestor_or_eq]
  tauto

end ForestNamespaceLemmas

section ParentGraph

/-- The undirected parent-child graph induced by a `ForestNamespace`. -/
def parentGraph (N : Type*) [ForestNamespace N] : SimpleGraph N where
  Adj u v := ForestNamespace.parent u = some v ∨ ForestNamespace.parent v = some u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with h | h <;> exact parent_ne_self u h⟩

variable {N : Type*} [ForestNamespace N]

theorem parentGraph_adj {u v : N} :
    (parentGraph N).Adj u v ↔
      ForestNamespace.parent u = some v ∨ ForestNamespace.parent v = some u := Iff.rfl

private lemma parent_eq_of_parentGraph_adj_of_depth_le {u v : N}
    (hadj : (parentGraph N).Adj u v) (hle : depth v ≤ depth u) :
    ForestNamespace.parent u = some v := by
  rcases hadj with h | h
  · exact h
  · have hlt := depth_of_parent_eq_some h
    omega

/-- The undirected parent-child graph of any `ForestNamespace` is acyclic. -/
theorem isAcyclic_parentGraph : (parentGraph N).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hne : (Finset.univ : Finset (Fin c.length)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk_max⟩ :=
    Finset.univ.exists_max_image (fun i : Fin c.length ↦ depth (c.getVert i.1)) hne
  have hk_lt : k.1 < c.length := k.2
  have hle_next : depth (c.getVert (k.1 + 1)) ≤ depth (c.getVert k.1) := by
    by_cases htop : k.1 + 1 = c.length
    · have h0 : c.getVert (k.1 + 1) = c.getVert 0 := by
        rw [htop, c.getVert_length, c.getVert_zero]
      rw [h0]
      exact hk_max ⟨0, by omega⟩ (Finset.mem_univ _)
    · exact hk_max ⟨k.1 + 1, by omega⟩ (Finset.mem_univ _)
  have hadj_next : (parentGraph N).Adj (c.getVert k.1) (c.getVert (k.1 + 1)) :=
    c.adj_getVert_succ hk_lt
  have hpar_next : ForestNamespace.parent (c.getVert k.1) = some (c.getVert (k.1 + 1)) :=
    parent_eq_of_parentGraph_adj_of_depth_le hadj_next hle_next
  let p : ℕ := (k.1 + c.length - 1) % c.length
  have hp_lt : p < c.length := Nat.mod_lt _ (by omega)
  have hle_prev : depth (c.getVert p) ≤ depth (c.getVert k.1) :=
    hk_max ⟨p, hp_lt⟩ (Finset.mem_univ _)
  have hp_cases : (k.1 = 0 ∧ p = c.length - 1) ∨ (0 < k.1 ∧ p = k.1 - 1) := by
    dsimp [p]
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · exact Or.inl ⟨hk0, by rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]⟩
    · have heq : k.1 + c.length - 1 = (k.1 - 1) + c.length := by omega
      exact Or.inr ⟨hkpos, by rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]⟩
  have hpk : c.getVert (p + 1) = c.getVert k.1 := by
    rcases hp_cases with ⟨hk0, hp_eq⟩ | ⟨hkpos, hp_eq⟩
    · rw [hp_eq, Nat.sub_add_cancel (by omega), c.getVert_length, hk0, c.getVert_zero]
    · rw [hp_eq, Nat.sub_add_cancel hkpos]
  have hadj_prev : (parentGraph N).Adj (c.getVert p) (c.getVert k.1) :=
    hpk ▸ c.adj_getVert_succ hp_lt
  have hpar_prev : ForestNamespace.parent (c.getVert k.1) = some (c.getVert p) :=
    parent_eq_of_parentGraph_adj_of_depth_le hadj_prev.symm hle_prev
  have hv_eq : c.getVert (k.1 + 1) = c.getVert p :=
    Option.some.inj (hpar_next.symm.trans hpar_prev)
  have hk_edges : k.1 < c.edges.length := by simp [hk_lt]
  have hp_edges : p < c.edges.length := by simp [hp_lt]
  have hedge_eq : c.edges[k.1]'hk_edges = c.edges[p]'hp_edges := by
    rw [c.getElem_edges hk_edges, c.getElem_edges hp_edges, hpk, ← hv_eq, Sym2.eq_swap]
  have hp_ne : k.1 ≠ p := by
    rcases hp_cases with ⟨hk0, hp_eq⟩ | ⟨_, hp_eq⟩ <;> omega
  have hinj := List.nodup_iff_injective_getElem.mp hc.isTrail.edges_nodup
  exact hp_ne (congrArg Fin.val (@hinj ⟨k.1, hk_edges⟩ ⟨p, hp_edges⟩ hedge_eq))

end ParentGraph

/-! ### 2. Concrete Path Namespace -/

/-- Concrete path namespace where a node stores its reversed list of path components. -/
@[ext]
structure PathNode where
  /-- Path components listed from deepest node up to root (`[]` denotes the root). -/
  components : List String
  deriving DecidableEq, Repr

/-- The root path node `/`. -/
@[expose] def PathNode.root : PathNode := ⟨[]⟩

/-- The child path node obtained by appending segment `seg` below `p`. -/
@[expose] def PathNode.child (p : PathNode) (seg : String) : PathNode := ⟨seg :: p.components⟩

/-- The parent of a concrete path node drops its deepest path component, and is `none` at root. -/
@[expose] def PathNode.parent : PathNode → Option PathNode
  | ⟨[]⟩ => none
  | ⟨_ :: p⟩ => some ⟨p⟩

@[simp]
theorem PathNode.parent_root : PathNode.root.parent = none := rfl

@[simp]
theorem PathNode.parent_child (p : PathNode) (seg : String) :
    (p.child seg).parent = some p := rfl

@[simp]
theorem PathNode.parent_mk_nil : (⟨[]⟩ : PathNode).parent = none := rfl

@[simp]
theorem PathNode.parent_mk_cons (s : String) (p : List String) :
    (⟨s :: p⟩ : PathNode).parent = some ⟨p⟩ := rfl

/-- Concrete paths `PathNode` form a `ForestNamespace`. -/
instance instForestNamespacePathNode : ForestNamespace PathNode where
  parent := PathNode.parent
  exists_parentIter_eq_none p := by
    rcases p with ⟨cs⟩
    refine ⟨cs.length + 1, ?_⟩
    induction cs with
    | nil => rfl
    | cons _ cs ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      exact ih

/-- Top-down lexicographic linear order on `PathNode` via reversed path components. -/
instance instLinearOrderPathNode : LinearOrder PathNode :=
  let : LinearOrder (List String) := List.instLinearOrder
  let : LE PathNode := ⟨fun a b ↦ a.components.reverse ≤ b.components.reverse⟩
  let : LT PathNode := ⟨fun a b ↦ a.components.reverse < b.components.reverse⟩
  let : Max PathNode := ⟨fun a b ↦ if a.components.reverse ≤ b.components.reverse then b else a⟩
  let : Min PathNode := ⟨fun a b ↦ if a.components.reverse ≤ b.components.reverse then a else b⟩
  let : Ord PathNode :=
    ⟨fun a b ↦ @Ord.compare (List String) List.instLinearOrder.toOrd
      a.components.reverse b.components.reverse⟩
  let : DecidableLE PathNode :=
    fun a b ↦ inferInstanceAs (Decidable (a.components.reverse ≤ b.components.reverse))
  let : DecidableLT PathNode :=
    fun a b ↦ inferInstanceAs (Decidable (a.components.reverse < b.components.reverse))
  Function.Injective.linearOrder (fun p : PathNode ↦ p.components.reverse)
    (fun _ _ h ↦ PathNode.ext (List.reverse_injective h)) .rfl .rfl
    (fun _ _ ↦ (apply_ite (fun p : PathNode ↦ p.components.reverse) _ _ _).trans (min_def _ _).symm)
    (fun _ _ ↦ (apply_ite (fun p : PathNode ↦ p.components.reverse) _ _ _).trans (max_def _ _).symm)
    (fun _ _ ↦ rfl)

theorem PathNode.lt_iff_lex (a b : PathNode) :
    a < b ↔ List.Lex (· < ·) a.components.reverse b.components.reverse := by
  change List.Lex (· < ·) a.components.reverse b.components.reverse ↔
    List.Lex (· < ·) a.components.reverse b.components.reverse
  exact Iff.rfl

private lemma pathNode_parentIter_eq_some_iff (k : ℕ) (m n : PathNode) :
    parentIter k n = some m ↔ ∃ pref : List String, pref.length = k ∧
      n.components = pref ++ m.components := by
  induction k generalizing n with
  | zero =>
    simp only [parentIter_zero, Option.some.injEq, List.length_eq_zero_iff, exists_eq_left,
      List.nil_append, PathNode.ext_iff, eq_comm]
  | succ k ih =>
    rcases n with ⟨cs⟩
    cases cs with
    | nil =>
      simp only [parentIter_succ_apply, ForestNamespace.parent, PathNode.parent_mk_nil,
        Option.bind_none, reduceCtorEq, false_iff, not_exists, not_and]
      intro pref hlen hnil
      have := congrArg List.length hnil
      simp [hlen] at this
      omega
    | cons s rest =>
      rw [parentIter_succ_apply, show ForestNamespace.parent (⟨s :: rest⟩ : PathNode) =
        some ⟨rest⟩ from rfl, Option.bind_some, ih]
      constructor
      · rintro ⟨pref, hlen, hrest⟩
        exact ⟨s :: pref, by simp [hlen], by simpa using hrest⟩
      · rintro ⟨pref, hlen, hcons⟩
        cases pref with
        | nil => simp at hlen
        | cons s' pref' =>
          simp only [List.cons_append, List.cons.injEq] at hcons
          exact ⟨pref', by simpa using hlen, by simpa using hcons.2⟩

theorem PathNode.isProperAncestor_iff (m n : PathNode) :
    IsProperAncestor m n ↔ m.components.reverse <+: n.components.reverse ∧ m ≠ n := by
  rw [Papers.arxiv_2302_09666.isProperAncestor_iff]
  constructor
  · rintro ⟨k, hk, hiter⟩
    rcases (pathNode_parentIter_eq_some_iff k m n).mp hiter with ⟨pref, hlen, hcs⟩
    have hne : m ≠ n := by
      intro h; subst h
      have hlen0 : pref.length = 0 := by simpa using congrArg List.length hcs
      omega
    refine ⟨⟨pref.reverse, ?_⟩, hne⟩
    rw [← List.reverse_append, ← hcs]
  · rintro ⟨⟨suf, hsuf⟩, hne⟩
    have hcs : n.components = suf.reverse ++ m.components := by
      have := congrArg List.reverse hsuf
      simpa using this.symm
    have hsuf_ne : suf ≠ [] := by
      rintro rfl; simp at hcs; exact hne (PathNode.ext hcs.symm)
    exact ⟨suf.length, List.length_pos_iff_ne_nil.mpr hsuf_ne,
      (pathNode_parentIter_eq_some_iff suf.length m n).mpr ⟨suf.reverse, by simp, hcs⟩⟩

/-! ### 3. Value Types, Node Values, and Filesystems -/

/-- The three filesystem value types: empty ($\E$), file ($\F$), and directory ($\D$). -/
inductive ValType : Type
  | empty | file | dir
  deriving DecidableEq, Repr

/-- Numerical encoding $\E \mapsto 0 < \F \mapsto 1 < \D \mapsto 2$ of value types. -/
@[expose] def ValType.toNat : ValType → ℕ
  | .empty => 0 | .file => 1 | .dir => 2

@[simp] theorem ValType.toNat_empty : ValType.empty.toNat = 0 := rfl
@[simp] theorem ValType.toNat_file : ValType.file.toNat = 1 := rfl
@[simp] theorem ValType.toNat_dir : ValType.dir.toNat = 2 := rfl

theorem ValType.toNat_injective : Function.Injective ValType.toNat := by
  intro a b h; cases a <;> cases b <;> simp at h <;> rfl

/-- Linear order $\E < \F < \D$ on `ValType`. -/
instance instLinearOrderValType : LinearOrder ValType :=
  let : LE ValType := ⟨fun a b ↦ a.toNat ≤ b.toNat⟩
  let : LT ValType := ⟨fun a b ↦ a.toNat < b.toNat⟩
  let : Max ValType := ⟨fun a b ↦ if a.toNat ≤ b.toNat then b else a⟩
  let : Min ValType := ⟨fun a b ↦ if a.toNat ≤ b.toNat then a else b⟩
  let : Ord ValType := ⟨fun a b ↦ compare a.toNat b.toNat⟩
  let : DecidableLE ValType := fun a b ↦ inferInstanceAs (Decidable (a.toNat ≤ b.toNat))
  let : DecidableLT ValType := fun a b ↦ inferInstanceAs (Decidable (a.toNat < b.toNat))
  Function.Injective.linearOrder ValType.toNat ValType.toNat_injective .rfl .rfl
    (fun _ _ ↦ (apply_ite ValType.toNat _ _ _).trans (min_def _ _).symm)
    (fun _ _ ↦ (apply_ite ValType.toNat _ _ _).trans (max_def _ _).symm)
    (fun _ _ ↦ rfl)

/-- Finite type instance for `ValType`. -/
instance instFintypeValType : Fintype ValType where
  elems := {.empty, .file, .dir}
  complete x := by cases x <;> simp

@[simp] theorem ValType.empty_lt_file : ValType.empty < ValType.file := by decide
@[simp] theorem ValType.file_lt_dir : ValType.file < ValType.dir := by decide
@[simp] theorem ValType.empty_lt_dir : ValType.empty < ValType.dir := by decide
@[simp] theorem ValType.empty_le (t : ValType) : ValType.empty ≤ t := by cases t <;> decide
@[simp] theorem ValType.le_dir (t : ValType) : t ≤ ValType.dir := by cases t <;> decide

/-- A value stored at a filesystem node, parameterized by the type `C` of file contents. -/
inductive NodeVal (C : Type*) : Type _
  | empty | file (c : C) | dir
  deriving DecidableEq, Repr

/-- The value type $\mathrm{type}(x) \in \{\E, \F, \D\}$ of a node value $x$. -/
@[expose] def NodeVal.tp {C : Type*} : NodeVal C → ValType
  | .empty => .empty | .file _ => .file | .dir => .dir

@[simp] theorem NodeVal.tp_empty {C : Type*} : (NodeVal.empty : NodeVal C).tp = .empty := rfl
@[simp] theorem NodeVal.tp_file {C : Type*} (c : C) : (NodeVal.file c).tp = .file := rfl
@[simp] theorem NodeVal.tp_dir {C : Type*} : (NodeVal.dir : NodeVal C).tp = .dir := rfl

@[simp]
theorem NodeVal.tp_eq_empty_iff {C : Type*} {v : NodeVal C} :
    v.tp = .empty ↔ v = .empty := by cases v <;> simp

@[simp]
theorem NodeVal.tp_eq_dir_iff {C : Type*} {v : NodeVal C} :
    v.tp = .dir ↔ v = .dir := by cases v <;> simp

theorem NodeVal.tp_eq_file_iff {C : Type*} {v : NodeVal C} :
    v.tp = .file ↔ ∃ c : C, v = .file c := by cases v <;> simp

theorem NodeVal.tp_lt_dir_iff {C : Type*} {v : NodeVal C} :
    v.tp < .dir ↔ v ≠ .dir := by cases v <;> simp

theorem NodeVal.empty_lt_tp_iff {C : Type*} {v : NodeVal C} :
    .empty < v.tp ↔ v ≠ .empty := by cases v <;> simp

section TreeProperty

variable {N C : Type*} [ForestNamespace N]

/-- A valuation `Φ : N → NodeVal C` has the tree property if non-empty nodes have `.dir` parents. -/
def HasTreeProperty (Φ : N → NodeVal C) : Prop :=
  ∀ ⦃p n : N⦄, ForestNamespace.parent n = some p → Φ n ≠ .empty → Φ p = .dir

theorem hasTreeProperty_iff {Φ : N → NodeVal C} :
    HasTreeProperty Φ ↔
      ∀ ⦃p n : N⦄, ForestNamespace.parent n = some p → Φ n ≠ .empty → Φ p = .dir := Iff.rfl

theorem hasTreeProperty_iff_isProperAncestor {Φ : N → NodeVal C} :
    HasTreeProperty Φ ↔ ∀ ⦃m n : N⦄, IsProperAncestor m n → Φ n ≠ .empty → Φ m = .dir := by
  constructor
  · intro hΦ m n ⟨i, hi, hiter⟩ hn
    induction i generalizing n with
    | zero => omega
    | succ i ih =>
      rw [parentIter_succ_apply] at hiter
      cases hp : ForestNamespace.parent n with
      | none => simp [hp] at hiter
      | some p =>
        rw [hp, Option.bind_some] at hiter; have hdir : Φ p = .dir := hΦ hp hn
        cases i with
        | zero => simp only [parentIter_zero, Option.some.injEq] at hiter; rwa [← hiter]
        | succ i => exact ih (Nat.zero_lt_succ i) hiter (by simp [hdir])
  · exact fun h _ _ hp hn ↦ h (isProperAncestor_of_parent_eq_some hp) hn

theorem hasTreeProperty_iff_descendant_empty {Φ : N → NodeVal C} :
    HasTreeProperty Φ ↔ ∀ ⦃m n : N⦄, IsProperAncestor m n → Φ m ≠ .dir → Φ n = .empty := by
  rw [hasTreeProperty_iff_isProperAncestor]
  exact ⟨fun h m n hmn hm ↦ by_contra fun hn ↦ hm (h hmn hn),
    fun h m n hmn hn ↦ by_contra fun hm ↦ hn (h hmn hm)⟩

/-- Along any ancestor chain under `HasTreeProperty`, value types are non-increasing. -/
theorem tp_le_tp_of_hasTreeProperty {Φ : N → NodeVal C}
    (hΦ : HasTreeProperty Φ) {m n : N} (hmn : IsAncestor m n) : (Φ n).tp ≤ (Φ m).tp := by
  rcases isAncestor_iff_isProperAncestor_or_eq.mp hmn with hmn | rfl
  · by_cases hn : Φ n = .empty
    · rw [hn, NodeVal.tp_empty]; exact ValType.empty_le _
    · rw [hasTreeProperty_iff_isProperAncestor.mp hΦ hmn hn, NodeVal.tp_dir]; exact ValType.le_dir _
  · exact le_rfl

/-- A node valuation is broken if it fails the tree property. -/
def IsBroken (Φ : N → NodeVal C) : Prop := ¬ HasTreeProperty Φ

theorem isBroken_iff {Φ : N → NodeVal C} : IsBroken Φ ↔ ¬ HasTreeProperty Φ := Iff.rfl

end TreeProperty

/-- A valid filesystem on `N` with content type `C` is a valuation satisfying `HasTreeProperty`. -/
@[ext]
structure Filesystem (N C : Type*) [ForestNamespace N] where
  /-- The value stored at each node of the filesystem. -/
  val : N → NodeVal C
  /-- Every non-empty node has a directory as its parent. -/
  tree_prop : HasTreeProperty val

section FilesystemLemmas

variable {N C : Type*} [ForestNamespace N]

/-- Coercion of a filesystem to its underlying node valuation function `N → NodeVal C`. -/
instance instCoeFunFilesystem : CoeFun (Filesystem N C) (fun _ ↦ N → NodeVal C) :=
  ⟨Filesystem.val⟩

@[simp]
theorem Filesystem.coe_mk (val : N → NodeVal C) (h : HasTreeProperty val) :
    ((⟨val, h⟩ : Filesystem N C) : N → NodeVal C) = val := rfl

/-- The empty filesystem storing `.empty` at every node. -/
@[expose] def Filesystem.emptyFs : Filesystem N C where
  val _ := .empty
  tree_prop := hasTreeProperty_iff.mpr fun _ _ _ h ↦ absurd rfl h

@[simp]
theorem Filesystem.emptyFs_apply (n : N) :
    (Filesystem.emptyFs : Filesystem N C) n = .empty := rfl

theorem Filesystem.parent_eq_dir_of_ne_empty (Φ : Filesystem N C) {p n : N}
    (hp : ForestNamespace.parent n = some p) (hn : Φ n ≠ .empty) : Φ p = .dir :=
  Φ.tree_prop hp hn

theorem Filesystem.ancestor_eq_dir_of_ne_empty (Φ : Filesystem N C) {m n : N}
    (hmn : IsProperAncestor m n) (hn : Φ n ≠ .empty) : Φ m = .dir :=
  hasTreeProperty_iff_isProperAncestor.mp Φ.tree_prop hmn hn

theorem Filesystem.descendant_eq_empty_of_ne_dir (Φ : Filesystem N C) {m n : N}
    (hmn : IsProperAncestor m n) (hm : Φ m ≠ .dir) : Φ n = .empty :=
  hasTreeProperty_iff_descendant_empty.mp Φ.tree_prop hmn hm

theorem Filesystem.tp_le_tp_of_isAncestor (Φ : Filesystem N C) {m n : N}
    (hmn : IsAncestor m n) : (Φ n).tp ≤ (Φ m).tp :=
  tp_le_tp_of_hasTreeProperty Φ.tree_prop hmn

end FilesystemLemmas

/-! ### 4. Filesystem Commands, Sequences, Equivalence, and Inverses -/

/-- A single-node command $\sigma = \langle n, x, y \rangle$ on `node` from `input` to `output`. -/
@[ext]
structure Cmd (N C : Type*) where
  /-- The node on which the command acts. -/
  node : N
  /-- The precondition value required at `node` prior to execution. -/
  input : NodeVal C
  /-- The new value stored at `node` after execution. -/
  output : NodeVal C
  deriving DecidableEq, Repr

/-- The directory removal command $\mathrm{rmdir}(n) = \langle n, \D, \E \rangle$. -/
@[expose] def rmdir {N C : Type*} (n : N) : Cmd N C := ⟨n, .dir, .empty⟩

@[simp] theorem rmdir_node {N C : Type*} (n : N) : (rmdir n : Cmd N C).node = n := rfl
@[simp] theorem rmdir_input {N C : Type*} (n : N) : (rmdir n : Cmd N C).input = .dir := rfl
@[simp] theorem rmdir_output {N C : Type*} (n : N) : (rmdir n : Cmd N C).output = .empty := rfl

/-- The directory creation command $\mathrm{mkdir}(n) = \langle n, \E, \D \rangle$. -/
@[expose] def mkdir {N C : Type*} (n : N) : Cmd N C := ⟨n, .empty, .dir⟩

@[simp] theorem mkdir_node {N C : Type*} (n : N) : (mkdir n : Cmd N C).node = n := rfl
@[simp] theorem mkdir_input {N C : Type*} (n : N) : (mkdir n : Cmd N C).input = .empty := rfl
@[simp] theorem mkdir_output {N C : Type*} (n : N) : (mkdir n : Cmd N C).output = .dir := rfl

/-- The file edit command $\mathrm{edit}(n, c_1, c_2)$ replacing $\file(c_1)$ by $\file(c_2)$. -/
@[expose] def edit {N C : Type*} (n : N) (c₁ c₂ : C) : Cmd N C := ⟨n, .file c₁, .file c₂⟩

@[simp] theorem edit_node {N C : Type*} (n : N) (c₁ c₂ : C) :
    (edit n c₁ c₂).node = n := rfl
@[simp] theorem edit_input {N C : Type*} (n : N) (c₁ c₂ : C) :
    (edit n c₁ c₂).input = .file c₁ := rfl
@[simp] theorem edit_output {N C : Type*} (n : N) (c₁ c₂ : C) :
    (edit n c₁ c₂).output = .file c₂ := rfl

/-- The inverse of a command $\sigma = \langle n, x, y \rangle$ is $\langle n, y, x \rangle$. -/
@[expose] def Cmd.inv {N C : Type*} (σ : Cmd N C) : Cmd N C := ⟨σ.node, σ.output, σ.input⟩

@[simp] theorem Cmd.inv_node {N C : Type*} (σ : Cmd N C) : σ.inv.node = σ.node := rfl
@[simp] theorem Cmd.inv_input {N C : Type*} (σ : Cmd N C) : σ.inv.input = σ.output := rfl
@[simp] theorem Cmd.inv_output {N C : Type*} (σ : Cmd N C) : σ.inv.output = σ.input := rfl
@[simp] theorem Cmd.inv_inv {N C : Type*} (σ : Cmd N C) : σ.inv.inv = σ := rfl

theorem Cmd.inv_injective {N C : Type*} : Function.Injective (Cmd.inv : Cmd N C → Cmd N C) :=
  fun σ τ h ↦ by simpa using congrArg Cmd.inv h

/-- The inverse of a command sequence $\alpha$ reverses the sequence and inverts each command. -/
@[expose] def seqInv {N C : Type*} (α : List (Cmd N C)) : List (Cmd N C) :=
  (α.map Cmd.inv).reverse

@[simp] theorem seqInv_nil {N C : Type*} : seqInv ([] : List (Cmd N C)) = [] := rfl
@[simp] theorem seqInv_cons {N C : Type*} (σ : Cmd N C) (α : List (Cmd N C)) :
    seqInv (σ :: α) = seqInv α ++ [σ.inv] := by simp [seqInv]
@[simp] theorem seqInv_singleton {N C : Type*} (σ : Cmd N C) : seqInv [σ] = [σ.inv] := rfl
@[simp] theorem seqInv_append {N C : Type*} (α β : List (Cmd N C)) :
    seqInv (α ++ β) = seqInv β ++ seqInv α := by simp [seqInv]
@[simp] theorem seqInv_seqInv {N C : Type*} (α : List (Cmd N C)) : seqInv (seqInv α) = α := by
  induction α with | nil => rfl | cons _ _ ih => simp [ih]

section CommandExecution

variable {N C : Type*} [ForestNamespace N]

/-- A command `σ` is applicable to `Φ` if `Φ σ.node = σ.input` and updating preserves trees. -/
def Cmd.Applicable (σ : Cmd N C) (Φ : Filesystem N C) : Prop :=
  Φ σ.node = σ.input ∧
    (σ.output ≠ .empty → ∀ p, ForestNamespace.parent σ.node = some p → Φ p = .dir) ∧
    (σ.output ≠ .dir → ∀ c, ForestNamespace.parent c = some σ.node → Φ c = .empty)

theorem Cmd.applicable_iff (σ : Cmd N C) (Φ : Filesystem N C) : σ.Applicable Φ ↔
      Φ σ.node = σ.input ∧
        (σ.output ≠ .empty → ∀ p, ForestNamespace.parent σ.node = some p → Φ p = .dir) ∧
        (σ.output ≠ .dir → ∀ c, ForestNamespace.parent c = some σ.node → Φ c = .empty) :=
  Iff.rfl

theorem Cmd.applicable_def [DecidableEq N] (σ : Cmd N C) (Φ : Filesystem N C) :
    σ.Applicable Φ ↔
      Φ σ.node = σ.input ∧ HasTreeProperty (Function.update Φ.val σ.node σ.output) := by
  rw [Cmd.applicable_iff]; refine and_congr_right fun _ ↦ ⟨?_, fun htree ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hpar, hchild⟩ p n hpn hn
    by_cases hn_eq : n = σ.node
    · subst hn_eq; have hp_ne : p ≠ σ.node := fun h ↦ parent_ne_self σ.node (h ▸ hpn)
      rw [Function.update_self] at hn; rw [Function.update_of_ne hp_ne]; exact hpar hn p hpn
    · rw [Function.update_of_ne hn_eq] at hn
      by_cases hp_eq : p = σ.node
      · subst hp_eq; rw [Function.update_self]; by_contra hout; exact hn (hchild hout n hpn)
      · rw [Function.update_of_ne hp_eq]; exact Φ.tree_prop hpn hn
  · intro hout p hp
    have hpne : p ≠ σ.node := fun h ↦ parent_ne_self σ.node (h ▸ hp)
    simpa [Function.update_of_ne hpne] using htree hp (by simpa [Function.update_self] using hout)
  · intro hout c hc
    have hcne : c ≠ σ.node := fun h ↦ parent_ne_self σ.node (h ▸ hc)
    by_contra hne; have hdir := htree hc (by simpa [Function.update_of_ne hcne] using hne)
    rw [Function.update_self] at hdir; exact hout hdir

theorem Cmd.applicable_iff_ancestors_descendants (σ : Cmd N C) (Φ : Filesystem N C) :
    σ.Applicable Φ ↔ Φ σ.node = σ.input ∧
        (σ.output ≠ .empty → ∀ m, IsProperAncestor m σ.node → Φ m = .dir) ∧
        (σ.output ≠ .dir → ∀ m, IsProperAncestor σ.node m → Φ m = .empty) := by
  rw [Cmd.applicable_iff]; refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h hout m hm ↦ ?_,
      fun h hout p hp ↦ h hout p (isProperAncestor_of_parent_eq_some hp)⟩
    rcases isProperAncestor_iff_parent_or_exists.mp hm with hp | ⟨p, hp, hmp⟩
    · exact h hout m hp
    · exact Φ.ancestor_eq_dir_of_ne_empty hmp (by simp [h hout p hp])
  · refine ⟨fun h hout m hm ↦ ?_,
      fun h hout c hc ↦ h hout c (isProperAncestor_of_parent_eq_some hc)⟩
    rcases isProperAncestor_iff_exists_child.mp hm with ⟨c, hc, hcm⟩
    have hc_emp : Φ c = .empty := h hout c hc
    rcases isAncestor_iff_isProperAncestor_or_eq.mp hcm with hcm | rfl
    exacts [Φ.descendant_eq_empty_of_ne_dir hcm (by simp [hc_emp]), hc_emp]

/-- A command `σ` breaks a filesystem `Φ` if `σ` is not applicable to `Φ`. -/
def Cmd.Breaks (σ : Cmd N C) (Φ : Filesystem N C) : Prop := ¬ σ.Applicable Φ

theorem Cmd.breaks_iff (σ : Cmd N C) (Φ : Filesystem N C) :
    σ.Breaks Φ ↔ ¬ σ.Applicable Φ := Iff.rfl

/-- Apply an applicable command `σ` to a filesystem `Φ`. -/
def Cmd.apply [DecidableEq N] (σ : Cmd N C) (Φ : Filesystem N C) (h : σ.Applicable Φ) :
    Filesystem N C where
  val := Function.update Φ.val σ.node σ.output
  tree_prop := ((Cmd.applicable_def σ Φ).mp h).2

@[simp]
theorem Cmd.apply_node [DecidableEq N] (σ : Cmd N C) (Φ : Filesystem N C) (h : σ.Applicable Φ) :
    (σ.apply Φ h) σ.node = σ.output := by simp [Cmd.apply]

@[simp]
theorem Cmd.apply_ne [DecidableEq N] (σ : Cmd N C) (Φ : Filesystem N C) (h : σ.Applicable Φ)
    {n : N} (hne : n ≠ σ.node) : (σ.apply Φ h) n = Φ n := by simp [Cmd.apply, hne]

/-- Execute a single command `σ` on `Φ`, returning `none` if `σ` breaks `Φ`. -/
noncomputable def execCmd (σ : Cmd N C) (Φ : Filesystem N C) : Option (Filesystem N C) :=
  @dite _ (σ.Applicable Φ) (Classical.propDecidable _)
    (fun h ↦ some (@Cmd.apply N C _ (Classical.decEq N) σ Φ h)) (fun _ ↦ none)

theorem execCmd_eq_some_iff [DecidableEq N] {σ : Cmd N C} {Φ Ψ : Filesystem N C} :
    execCmd σ Φ = some Ψ ↔ ∃ h : σ.Applicable Φ, Ψ = σ.apply Φ h := by
  unfold execCmd
  have hsub : ∀ h : σ.Applicable Φ,
      @Cmd.apply N C _ (Classical.decEq N) σ Φ h = σ.apply Φ h := fun h ↦ by
    ext n; by_cases hn : n = σ.node <;> simp [Cmd.apply, hn]
  split_ifs with h <;> simp [h, hsub, eq_comm]

theorem execCmd_eq_none_iff {σ : Cmd N C} {Φ : Filesystem N C} :
    execCmd σ Φ = none ↔ ¬ σ.Applicable Φ := by
  unfold execCmd; split_ifs with h <;> simp [h]

@[simp]
theorem isSome_execCmd_iff {σ : Cmd N C} {Φ : Filesystem N C} :
    (execCmd σ Φ).isSome ↔ σ.Applicable Φ := by
  unfold execCmd; split_ifs with h <;> simp [h]

/-- Execute a sequence of commands from left to right on a filesystem `Φ`. -/
@[expose] noncomputable def execSeq : List (Cmd N C) → Filesystem N C → Option (Filesystem N C)
  | [], Φ => some Φ
  | σ :: α, Φ => (execCmd σ Φ).bind fun Ψ ↦ execSeq α Ψ

@[simp]
theorem execSeq_nil (Φ : Filesystem N C) : execSeq ([] : List (Cmd N C)) Φ = some Φ := rfl

@[simp]
theorem execSeq_cons (σ : Cmd N C) (α : List (Cmd N C)) (Φ : Filesystem N C) :
    execSeq (σ :: α) Φ = (execCmd σ Φ).bind fun Ψ ↦ execSeq α Ψ := rfl

theorem execSeq_singleton (σ : Cmd N C) (Φ : Filesystem N C) :
    execSeq [σ] Φ = execCmd σ Φ := by simp

theorem execSeq_pair (σ τ : Cmd N C) (Φ : Filesystem N C) :
    execSeq [σ, τ] Φ = (execCmd σ Φ).bind (execCmd τ) := by
  rw [execSeq_cons]; cases execCmd σ Φ <;> simp

@[simp]
theorem execSeq_append (α β : List (Cmd N C)) (Φ : Filesystem N C) :
    execSeq (α ++ β) Φ = (execSeq α Φ).bind (execSeq β) := by
  induction α generalizing Φ with
  | nil => rfl
  | cons σ α ih =>
    simp only [List.cons_append, execSeq_cons]
    cases execCmd σ Φ with | none => rfl | some Ψ => exact ih Ψ

/-- A command sequence `α` is applicable to `Φ` (does not break `Φ`) if `execSeq α Φ` succeeds. -/
def SeqApplicable (α : List (Cmd N C)) (Φ : Filesystem N C) : Prop :=
  (execSeq α Φ).isSome = true

theorem seqApplicable_iff (α : List (Cmd N C)) (Φ : Filesystem N C) :
    SeqApplicable α Φ ↔ (execSeq α Φ).isSome = true := Iff.rfl

@[simp]
theorem seqApplicable_nil (Φ : Filesystem N C) :
    SeqApplicable ([] : List (Cmd N C)) Φ := by simp [SeqApplicable]

@[simp]
theorem seqApplicable_singleton (σ : Cmd N C) (Φ : Filesystem N C) :
    SeqApplicable [σ] Φ ↔ σ.Applicable Φ := by
  rw [SeqApplicable, execSeq_singleton, isSome_execCmd_iff]

theorem seqApplicable_cons [DecidableEq N] (σ : Cmd N C) (α : List (Cmd N C))
    (Φ : Filesystem N C) :
    SeqApplicable (σ :: α) Φ ↔ ∃ h : σ.Applicable Φ, SeqApplicable α (σ.apply Φ h) := by
  rw [SeqApplicable, execSeq_cons]
  cases h : execCmd σ Φ with
  | none => simp [execCmd_eq_none_iff.mp h]
  | some Ψ => rcases execCmd_eq_some_iff.mp h with ⟨hσ, rfl⟩; simp [SeqApplicable, hσ]

theorem seqApplicable_pair [DecidableEq N] (σ τ : Cmd N C) (Φ : Filesystem N C) :
    SeqApplicable [σ, τ] Φ ↔ ∃ h : σ.Applicable Φ, τ.Applicable (σ.apply Φ h) := by
  rw [seqApplicable_cons]; simp only [seqApplicable_singleton]

theorem seqApplicable_append (α β : List (Cmd N C)) (Φ : Filesystem N C) :
    SeqApplicable (α ++ β) Φ ↔ ∃ Ψ, execSeq α Φ = some Ψ ∧ SeqApplicable β Ψ := by
  rw [SeqApplicable, execSeq_append]; cases execSeq α Φ <;> simp [SeqApplicable]

/-- A command sequence `α` is non-breaking if it is applicable to at least one filesystem. -/
def IsNonBreaking (α : List (Cmd N C)) : Prop := ∃ Φ : Filesystem N C, SeqApplicable α Φ

theorem isNonBreaking_iff {α : List (Cmd N C)} :
    IsNonBreaking α ↔ ∃ Φ : Filesystem N C, SeqApplicable α Φ := Iff.rfl

/-- A command sequence `α` is breaking if it breaks every filesystem. -/
def IsBreaking (α : List (Cmd N C)) : Prop := ¬ IsNonBreaking α

theorem isBreaking_iff {α : List (Cmd N C)} : IsBreaking α ↔ ¬ IsNonBreaking α := Iff.rfl

/-- Command sequences are semantically equivalent ($\alpha \equiv \beta$) if equal on all `Φ`. -/
def SemEquiv (α β : List (Cmd N C)) : Prop := ∀ Φ : Filesystem N C, execSeq α Φ = execSeq β Φ

theorem semEquiv_iff {α β : List (Cmd N C)} :
    SemEquiv α β ↔ ∀ Φ : Filesystem N C, execSeq α Φ = execSeq β Φ := Iff.rfl

/-- Sequence `β` semantically extends `α` ($\alpha \sqsubseteq \beta$) if equal where `α` works. -/
def SemLe (α β : List (Cmd N C)) : Prop :=
  ∀ Φ : Filesystem N C, SeqApplicable α Φ → execSeq α Φ = execSeq β Φ

theorem semLe_iff {α β : List (Cmd N C)} :
    SemLe α β ↔ ∀ Φ : Filesystem N C, SeqApplicable α Φ → execSeq α Φ = execSeq β Φ := Iff.rfl

@[simp] theorem semEquiv_refl (α : List (Cmd N C)) : SemEquiv α α := fun _ ↦ rfl
theorem semEquiv_symm {α β : List (Cmd N C)} (h : SemEquiv α β) : SemEquiv β α :=
  fun Φ ↦ (h Φ).symm
theorem semEquiv_trans {α β γ : List (Cmd N C)} (h₁ : SemEquiv α β) (h₂ : SemEquiv β γ) :
    SemEquiv α γ := fun Φ ↦ (h₁ Φ).trans (h₂ Φ)

@[simp] theorem semLe_refl (α : List (Cmd N C)) : SemLe α α := fun _ _ ↦ rfl
theorem semLe_of_semEquiv {α β : List (Cmd N C)} (h : SemEquiv α β) : SemLe α β :=
  fun Φ _ ↦ h Φ
theorem semLe_trans {α β γ : List (Cmd N C)} (h₁ : SemLe α β) (h₂ : SemLe β γ) : SemLe α γ := by
  intro Φ hΦ; have hαβ := h₁ Φ hΦ
  exact hαβ.trans (h₂ Φ (by simpa [SeqApplicable, ← hαβ] using hΦ))

/-- Creating a file at `n` and replacing it with a directory is equivalent to creating `.dir`. -/
theorem semEquiv_create_file_then_dir (n : N) (c : C) :
    SemEquiv [⟨n, .empty, .file c⟩, ⟨n, .file c, .dir⟩] [⟨n, .empty, .dir⟩] := by
  classical
  intro Φ; let σ₁ : Cmd N C := ⟨n, .empty, .file c⟩
  let σ₂ : Cmd N C := ⟨n, .file c, .dir⟩; let τ : Cmd N C := ⟨n, .empty, .dir⟩
  rw [execSeq_pair, execSeq_singleton]
  by_cases hτ : τ.Applicable Φ
  · have hτ' := (Cmd.applicable_iff τ Φ).mp hτ
    have hσ₁ : σ₁.Applicable Φ := (Cmd.applicable_iff σ₁ Φ).mpr ⟨hτ'.1,
      fun _ p hp ↦ hτ'.2.1 (by simp [τ]) p hp, fun _ ch hch ↦
        Φ.descendant_eq_empty_of_ne_dir (isProperAncestor_of_parent_eq_some hch)
          (by rw [hτ'.1]; simp [τ])⟩
    have hσ₂ : σ₂.Applicable (σ₁.apply Φ hσ₁) := (Cmd.applicable_iff σ₂ _).mpr
      ⟨Cmd.apply_node σ₁ Φ hσ₁, fun _ p hp ↦ by
        rw [Cmd.apply_ne σ₁ Φ hσ₁ (by rintro rfl; exact parent_ne_self p hp)]
        exact hτ'.2.1 (by simp [τ]) p hp, fun h ↦ absurd rfl h⟩
    rw [execCmd_eq_some_iff.mpr ⟨hσ₁, rfl⟩, Option.bind_some, execCmd_eq_some_iff.mpr ⟨hσ₂, rfl⟩,
      execCmd_eq_some_iff.mpr ⟨hτ, rfl⟩]
    exact congrArg some (Filesystem.ext (Function.update_idem ..))
  · have hσ₁ : ¬ σ₁.Applicable Φ := fun h₁ ↦ hτ <| by
      rcases (Cmd.applicable_iff σ₁ Φ).mp h₁ with ⟨hin, hpar, _⟩
      exact (Cmd.applicable_iff τ Φ).mpr ⟨hin, fun _ p hp ↦ hpar (by simp [σ₁]) p hp,
        fun h ↦ absurd rfl h⟩
    rw [execCmd_eq_none_iff.mpr hσ₁, Option.bind_none, execCmd_eq_none_iff.mpr hτ]

/-- Creating and deleting a file at `n` is semantically extended by $\langle n, \E, \E \rangle$. -/
theorem semLe_create_file_then_delete (n : N) (c : C) :
    SemLe [⟨n, .empty, .file c⟩, ⟨n, .file c, .empty⟩] [⟨n, .empty, .empty⟩] := by
  classical
  intro Φ hΦ; let σ₁ : Cmd N C := ⟨n, .empty, .file c⟩
  let σ₂ : Cmd N C := ⟨n, .file c, .empty⟩; let τ : Cmd N C := ⟨n, .empty, .empty⟩
  rcases (seqApplicable_pair σ₁ σ₂ Φ).mp hΦ with ⟨hσ₁, hσ₂⟩
  have hupd : Function.update (Function.update Φ.val n (.file c)) n .empty =
      Function.update Φ.val n .empty := Function.update_idem ..
  have hτ : τ.Applicable Φ := (Cmd.applicable_def τ Φ).mpr ⟨hσ₁.1, by
    have h₂ := ((Cmd.applicable_def σ₂ _).mp hσ₂).2
    dsimp [σ₁, σ₂, Cmd.apply] at h₂; rwa [hupd] at h₂⟩
  rw [execSeq_pair, execSeq_singleton, execCmd_eq_some_iff.mpr ⟨hσ₁, rfl⟩, Option.bind_some,
    execCmd_eq_some_iff.mpr ⟨hσ₂, rfl⟩, execCmd_eq_some_iff.mpr ⟨hτ, rfl⟩]
  exact congrArg some (Filesystem.ext hupd)

/-- When `n` has a parent `p`, creating and deleting a file at `n` is not equivalent to null. -/
theorem not_semEquiv_create_file_then_delete
    {n p : N} (hp : ForestNamespace.parent n = some p) (c : C) :
    ¬ SemEquiv [⟨n, .empty, .file c⟩, ⟨n, .file c, .empty⟩] [⟨n, .empty, .empty⟩] := by
  classical
  let val : N → NodeVal C := fun m ↦
    if IsProperAncestor m p then .dir else if m = p then .file c else .empty
  have htree : HasTreeProperty val := fun q m hqm hm ↦ by
    have hanc : IsAncestor m p := by
      dsimp [val] at hm; split_ifs at hm with h₁ h₂
      · exact (isProperAncestor_iff_isAncestor_and_ne.mp h₁).1
      · exact h₂ ▸ isAncestor_refl m
      · exact absurd rfl hm
    simp [val, isProperAncestor_of_isProperAncestor_of_isAncestor
      (isProperAncestor_of_parent_eq_some hqm) hanc]
  let Φ : Filesystem N C := ⟨val, htree⟩
  have hpn : IsProperAncestor p n := isProperAncestor_of_parent_eq_some hp
  have hne : n ≠ p := fun h ↦ isProperAncestor_irrefl p (h ▸ hpn)
  have hΦn : Φ n = .empty := by simp [Φ, val, isProperAncestor_asymm hpn, hne]
  have hΦp : Φ p = .file c := by simp [Φ, val, isProperAncestor_irrefl p]
  let σ₁ : Cmd N C := ⟨n, .empty, .file c⟩; let τ : Cmd N C := ⟨n, .empty, .empty⟩
  have hτ : τ.Applicable Φ := (Cmd.applicable_def τ Φ).mpr (by
    refine ⟨hΦn, ?_⟩
    have hupd : Function.update Φ.val n .empty = Φ.val :=
      Function.update_eq_self_iff.mpr hΦn.symm
    simpa [τ, hupd] using Φ.tree_prop)
  have hσ₁ : ¬ σ₁.Applicable Φ := fun h ↦ by
    have hdir := (Cmd.applicable_iff σ₁ Φ).mp h |>.2.1 (by simp [σ₁]) p hp; simp [hΦp] at hdir
  intro heq; have hΦeq := heq Φ
  rw [execSeq_pair, execSeq_singleton, execCmd_eq_none_iff.mpr hσ₁, Option.bind_none,
    execCmd_eq_some_iff.mpr ⟨hτ, rfl⟩] at hΦeq
  nomatch hΦeq

/-- If executing `σ` on `Φ` yields `Ψ`, then executing `σ.inv` on `Ψ` rolls back to `Φ`. -/
theorem execCmd_inv_of_execCmd_eq_some {σ : Cmd N C} {Φ Ψ : Filesystem N C}
    (h : execCmd σ Φ = some Ψ) : execCmd σ.inv Ψ = some Φ := by
  classical
  rcases execCmd_eq_some_iff.mp h with ⟨hσ, rfl⟩
  have hupd : Function.update (Function.update Φ.val σ.node σ.output) σ.node σ.input = Φ.val := by
    rw [Function.update_idem, Function.update_eq_self_iff.mpr hσ.1.symm]
  exact execCmd_eq_some_iff.mpr
    ⟨(Cmd.applicable_def σ.inv (σ.apply Φ hσ)).mpr
      ⟨by simp [Cmd.inv], by simpa [Cmd.inv, Cmd.apply, hupd] using Φ.tree_prop⟩,
      Filesystem.ext hupd.symm⟩

/-- If executing sequence `α` on `Φ` yields `Ψ`, then executing `seqInv α` on `Ψ` restores `Φ`. -/
theorem execSeq_seqInv_of_execSeq_eq_some {α : List (Cmd N C)} {Φ Ψ : Filesystem N C}
    (h : execSeq α Φ = some Ψ) : execSeq (seqInv α) Ψ = some Φ := by
  induction α generalizing Φ Ψ with
  | nil => simp only [execSeq_nil, Option.some.injEq] at h; subst h; rfl
  | cons σ α ih =>
    rcases Option.bind_eq_some_iff.mp h with ⟨Θ, hσ, hα⟩
    simp only [seqInv_cons, execSeq_append, ih hα, Option.bind_some, execSeq_singleton,
      execCmd_inv_of_execCmd_eq_some hσ]

/-- Rollback identity: if `α` is applicable to `Φ`, then `execSeq (α ++ seqInv α) Φ = some Φ`. -/
theorem execSeq_append_seqInv_of_seqApplicable {α : List (Cmd N C)} {Φ : Filesystem N C}
    (h : SeqApplicable α Φ) : execSeq (α ++ seqInv α) Φ = some Φ := by
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp h
  rw [execSeq_append, hΨ, Option.bind_some, execSeq_seqInv_of_execSeq_eq_some hΨ]

/-- A command sequence is non-breaking if and only if its inverse sequence is non-breaking. -/
theorem isNonBreaking_seqInv_iff {α : List (Cmd N C)} :
    IsNonBreaking (seqInv α) ↔ IsNonBreaking α := by
  refine ⟨fun ⟨Φ, hΦ⟩ ↦ ?_, fun ⟨Φ, hΦ⟩ ↦ ?_⟩
  · obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp hΦ
    have hinv := execSeq_seqInv_of_execSeq_eq_some hΨ
    rw [seqInv_seqInv] at hinv; exact ⟨Ψ, by simp [SeqApplicable, hinv]⟩
  · obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp hΦ
    exact ⟨Ψ, by simp [SeqApplicable, execSeq_seqInv_of_execSeq_eq_some hΨ]⟩

end CommandExecution

/-! ### 5. Command Types, Execution Order, Canonical Sets, Refluence, Conflicts, and Mergers -/

/-- A command is a null command if its input and output values are identical. -/
def Cmd.IsNull {N C : Type*} (σ : Cmd N C) : Prop := σ.input = σ.output

theorem Cmd.isNull_iff {N C : Type*} (σ : Cmd N C) : σ.IsNull ↔ σ.input = σ.output := Iff.rfl

/-- A command is structural if it changes the value type (`σ.input.tp ≠ σ.output.tp`). -/
def Cmd.IsStructural {N C : Type*} (σ : Cmd N C) : Prop := σ.input.tp ≠ σ.output.tp

theorem Cmd.isStructural_iff {N C : Type*} (σ : Cmd N C) :
    σ.IsStructural ↔ σ.input.tp ≠ σ.output.tp := Iff.rfl

/-- A command is a constructor if it strictly increases the value type. -/
def Cmd.IsConstructor {N C : Type*} (σ : Cmd N C) : Prop := σ.input.tp < σ.output.tp

theorem Cmd.isConstructor_iff {N C : Type*} (σ : Cmd N C) :
    σ.IsConstructor ↔ σ.input.tp < σ.output.tp := Iff.rfl

/-- A command is a destructor if it strictly decreases the value type. -/
def Cmd.IsDestructor {N C : Type*} (σ : Cmd N C) : Prop := σ.output.tp < σ.input.tp

theorem Cmd.isDestructor_iff {N C : Type*} (σ : Cmd N C) :
    σ.IsDestructor ↔ σ.output.tp < σ.input.tp := Iff.rfl

/-- A command is an edit if it is non-null and its input and output both have type `.file`. -/
def Cmd.IsEdit {N C : Type*} (σ : Cmd N C) : Prop :=
  ¬ σ.IsNull ∧ σ.input.tp = .file ∧ σ.output.tp = .file

theorem Cmd.isEdit_iff {N C : Type*} (σ : Cmd N C) :
    σ.IsEdit ↔ ¬ σ.IsNull ∧ σ.input.tp = .file ∧ σ.output.tp = .file := Iff.rfl

@[simp] theorem Cmd.isNull_inv_iff {N C : Type*} (σ : Cmd N C) : σ.inv.IsNull ↔ σ.IsNull :=
  eq_comm
@[simp] theorem Cmd.isConstructor_inv_iff_isDestructor {N C : Type*} (σ : Cmd N C) :
    σ.inv.IsConstructor ↔ σ.IsDestructor := Iff.rfl
@[simp] theorem Cmd.isDestructor_inv_iff_isConstructor {N C : Type*} (σ : Cmd N C) :
    σ.inv.IsDestructor ↔ σ.IsConstructor := Iff.rfl

theorem Cmd.not_isConstructor_and_isDestructor {N C : Type*} (σ : Cmd N C) :
    ¬ (σ.IsConstructor ∧ σ.IsDestructor) := fun ⟨h₁, h₂⟩ ↦ lt_asymm h₁ h₂

theorem Cmd.not_isNull_of_isConstructor {N C : Type*} {σ : Cmd N C} (h : σ.IsConstructor) :
    ¬ σ.IsNull := by
  intro hnull; rw [Cmd.IsConstructor, hnull] at h; exact lt_irrefl _ h

theorem Cmd.not_isNull_of_isDestructor {N C : Type*} {σ : Cmd N C} (h : σ.IsDestructor) :
    ¬ σ.IsNull := by
  intro hnull; rw [Cmd.IsDestructor, hnull] at h; exact lt_irrefl _ h

/-- Every non-null command is a constructor, a destructor, or an edit. -/
theorem Cmd.isConstructor_or_isDestructor_or_isEdit_of_not_isNull {N C : Type*}
    {σ : Cmd N C} (h : ¬ σ.IsNull) : σ.IsConstructor ∨ σ.IsDestructor ∨ σ.IsEdit := by
  rcases lt_trichotomy σ.input.tp σ.output.tp with hlt | heq | hgt
  · exact Or.inl hlt
  · cases htp : σ.input.tp with
    | empty =>
      have h₂ := heq.symm.trans htp
      exact absurd ((NodeVal.tp_eq_empty_iff.mp htp).trans (NodeVal.tp_eq_empty_iff.mp h₂).symm) h
    | file => exact Or.inr (Or.inr ⟨h, htp, heq.symm.trans htp⟩)
    | dir =>
      have h₂ := heq.symm.trans htp
      exact absurd ((NodeVal.tp_eq_dir_iff.mp htp).trans (NodeVal.tp_eq_dir_iff.mp h₂).symm) h
  · exact Or.inr (Or.inl hgt)

section ExecOrderAndCanonical

variable {N C : Type*} [ForestNamespace N]

/-- Destructor pair: $\sigma$ deletes a child node before $\tau$ downgrades its parent directory. -/
def IsDestructorPair (σ τ : Cmd N C) : Prop :=
  ForestNamespace.parent σ.node = some τ.node ∧
    σ.input ≠ .empty ∧ σ.output = .empty ∧ τ.input = .dir ∧ τ.output ≠ .dir

theorem isDestructorPair_iff {σ τ : Cmd N C} :
    IsDestructorPair σ τ ↔
      ForestNamespace.parent σ.node = some τ.node ∧
        σ.input ≠ .empty ∧ σ.output = .empty ∧ τ.input = .dir ∧ τ.output ≠ .dir := Iff.rfl

/-- Constructor pair: $\sigma$ creates a parent directory before $\tau$ populates a child node. -/
def IsConstructorPair (σ τ : Cmd N C) : Prop :=
  ForestNamespace.parent τ.node = some σ.node ∧
    σ.input ≠ .dir ∧ σ.output = .dir ∧ τ.input = .empty ∧ τ.output ≠ .empty

theorem isConstructorPair_iff {σ τ : Cmd N C} :
    IsConstructorPair σ τ ↔
      ForestNamespace.parent τ.node = some σ.node ∧
        σ.input ≠ .dir ∧ σ.output = .dir ∧ τ.input = .empty ∧ τ.output ≠ .empty := Iff.rfl

/-- The execution order relation $\sigma \orel \tau$ between parent-child commands. -/
def ExecOrder (σ τ : Cmd N C) : Prop := IsDestructorPair σ τ ∨ IsConstructorPair σ τ

theorem execOrder_iff {σ τ : Cmd N C} :
    ExecOrder σ τ ↔ IsDestructorPair σ τ ∨ IsConstructorPair σ τ := Iff.rfl

theorem isDestructor_and_isDestructor_of_isDestructorPair {σ τ : Cmd N C}
    (h : IsDestructorPair σ τ) : σ.IsDestructor ∧ τ.IsDestructor := by
  rcases h with ⟨_, hσi, hσo, hτi, hτo⟩
  exact ⟨by rwa [Cmd.IsDestructor, hσo, NodeVal.tp_empty, NodeVal.empty_lt_tp_iff],
    by rwa [Cmd.IsDestructor, hτi, NodeVal.tp_dir, NodeVal.tp_lt_dir_iff]⟩

theorem isConstructor_and_isConstructor_of_isConstructorPair {σ τ : Cmd N C}
    (h : IsConstructorPair σ τ) : σ.IsConstructor ∧ τ.IsConstructor := by
  rcases h with ⟨_, hσi, hσo, hτi, hτo⟩
  exact ⟨by rwa [Cmd.IsConstructor, hσo, NodeVal.tp_dir, NodeVal.tp_lt_dir_iff],
    by rwa [Cmd.IsConstructor, hτi, NodeVal.tp_empty, NodeVal.empty_lt_tp_iff]⟩

/-- Inversion reverses the execution order: $\sigma^{-1} \orel \tau^{-1} \iff \tau \orel \sigma$. -/
@[simp]
theorem execOrder_inv_iff {σ τ : Cmd N C} : ExecOrder σ.inv τ.inv ↔ ExecOrder τ σ := by
  dsimp [ExecOrder, IsDestructorPair, IsConstructorPair, Cmd.inv]; tauto

theorem execOrder_irrefl (σ : Cmd N C) : ¬ ExecOrder σ σ := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact parent_ne_self σ.node h

theorem execOrder_asymm {σ τ : Cmd N C} (h : ExecOrder σ τ) : ¬ ExecOrder τ σ := by
  intro h'; rcases h with h₁ | h₁ <;> rcases h' with h₂ | h₂
  · exact isProperAncestor_asymm (isProperAncestor_of_parent_eq_some h₁.1)
      (isProperAncestor_of_parent_eq_some h₂.1)
  · exact lt_asymm (isConstructor_and_isConstructor_of_isConstructorPair h₂).2
      (isDestructor_and_isDestructor_of_isDestructorPair h₁).1
  · exact lt_asymm (isConstructor_and_isConstructor_of_isConstructorPair h₁).1
      (isDestructor_and_isDestructor_of_isDestructorPair h₂).2
  · exact isProperAncestor_asymm (isProperAncestor_of_parent_eq_some h₁.1)
      (isProperAncestor_of_parent_eq_some h₂.1)

/-- A directed $\orel$-path in a finite command set `A` from `σ` to `τ`. -/
def ExecPath (A : Finset (Cmd N C)) (σ τ : Cmd N C) : Prop :=
  Relation.TransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ ExecOrder a b) σ τ

theorem execPath_iff {A : Finset (Cmd N C)} {σ τ : Cmd N C} :
    ExecPath A σ τ ↔ Relation.TransGen (fun a b ↦ a ∈ A ∧ b ∈ A ∧ ExecOrder a b) σ τ :=
  Iff.rfl

/-- An $\orel$-chain in a finite command set `A` connecting `σ` and `τ` in either direction. -/
def ExecChain (A : Finset (Cmd N C)) (σ τ : Cmd N C) : Prop :=
  ExecPath A σ τ ∨ ExecPath A τ σ

theorem execChain_iff {A : Finset (Cmd N C)} {σ τ : Cmd N C} :
    ExecChain A σ τ ↔ ExecPath A σ τ ∨ ExecPath A τ σ := Iff.rfl

theorem execChain_symm {A : Finset (Cmd N C)} {σ τ : Cmd N C} :
    ExecChain A σ τ ↔ ExecChain A τ σ := Or.comm

/-- A command sequence `α` honors $\orel$ if $\alpha[i] \orel \alpha[j]$ implies $i < j$. -/
def HonorsExecOrder (α : List (Cmd N C)) : Prop :=
  ∀ ⦃i j : ℕ⦄ (hi : i < α.length) (hj : j < α.length), ExecOrder (α[i]'hi) (α[j]'hj) → i < j

theorem honorsExecOrder_iff {α : List (Cmd N C)} :
    HonorsExecOrder α ↔
      ∀ ⦃i j : ℕ⦄ (hi : i < α.length) (hj : j < α.length),
        ExecOrder (α[i]'hi) (α[j]'hj) → i < j := Iff.rfl

@[simp]
theorem honorsExecOrder_nil : HonorsExecOrder ([] : List (Cmd N C)) :=
  fun i _ hi ↦ absurd hi (Nat.not_lt_zero i)

/-- Set `A` is $\orel$-connected if comparable commands in `A` are linked by `ExecChain`. -/
def IsExecConnected (A : Finset (Cmd N C)) : Prop :=
  ∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node ≠ τ.node →
    Comparable σ.node τ.node → ExecChain A σ τ

theorem isExecConnected_iff {A : Finset (Cmd N C)} :
    IsExecConnected A ↔
      ∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node ≠ τ.node →
        Comparable σ.node τ.node → ExecChain A σ τ := Iff.rfl

/-- A command set `A` is canonical if it has no null commands, one command per node, and chains. -/
def IsCanonicalSet (A : Finset (Cmd N C)) : Prop :=
  (∀ σ ∈ A, ¬ σ.IsNull) ∧ (∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node = τ.node → σ = τ) ∧
    IsExecConnected A

theorem isCanonicalSet_iff {A : Finset (Cmd N C)} :
    IsCanonicalSet A ↔
      (∀ σ ∈ A, ¬ σ.IsNull) ∧ (∀ ⦃σ τ : Cmd N C⦄, σ ∈ A → τ ∈ A → σ.node = τ.node → σ = τ) ∧
        IsExecConnected A := Iff.rfl

@[simp]
theorem isCanonicalSet_empty : IsCanonicalSet (∅ : Finset (Cmd N C)) :=
  ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ h ↦ absurd h (Finset.notMem_empty _),
    fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩

/-- The node-wise condition characterizing when a canonical command set `A` is applicable to `Φ`. -/
def Claim1Cond (A : Finset (Cmd N C)) (Φ : Filesystem N C) : Prop :=
  ∀ σ ∈ A, Φ σ.node = σ.input ∧
    (σ.IsDestructor → ∀ n', IsProperAncestor σ.node n' → (∀ τ ∈ A, τ.node ≠ n') → Φ n' = .empty) ∧
    (σ.IsConstructor → ∀ n', IsProperAncestor n' σ.node → (∀ τ ∈ A, τ.node ≠ n') → Φ n' = .dir)

theorem claim1Cond_iff {A : Finset (Cmd N C)} {Φ : Filesystem N C} :
    Claim1Cond A Φ ↔
      ∀ σ ∈ A, Φ σ.node = σ.input ∧
        (σ.IsDestructor →
          ∀ n', IsProperAncestor σ.node n' → (∀ τ ∈ A, τ.node ≠ n') → Φ n' = .empty) ∧
        (σ.IsConstructor →
          ∀ n', IsProperAncestor n' σ.node → (∀ τ ∈ A, τ.node ≠ n') → Φ n' = .dir) := Iff.rfl

/-- Subset `B` is an initial segment of canonical `A` ($B \sqsubseteq A$) if downward closed. -/
def IsInitialSegment (B A : Finset (Cmd N C)) : Prop :=
  IsCanonicalSet A ∧ B ⊆ A ∧ ∀ ⦃σ τ : Cmd N C⦄, σ ∈ B → τ ∈ A → ExecOrder τ σ → τ ∈ B

theorem isInitialSegment_iff {B A : Finset (Cmd N C)} :
    IsInitialSegment B A ↔
      IsCanonicalSet A ∧ B ⊆ A ∧
        ∀ ⦃σ τ : Cmd N C⦄, σ ∈ B → τ ∈ A → ExecOrder τ σ → τ ∈ B := Iff.rfl

theorem isInitialSegment_empty {A : Finset (Cmd N C)} (hA : IsCanonicalSet A) :
    IsInitialSegment ∅ A :=
  ⟨hA, Finset.empty_subset A, fun _ _ h ↦ absurd h (Finset.notMem_empty _)⟩

theorem isInitialSegment_self {A : Finset (Cmd N C)} (hA : IsCanonicalSet A) :
    IsInitialSegment A A := ⟨hA, Finset.Subset.refl A, fun _ _ _ hτ _ ↦ hτ⟩

/-- Two commands conflict if distinct on the same node or have incompatible ancestor outputs. -/
def InConflict (σ τ : Cmd N C) : Prop :=
  (σ ≠ τ ∧ σ.node = τ.node) ∨
    (IsProperAncestor σ.node τ.node ∧ σ.output ≠ .dir ∧ τ.output ≠ .empty) ∨
    (IsProperAncestor τ.node σ.node ∧ τ.output ≠ .dir ∧ σ.output ≠ .empty)

theorem inConflict_iff {σ τ : Cmd N C} :
    InConflict σ τ ↔
      (σ ≠ τ ∧ σ.node = τ.node) ∨
        (IsProperAncestor σ.node τ.node ∧ σ.output ≠ .dir ∧ τ.output ≠ .empty) ∨
        (IsProperAncestor τ.node σ.node ∧ τ.output ≠ .dir ∧ σ.output ≠ .empty) := Iff.rfl

/-- A command is never in conflict with itself. -/
theorem inConflict_irrefl (σ : Cmd N C) : ¬ InConflict σ σ := by
  rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  exacts [h rfl, isProperAncestor_irrefl σ.node h, isProperAncestor_irrefl σ.node h]

/-- The conflict relation between commands is symmetric. -/
theorem inConflict_symm {σ τ : Cmd N C} : InConflict σ τ ↔ InConflict τ σ := by
  unfold InConflict; rw [ne_comm, eq_comm]; tauto

/-- A finite set of commands `S` is conflict-free if no two commands in `S` are in conflict. -/
def IsConflictFree (S : Finset (Cmd N C)) : Prop :=
  ∀ ⦃σ τ : Cmd N C⦄, σ ∈ S → τ ∈ S → ¬ InConflict σ τ

theorem isConflictFree_iff {S : Finset (Cmd N C)} :
    IsConflictFree S ↔ ∀ ⦃σ τ : Cmd N C⦄, σ ∈ S → τ ∈ S → ¬ InConflict σ τ := Iff.rfl

@[simp]
theorem isConflictFree_empty : IsConflictFree (∅ : Finset (Cmd N C)) :=
  fun _ _ h ↦ absurd h (Finset.notMem_empty _)

end ExecOrderAndCanonical

section CommutativityAndComposition

variable {N C : Type*} [ForestNamespace N]

private lemma applicable_comm_of_not_parent_child [DecidableEq N] {σ τ : Cmd N C}
    {Φ : Filesystem N C} (hne : σ.node ≠ τ.node)
    (h₁ : ForestNamespace.parent σ.node ≠ some τ.node)
    (h₂ : ForestNamespace.parent τ.node ≠ some σ.node) (hσ : σ.Applicable Φ) :
    τ.Applicable (σ.apply Φ hσ) ↔ τ.Applicable Φ := by
  rw [Cmd.applicable_iff, Cmd.applicable_iff]
  have hnode : (σ.apply Φ hσ) τ.node = Φ τ.node := Cmd.apply_ne σ Φ hσ hne.symm
  refine and_congr (by rw [hnode]) (and_congr ?_ ?_)
  · refine forall_congr' fun _ ↦ forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    rw [Cmd.apply_ne σ Φ hσ (fun h ↦ h₂ (h ▸ hp))]
  · refine forall_congr' fun _ ↦ forall_congr' fun c ↦ imp_congr_right fun hc ↦ ?_
    rw [Cmd.apply_ne σ Φ hσ (fun h ↦ h₁ (h ▸ hc))]

/-- Commands on distinct non-parent-child nodes commute: $[\sigma, \tau] \equiv [\tau, \sigma]$. -/
theorem semEquiv_pair_of_not_parent_child {σ τ : Cmd N C}
    (hne : σ.node ≠ τ.node) (h₁ : ForestNamespace.parent σ.node ≠ some τ.node)
    (h₂ : ForestNamespace.parent τ.node ≠ some σ.node) : SemEquiv [σ, τ] [τ, σ] := by
  classical
  intro Φ; rw [execSeq_pair, execSeq_pair]
  by_cases hσ : σ.Applicable Φ
  · rw [execCmd_eq_some_iff.mpr ⟨hσ, rfl⟩, Option.bind_some]
    by_cases hτ : τ.Applicable Φ
    · have hτ' := (applicable_comm_of_not_parent_child hne h₁ h₂ hσ).mpr hτ
      have hσ' := (applicable_comm_of_not_parent_child hne.symm h₂ h₁ hτ).mpr hσ
      rw [execCmd_eq_some_iff.mpr ⟨hτ, rfl⟩, Option.bind_some,
        execCmd_eq_some_iff.mpr ⟨hτ', rfl⟩, execCmd_eq_some_iff.mpr ⟨hσ', rfl⟩]
      exact congrArg some (Filesystem.ext (Function.update_comm hne ..))
    · rw [execCmd_eq_none_iff.mpr (mt (applicable_comm_of_not_parent_child hne h₁ h₂ hσ).mp hτ),
        execCmd_eq_none_iff.mpr hτ, Option.bind_none]
  · rw [execCmd_eq_none_iff.mpr hσ, Option.bind_none]
    by_cases hτ : τ.Applicable Φ
    · rw [execCmd_eq_some_iff.mpr ⟨hτ, rfl⟩, Option.bind_some,
        execCmd_eq_none_iff.mpr (mt (applicable_comm_of_not_parent_child hne.symm h₂ h₁ hτ).mp hσ)]
    · rw [execCmd_eq_none_iff.mpr hτ, Option.bind_none]

private lemma isDestructorPair_of_isNonBreaking_pair {σ τ : Cmd N C}
    (hσ : ¬ σ.IsNull) (hτ : ¬ τ.IsNull) (hpar : ForestNamespace.parent σ.node = some τ.node)
    (hnb : IsNonBreaking [σ, τ]) : IsDestructorPair σ τ := by
  classical
  rcases hnb with ⟨Φ, hΦ⟩; rcases (seqApplicable_pair σ τ Φ).mp hΦ with ⟨hσΦ, hτΨ⟩
  have hne : τ.node ≠ σ.node := fun h ↦ parent_ne_self σ.node (h ▸ hpar)
  have hτ_in : Φ τ.node = τ.input := by have := hτΨ.1; rwa [Cmd.apply_ne σ Φ hσΦ hne] at this
  have hτ_dir : τ.input = .dir := by
    by_cases hσi : σ.input = .empty
    · rw [← hτ_in]
      exact (Cmd.applicable_iff σ Φ).mp hσΦ |>.2.1 (fun h ↦ hσ (hσi.trans h.symm)) τ.node hpar
    · rw [← hτ_in]; exact Φ.parent_eq_dir_of_ne_empty hpar (by rwa [hσΦ.1])
  have hτo : τ.output ≠ .dir := fun h ↦ hτ (hτ_dir.trans h.symm)
  have hσo : σ.output = .empty := by
    simpa using (Cmd.applicable_iff τ (σ.apply Φ hσΦ)).mp hτΨ |>.2.2 hτo σ.node hpar
  exact ⟨hpar, fun h ↦ hσ (h.trans hσo.symm), hσo, hτ_dir, hτo⟩

/-- Non-null commands on parent-child nodes with `[σ, τ]` non-breaking satisfy `ExecOrder σ τ`. -/
theorem execOrder_of_isNonBreaking_pair_parent_child {σ τ : Cmd N C}
    (hσ : ¬ σ.IsNull) (hτ : ¬ τ.IsNull)
    (hpc : ForestNamespace.parent σ.node = some τ.node ∨
      ForestNamespace.parent τ.node = some σ.node)
    (hnb : IsNonBreaking [σ, τ]) : ExecOrder σ τ := by
  rcases hpc with hpar | hpar
  · exact Or.inl (isDestructorPair_of_isNonBreaking_pair hσ hτ hpar hnb)
  · have hinv := isDestructorPair_of_isNonBreaking_pair
      (mt (Cmd.isNull_inv_iff τ).mp hτ) (mt (Cmd.isNull_inv_iff σ).mp hσ) hpar
      (isNonBreaking_seqInv_iff.mpr hnb)
    exact Or.inr ⟨hinv.1, hinv.2.2.2.2, hinv.2.2.2.1, hinv.2.2.1, hinv.2.1⟩

/-- Consecutive commands on the same node are extended by their single-command composition. -/
theorem semLe_pair_same_node {σ τ : Cmd N C} (hn : σ.node = τ.node) :
    SemLe [σ, τ] [⟨σ.node, σ.input, τ.output⟩] := by
  classical
  intro Φ hΦ; rcases (seqApplicable_pair σ τ Φ).mp hΦ with ⟨hσ, hτ⟩
  let ρ : Cmd N C := ⟨σ.node, σ.input, τ.output⟩
  have hupd : Function.update (Function.update Φ.val σ.node σ.output) τ.node τ.output =
      Function.update Φ.val σ.node τ.output := by rw [← hn, Function.update_idem]
  have hρ : ρ.Applicable Φ := (Cmd.applicable_def ρ Φ).mpr ⟨hσ.1, by
    have h₂ := ((Cmd.applicable_def τ _).mp hτ).2
    simpa [ρ, Cmd.apply, hupd] using h₂⟩
  rw [execSeq_pair, execSeq_singleton, execCmd_eq_some_iff.mpr ⟨hσ, rfl⟩, Option.bind_some,
    execCmd_eq_some_iff.mpr ⟨hτ, rfl⟩, execCmd_eq_some_iff.mpr ⟨hρ, rfl⟩]
  exact congrArg some (Filesystem.ext hupd)

/-- Consecutive commands on the same node with `σ.output ≠ τ.input` form a breaking sequence. -/
theorem isBreaking_pair_same_node_of_ne {σ τ : Cmd N C}
    (hn : σ.node = τ.node) (hval : σ.output ≠ τ.input) : IsBreaking [σ, τ] := by
  classical
  rintro ⟨Φ, hΦ⟩; rcases (seqApplicable_pair σ τ Φ).mp hΦ with ⟨hσ, hτ⟩
  have h := hτ.1; rw [← hn, Cmd.apply_node] at h; exact hval h

end CommutativityAndComposition

section CanonicalSeqRefluenceMerger

variable {N C : Type*} [ForestNamespace N]

/-- A command sequence `α` is canonical if nodup, its finset is canonical, and it honors $\orel$. -/
def IsCanonicalSeq (α : List (Cmd N C)) : Prop :=
  α.Nodup ∧ (∃ S : Finset (Cmd N C), (∀ σ, σ ∈ S ↔ σ ∈ α) ∧ IsCanonicalSet S) ∧
    HonorsExecOrder α

theorem isCanonicalSeq_iff [DecidableEq N] [DecidableEq C] {α : List (Cmd N C)} :
    IsCanonicalSeq α ↔ α.Nodup ∧ IsCanonicalSet α.toFinset ∧ HonorsExecOrder α :=
  ⟨fun ⟨h1, ⟨_, hS, hcan⟩, h3⟩ ↦
    ⟨h1, (Finset.ext fun σ ↦ (hS σ).trans List.mem_toFinset.symm) ▸ hcan, h3⟩,
   fun ⟨h1, h2, h3⟩ ↦ ⟨h1, ⟨α.toFinset, fun _ ↦ List.mem_toFinset, h2⟩, h3⟩⟩

@[simp] theorem isCanonicalSeq_nil : IsCanonicalSeq ([] : List (Cmd N C)) :=
  ⟨List.nodup_nil, ⟨∅, by simp, isCanonicalSet_empty⟩, honorsExecOrder_nil⟩

theorem isCanonicalSeq_nodup_node {α : List (Cmd N C)} (h : IsCanonicalSeq α) :
    (α.map Cmd.node).Nodup := by
  rw [List.nodup_map_iff_inj_on h.1]
  obtain ⟨_, hS, hcan⟩ := h.2.1
  intro σ hσ τ hτ hnode
  exact hcan.2.1 ((hS σ).mpr hσ) ((hS τ).mpr hτ) hnode

/-- Command set `A` is applicable to `Φ` if some canonical sequence for `A` applies to `Φ`. -/
def SetApplicable (A : Finset (Cmd N C)) (Φ : Filesystem N C) : Prop :=
  ∃ α : List (Cmd N C), IsCanonicalSeq α ∧ (∀ σ, σ ∈ α ↔ σ ∈ A) ∧ SeqApplicable α Φ

theorem setApplicable_iff [DecidableEq N] [DecidableEq C]
    {A : Finset (Cmd N C)} {Φ : Filesystem N C} :
    SetApplicable A Φ ↔
      ∃ α : List (Cmd N C), IsCanonicalSeq α ∧ α.toFinset = A ∧ SeqApplicable α Φ :=
  ⟨fun ⟨α, h1, h2, h3⟩ ↦ ⟨α, h1, Finset.ext fun σ ↦ List.mem_toFinset.trans (h2 σ), h3⟩,
   fun ⟨α, h1, h2, h3⟩ ↦ ⟨α, h1, fun σ ↦ (h2 ▸ List.mem_toFinset.symm : σ ∈ α ↔ σ ∈ A), h3⟩⟩

@[simp] theorem setApplicable_empty (Φ : Filesystem N C) :
    SetApplicable (∅ : Finset (Cmd N C)) Φ :=
  ⟨[], isCanonicalSeq_nil, by simp, seqApplicable_nil Φ⟩

/-- Canonical sets `A` and `B` are refluent if both are applicable to a common filesystem `Φ`. -/
def AreRefluent (A B : Finset (Cmd N C)) : Prop :=
  IsCanonicalSet A ∧ IsCanonicalSet B ∧
    ∃ Φ : Filesystem N C, SetApplicable A Φ ∧ SetApplicable B Φ

theorem areRefluent_iff {A B : Finset (Cmd N C)} :
    AreRefluent A B ↔ IsCanonicalSet A ∧ IsCanonicalSet B ∧
      ∃ Φ : Filesystem N C, SetApplicable A Φ ∧ SetApplicable B Φ := Iff.rfl

theorem areRefluent_symm {A B : Finset (Cmd N C)} (h : AreRefluent A B) : AreRefluent B A :=
  ⟨h.2.1, h.1, let ⟨Φ, hA, hB⟩ := h.2.2; ⟨Φ, hB, hA⟩⟩

/-- A family `A` of canonical command sets is jointly refluent if all apply to a single `Φ`. -/
def AreJointlyRefluent {ι : Type*} (A : ι → Finset (Cmd N C)) : Prop :=
  (∀ i, IsCanonicalSet (A i)) ∧ ∃ Φ : Filesystem N C, ∀ i, SetApplicable (A i) Φ

theorem areJointlyRefluent_iff {ι : Type*} {A : ι → Finset (Cmd N C)} :
    AreJointlyRefluent A ↔
      (∀ i, IsCanonicalSet (A i)) ∧ ∃ Φ : Filesystem N C, ∀ i, SetApplicable (A i) Φ := Iff.rfl

/-- Any two members of a jointly refluent family of canonical sets are pairwise refluent. -/
theorem areRefluent_of_areJointlyRefluent {ι : Type*} {A : ι → Finset (Cmd N C)}
    (h : AreJointlyRefluent A) (i j : ι) : AreRefluent (A i) (A j) :=
  ⟨h.1 i, h.1 j, let ⟨Φ, hΦ⟩ := h.2; ⟨Φ, hΦ i, hΦ j⟩⟩

/-- A merger of `A` is an inclusion-maximal canonical subset $M \subseteq \bigcup_i A_i$. -/
def IsMerger {ι : Type*} (A : ι → Finset (Cmd N C)) (M : Finset (Cmd N C)) : Prop :=
  (∀ σ ∈ M, ∃ i, σ ∈ A i) ∧ IsCanonicalSet M ∧
    ∀ M' : Finset (Cmd N C), (∀ σ ∈ M', ∃ i, σ ∈ A i) → IsCanonicalSet M' → M ⊆ M' → M' = M

theorem isMerger_def {ι : Type*} {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} :
    IsMerger A M ↔ (∀ σ ∈ M, ∃ i, σ ∈ A i) ∧ IsCanonicalSet M ∧ ∀ M' : Finset (Cmd N C),
      (∀ σ ∈ M', ∃ i, σ ∈ A i) → IsCanonicalSet M' → M ⊆ M' → M' = M := Iff.rfl

theorem isMerger_iff {ι : Type*} [Fintype ι] [DecidableEq N] [DecidableEq C]
    {A : ι → Finset (Cmd N C)} {M : Finset (Cmd N C)} :
    IsMerger A M ↔ M ⊆ Finset.univ.biUnion A ∧ IsCanonicalSet M ∧ ∀ M' : Finset (Cmd N C),
      M' ⊆ Finset.univ.biUnion A → IsCanonicalSet M' → M ⊆ M' → M' = M := by
  simp only [IsMerger, Finset.subset_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]

end CanonicalSeqRefluenceMerger

end Papers.arxiv_2302_09666
end
