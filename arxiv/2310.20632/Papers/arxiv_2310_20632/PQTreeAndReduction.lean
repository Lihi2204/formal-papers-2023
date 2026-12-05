module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Ignaz Rutter, "Constrained
   Planarity in Practice -- Engineering the Synchronized Planarity Algorithm", arXiv:2310.20632,
   https://arxiv.org/abs/2310.20632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20632.SynchronizedPlanarity
public import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.Data.List.Rotate

/-!
# Embedding Trees (PQ-Trees), Intersection Semantics, and Three-Phase Reduction

Formalizes the PQ-tree / embedding-tree semantics (`main.tex:206-207`, `main.tex:296-300`,
`main.tex:704-707`, `main.tex:743-746`) and the three-phase reduction and embedding-undo
architecture (`main.tex:311-320`) of Fink and Rutter, *"Constrained Planarity in Practice --
Engineering the Synchronized Planarity Algorithm"* (`arXiv:2310.20632`):

1. **PQ-trees / Embedding trees** (`main.tex:206-207`): inductive `PQTree α` with leaves,
   arbitrary-permutation P-nodes, and reversal-only Q-nodes, together with the exact Booth–Lueker
   frontier relation `PQTree.MemFrontier` and cyclic-order representation
   `PQTree.RepresentsCyclicOrder` via Mathlib's `List.formPerm`.
2. **Core PQ-tree theorems**:
   - frontier leaf preservation (`PQTree.memFrontier_perm`) and reversal / mirror invariance
     (`PQTree.memFrontier_reverse`, `PQTree.representsCyclicOrder_inv`),
   - **trivial P-node universality** (`PQTree.trivial_represents_all`): a single P-node represents
     every single-cycle rotation on its leaf set (`main.tex:300-301`),
   - **Q-node binary rigidity** (`PQTree.rigid_memFrontier_iff`,
     `PQTree.rigid_representsCyclicOrder_iff`): a single Q-node allows only the fixed order and its
     reversal (`main.tex:207`, `main.tex:298`),
   - **embedding-tree pushforward and intersection semantics** (`PQTree.map`,
     `PQTree.representsCyclicOrder_map`, `PQTree.pipe_compatible_iff_inter`, `main.tex:704-707`),
   - non-degenerate `Fin 4` witness separating P-nodes and Q-nodes (`pqTree_fin4_separation`).
3. **Three-phase reduction, potential-bounded termination, and embedding undo**
   (`main.tex:311-320`):
   - `SyncPlanStep`: equivalence-preserving, undoable reduction step between Synchronized Planarity
     instances (with concrete constructors from `SimplifyMatching`),
   - `ReductionTrace`: finite reduction sequence to a pipe-free reduced instance, proving Phase 1+2
     equivalence (`ReductionTrace.iff_reduced_planar`), Phase 3 backward embedding undo
     (`ReductionTrace.undo_embedding`), and potential-bounded termination
     (`exists_bounded_reduction`).

## Main definitions

- `Papers.arxiv_2310_20632.PQTree`: PQ-tree with `leaf`, `pNode`, and `qNode` constructors.
- `Papers.arxiv_2310_20632.PQTree.MemFrontier`,
  `Papers.arxiv_2310_20632.PQTree.RepresentsCyclicOrder`: linear frontier and cyclic-order
  semantics of an embedding tree.
- `Papers.arxiv_2310_20632.PQTree.trivial`, `Papers.arxiv_2310_20632.PQTree.rigid`,
  `Papers.arxiv_2310_20632.PQTree.map`: single-P-node, single-Q-node, and relabeled PQ-trees.
- `Papers.arxiv_2310_20632.SyncPlanStep`, `Papers.arxiv_2310_20632.ReductionTrace`:
  undoable reduction steps and three-phase reduction traces.

## Main results

- `Papers.arxiv_2310_20632.PQTree.memFrontier_reverse`,
  `Papers.arxiv_2310_20632.PQTree.representsCyclicOrder_inv`: reversal and mirror invariance.
- `Papers.arxiv_2310_20632.PQTree.trivial_represents_all`: P-node universality.
- `Papers.arxiv_2310_20632.PQTree.rigid_representsCyclicOrder_iff`: Q-node binary orientation.
- `Papers.arxiv_2310_20632.PQTree.pipe_compatible_iff_inter`: pipe-synchronized rotations lie in
  the embedding-tree intersection.
- `Papers.arxiv_2310_20632.pqTree_fin4_separation`: concrete `Fin 4` P-node vs Q-node separation.
- `Papers.arxiv_2310_20632.ReductionTrace.iff_reduced_planar`,
  `Papers.arxiv_2310_20632.ReductionTrace.undo_embedding`,
  `Papers.arxiv_2310_20632.exists_bounded_reduction`,
  `Papers.arxiv_2310_20632.exists_nondegenerate_reductionTrace`.
-/

public section

namespace Papers.arxiv_2310_20632

open Equiv SimpleGraph

/-! ### 1. PQ-Trees and Embedding-Tree Semantics (`main.tex:206-207`) -/

section PQTrees

/-- A **PQ-tree** (embedding tree, `main.tex:206-207`) over leaf type `α`: leaves correspond to
incident edges around a vertex, `pNode` allows arbitrary permutation of its children, and `qNode`
allows only the fixed child ordering or its reversal. -/
inductive PQTree (α : Type*) : Type _
  /-- A leaf representing a single incident edge. -/
  | leaf (a : α) : PQTree α
  /-- A P-node allowing arbitrary permutation of its children (`main.tex:207`). -/
  | pNode (children : List (PQTree α)) : PQTree α
  /-- A Q-node fixing the order of its children up to reversal (`main.tex:207`). -/
  | qNode (children : List (PQTree α)) : PQTree α

namespace PQTree

variable {α β : Type*}

/-- Left-to-right list of leaves of a PQ-tree. -/
def leaves : PQTree α → List α
  | .leaf a => [a]
  | .pNode cs => (cs.map leaves).flatten
  | .qNode cs => (cs.map leaves).flatten

/-- Relabel all leaves of a PQ-tree along a function `f : α → β`. -/
def map (f : α → β) : PQTree α → PQTree β
  | .leaf a => .leaf (f a)
  | .pNode cs => .pNode (cs.map (map f))
  | .qNode cs => .qNode (cs.map (map f))

/-- The **trivial embedding tree** (`main.tex:296`, `main.tex:300`): a single P-node whose children
are the leaves of `L`. -/
def trivial (L : List α) : PQTree α :=
  .pNode (L.map .leaf)

/-- A **single-Q-node (rigid) embedding tree** (`main.tex:207`, `main.tex:298`): a single Q-node
whose children are the leaves of `L`. -/
def rigid (L : List α) : PQTree α :=
  .qNode (L.map .leaf)

/-- Exact Booth–Lueker **frontier relation** (`main.tex:207`): `T.MemFrontier L` holds when `L` is a
linear ordering of leaves obtainable by permuting children of P-nodes arbitrarily and optionally
reversing children of Q-nodes. -/
inductive MemFrontier : PQTree α → List α → Prop
  | leaf (a : α) : MemFrontier (.leaf a) [a]
  | pNode {cs cs' : List (PQTree α)} {ls : List (List α)}
      (hperm : cs'.Perm cs) (hchildren : List.Forall₂ MemFrontier cs' ls) :
      MemFrontier (.pNode cs) ls.flatten
  | qNode_fwd {cs : List (PQTree α)} {ls : List (List α)}
      (hchildren : List.Forall₂ MemFrontier cs ls) :
      MemFrontier (.qNode cs) ls.flatten
  | qNode_rev {cs : List (PQTree α)} {ls : List (List α)}
      (hchildren : List.Forall₂ MemFrontier cs.reverse ls) :
      MemFrontier (.qNode cs) ls.flatten

/-- A PQ-tree `T` **represents a cyclic order** `σ : Perm α` (`main.tex:206`) if some duplicate-free
frontier `L` of `T` induces `σ` as its cyclic permutation `L.formPerm`. -/
def RepresentsCyclicOrder [DecidableEq α] (T : PQTree α) (σ : Perm α) : Prop :=
  ∃ L : List α, T.MemFrontier L ∧ L.Nodup ∧ L.formPerm = σ

private lemma flatten_perm_of_forall₂ {ls₁ ls₂ : List (List α)}
    (h : List.Forall₂ List.Perm ls₁ ls₂) : ls₁.flatten.Perm ls₂.flatten := by
  induction h with
  | nil => exact List.Perm.nil
  | cons hab _ ih => exact hab.append ih

private lemma perm_flatten_of_perm {ls₁ ls₂ : List (List α)} (h : ls₁.Perm ls₂) :
    ls₁.flatten.Perm ls₂.flatten := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => exact ih.append_left x
  | swap x y l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right l.flatten
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma sizeOf_lt_pNode {t : PQTree α} {cs : List (PQTree α)} (h : t ∈ cs) :
    sizeOf t < sizeOf (PQTree.pNode cs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [PQTree.pNode.sizeOf_spec]
  omega

private lemma sizeOf_lt_qNode {t : PQTree α} {cs : List (PQTree α)} (h : t ∈ cs) :
    sizeOf t < sizeOf (PQTree.qNode cs) := by
  have := List.sizeOf_lt_of_mem h
  simp only [PQTree.qNode.sizeOf_spec]
  omega

private lemma pqTree_ind {P : PQTree α → Prop}
    (hleaf : ∀ a, P (.leaf a))
    (hp : ∀ cs, (∀ t ∈ cs, P t) → P (.pNode cs))
    (hq : ∀ cs, (∀ t ∈ cs, P t) → P (.qNode cs))
    (T : PQTree α) : P T := by
  generalize hn : sizeOf T = n
  induction n using Nat.strongRecOn generalizing T with
  | _ n ih =>
    cases T with
    | leaf a => exact hleaf a
    | pNode cs => exact hp cs fun t ht ↦ ih (sizeOf t) (hn ▸ sizeOf_lt_pNode ht) t rfl
    | qNode cs => exact hq cs fun t ht ↦ ih (sizeOf t) (hn ▸ sizeOf_lt_qNode ht) t rfl

private lemma forall₂_imp_mem {X Y : Type*} {R S : X → Y → Prop}
    {xs : List X} {ys : List Y} (h : List.Forall₂ R xs ys)
    (himp : ∀ x ∈ xs, ∀ y, R x y → S x y) : List.Forall₂ S xs ys := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (himp _ List.mem_cons_self _ hab)
      (ih fun x hx y hxy ↦ himp x (List.mem_cons_of_mem _ hx) y hxy)

private lemma forall₂_perm_leaves {ts : List (PQTree α)} {ls : List (List α)}
    (h : List.Forall₂ (fun t l ↦ l.Perm t.leaves) ts ls) :
    List.Forall₂ List.Perm ls (ts.map leaves) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons hab ih

/-- Every frontier of a PQ-tree `T` is a permutation of `T.leaves`. -/
theorem memFrontier_perm {T : PQTree α} {L : List α} (h : T.MemFrontier L) :
    L.Perm T.leaves := by
  refine pqTree_ind (P := fun T ↦ ∀ L, T.MemFrontier L → L.Perm T.leaves) ?_ ?_ ?_ T L h
  · intro a L h
    cases h
    simp only [leaves]
    exact List.Perm.refl [a]
  · intro cs ih L h
    cases h with
    | @pNode _ cs' ls hperm hch =>
      simp only [leaves]
      have hf := forall₂_perm_leaves (forall₂_imp_mem hch
        (fun t ht l hl ↦ ih t (hperm.mem_iff.mp ht) l hl))
      exact (flatten_perm_of_forall₂ hf).trans (perm_flatten_of_perm (hperm.map leaves))
  · intro cs ih L h
    cases h with
    | @qNode_fwd _ ls hch =>
      simp only [leaves]
      exact flatten_perm_of_forall₂ (forall₂_perm_leaves (forall₂_imp_mem hch
        (fun t ht l hl ↦ ih t ht l hl)))
    | @qNode_rev _ ls hch =>
      simp only [leaves]
      have hf := forall₂_perm_leaves (forall₂_imp_mem hch
        (fun t ht l hl ↦ ih t (List.mem_reverse.mp ht) l hl))
      exact (flatten_perm_of_forall₂ hf).trans
        (perm_flatten_of_perm ((List.reverse_perm cs).map leaves))

private lemma flatten_reverse_map (ls : List (List α)) :
    (ls.reverse.map List.reverse).flatten = ls.flatten.reverse := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_cons,
      List.reverse_append, ih]

private lemma forall₂_append {X Y : Type*} {R : X → Y → Prop}
    {xs₁ xs₂ : List X} {ys₁ ys₂ : List Y}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact List.Forall₂.cons hab ih

private lemma forall₂_reverse_map_of_imp {X Y : Type*} {R : X → List Y → Prop}
    {xs : List X} {ls : List (List Y)}
    (h : List.Forall₂ (fun x l ↦ R x l.reverse) xs ls) :
    List.Forall₂ R xs.reverse (ls.reverse.map List.reverse) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact forall₂_append ih (List.Forall₂.cons hab List.Forall₂.nil)

/-- **Reversal invariance of PQ-tree frontiers**: if `L` is an admissible frontier of `T`, then so
is `L.reverse`. -/
theorem memFrontier_reverse {T : PQTree α} {L : List α} (h : T.MemFrontier L) :
    T.MemFrontier L.reverse := by
  refine pqTree_ind (P := fun T ↦ ∀ L, T.MemFrontier L → T.MemFrontier L.reverse) ?_ ?_ ?_ T L h
  · intro a L h; cases h; exact MemFrontier.leaf a
  · intro cs ih L h
    cases h with
    | @pNode _ cs' ls hperm hch =>
      rw [← flatten_reverse_map]
      exact MemFrontier.pNode ((List.reverse_perm cs').trans hperm)
        (forall₂_reverse_map_of_imp (forall₂_imp_mem hch
          (fun t ht l hl ↦ ih t (hperm.mem_iff.mp ht) l hl)))
  · intro cs ih L h
    cases h with
    | @qNode_fwd _ ls hch =>
      rw [← flatten_reverse_map]
      exact MemFrontier.qNode_rev
        (forall₂_reverse_map_of_imp (forall₂_imp_mem hch (fun t ht l hl ↦ ih t ht l hl)))
    | @qNode_rev _ ls hch =>
      rw [← flatten_reverse_map]
      have hrev := forall₂_reverse_map_of_imp (forall₂_imp_mem hch
        (fun t ht l hl ↦ ih t (List.mem_reverse.mp ht) l hl))
      rw [List.reverse_reverse] at hrev
      exact MemFrontier.qNode_fwd hrev

/-- **Mirror invariance of embedding trees**: a PQ-tree represents `σ` if and only if it represents
the reversed cyclic order `σ⁻¹`. -/
theorem representsCyclicOrder_inv [DecidableEq α] {T : PQTree α} {σ : Perm α} :
    T.RepresentsCyclicOrder σ⁻¹ ↔ T.RepresentsCyclicOrder σ := by
  have himp : ∀ τ : Perm α, T.RepresentsCyclicOrder τ → T.RepresentsCyclicOrder τ⁻¹ := by
    rintro τ ⟨L, hmem, hnd, hfp⟩
    refine ⟨L.reverse, memFrontier_reverse hmem, List.nodup_reverse.mpr hnd, ?_⟩
    rw [List.formPerm_reverse, hfp]
  exact ⟨fun h ↦ by simpa using himp σ⁻¹ h, fun h ↦ himp σ h⟩

private lemma forall₂_leaf_memFrontier {xs : List α} {ls : List (List α)}
    (h : List.Forall₂ MemFrontier (xs.map PQTree.leaf) ls) :
    ls = xs.map (fun a ↦ [a]) := by
  induction xs generalizing ls with
  | nil =>
    cases h
    rfl
  | cons x xs ih =>
    cases h with
    | cons h1 hrest =>
      cases h1
      rw [ih hrest]
      rfl

private lemma flatten_map_singleton (xs : List α) :
    (xs.map (fun a ↦ [a])).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private lemma forall₂_map_leaf_memFrontier (xs : List α) :
    List.Forall₂ MemFrontier (xs.map PQTree.leaf) (xs.map fun a ↦ [a]) := by
  induction xs with
  | nil => exact List.Forall₂.nil
  | cons a as ih => exact List.Forall₂.cons (MemFrontier.leaf a) ih

/-- Exact characterization of frontiers of a trivial P-node (`main.tex:207`, `main.tex:300`):
`(.trivial L₀).MemFrontier L ↔ L.Perm L₀`. -/
theorem trivial_memFrontier_iff (L₀ L : List α) :
    (PQTree.trivial L₀).MemFrontier L ↔ L.Perm L₀ := by
  constructor
  · intro h
    have hperm := memFrontier_perm h
    have hleaves : (PQTree.trivial L₀).leaves = L₀ := by
      simp [PQTree.trivial, PQTree.leaves, List.map_map, Function.comp_def, flatten_map_singleton]
    rwa [hleaves] at hperm
  · intro hperm
    rw [← flatten_map_singleton L]
    exact MemFrontier.pNode (hperm.map PQTree.leaf) (forall₂_map_leaf_memFrontier L)

/-- **Trivial P-node universality** (`main.tex:300-301`): if `L₀` is a duplicate-free enumeration of
a finite type `α`, then `PQTree.trivial L₀` represents **every** single-cycle permutation on `α`. -/
theorem trivial_represents_all [Finite α] [DecidableEq α] {L₀ : List α} (hnd : L₀.Nodup)
    (hmem : ∀ a : α, a ∈ L₀) {σ : Perm α} (hcyc : ∀ a b : α, σ.SameCycle a b) :
    (PQTree.trivial L₀).RepresentsCyclicOrder σ := by
  let _ : Fintype α := Fintype.ofFinite α
  by_cases hle : Fintype.card α ≤ 1
  · refine ⟨L₀, (trivial_memFrontier_iff L₀ L₀).mpr (List.Perm.refl L₀), hnd, ?_⟩
    ext x
    exact Fintype.card_le_one_iff.mp hle _ _
  · have h2 : 2 ≤ Fintype.card α := by omega
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x₀⟩ := hne
    obtain ⟨y₀, hy₀⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x₀
    have hsupp : x₀ ∈ σ.support := by
      rw [Perm.mem_support]
      intro hfix
      have hfix_inv : σ⁻¹ x₀ = x₀ := σ.injective (by simpa using hfix.symm)
      obtain ⟨k, hk⟩ := hcyc x₀ y₀
      have hpow : ∀ m : ℤ, (σ ^ m) x₀ = x₀ := fun m ↦
        Int.induction_on m rfl
          (fun _ ih ↦ by rw [zpow_add_one, Perm.mul_apply, hfix, ih])
          (fun _ ih ↦ by rw [zpow_sub_one, Perm.mul_apply, hfix_inv, ih])
      exact hy₀ ((hpow k).symm.trans hk).symm
    let L := σ.toList x₀
    have hL_nd : L.Nodup := Perm.nodup_toList σ x₀
    have hL_perm : L.Perm L₀ := by
      rw [List.perm_ext_iff_of_nodup hL_nd hnd]
      intro a
      simp only [L, Perm.mem_toList_iff, hcyc x₀ a, hsupp, and_self, hmem a]
    have hL_fp : L.formPerm = σ := by
      rw [Perm.formPerm_toList]
      ext a
      obtain ⟨k, rfl⟩ := hcyc x₀ a
      rw [Perm.cycleOf_apply_apply_zpow_self, show (k + 1 : ℤ) = 1 + k by omega, zpow_add,
        zpow_one, Perm.mul_apply]
    exact ⟨L, (trivial_memFrontier_iff L₀ L).mpr hL_perm, hL_nd, hL_fp⟩

/-- Exact characterization of frontiers of a single Q-node (`main.tex:207`, `main.tex:298`):
`(.rigid L₀).MemFrontier L ↔ L = L₀ ∨ L = L₀.reverse`. -/
theorem rigid_memFrontier_iff (L₀ L : List α) :
    (PQTree.rigid L₀).MemFrontier L ↔ L = L₀ ∨ L = L₀.reverse := by
  constructor
  · intro h
    cases h with
    | @qNode_fwd _ ls hch =>
      left
      rw [forall₂_leaf_memFrontier hch, flatten_map_singleton]
    | @qNode_rev _ ls hch =>
      right
      rw [← List.map_reverse] at hch
      rw [forall₂_leaf_memFrontier hch, flatten_map_singleton]
  · rintro (h | h)
    · rw [h]
      have hf := MemFrontier.qNode_fwd (forall₂_map_leaf_memFrontier L₀)
      rwa [flatten_map_singleton] at hf
    · rw [h]
      have hch := forall₂_map_leaf_memFrontier L₀.reverse
      rw [List.map_reverse] at hch
      have hf := MemFrontier.qNode_rev hch
      rwa [flatten_map_singleton] at hf

/-- **Q-node binary rigidity** (`main.tex:207`, `main.tex:298`): a single Q-node on a
duplicate-free list `L₀` represents a cyclic order `σ` if and only if `σ = L₀.formPerm` or
`σ = L₀.formPerm⁻¹` (a binary orientation choice encodable via 2-SAT). -/
theorem rigid_representsCyclicOrder_iff [DecidableEq α] {L₀ : List α} (hnd : L₀.Nodup)
    (σ : Perm α) :
    (PQTree.rigid L₀).RepresentsCyclicOrder σ ↔ σ = L₀.formPerm ∨ σ = L₀.formPerm⁻¹ := by
  constructor
  · rintro ⟨L, hmem, _, rfl⟩
    rcases (rigid_memFrontier_iff L₀ L).mp hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (List.formPerm_reverse L₀)
  · rintro (rfl | rfl)
    · exact ⟨L₀, (rigid_memFrontier_iff L₀ L₀).mpr (Or.inl rfl), hnd, rfl⟩
    · exact ⟨L₀.reverse, (rigid_memFrontier_iff L₀ L₀.reverse).mpr (Or.inr rfl),
        List.nodup_reverse.mpr hnd, List.formPerm_reverse L₀⟩

/-! ### 2. Embedding-Tree Pushforward and Intersection Semantics (`main.tex:704-707`) -/

private lemma forall₂_map_left_iff {γ : Type*} {R : β → γ → Prop} (f : α → β)
    {xs : List α} {ys : List γ} :
    List.Forall₂ R (xs.map f) ys ↔ List.Forall₂ (fun x y ↦ R (f x) y) xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ ↦ List.Forall₂.nil, fun _ ↦ List.Forall₂.nil⟩
    | cons _ _ => constructor <;> (intro h; cases h)
  | cons x xs ih =>
    cases ys with
    | nil => constructor <;> (intro h; cases h)
    | cons y ys =>
      constructor <;> intro h
      · cases h with
        | cons hxy hrest => exact List.Forall₂.cons hxy (ih.mp hrest)
      · cases h with
        | cons hxy hrest => exact List.Forall₂.cons hxy (ih.mpr hrest)

private lemma flatten_map_listMap (f : α → β) (ls : List (List α)) :
    (ls.map (List.map f)).flatten = ls.flatten.map f := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]

private lemma perm_map_exists {X Y : Type*} (g : X → Y) {xs : List X} {ys : List Y}
    (h : ys.Perm (xs.map g)) : ∃ xs' : List X, xs'.Perm xs ∧ xs'.map g = ys := by
  generalize hzs : xs.map g = zs at h
  induction h generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], List.Perm.nil, rfl⟩
    | cons _ _ => simp at hzs
  | @cons y l₁ l₂ _ ih =>
    cases xs with
    | nil => simp at hzs
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at hzs
      rcases hzs with ⟨rfl, rfl⟩
      obtain ⟨xs', hp, hmap⟩ := ih rfl
      exact ⟨x :: xs', hp.cons x, by simp [hmap]⟩
  | @swap y₁ y₂ l =>
    cases xs with
    | nil => simp at hzs
    | cons x₁ xs =>
      cases xs with
      | nil => simp at hzs
      | cons x₂ xs =>
        simp only [List.map_cons, List.cons.injEq] at hzs
        rcases hzs with ⟨rfl, rfl, rfl⟩
        exact ⟨x₂ :: x₁ :: xs, List.Perm.swap x₁ x₂ xs, rfl⟩
  | @trans l₁ l₂ l₃ _ _ ih₁ ih₂ =>
    obtain ⟨xs₂, hp₂, hm₂⟩ := ih₂ hzs
    obtain ⟨xs₁, hp₁, hm₁⟩ := ih₁ hm₂
    exact ⟨xs₁, hp₁.trans hp₂, hm₁⟩

private lemma forall₂_exists_lift {X Y Z : Type*} {P : X → Z → Prop} (g : Z → Y)
    {xs : List X} {ys : List Y} (h : List.Forall₂ (fun x y ↦ ∃ z, P x z ∧ g z = y) xs ys) :
    ∃ zs : List Z, List.Forall₂ P xs zs ∧ zs.map g = ys := by
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
  | cons hab _ ih =>
    rcases hab with ⟨z, hz, rfl⟩
    rcases ih with ⟨zs, hzs, rfl⟩
    exact ⟨z :: zs, List.Forall₂.cons hz hzs, rfl⟩

private lemma memFrontier_map_mp (f : α → β) {T : PQTree α} {L : List β}
    (h : (T.map f).MemFrontier L) : ∃ L₁ : List α, T.MemFrontier L₁ ∧ L₁.map f = L := by
  refine pqTree_ind (P := fun T ↦ ∀ L, (T.map f).MemFrontier L →
      ∃ L₁ : List α, T.MemFrontier L₁ ∧ L₁.map f = L) ?_ ?_ ?_ T L h
  · intro a L h
    simp only [PQTree.map] at h
    cases h
    exact ⟨[a], MemFrontier.leaf a, rfl⟩
  · intro ts ih L h
    simp only [PQTree.map] at h
    cases h with
    | @pNode _ cs' ls hperm hch =>
      obtain ⟨ts', htp, htm⟩ := perm_map_exists (PQTree.map f) hperm
      rw [← htm, forall₂_map_left_iff] at hch
      have hlift := forall₂_imp_mem hch (fun t ht l hl ↦ ih t (htp.mem_iff.mp ht) l hl)
      obtain ⟨ls₁, hch₁, hmap₁⟩ := forall₂_exists_lift (List.map f) hlift
      refine ⟨ls₁.flatten, MemFrontier.pNode htp hch₁, ?_⟩
      rw [← flatten_map_listMap, hmap₁]
  · intro ts ih L h
    simp only [PQTree.map] at h
    cases h with
    | @qNode_fwd _ ls hch =>
      rw [forall₂_map_left_iff] at hch
      have hlift := forall₂_imp_mem hch (fun t ht l hl ↦ ih t ht l hl)
      obtain ⟨ls₁, hch₁, hmap₁⟩ := forall₂_exists_lift (List.map f) hlift
      refine ⟨ls₁.flatten, MemFrontier.qNode_fwd hch₁, ?_⟩
      rw [← flatten_map_listMap, hmap₁]
    | @qNode_rev _ ls hch =>
      rw [← List.map_reverse, forall₂_map_left_iff] at hch
      have hlift := forall₂_imp_mem hch (fun t ht l hl ↦ ih t (List.mem_reverse.mp ht) l hl)
      obtain ⟨ls₁, hch₁, hmap₁⟩ := forall₂_exists_lift (List.map f) hlift
      refine ⟨ls₁.flatten, MemFrontier.qNode_rev hch₁, ?_⟩
      rw [← flatten_map_listMap, hmap₁]

private lemma forall₂_map_right {X Y Z : Type*} {R : X → Y → Prop} {S : X → Z → Prop}
    (g : Y → Z) {xs : List X} {ys : List Y}
    (h : List.Forall₂ R xs ys) (himp : ∀ x ∈ xs, ∀ y, R x y → S x (g y)) :
    List.Forall₂ S xs (ys.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (himp _ List.mem_cons_self _ hab)
      (ih fun x hx y hxy ↦ himp x (List.mem_cons_of_mem _ hx) y hxy)

private lemma memFrontier_map_mpr (f : α → β) {T : PQTree α} {L₁ : List α}
    (h : T.MemFrontier L₁) : (T.map f).MemFrontier (L₁.map f) := by
  refine pqTree_ind (P := fun T ↦ ∀ L₁, T.MemFrontier L₁ →
      (T.map f).MemFrontier (L₁.map f)) ?_ ?_ ?_ T L₁ h
  · intro a L₁ h
    cases h
    simp only [PQTree.map, List.map_cons, List.map_nil]
    exact MemFrontier.leaf (f a)
  · intro cs ih L₁ h
    cases h with
    | @pNode _ cs' ls hperm hch =>
      simp only [PQTree.map]
      rw [← flatten_map_listMap]
      refine MemFrontier.pNode (hperm.map (PQTree.map f)) ?_
      rw [forall₂_map_left_iff]
      exact forall₂_map_right (List.map f) hch (fun t ht l hl ↦ ih t (hperm.mem_iff.mp ht) l hl)
  · intro cs ih L₁ h
    cases h with
    | @qNode_fwd _ ls hch =>
      simp only [PQTree.map]
      rw [← flatten_map_listMap]
      refine MemFrontier.qNode_fwd ?_
      rw [forall₂_map_left_iff]
      exact forall₂_map_right (List.map f) hch (fun t ht l hl ↦ ih t ht l hl)
    | @qNode_rev _ ls hch =>
      simp only [PQTree.map]
      rw [← flatten_map_listMap]
      refine MemFrontier.qNode_rev ?_
      rw [← List.map_reverse, forall₂_map_left_iff]
      exact forall₂_map_right (List.map f) hch
        (fun t ht l hl ↦ ih t (List.mem_reverse.mp ht) l hl)

/-- Relabeling a PQ-tree along `f` pushes forward its frontier set by `List.map f`. -/
theorem memFrontier_map (f : α → β) (T : PQTree α) (L : List β) :
    (T.map f).MemFrontier L ↔ ∃ L₁ : List α, T.MemFrontier L₁ ∧ L₁.map f = L :=
  ⟨memFrontier_map_mp f, fun ⟨_, h, hL⟩ ↦ hL ▸ memFrontier_map_mpr f h⟩

/-- Relabeling a PQ-tree along a bijection `φ : α ≃ β` conjugates the represented cyclic orders by
`φ.permCongr`. -/
theorem representsCyclicOrder_map [DecidableEq α] [DecidableEq β] (φ : α ≃ β) (T : PQTree α)
    (σ : Perm α) :
    (T.map φ).RepresentsCyclicOrder (φ.permCongr σ) ↔ T.RepresentsCyclicOrder σ := by
  constructor
  · rintro ⟨L, hmem, hnd, hfp⟩
    obtain ⟨L₁, hmem₁, rfl⟩ := (memFrontier_map φ T L).mp hmem
    refine ⟨L₁, hmem₁, List.Nodup.of_map φ hnd, ?_⟩
    rw [List.formPerm_map_equiv] at hfp
    exact φ.permCongr.injective hfp
  · rintro ⟨L₁, hmem₁, hnd₁, rfl⟩
    refine ⟨L₁.map φ, (memFrontier_map φ T _).mpr ⟨L₁, hmem₁, rfl⟩, hnd₁.map φ.injective, ?_⟩
    exact List.formPerm_map_equiv L₁ φ

/-- **Embedding-tree intersection semantics across a pipe** (`main.tex:704-707`, variants `[d i]`,
`[s i]`, `[s bi]`): if `M` respects a pipe `p = (v₁, v₂, φ)` and `T₁, T₂` represent the rotations
at `p.v₁, p.v₂` respectively, then `M.vertexRotation p.v₂` lies in the intersection of the
represented cyclic-order sets of `T₁.map p.bij` and `T₂`. -/
theorem pipe_compatible_iff_inter {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {M : PlanarRotationSystem G} {p : Pipe G}
    {T₁ : PQTree (G.neighborSet p.v₁)} {T₂ : PQTree (G.neighborSet p.v₂)}
    (hp : M.RespectsPipe p) :
    (T₁.RepresentsCyclicOrder (M.vertexRotation p.v₁) ∧
      T₂.RepresentsCyclicOrder (M.vertexRotation p.v₂)) ↔
    ((T₁.map p.bij).RepresentsCyclicOrder (M.vertexRotation p.v₂) ∧
      T₂.RepresentsCyclicOrder (M.vertexRotation p.v₂)) := by
  have h1 : (T₁.map p.bij).RepresentsCyclicOrder (M.vertexRotation p.v₂) ↔
      T₁.RepresentsCyclicOrder (M.vertexRotation p.v₁) := by
    rw [← representsCyclicOrder_inv (T := T₁.map p.bij) (σ := M.vertexRotation p.v₂)]
    rw [← hp]
    exact representsCyclicOrder_map p.bij T₁ (M.vertexRotation p.v₁)
  exact ⟨fun ⟨a, b⟩ ↦ ⟨h1.mpr a, b⟩, fun ⟨a, b⟩ ↦ ⟨h1.mp a, b⟩⟩

end PQTree

/-- **Concrete `Fin 4` separation between P-nodes and Q-nodes**: on `L₀ = [0, 1, 2, 3]`, the
trivial P-node represents both `[0, 1, 2, 3].formPerm` and `[0, 2, 1, 3].formPerm`, whereas the
rigid Q-node represents `[0, 1, 2, 3].formPerm` and its inverse `[3, 2, 1, 0].formPerm` while
excluding `[0, 2, 1, 3].formPerm`. -/
theorem pqTree_fin4_separation :
    let L₀ : List (Fin 4) := [0, 1, 2, 3]
    let σ₁ : Perm (Fin 4) := ([0, 1, 2, 3] : List (Fin 4)).formPerm
    let σ₂ : Perm (Fin 4) := ([0, 2, 1, 3] : List (Fin 4)).formPerm
    (PQTree.trivial L₀).RepresentsCyclicOrder σ₁ ∧
      (PQTree.trivial L₀).RepresentsCyclicOrder σ₂ ∧
      (PQTree.rigid L₀).RepresentsCyclicOrder σ₁ ∧
      (PQTree.rigid L₀).RepresentsCyclicOrder σ₁⁻¹ ∧
      ¬ (PQTree.rigid L₀).RepresentsCyclicOrder σ₂ := by
  intro L₀ σ₁ σ₂
  have hnd₀ : L₀.Nodup := by decide
  have hnd₂ : ([0, 2, 1, 3] : List (Fin 4)).Nodup := by decide
  have hperm₂ : ([0, 2, 1, 3] : List (Fin 4)).Perm L₀ := by
    rw [List.perm_ext_iff_of_nodup hnd₂ hnd₀]
    decide
  refine ⟨⟨L₀, (PQTree.trivial_memFrontier_iff L₀ L₀).mpr (List.Perm.refl _), hnd₀, rfl⟩,
    ⟨[0, 2, 1, 3], (PQTree.trivial_memFrontier_iff L₀ _).mpr hperm₂, hnd₂, rfl⟩,
    (PQTree.rigid_representsCyclicOrder_iff hnd₀ σ₁).mpr (Or.inl rfl),
    (PQTree.rigid_representsCyclicOrder_iff hnd₀ σ₁⁻¹).mpr (Or.inr rfl), ?_⟩
  rw [PQTree.rigid_representsCyclicOrder_iff hnd₀ σ₂]
  rintro (heq | heq)
  · have h0 := congrArg (fun π : Perm (Fin 4) ↦ π 0) heq
    have hs₂ : σ₂ 0 = 2 := by
      simpa [σ₂] using List.formPerm_apply_head (0 : Fin 4) 2 [1, 3] hnd₂
    have hs₁ : σ₁ 0 = 1 := by
      simpa [σ₁] using List.formPerm_apply_head (0 : Fin 4) 1 [2, 3] hnd₀
    rw [hs₂, hs₁] at h0
    exact absurd h0 (by decide)
  · have h0 := congrArg (fun π : Perm (Fin 4) ↦ π 0) heq
    have hs₂ : σ₂ 0 = 2 := by
      simpa [σ₂] using List.formPerm_apply_head (0 : Fin 4) 2 [1, 3] hnd₂
    have hs₁inv : σ₁⁻¹ 0 = 3 := by
      rw [← List.formPerm_reverse L₀]
      have hnd_r : ([3, 2, 1, 0] : List (Fin 4)).Nodup := by decide
      have hrot : ([3, 2, 1, 0] : List (Fin 4)).rotate 3 = [0, 3, 2, 1] := by decide
      have hfp : ([3, 2, 1, 0] : List (Fin 4)).formPerm =
          ([0, 3, 2, 1] : List (Fin 4)).formPerm := by
        rw [← hrot, List.formPerm_rotate _ hnd_r 3]
      change ([3, 2, 1, 0] : List (Fin 4)).formPerm 0 = 3
      rw [hfp]
      exact List.formPerm_apply_head (0 : Fin 4) 3 [2, 1] (by decide)
    rw [hs₂, hs₁inv] at h0
    exact absurd h0 (by decide)

end PQTrees

/-! ### 3. Three-Phase Reduction, Termination, and Embedding Undo (`main.tex:311-320`) -/

section ThreePhaseReduction

universe u v

/-- A single **equivalence-preserving, undoable reduction step** (`main.tex:311-320`) from a
Synchronized Planarity instance `I₁` to `I₂`: soundness in the forward direction together with an
explicit embedding-undo witness lifting any valid solution of `I₂` back to a valid solution of
`I₁`. -/
structure SyncPlanStep {V₁ V₂ : Type*} (I₁ : SyncPlanInstance V₁) (I₂ : SyncPlanInstance V₂) where
  /-- Forward preservation of Synchronized Planarity. -/
  forward : IsSynchronizedPlanar I₁ → IsSynchronizedPlanar I₂
  /-- Backward embedding undo: any synchronized planar rotation system for `I₂` lifts to one for
  `I₁` (`main.tex:314`, `main.tex:319`). -/
  undo : ∀ M₂ : PlanarRotationSystem I₂.graph, (∀ p ∈ I₂.pipes, M₂.RespectsPipe p) →
    ∃ M₁ : PlanarRotationSystem I₁.graph, ∀ p ∈ I₁.pipes, M₁.RespectsPipe p

namespace SyncPlanStep

/-- Every undoable reduction step preserves Synchronized Planarity in both directions. -/
theorem iff_isSynchronizedPlanar {V₁ V₂ : Type*} {I₁ : SyncPlanInstance V₁}
    {I₂ : SyncPlanInstance V₂} (step : SyncPlanStep I₁ I₂) :
    IsSynchronizedPlanar I₁ ↔ IsSynchronizedPlanar I₂ :=
  ⟨step.forward, fun ⟨M₂, hM₂⟩ ↦ step.undo M₂ hM₂⟩

/-- Concrete `SyncPlanStep` constructor for removing a degree-`≤ 2` pipe (`SimplifyMatching`). -/
theorem ofRemoveDegLeTwo {V : Type*} [Finite V] (I : SyncPlanInstance V) {p : Pipe I.graph}
    (hdeg : Nat.card (I.graph.neighborSet p.v₁) ≤ 2) :
    SyncPlanStep I (I.removePipe p) where
  forward h := h.removePipe p
  undo M hM := ⟨M, fun q hq ↦ by
    by_cases hqp : q = p
    · subst hqp; exact M.respectsPipe_of_card_le_two q hdeg
    · exact hM q ⟨hq, hqp⟩⟩

/-- Concrete `SyncPlanStep` constructor for removing a free-endpoint pipe (`main.tex:301`). -/
theorem ofRemoveFree {V : Type*} (I : SyncPlanInstance V) {p : Pipe I.graph}
    (hfree : ∀ M : PlanarRotationSystem I.graph,
      (∀ q ∈ I.pipes \ {p}, M.RespectsPipe q) →
      ∀ σ : Perm (I.graph.neighborSet p.v₁),
        (∀ a b, σ.SameCycle a b) →
        ∃ M' : PlanarRotationSystem I.graph,
          M'.vertexRotation p.v₁ = σ ∧
          M'.vertexRotation p.v₂ = M.vertexRotation p.v₂ ∧
          ∀ q ∈ I.pipes \ {p}, M'.RespectsPipe q) :
    SyncPlanStep I (I.removePipe p) where
  forward h := h.removePipe p
  undo M hM := (isSynchronizedPlanar_removePipe_of_free I hfree).mpr ⟨M, hM⟩

/-- Concrete `SyncPlanStep` constructor for removing a self-matching parallel pipe
(`main.tex:303`). -/
theorem ofRemoveSelfParallel {V : Type*} (I : SyncPlanInstance V) {p : Pipe I.graph}
    (hself : ∀ M : PlanarRotationSystem I.graph,
      (∀ q ∈ I.pipes \ {p}, M.RespectsPipe q) → M.RespectsPipe p) :
    SyncPlanStep I (I.removePipe p) where
  forward h := h.removePipe p
  undo M hM := (isSynchronizedPlanar_removePipe_of_selfParallel I hself).mpr ⟨M, hM⟩

end SyncPlanStep

/-- A **three-phase reduction trace** (`main.tex:315-320`): a finite sequence of `SyncPlanStep`s
reducing an input instance `I₀` to a pipe-free (reduced) instance `I_red` (`I_red.pipes = ∅`). -/
inductive ReductionTrace : ∀ {V₁ V₂ : Type u},
    SyncPlanInstance V₁ → SyncPlanInstance V₂ → ℕ → Type (u + 1)
  /-- Base case: the instance is already pipe-free (Phase 1 complete). -/
  | done {V : Type u} (I : SyncPlanInstance V) (hempty : I.pipes = ∅) :
      ReductionTrace I I 0
  /-- Inductive step: apply one undoable operation and continue reducing. -/
  | step {V₁ V₂ V₃ : Type u} {I₁ : SyncPlanInstance V₁} {I₂ : SyncPlanInstance V₂}
      {I₃ : SyncPlanInstance V₃} {n : ℕ}
      (op : SyncPlanStep I₁ I₂) (rest : ReductionTrace I₂ I₃ n) :
      ReductionTrace I₁ I₃ (n + 1)

namespace ReductionTrace

/-- The terminal instance of a `ReductionTrace` is pipe-free (`main.tex:318`). -/
theorem target_pipes_empty {V₁ V₂ : Type u} {I₁ : SyncPlanInstance V₁}
    {I₂ : SyncPlanInstance V₂} {n : ℕ} (tr : ReductionTrace I₁ I₂ n) :
    I₂.pipes = ∅ := by
  induction tr with
  | done _ hempty => exact hempty
  | step _ _ ih => exact ih

/-- **Phase 3 embedding undo correctness** (`main.tex:314`, `main.tex:319`): undoing all operations
of a reduction trace in reverse order lifts any planar rotation system of the reduced pipe-free
graph `I₂.graph` to a synchronized planar rotation system of `I₁`. -/
theorem undo_embedding {V₁ V₂ : Type u} {I₁ : SyncPlanInstance V₁} {I₂ : SyncPlanInstance V₂}
    {n : ℕ} (tr : ReductionTrace I₁ I₂ n) (M₂ : PlanarRotationSystem I₂.graph) :
    ∃ M₁ : PlanarRotationSystem I₁.graph, ∀ p ∈ I₁.pipes, M₁.RespectsPipe p := by
  induction tr with
  | done I hempty =>
    exact ⟨M₂, fun p hp ↦ (by rw [hempty] at hp; exact hp.elim)⟩
  | step op _ ih =>
    obtain ⟨Mmid, hMmid⟩ := ih M₂
    exact op.undo Mmid hMmid

/-- **Phase 1 + Phase 2 + Phase 3 end-to-end equivalence** (`main.tex:313-320`): an instance `I₁`
admitting a reduction trace to `I₂` is Synchronized Planar if and only if the reduced pipe-free
graph `I₂.graph` admits a genus-zero rotation system. -/
theorem iff_reduced_planar {V₁ V₂ : Type u} {I₁ : SyncPlanInstance V₁} {I₂ : SyncPlanInstance V₂}
    {n : ℕ} (tr : ReductionTrace I₁ I₂ n) :
    IsSynchronizedPlanar I₁ ↔ Nonempty (PlanarRotationSystem I₂.graph) := by
  constructor
  · intro h
    induction tr with
    | done _ _ =>
      rcases h with ⟨M, _⟩; exact ⟨M⟩
    | step op _ ih =>
      exact ih (op.forward h)
  · rintro ⟨M₂⟩
    exact tr.undo_embedding M₂

end ReductionTrace

/-- **Potential-bounded termination of Phase 1** (`main.tex:311-312`): given a family of
Synchronized Planarity instances with a natural-number potential `Φ` (such as total paired vertex
degree) such that every non-empty-pipe instance admits an undoable `SyncPlanStep` strictly
decreasing `Φ`, every instance `I₀` reduces to a pipe-free instance in at most `Φ I₀` steps. -/
theorem exists_bounded_reduction {Idx : Type u} (V : Idx → Type v)
    (inst : ∀ i : Idx, SyncPlanInstance (V i)) (Φ : Idx → ℕ)
    (hstep : ∀ i : Idx, (inst i).pipes ≠ ∅ →
      ∃ j : Idx, Φ j < Φ i ∧ Nonempty (SyncPlanStep (inst i) (inst j))) :
    ∀ i : Idx, ∃ j : Idx, ∃ n : ℕ, n ≤ Φ i ∧ Nonempty (ReductionTrace (inst i) (inst j) n) := by
  intro i
  generalize hB : Φ i = B
  induction B using Nat.strongRecOn generalizing i with
  | _ B ih =>
    by_cases hempty : (inst i).pipes = ∅
    · exact ⟨i, 0, Nat.zero_le B, ⟨ReductionTrace.done (inst i) hempty⟩⟩
    · obtain ⟨j, hlt, ⟨op⟩⟩ := hstep i hempty
      rw [hB] at hlt
      obtain ⟨k, n, hle, ⟨tr⟩⟩ := ih (Φ j) hlt j rfl
      exact ⟨k, n + 1, by omega, ⟨ReductionTrace.step op tr⟩⟩

/-- **Non-degenerate witness for `ReductionTrace` and embedding undo**: on `K₃` with a single
degree-`2` pipe synchronizing vertices `0` and `1`, `SyncPlanStep.ofRemoveDegLeTwo` produces a
1-step `ReductionTrace` to a pipe-free `K₃`, and `ReductionTrace.undo_embedding` lifts an explicit
planar rotation system of `K₃` back to a synchronized planar rotation system satisfying the pipe. -/
theorem exists_nondegenerate_reductionTrace :
    ∃ (I₀ I_red : SyncPlanInstance (Fin 3)),
      I₀.graph = ⊤ ∧ I₀.pipes.Nonempty ∧
      Nonempty (ReductionTrace I₀ I_red 1) ∧ IsSynchronizedPlanar I₀ := by
  let G : SimpleGraph (Fin 3) := ⊤
  let bij : G.neighborSet 0 ≃ G.neighborSet 1 :=
    { toFun := fun ⟨x, hx⟩ ↦
        if h1 : x = 1 then ⟨0, by decide⟩
        else ⟨2, by decide⟩
      invFun := fun ⟨y, hy⟩ ↦
        if h0 : y = 0 then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        fin_cases x
        · exact absurd hx (by decide)
        · simp
        · simp
      right_inv := fun ⟨y, hy⟩ ↦ by
        fin_cases y
        · simp
        · exact absurd hy (by decide)
        · simp }
  let p : Pipe G := ⟨0, 1, by decide, bij⟩
  let I₀ : SyncPlanInstance (Fin 3) :=
    ⟨G, {p}, fun q₁ hq₁ q₂ hq₂ _ ↦ by rw [Set.mem_singleton_iff] at hq₁ hq₂; rw [hq₁, hq₂]⟩
  have hdeg : Nat.card (G.neighborSet 0) ≤ 2 := by
    have hcard : Fintype.card (G.neighborSet 0) = 2 := by decide
    rw [Nat.card_eq_fintype_card, hcard]
  have hrem : (I₀.removePipe p).pipes = ∅ := Set.sdiff_self
  let tr : ReductionTrace I₀ (I₀.removePipe p) 1 :=
    ReductionTrace.step (SyncPlanStep.ofRemoveDegLeTwo I₀ hdeg)
      (ReductionTrace.done (I₀.removePipe p) hrem)
  -- Explicit planar map on `K₃`: every vertex has degree 2 so `rot` swaps its two outgoing darts.
  let rotFun : G.Dart → G.Dart
    | ⟨(0, 1), _⟩ => ⟨(0, 2), by decide⟩
    | ⟨(0, 2), _⟩ => ⟨(0, 1), by decide⟩
    | ⟨(1, 0), _⟩ => ⟨(1, 2), by decide⟩
    | ⟨(1, 2), _⟩ => ⟨(1, 0), by decide⟩
    | ⟨(2, 0), _⟩ => ⟨(2, 1), by decide⟩
    | ⟨(2, 1), _⟩ => ⟨(2, 0), by decide⟩
    | ⟨(0, 0), h⟩ => absurd h (by decide)
    | ⟨(1, 1), h⟩ => absurd h (by decide)
    | ⟨(2, 2), h⟩ => absurd h (by decide)
  have hinv : Function.Involutive rotFun := by
    rintro ⟨⟨a, b⟩, h⟩
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd h (by decide) | rfl
  let rot : Perm G.Dart := hinv.toPerm rotFun
  have hfst : ∀ d : G.Dart, (rot d).fst = d.fst := by
    rintro ⟨⟨a, b⟩, h⟩
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd h (by decide) | rfl
  have hsame : ∀ d₁ d₂ : G.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    rintro ⟨⟨a, b⟩, h1⟩ ⟨⟨c, d⟩, h2⟩ hfst'
    change a = c at hfst'; subst hfst'
    fin_cases a <;> fin_cases b <;> fin_cases d
    all_goals first
      | exact absurd h1 (by decide)
      | exact absurd h2 (by decide)
      | exact Perm.SameCycle.refl _ _
      | exact ⟨1, by rw [zpow_one]; rfl⟩
  have hdart : Nat.card G.Dart = 6 := by
    let e : G.Dart ≃ {x : Fin 3 × Fin 3 // x.1 ≠ x.2} :=
      { toFun := fun d ↦ ⟨(d.fst, d.snd), d.adj⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  have hV : TauCeti.orbitCount rot = 3 := by
    let eV : Quotient (Perm.SameCycle.setoid rot) ≃ Fin 3 :=
      { toFun := Quotient.lift (fun d : G.Dart ↦ d.fst) (fun a b ⟨k, hk⟩ ↦ by
          have hpow : ∀ m : ℤ, ((rot ^ m) a).fst = a.fst := fun m ↦
            Int.induction_on m rfl
              (fun n ih ↦ by
                rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_one, Perm.mul_apply,
                  hfst, ih])
              (fun n ih ↦ by
                rw [show -(n : ℤ) - 1 = -1 + (-n) by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
                have hri : ∀ x, (rot⁻¹ x).fst = x.fst := fun x ↦ by
                  have := hfst (rot⁻¹ x); simpa using this.symm
                rw [hri, ih])
          rw [← hk, hpow k])
        invFun := fun v ↦
          if h : v = 0 then Quotient.mk _ ⟨(0, 1), by decide⟩
          else if h1 : v = 1 then Quotient.mk _ ⟨(1, 0), by decide⟩
          else Quotient.mk _ ⟨(2, 0), by decide⟩
        left_inv := fun q ↦ Quotient.inductionOn q fun ⟨⟨a, b⟩, hab⟩ ↦ by
          fin_cases a <;> fin_cases b
          all_goals first
            | exact absurd hab (by decide)
            | exact Quotient.sound (hsame _ _ rfl)
        right_inv := fun v ↦ by fin_cases v <;> rfl }
    rw [TauCeti.orbitCount_def, Nat.card_congr eV, Nat.card_eq_fintype_card]; decide
  have hE : TauCeti.orbitCount G.dartSymmPerm = 3 := by
    have hpm := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
    rw [hdart] at hpm; omega
  have hF : TauCeti.orbitCount (G.dartSymmPerm * rot) = 2 := by
    rw [TauCeti.orbitCount_mul_comm]
    let f := rot * G.dartSymmPerm
    let faceId : G.Dart → Bool
      | ⟨(0, 1), _⟩ | ⟨(1, 2), _⟩ | ⟨(2, 0), _⟩ => true
      | _ => false
    have hstep : ∀ d : G.Dart, faceId (f d) = faceId d := by
      rintro ⟨⟨a, b⟩, h⟩
      fin_cases a <;> fin_cases b
      all_goals first | exact absurd h (by decide) | rfl
    let eF : Quotient (Perm.SameCycle.setoid f) ≃ Bool :=
      { toFun := Quotient.lift faceId (fun a b ⟨k, hk⟩ ↦ by
          have hpow : ∀ m : ℤ, faceId ((f ^ m) a) = faceId a := fun m ↦
            Int.induction_on m rfl
              (fun n ih ↦ by
                rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_one, Perm.mul_apply,
                  hstep, ih])
              (fun n ih ↦ by
                rw [show -(n : ℤ) - 1 = -1 + (-n) by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
                have hfi : ∀ x, faceId (f⁻¹ x) = faceId x := fun x ↦ by
                  have := hstep (f⁻¹ x); simpa using this.symm
                rw [hfi, ih])
          rw [← hk, hpow k])
        invFun := fun b ↦
          if b then Quotient.mk _ ⟨(0, 1), by decide⟩
          else Quotient.mk _ ⟨(1, 0), by decide⟩
        left_inv := fun q ↦ Quotient.inductionOn q fun ⟨⟨a, b⟩, hab⟩ ↦ by
          fin_cases a <;> fin_cases b
          all_goals first
            | exact absurd hab (by decide)
            | exact Quotient.sound (Perm.SameCycle.refl _ _)
            | exact Quotient.sound ⟨1, by rw [zpow_one]; rfl⟩
            | exact Quotient.sound ⟨2, by
                rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Perm.mul_apply]; rfl⟩
        right_inv := fun b ↦ by cases b <;> rfl }
    rw [TauCeti.orbitCount_def, Nat.card_congr eF, Nat.card_eq_fintype_card]; decide
  let M_map : PlanarMap G := ⟨rot, hfst, hsame, by omega⟩
  have hconn : G.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact SimpleGraph.Adj.reachable hxy
  let M_red : PlanarRotationSystem G :=
    PlanarMap.toPlanarRotationSystem M_map hconn ⟨⟨(0, 1), by decide⟩⟩
  exact ⟨I₀, I₀.removePipe p, rfl, ⟨p, Set.mem_singleton p⟩, ⟨tr⟩, tr.undo_embedding M_red⟩

end ThreePhaseReduction

end Papers.arxiv_2310_20632
