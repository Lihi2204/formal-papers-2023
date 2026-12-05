module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Ovcharov, "OBDD(Join) Proofs Cannot Be
   Balanced", lipics-mfcs-2023-72, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2023.72. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_72.OBDD
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# OBDD(Join, Reordering) Propositional Proof System

This module formalizes the `OBDD(∧, reordering)` and `π-OBDD(∧)` refutational proof systems
(Definition 3), their size, depth, and tree-like predicates, soundness, the clause-set
invariant used in the size-vs-depth trade-off proof, and variable-embedding transport.

## Main definitions

* `Papers.«lipics-mfcs-2023-72».RefutationStep`: clause axiom, conjunction (join), or reordering.
* `Papers.«lipics-mfcs-2023-72».OBDDRefutation`: DAG-like `OBDD(∧, reordering)` refutation of a
  CNF formula.
* `Papers.«lipics-mfcs-2023-72».OBDDRefutation.size`,
  `Papers.«lipics-mfcs-2023-72».OBDDRefutation.depth`: refutation size and depth.
* `Papers.«lipics-mfcs-2023-72».OBDDRefutation.IsTreeLike`,
  `Papers.«lipics-mfcs-2023-72».OBDDRefutation.IsPiOBDDJoin`,
  `Papers.«lipics-mfcs-2023-72».OBDDRefutation.IsOBDDJoin`.
* `Papers.«lipics-mfcs-2023-72».OBDDRefutation.nodeClauses`: the subset of initial clauses
  represented by each node of the refutation DAG.
* `Papers.«lipics-mfcs-2023-72».OBDDRefutation.renamePi`,
  `Papers.«lipics-mfcs-2023-72».OBDDRefutation.pullback`: forward renaming and pullback of
  refutations along an embedding `e : V ↪ W`.

## Main results

* `Papers.«lipics-mfcs-2023-72».OBDDRefutation.eval_iff_forall_nodeClauses`: every node OBDD is
  semantically equivalent to the conjunction of `nodeClauses`.
* `Papers.«lipics-mfcs-2023-72».OBDDRefutation.not_satisfiable`: soundness of `OBDD(∧, reordering)`.
* `Papers.«lipics-mfcs-2023-72».OBDDRefutation.exists_non_reorder_descendant`: following reordering
  edges reaches a non-reordering descendant with the same clause set and no greater depth.
-/

public section

namespace Papers.lipics_mfcs_2023_72

open Cslib.Logic.PL

variable {V W : Type*}

/-- Justification of proof line `k` in an `OBDD(∧, reordering)` refutation of `φ`: either an initial
clause of `φ`, a conjunction (join) of two earlier lines, or a reordering of one earlier line. -/
inductive RefutationStep (φ : CNF V) (k : ℕ) where
  /-- A sink node representing an initial clause of `φ`. -/
  | clause (c : Clause V) (hc : c ∈ φ)
  /-- Conjunction (join) of two earlier proof lines with the same variable ordering. -/
  | join (j₁ j₂ : Fin k)
  /-- Reordering of an earlier proof line to a possibly different variable ordering. -/
  | reorder (j : Fin k)

/-- Validity condition for proof step `s` at node `i` in a refutation. -/
@[expose] def ValidStep {φ : CNF V} {len : ℕ} (obdd : Fin len → OBDD V) (i : Fin len) :
    RefutationStep φ i.val → Prop
  | .clause c _ => ∀ x : V → Bool, (obdd i).eval x = c.eval x
  | .join j₁ j₂ =>
    let u₁ : Fin len := ⟨j₁.val, Nat.lt_trans j₁.isLt i.isLt⟩
    let u₂ : Fin len := ⟨j₂.val, Nat.lt_trans j₂.isLt i.isLt⟩
    (obdd i).order = (obdd u₁).order ∧ (obdd i).order = (obdd u₂).order ∧
      ∀ x : V → Bool, (obdd i).eval x = ((obdd u₁).eval x && (obdd u₂).eval x)
  | .reorder j =>
    let u : Fin len := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
    ∀ x : V → Bool, (obdd i).eval x = (obdd u).eval x

/-- Order preservation for a valid conjunction (join) step. -/
theorem validStep_join_order {φ : CNF V} {len : ℕ} {obdd : Fin len → OBDD V} {i : Fin len}
    {j₁ j₂ : Fin i.val} (hv : ValidStep obdd i (RefutationStep.join (φ := φ) j₁ j₂)) :
    (obdd i).order = (obdd ⟨j₁.val, Nat.lt_trans j₁.isLt i.isLt⟩).order ∧
    (obdd i).order = (obdd ⟨j₂.val, Nat.lt_trans j₂.isLt i.isLt⟩).order :=
  ⟨hv.1, hv.2.1⟩

/-- An `OBDD(∧, reordering)` refutation of a CNF formula `φ` (Definition 3), represented in
topological order as a DAG on `Fin len` whose root derives the identically false OBDD. -/
structure OBDDRefutation (V : Type*) (φ : CNF V) where
  /-- The number of proof lines (nodes in the refutation DAG). -/
  len : ℕ
  /-- The designated source node deriving the contradiction. -/
  root : Fin len
  /-- The OBDD labeling each node. -/
  obdd : Fin len → OBDD V
  /-- The derivation rule applied at each node, referencing only earlier nodes. -/
  step : (i : Fin len) → RefutationStep φ i.val
  /-- Each derivation step is valid according to the `OBDD(∧, reordering)` rules. -/
  valid : ∀ i : Fin len, ValidStep obdd i (step i)
  /-- The root OBDD represents the constant false Boolean function. -/
  root_false : ∀ x : V → Bool, (obdd root).eval x = false

namespace OBDDRefutation

variable {φ : CNF V}

/-- The size of a refutation is the sum of the sizes of all OBDDs in it (Definition 3). -/
@[expose] def size (R : OBDDRefutation V φ) : ℕ :=
  ∑ i : Fin R.len, (R.obdd i).size

/-- Every individual OBDD in a refutation has size at most the total refutation size. -/
theorem obdd_size_le_size (R : OBDDRefutation V φ) (i : Fin R.len) :
    (R.obdd i).size ≤ R.size :=
  Finset.single_le_sum (f := fun j : Fin R.len => (R.obdd j).size)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Every refutation has positive size (at least `1`). -/
theorem size_pos (R : OBDDRefutation V φ) : 1 ≤ R.size :=
  le_trans (R.obdd R.root).size_pos (R.obdd_size_le_size R.root)

/-- The depth of node `i` in the refutation DAG: length of the longest path from `i` to a sink. -/
def nodeDepth (R : OBDDRefutation V φ) (i : Fin R.len) : ℕ :=
  match R.step i with
  | .clause _ _ => 0
  | .reorder j =>
    have hj : j.val < i.val := j.isLt
    R.nodeDepth ⟨j.val, Nat.lt_trans hj i.isLt⟩ + 1
  | .join j₁ j₂ =>
    have hj₁ : j₁.val < i.val := j₁.isLt
    have hj₂ : j₂.val < i.val := j₂.isLt
    max (R.nodeDepth ⟨j₁.val, Nat.lt_trans hj₁ i.isLt⟩)
      (R.nodeDepth ⟨j₂.val, Nat.lt_trans hj₂ i.isLt⟩) + 1
termination_by i.val

/-- Depth equation for a clause node. -/
theorem nodeDepth_clause (R : OBDDRefutation V φ) {i : Fin R.len} {c : Clause V} {hc : c ∈ φ}
    (h : R.step i = .clause c hc) : R.nodeDepth i = 0 := by
  unfold nodeDepth
  rw [h]

/-- Depth equation for a reordering node. -/
theorem nodeDepth_reorder (R : OBDDRefutation V φ) {i : Fin R.len} {j : Fin i.val}
    (h : R.step i = .reorder j) :
    R.nodeDepth i = R.nodeDepth ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ + 1 := by
  conv_lhs => unfold nodeDepth
  rw [h]

/-- Depth equation for a conjunction (join) node. -/
theorem nodeDepth_join (R : OBDDRefutation V φ) {i : Fin R.len} {j₁ j₂ : Fin i.val}
    (h : R.step i = .join j₁ j₂) :
    R.nodeDepth i = max (R.nodeDepth ⟨j₁.val, Nat.lt_trans j₁.isLt i.isLt⟩)
      (R.nodeDepth ⟨j₂.val, Nat.lt_trans j₂.isLt i.isLt⟩) + 1 := by
  conv_lhs => unfold nodeDepth
  rw [h]

/-- The depth of a refutation is the depth of its source (root) node (Definition 3). -/
@[expose] def depth (R : OBDDRefutation V φ) : ℕ :=
  R.nodeDepth R.root

/-- Definitional projection for `depth`. -/
theorem depth_eq (R : OBDDRefutation V φ) : R.depth = R.nodeDepth R.root := rfl

/-- Contribution of node `i` to the indegree of node `u` in the refutation DAG. -/
@[expose] def edgeContrib (R : OBDDRefutation V φ) (i u : Fin R.len) : ℕ :=
  match R.step i with
  | .clause _ _ => 0
  | .reorder j => if j.val = u.val then 1 else 0
  | .join j₁ j₂ => (if j₁.val = u.val then 1 else 0) + (if j₂.val = u.val then 1 else 0)

/-- `edgeContrib` at a clause node. -/
theorem edgeContrib_clause (R : OBDDRefutation V φ) {i u : Fin R.len} {c : Clause V} {hc : c ∈ φ}
    (h : R.step i = .clause c hc) : R.edgeContrib i u = 0 := by
  unfold edgeContrib
  rw [h]

/-- `edgeContrib` at a join node. -/
theorem edgeContrib_join (R : OBDDRefutation V φ) {i u : Fin R.len} {j₁ j₂ : Fin i.val}
    (h : R.step i = .join j₁ j₂) :
    R.edgeContrib i u = (if j₁.val = u.val then 1 else 0) + (if j₂.val = u.val then 1 else 0) := by
  unfold edgeContrib
  rw [h]

/-- The indegree of node `u` in the refutation DAG (number of parent references to `u`). -/
@[expose] def indegree (R : OBDDRefutation V φ) (u : Fin R.len) : ℕ :=
  ∑ i : Fin R.len, R.edgeContrib i u

/-- A refutation is tree-like if the root has indegree `0` and every other node has indegree `1`
(Definition 3). -/
@[expose] def IsTreeLike (R : OBDDRefutation V φ) : Prop :=
  R.indegree R.root = 0 ∧ ∀ u : Fin R.len, u ≠ R.root → R.indegree u = 1

/-- A refutation is a `π-OBDD(∧)` refutation if all OBDDs share the variable order `π` and the
reordering rule is never applied (Definition 3). -/
@[expose] def IsPiOBDDJoin (π : LinearOrder V) (R : OBDDRefutation V φ) : Prop :=
  (∀ i : Fin R.len, (R.obdd i).order = π) ∧
    ∀ i : Fin R.len, match R.step i with | .reorder _ => False | _ => True

/-- A refutation is an `OBDD(∧)` refutation if it is a `π-OBDD(∧)` refutation for some variable
order `π`. -/
@[expose] def IsOBDDJoin (R : OBDDRefutation V φ) : Prop :=
  ∃ π : LinearOrder V, R.IsPiOBDDJoin π

/-- The finite set of initial clauses of `φ` whose conjunction equals the OBDD at node `i`. -/
def nodeClauses [DecidableEq V] (R : OBDDRefutation V φ) (i : Fin R.len) : Finset (Clause V) :=
  match R.step i with
  | .clause c _ => {c}
  | .reorder j =>
    have hj : j.val < i.val := j.isLt
    R.nodeClauses ⟨j.val, Nat.lt_trans hj i.isLt⟩
  | .join j₁ j₂ =>
    have hj₁ : j₁.val < i.val := j₁.isLt
    have hj₂ : j₂.val < i.val := j₂.isLt
    R.nodeClauses ⟨j₁.val, Nat.lt_trans hj₁ i.isLt⟩ ∪
      R.nodeClauses ⟨j₂.val, Nat.lt_trans hj₂ i.isLt⟩
termination_by i.val

/-- Clause-set equation for a clause node. -/
theorem nodeClauses_clause [DecidableEq V] (R : OBDDRefutation V φ) {i : Fin R.len}
    {c : Clause V} {hc : c ∈ φ} (h : R.step i = .clause c hc) :
    R.nodeClauses i = {c} := by
  unfold nodeClauses
  rw [h]

/-- Clause-set equation for a reordering node. -/
theorem nodeClauses_reorder [DecidableEq V] (R : OBDDRefutation V φ) {i : Fin R.len}
    {j : Fin i.val} (h : R.step i = .reorder j) :
    R.nodeClauses i = R.nodeClauses ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := by
  conv_lhs => unfold nodeClauses
  rw [h]

/-- Clause-set equation for a conjunction (join) node. -/
theorem nodeClauses_join [DecidableEq V] (R : OBDDRefutation V φ) {i : Fin R.len}
    {j₁ j₂ : Fin i.val} (h : R.step i = .join j₁ j₂) :
    R.nodeClauses i = R.nodeClauses ⟨j₁.val, Nat.lt_trans j₁.isLt i.isLt⟩ ∪
      R.nodeClauses ⟨j₂.val, Nat.lt_trans j₂.isLt i.isLt⟩ := by
  conv_lhs => unfold nodeClauses
  rw [h]

/-- Every clause in `R.nodeClauses i` belongs to `φ`. -/
theorem mem_of_mem_nodeClauses [DecidableEq V] (R : OBDDRefutation V φ) (i : Fin R.len) :
    ∀ c ∈ R.nodeClauses i, c ∈ φ := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    cases hstep : R.step i with
    | clause c hc =>
      rw [R.nodeClauses_clause hstep]
      intro c' hc'
      rw [Finset.mem_singleton.mp hc']
      exact hc
    | reorder j =>
      rw [R.nodeClauses_reorder hstep]
      exact ih j.val (hi ▸ j.isLt) ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ rfl
    | join j₁ j₂ =>
      rw [R.nodeClauses_join hstep]
      intro c hc
      rcases Finset.mem_union.mp hc with h1 | h2
      · exact ih j₁.val (hi ▸ j₁.isLt) ⟨j₁.val, Nat.lt_trans j₁.isLt i.isLt⟩ rfl c h1
      · exact ih j₂.val (hi ▸ j₂.isLt) ⟨j₂.val, Nat.lt_trans j₂.isLt i.isLt⟩ rfl c h2

/-- Every node's OBDD is semantically equivalent to the conjunction of its `nodeClauses`. -/
theorem eval_iff_forall_nodeClauses [DecidableEq V] (R : OBDDRefutation V φ) (i : Fin R.len)
    (x : V → Bool) :
    (R.obdd i).eval x = true ↔ ∀ c ∈ R.nodeClauses i, c.eval x = true := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    have hval := R.valid i
    cases hstep : R.step i with
    | clause c hc =>
      rw [hstep] at hval
      rw [R.nodeClauses_clause hstep, hval x]
      simp
    | reorder j =>
      rw [hstep] at hval
      rw [R.nodeClauses_reorder hstep, hval x]
      exact ih j.val (hi ▸ j.isLt) ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ rfl
    | join j₁ j₂ =>
      rw [hstep] at hval
      obtain ⟨_, _, heval⟩ := hval
      rw [R.nodeClauses_join hstep, heval x, Bool.and_eq_true]
      rw [ih j₁.val (hi ▸ j₁.isLt) ⟨j₁.val, Nat.lt_trans j₁.isLt i.isLt⟩ rfl,
        ih j₂.val (hi ▸ j₂.isLt) ⟨j₂.val, Nat.lt_trans j₂.isLt i.isLt⟩ rfl]
      simp [or_imp, forall_and]

/-- The clause set at the root of a refutation is unsatisfiable. -/
theorem nodeClauses_root_unsat [DecidableEq V] (R : OBDDRefutation V φ) (x : V → Bool) :
    ¬ ∀ c ∈ R.nodeClauses R.root, c.eval x = true := by
  rw [← R.eval_iff_forall_nodeClauses R.root x, R.root_false x]
  simp

/-- **Soundness**: any formula admitting an `OBDD(∧, reordering)` refutation is unsatisfiable. -/
theorem not_satisfiable (R : OBDDRefutation V φ) : ¬ φ.Satisfiable := by
  classical
  rintro ⟨x, hx⟩
  rw [CNF.eval_eq_true_iff] at hx
  exact R.nodeClauses_root_unsat x fun c hc => hx c (R.mem_of_mem_nodeClauses R.root c hc)

/-- Following reordering edges from any node `i` terminates at a descendant `i'` that is not a
reordering node, with the same clause set and no greater depth. -/
theorem exists_non_reorder_descendant [DecidableEq V] (R : OBDDRefutation V φ) (i : Fin R.len) :
    ∃ i' : Fin R.len,
      R.nodeClauses i' = R.nodeClauses i ∧
      R.nodeDepth i' ≤ R.nodeDepth i ∧
      (match R.step i' with | .reorder _ => False | _ => True) := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    cases hstep : R.step i with
    | clause c hc => exact ⟨i, rfl, le_rfl, by rw [hstep]; trivial⟩
    | join j₁ j₂ => exact ⟨i, rfl, le_rfl, by rw [hstep]; trivial⟩
    | reorder j =>
      let u : Fin R.len := ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
      obtain ⟨i', hcl, hdep, hnr⟩ := ih j.val (hi ▸ j.isLt) u rfl
      refine ⟨i', ?_, ?_, hnr⟩
      · rw [hcl, R.nodeClauses_reorder hstep]
      · rw [R.nodeDepth_reorder hstep]
        exact le_trans hdep (Nat.le_succ _)

/-- Rename all variables of a fixed-order `π-OBDD(∧)` refutation along an embedding `e : V ↪ W`. -/
def renamePi (e : V ↪ W) (πW : LinearOrder W) (R : OBDDRefutation V φ)
    (hπ : R.IsPiOBDDJoin (@LinearOrder.lift' _ _ πW e e.injective)) :
    OBDDRefutation W (φ.relabel e) where
  len := R.len
  root := R.root
  obdd i := (R.obdd i).rename e πW (by
    intro a b hab
    rw [hπ.1 i] at hab
    exact hab)
  step i := match R.step i with
    | .clause c hc => .clause (c.relabel e) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    | .join j₁ j₂ => .join j₁ j₂
    | .reorder j => .reorder j
  valid i := by
    have hv := R.valid i
    cases hstep : R.step i with
    | clause c hc =>
      simp only [hstep, ValidStep] at hv ⊢
      intro x
      rw [OBDD.eval_rename, hv (x ∘ e)]
      simp [Clause.eval_relabel]
    | join j₁ j₂ =>
      simp only [hstep, ValidStep] at hv ⊢
      refine ⟨by simp, by simp, fun x => ?_⟩
      simp only [OBDD.eval_rename]
      exact hv.2.2 (x ∘ e)
    | reorder j =>
      exfalso
      have hnr := hπ.2 i
      rw [hstep] at hnr
      exact hnr
  root_false x := by
    simp only [OBDD.eval_rename]
    exact R.root_false (x ∘ e)

/-- `renamePi` preserves refutation size. -/
theorem size_renamePi (e : V ↪ W) (πW : LinearOrder W) (R : OBDDRefutation V φ)
    (hπ : R.IsPiOBDDJoin (@LinearOrder.lift' _ _ πW e e.injective)) :
    (R.renamePi e πW hπ).size = R.size := by
  unfold size renamePi
  simp only [OBDD.size_rename]

/-- `renamePi` preserves node depth. -/
private theorem nodeDepth_renamePi (e : V ↪ W) (πW : LinearOrder W) (R : OBDDRefutation V φ)
    (hπ : R.IsPiOBDDJoin (@LinearOrder.lift' _ _ πW e e.injective)) (i : Fin R.len) :
    (R.renamePi e πW hπ).nodeDepth i = R.nodeDepth i := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    cases hstep : R.step i with
    | clause c hc =>
      have h1 : (R.renamePi e πW hπ).step i =
          .clause (c.relabel e) (List.mem_map.mpr ⟨c, hc, rfl⟩) := by
        simp [renamePi, hstep]
      rw [(R.renamePi e πW hπ).nodeDepth_clause h1, R.nodeDepth_clause hstep]
    | join j₁ j₂ =>
      have h1 : (R.renamePi e πW hπ).step i = .join j₁ j₂ := by
        simp [renamePi, hstep]
      rw [(R.renamePi e πW hπ).nodeDepth_join h1, R.nodeDepth_join hstep]
      have hd1 := ih j₁.val (hi ▸ j₁.isLt) ⟨j₁.val, Nat.lt_trans j₁.isLt i.isLt⟩ rfl
      have hd2 := ih j₂.val (hi ▸ j₂.isLt) ⟨j₂.val, Nat.lt_trans j₂.isLt i.isLt⟩ rfl
      exact congrArg (· + 1) (congrArg₂ max hd1 hd2)
    | reorder j =>
      exfalso
      have hnr := hπ.2 i
      rw [hstep] at hnr
      exact hnr

/-- `renamePi` preserves refutation depth. -/
theorem depth_renamePi (e : V ↪ W) (πW : LinearOrder W) (R : OBDDRefutation V φ)
    (hπ : R.IsPiOBDDJoin (@LinearOrder.lift' _ _ πW e e.injective)) :
    (R.renamePi e πW hπ).depth = R.depth :=
  R.nodeDepth_renamePi e πW hπ R.root

/-- `renamePi` preserves `IsTreeLike`. -/
theorem isTreeLike_renamePi (e : V ↪ W) (πW : LinearOrder W) (R : OBDDRefutation V φ)
    (hπ : R.IsPiOBDDJoin (@LinearOrder.lift' _ _ πW e e.injective)) (ht : R.IsTreeLike) :
    (R.renamePi e πW hπ).IsTreeLike := by
  have hind : ∀ u : Fin R.len, (R.renamePi e πW hπ).indegree u = R.indegree u := by
    intro u
    unfold indegree
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold edgeContrib
    cases hstep : R.step i <;> simp [renamePi, hstep]
  refine ⟨?_, fun u hu => ?_⟩
  · exact (hind R.root).trans ht.1
  · exact (hind u).trans (ht.2 u hu)

/-- `renamePi` produces a `πW-OBDD(∧)` refutation. -/
theorem isPiOBDDJoin_renamePi (e : V ↪ W) (πW : LinearOrder W) (R : OBDDRefutation V φ)
    (hπ : R.IsPiOBDDJoin (@LinearOrder.lift' _ _ πW e e.injective)) :
    (R.renamePi e πW hπ).IsPiOBDDJoin πW := by
  refine ⟨fun _ => by simp [renamePi], fun i => ?_⟩
  have hnr := hπ.2 i
  cases hstep : R.step i with
  | clause _ _ => simp [renamePi, hstep]
  | join _ _ => simp [renamePi, hstep]
  | reorder _ =>
    rw [hstep] at hnr
    exact False.elim hnr

/-- Pull an arbitrary `OBDD(∧, reordering)` refutation of `φ.relabel e` back to a refutation of `φ`
with identical size and depth. -/
noncomputable def pullback (e : V ↪ W) (R : OBDDRefutation W (φ.relabel e)) :
    OBDDRefutation V φ where
  len := R.len
  root := R.root
  obdd i := (R.obdd i).pullback e
  step i := match R.step i with
    | .clause c hc =>
      have h : ∃ c₀ ∈ φ, c₀.relabel e = c := List.mem_map.mp hc
      .clause h.choose h.choose_spec.1
    | .join j₁ j₂ => .join j₁ j₂
    | .reorder j => .reorder j
  valid i := by
    have hv := R.valid i
    cases hstep : R.step i with
    | clause c hc =>
      simp only [hstep, ValidStep] at hv ⊢
      have h : ∃ c₀ ∈ φ, c₀.relabel e = c := List.mem_map.mp hc
      let c₀ : Clause V := h.choose
      have hc₀ : c₀.relabel e = c := h.choose_spec.2
      intro x
      change ((R.obdd i).pullback e).eval x = c₀.eval x
      rw [OBDD.eval_pullback, hv (extendFalse e x), ← hc₀, Clause.eval_relabel]
      have hcomp : extendFalse e x ∘ e = x := funext (extendFalse_apply e x)
      rw [hcomp]
    | join j₁ j₂ =>
      simp only [hstep, ValidStep] at hv ⊢
      refine ⟨?_, ?_, fun x => ?_⟩
      · rw [OBDD.order_pullback, OBDD.order_pullback, hv.1]
      · rw [OBDD.order_pullback, OBDD.order_pullback, hv.2.1]
      · simp only [OBDD.eval_pullback]
        exact hv.2.2 (extendFalse e x)
    | reorder j =>
      simp only [hstep, ValidStep] at hv ⊢
      intro x
      simp only [OBDD.eval_pullback]
      exact hv (extendFalse e x)
  root_false x := by
    rw [OBDD.eval_pullback]
    exact R.root_false (extendFalse e x)

/-- Pulling back a refutation preserves its size. -/
theorem size_pullback (e : V ↪ W) (R : OBDDRefutation W (φ.relabel e)) :
    (R.pullback e).size = R.size := by
  unfold size pullback
  simp only [OBDD.size_pullback]

/-- Pulling back a refutation preserves node depth. -/
private theorem nodeDepth_pullback (e : V ↪ W) (R : OBDDRefutation W (φ.relabel e))
    (i : Fin R.len) : (R.pullback e).nodeDepth i = R.nodeDepth i := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    cases hstep : R.step i with
    | clause c hc =>
      have h : ∃ c₀ ∈ φ, c₀.relabel e = c := List.mem_map.mp hc
      have h1 : (R.pullback e).step i = .clause h.choose h.choose_spec.1 := by
        simp [pullback, hstep]
      rw [(R.pullback e).nodeDepth_clause h1, R.nodeDepth_clause hstep]
    | reorder j =>
      have h1 : (R.pullback e).step i = .reorder j := by simp [pullback, hstep]
      rw [(R.pullback e).nodeDepth_reorder h1, R.nodeDepth_reorder hstep]
      have hd := ih j.val (hi ▸ j.isLt) ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ rfl
      exact congrArg (· + 1) hd
    | join j₁ j₂ =>
      have h1 : (R.pullback e).step i = .join j₁ j₂ := by simp [pullback, hstep]
      rw [(R.pullback e).nodeDepth_join h1, R.nodeDepth_join hstep]
      have hd1 := ih j₁.val (hi ▸ j₁.isLt) ⟨j₁.val, Nat.lt_trans j₁.isLt i.isLt⟩ rfl
      have hd2 := ih j₂.val (hi ▸ j₂.isLt) ⟨j₂.val, Nat.lt_trans j₂.isLt i.isLt⟩ rfl
      exact congrArg (· + 1) (congrArg₂ max hd1 hd2)

/-- Pulling back a refutation preserves its depth. -/
theorem depth_pullback (e : V ↪ W) (R : OBDDRefutation W (φ.relabel e)) :
    (R.pullback e).depth = R.depth :=
  R.nodeDepth_pullback e R.root

end OBDDRefutation

end Papers.lipics_mfcs_2023_72
