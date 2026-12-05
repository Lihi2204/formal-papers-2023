module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu Besançon,
Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic Abstract Branching
Model", arXiv:2312.07041 (v1), https://arxiv.org/abs/2312.07041v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2312_07041.BranchingTree

/-!
# Pandora's Multi-Variable Branching Model and Restarts

This module formalizes the stochastic abstract branch-and-bound model with restarts and
Pandora's Multi-Variable Branching (PVB) problem of Mexi, Shamsi, Besançon, and Le Bodic
(`arXiv:2312.07041v1`, Section 3.2) under standard Lean axioms:

- Dynamic leaf expansion (`BranchingTree.branchAtLeaf`) preserving node-count and
  branching-variable invariants.
- Non-clairvoyant adaptive decision strategies with restarts (`PVBStrategy`), operational
  semantics (`PVBStrategy.runFrom`, `PVBStrategy.run`, `PVBStrategy.finalTree`,
  `PVBStrategy.nodesUsed`, `PVBStrategy.revealedVars`), and non-clairvoyance
  (`PVBStrategy.run_congr_revealed`).
- Deterministic static-tree realization (`PVBStrategy.ofTree`) and strong-branching simulation
  via restarts (`PVBStrategy.sbStep`, `PVBStrategy.sbRestartThen`).
- Almost-everywhere and expected-cost solvability predicates for Pandora's Multi-Variable
  Branching Problem (`PVBStrategy.ClosesWithin`, `IsAESolvablePVB`, `IsExpectedSolvablePVB`).

## Main declarations

- **Leaf expansion**: `BranchingTree.branchAtLeaf`, `branchAtLeaf_of_not_isLeaf`,
  `nodeCount_branchAtLeaf`, `branchVars_branchAtLeaf`.
- **PVB strategies & non-clairvoyance**: `PVBStrategy`, `PVBStrategy.runFrom`, `PVBStrategy.run`,
  `PVBStrategy.finalTree`, `PVBStrategy.nodesUsed`, `PVBStrategy.revealedVars`,
  `PVBStrategy.used_le_and_subset_runFrom`,
  `PVBStrategy.nodeCount_le_and_branchVars_subset_runFrom`,
  `PVBStrategy.one_le_nodesUsed`, `PVBStrategy.nodeCount_finalTree_le_nodesUsed`,
  `PVBStrategy.branchVars_finalTree_subset_revealedVars`, `PVBStrategy.runFrom_congr_revealed`,
  `PVBStrategy.run_congr_revealed`, `PVBStrategy.finalTree_congr_revealed`,
  `PVBStrategy.nodesUsed_congr_revealed`, `PVBStrategy.revealedVars_congr_revealed`.
- **Static realization & strong-branching simulation**: `PVBStrategy.ofTree`,
  `PVBStrategy.runFrom_ofTree`, `PVBStrategy.run_ofTree`, `PVBStrategy.sbStep`,
  `PVBStrategy.runFrom_sbStep`, `PVBStrategy.sbRestartThen`, `PVBStrategy.runFrom_sbRestartThen`,
  `PVBStrategy.run_sbRestartThen`, `PVBStrategy.finalTree_sbRestartThen_ofTree`,
  `PVBStrategy.nodesUsed_sbRestartThen_ofTree`, `PVBStrategy.revealedVars_sbRestartThen_ofTree`.
- **PVB solvability**: `PVBStrategy.ClosesWithin`, `IsAESolvablePVB`, `IsExpectedSolvablePVB`.

## Source correspondence

Corresponds to `arXiv:2312.07041v1` (`dynamiclookahead.tex`):
- Section 3.2 (restarts preserving node counts and observed dual gains; Definition 2, Pandora's
  Multi-Variable Branching Problem): `BranchingTree.branchAtLeaf`, `PVBStrategy`,
  `PVBStrategy.run`, `PVBStrategy.run_congr_revealed`, `PVBStrategy.ofTree`,
  `PVBStrategy.sbRestartThen`, `PVBStrategy.ClosesWithin`, `IsAESolvablePVB`,
  `IsExpectedSolvablePVB`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

/-! ### Restarts, strong-branching simulation, and Pandora's MVB problem -/

section PVB

variable {V : Type*}

/-- Expands the leaf of `T` at path `p` by branching on variable `j` with two new leaf children;
returns `T` unchanged if `p` is not a leaf of `T`. -/
def BranchingTree.branchAtLeaf : BranchingTree V → List Bool → V → BranchingTree V
  | .leaf, [], j => .branch j .leaf .leaf
  | .leaf, _ :: _, _ => .leaf
  | .branch k L R, [], _ => .branch k L R
  | .branch k L R, false :: p, j => .branch k (L.branchAtLeaf p j) R
  | .branch k L R, true :: p, j => .branch k L (R.branchAtLeaf p j)

@[simp, grind =] lemma branchAtLeaf_leaf_nil (j : V) :
    (.leaf : BranchingTree V).branchAtLeaf [] j = .branch j .leaf .leaf := by rfl

@[simp, grind =] lemma branchAtLeaf_leaf_cons (b : Bool) (p : List Bool) (j : V) :
    (.leaf : BranchingTree V).branchAtLeaf (b :: p) j = .leaf := by rfl

@[simp, grind =] lemma branchAtLeaf_branch_nil (k : V) (L R : BranchingTree V) (j : V) :
    (BranchingTree.branch k L R).branchAtLeaf [] j = .branch k L R := by rfl

@[simp, grind =] lemma branchAtLeaf_branch_false_cons (k : V) (L R : BranchingTree V)
    (p : List Bool) (j : V) : (BranchingTree.branch k L R).branchAtLeaf (false :: p) j =
      .branch k (L.branchAtLeaf p j) R := by rfl

@[simp, grind =] lemma branchAtLeaf_branch_true_cons (k : V) (L R : BranchingTree V)
    (p : List Bool) (j : V) : (BranchingTree.branch k L R).branchAtLeaf (true :: p) j =
      .branch k L (R.branchAtLeaf p j) := by rfl

/-- If `p` is not a leaf of `T`, `T.branchAtLeaf p j` returns `T` unchanged. -/
theorem branchAtLeaf_of_not_isLeaf {T : BranchingTree V} {p : List Bool} (h : ¬ T.IsLeaf p)
    (j : V) : T.branchAtLeaf p j = T := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => exact False.elim (h (by simp))
    | cons _ _ => simp
  | branch _ _ _ ihL ihR =>
    cases p with
    | nil => simp
    | cons b q =>
      cases b with
      | false => simp [ihL fun hq ↦ h (by simpa using hq)]
      | true => simp [ihR fun hq ↦ h (by simpa using hq)]

/-- Branching at a leaf `p` of `T` adds two new child leaves, increasing `nodeCount` by `2`. -/
theorem nodeCount_branchAtLeaf {T : BranchingTree V} {p : List Bool} (h : T.IsLeaf p) (j : V) :
    (T.branchAtLeaf p j).nodeCount = T.nodeCount + 2 := by
  induction T generalizing p with
  | leaf => obtain rfl : p = [] := isLeaf_leaf_iff.mp h; simp
  | branch k L R ihL ihR =>
    cases p with
    | nil => exact False.elim (isLeaf_branch_nil k L R h)
    | cons b q =>
      cases b with
      | false =>
        simp only [branchAtLeaf_branch_false_cons, nodeCount_branch,
          ihL ((isLeaf_branch_false_cons k L R q).mp h)]; omega
      | true =>
        simp only [branchAtLeaf_branch_true_cons, nodeCount_branch,
          ihR ((isLeaf_branch_true_cons k L R q).mp h)]; omega

/-- Branching at a leaf `p` of `T` on variable `j` inserts `j` into `T.branchVars`. -/
theorem branchVars_branchAtLeaf {T : BranchingTree V} {p : List Bool} (h : T.IsLeaf p) (j : V) :
    (T.branchAtLeaf p j).branchVars = insert j T.branchVars := by
  induction T generalizing p with
  | leaf => obtain rfl : p = [] := isLeaf_leaf_iff.mp h; simp
  | branch k L R ihL ihR =>
    cases p with
    | nil => exact False.elim (isLeaf_branch_nil k L R h)
    | cons b q =>
      cases b with
      | false => ext v; simp [ihL ((isLeaf_branch_false_cons k L R q).mp h)]; tauto
      | true => ext v; simp [ihR ((isLeaf_branch_true_cons k L R q).mp h)]; tauto

/-- Non-clairvoyant adaptive decision tree for Pandora's Multi-Variable Branching (PVB) with
restarts: each `branch` operation at a leaf reveals `(l j, r j)` to its continuation, and
`restart` resets the active tree to `.leaf` while keeping prior node evaluations and revealed
gains. -/
inductive PVBStrategy (V : Type*) : Type _
  /-- Halt and return the current active branching tree. -/
  | stop : PVBStrategy V
  /-- Discard all branched nodes back to the root leaf while keeping `nodesUsed` and
  `revealedVars`. -/
  | restart (next : PVBStrategy V) : PVBStrategy V
  /-- Branch on variable `j` at leaf path `leafPath`, revealing `(l j, r j)` to `next`. -/
  | branch (leafPath : List Bool) (j : V) (next : ℝ × ℝ → PVBStrategy V) : PVBStrategy V

/-- Executes a PVB strategy from active state `(T, used, rev)` under true variable dual gains
`(l, r)`, returning `(finalTree, nodesUsed, revealedVars)`. -/
def PVBStrategy.runFrom (l r : V → ℝ) :
    PVBStrategy V → BranchingTree V → ℕ → Set V → BranchingTree V × ℕ × Set V
  | .stop, T, used, rev => (T, used, rev)
  | .restart next, _, used, rev => next.runFrom l r .leaf used rev
  | .branch p j next, T, used, rev =>
    if T.IsLeaf p then
      (next (l j, r j)).runFrom l r (T.branchAtLeaf p j) (used + 2) (insert j rev)
    else (T, used, rev)

@[simp, grind =] theorem PVBStrategy.runFrom_stop (l r : V → ℝ) (T : BranchingTree V) (used : ℕ)
    (rev : Set V) : PVBStrategy.stop.runFrom l r T used rev = (T, used, rev) := by rfl

@[simp, grind =] theorem PVBStrategy.runFrom_restart (l r : V → ℝ) (next : PVBStrategy V)
    (T : BranchingTree V) (used : ℕ) (rev : Set V) :
    (PVBStrategy.restart next).runFrom l r T used rev = next.runFrom l r .leaf used rev := by rfl

/-- Definitional unfolding of `PVBStrategy.runFrom` on `branch p j next`. -/
theorem PVBStrategy.runFrom_branch (l r : V → ℝ) (p : List Bool) (j : V)
    (next : ℝ × ℝ → PVBStrategy V) (T : BranchingTree V) (used : ℕ) (rev : Set V) :
    (PVBStrategy.branch p j next).runFrom l r T used rev =
      if T.IsLeaf p then
        (next (l j, r j)).runFrom l r (T.branchAtLeaf p j) (used + 2) (insert j rev)
      else (T, used, rev) := by rfl

/-- `runFrom` step on `branch p j next` when `p` is a leaf of `T`. -/
theorem PVBStrategy.runFrom_branch_of_isLeaf (l r : V → ℝ) {p : List Bool} (j : V)
    (next : ℝ × ℝ → PVBStrategy V) {T : BranchingTree V} (h : T.IsLeaf p) (used : ℕ)
    (rev : Set V) : (PVBStrategy.branch p j next).runFrom l r T used rev =
      (next (l j, r j)).runFrom l r (T.branchAtLeaf p j) (used + 2) (insert j rev) := by
  simp [PVBStrategy.runFrom_branch, h]

/-- `runFrom` step on `branch p j next` when `p` is not a leaf of `T`. -/
theorem PVBStrategy.runFrom_branch_of_not_isLeaf (l r : V → ℝ) {p : List Bool} (j : V)
    (next : ℝ × ℝ → PVBStrategy V) {T : BranchingTree V} (h : ¬ T.IsLeaf p) (used : ℕ)
    (rev : Set V) : (PVBStrategy.branch p j next).runFrom l r T used rev = (T, used, rev) := by
  simp [PVBStrategy.runFrom_branch, h]

/-- Full execution of a PVB strategy `π` starting from `(.leaf, 1, ∅)`. -/
def PVBStrategy.run (π : PVBStrategy V) (l r : V → ℝ) : BranchingTree V × ℕ × Set V :=
  π.runFrom l r .leaf 1 ∅

/-- Definitional unfolding of `PVBStrategy.run`. -/
theorem PVBStrategy.run_def (π : PVBStrategy V) (l r : V → ℝ) :
    π.run l r = π.runFrom l r .leaf 1 ∅ := by rfl

@[simp, grind =] theorem PVBStrategy.run_stop (l r : V → ℝ) :
    PVBStrategy.stop.run l r = (.leaf, 1, ∅) := by rfl

/-- Final branching tree produced by PVB strategy `π` under dual gains `(l, r)`. -/
def PVBStrategy.finalTree (π : PVBStrategy V) (l r : V → ℝ) : BranchingTree V := (π.run l r).1

/-- Definitional unfolding of `PVBStrategy.finalTree`. -/
theorem PVBStrategy.finalTree_def (π : PVBStrategy V) (l r : V → ℝ) :
    π.finalTree l r = (π.run l r).1 := by rfl

/-- Total number of nodes created during execution of `π` under `(l, r)`, including restarted
nodes. -/
def PVBStrategy.nodesUsed (π : PVBStrategy V) (l r : V → ℝ) : ℕ := (π.run l r).2.1

/-- Definitional unfolding of `PVBStrategy.nodesUsed`. -/
theorem PVBStrategy.nodesUsed_def (π : PVBStrategy V) (l r : V → ℝ) :
    π.nodesUsed l r = (π.run l r).2.1 := by rfl

/-- Set of variables branched on (hence having revealed dual gains) during execution of `π`. -/
def PVBStrategy.revealedVars (π : PVBStrategy V) (l r : V → ℝ) : Set V := (π.run l r).2.2

/-- Definitional unfolding of `PVBStrategy.revealedVars`. -/
theorem PVBStrategy.revealedVars_def (π : PVBStrategy V) (l r : V → ℝ) :
    π.revealedVars l r = (π.run l r).2.2 := by rfl

@[simp, grind =] theorem PVBStrategy.finalTree_stop (l r : V → ℝ) :
    (PVBStrategy.stop : PVBStrategy V).finalTree l r = .leaf := by rfl

@[simp, grind =] theorem PVBStrategy.nodesUsed_stop (l r : V → ℝ) :
    (PVBStrategy.stop : PVBStrategy V).nodesUsed l r = 1 := by rfl

@[simp, grind =] theorem PVBStrategy.revealedVars_stop (l r : V → ℝ) :
    (PVBStrategy.stop : PVBStrategy V).revealedVars l r = ∅ := by rfl

/-- Monotonicity of cumulative node count and revealed variable set along
`PVBStrategy.runFrom`. -/
theorem PVBStrategy.used_le_and_subset_runFrom (l r : V → ℝ) (π : PVBStrategy V)
    (T : BranchingTree V) (used : ℕ) (rev : Set V) :
    used ≤ (π.runFrom l r T used rev).2.1 ∧ rev ⊆ (π.runFrom l r T used rev).2.2 := by
  induction π generalizing T used rev with
  | stop => simp
  | restart _ ih => simpa using ih .leaf used rev
  | branch p j next ih =>
    by_cases hp : T.IsLeaf p
    · rw [PVBStrategy.runFrom_branch_of_isLeaf l r j next hp]
      obtain ⟨h1, h2⟩ := ih (l j, r j) (T.branchAtLeaf p j) (used + 2) (insert j rev)
      exact ⟨by omega, (Set.subset_insert j rev).trans h2⟩
    · rw [PVBStrategy.runFrom_branch_of_not_isLeaf l r j next hp]
      exact ⟨le_rfl, Set.Subset.rfl⟩

/-- Execution of `runFrom` preserves `T.nodeCount ≤ used` and `T.branchVars ⊆ rev`. -/
theorem PVBStrategy.nodeCount_le_and_branchVars_subset_runFrom (l r : V → ℝ) (π : PVBStrategy V)
    {T : BranchingTree V} {used : ℕ} {rev : Set V}
    (hnode : T.nodeCount ≤ used) (hvars : T.branchVars ⊆ rev) :
    (π.runFrom l r T used rev).1.nodeCount ≤ (π.runFrom l r T used rev).2.1 ∧
      (π.runFrom l r T used rev).1.branchVars ⊆ (π.runFrom l r T used rev).2.2 := by
  induction π generalizing T used rev with
  | stop => exact ⟨hnode, hvars⟩
  | restart _ ih =>
    exact ih (by simpa using (one_le_nodeCount T).trans hnode) (by simp)
  | branch p j next ih =>
    by_cases hp : T.IsLeaf p
    · rw [PVBStrategy.runFrom_branch_of_isLeaf l r j next hp]
      exact ih (l j, r j) (by rw [nodeCount_branchAtLeaf hp]; omega)
        (by rw [branchVars_branchAtLeaf hp]; exact Set.insert_subset_insert hvars)
    · rw [PVBStrategy.runFrom_branch_of_not_isLeaf l r j next hp]; exact ⟨hnode, hvars⟩

/-- Every PVB strategy evaluates at least `1` node. -/
theorem PVBStrategy.one_le_nodesUsed (π : PVBStrategy V) (l r : V → ℝ) : 1 ≤ π.nodesUsed l r := by
  rw [PVBStrategy.nodesUsed_def, PVBStrategy.run_def]
  exact (PVBStrategy.used_le_and_subset_runFrom l r π .leaf 1 ∅).1

/-- Total nodes used by `π` always upper-bounds the node count of its final tree. -/
theorem PVBStrategy.nodeCount_finalTree_le_nodesUsed (π : PVBStrategy V) (l r : V → ℝ) :
    (π.finalTree l r).nodeCount ≤ π.nodesUsed l r := by
  rw [PVBStrategy.finalTree_def, PVBStrategy.nodesUsed_def, PVBStrategy.run_def]
  exact (PVBStrategy.nodeCount_le_and_branchVars_subset_runFrom l r π (by simp) (by simp)).1

/-- Every variable appearing in `π.finalTree l r` was revealed during execution of `π`. -/
theorem PVBStrategy.branchVars_finalTree_subset_revealedVars (π : PVBStrategy V) (l r : V → ℝ) :
    (π.finalTree l r).branchVars ⊆ π.revealedVars l r := by
  rw [PVBStrategy.finalTree_def, PVBStrategy.revealedVars_def, PVBStrategy.run_def]
  exact (PVBStrategy.nodeCount_le_and_branchVars_subset_runFrom l r π (by simp) (by simp)).2

/-- Non-clairvoyance of `PVBStrategy.runFrom`: execution depends only on revealed variable
gains. -/
theorem PVBStrategy.runFrom_congr_revealed {l₁ r₁ l₂ r₂ : V → ℝ} (π : PVBStrategy V)
    (T : BranchingTree V) (used : ℕ) (rev : Set V)
    (h : ∀ j ∈ (π.runFrom l₁ r₁ T used rev).2.2, l₁ j = l₂ j ∧ r₁ j = r₂ j) :
    π.runFrom l₁ r₁ T used rev = π.runFrom l₂ r₂ T used rev := by
  induction π generalizing T used rev with
  | stop => simp
  | restart _ ih => simpa using ih .leaf used rev (by simpa using h)
  | branch p j next ih =>
    by_cases hp : T.IsLeaf p
    · rw [PVBStrategy.runFrom_branch_of_isLeaf l₁ r₁ j next hp,
          PVBStrategy.runFrom_branch_of_isLeaf l₂ r₂ j next hp]
      rw [PVBStrategy.runFrom_branch_of_isLeaf l₁ r₁ j next hp] at h
      have hj_mem := (PVBStrategy.used_le_and_subset_runFrom l₁ r₁ (next (l₁ j, r₁ j))
        (T.branchAtLeaf p j) (used + 2) (insert j rev)).2 (Set.mem_insert j rev)
      obtain ⟨hlj, hrj⟩ := h j hj_mem
      rw [← hlj, ← hrj]
      exact ih (l₁ j, r₁ j) (T.branchAtLeaf p j) (used + 2) (insert j rev) h
    · simp [PVBStrategy.runFrom_branch_of_not_isLeaf, hp]

/-- Non-clairvoyance of PVB strategies: if `(l₁, r₁)` and `(l₂, r₂)` agree on every variable in
`π.revealedVars l₁ r₁`, then `π.run l₁ r₁ = π.run l₂ r₂`. -/
theorem PVBStrategy.run_congr_revealed {l₁ r₁ l₂ r₂ : V → ℝ} {π : PVBStrategy V}
    (h : ∀ j ∈ π.revealedVars l₁ r₁, l₁ j = l₂ j ∧ r₁ j = r₂ j) :
    π.run l₁ r₁ = π.run l₂ r₂ := by
  rw [PVBStrategy.run_def, PVBStrategy.run_def]
  rw [PVBStrategy.revealedVars_def, PVBStrategy.run_def] at h
  exact PVBStrategy.runFrom_congr_revealed π .leaf 1 ∅ h

/-- Non-clairvoyance for `PVBStrategy.finalTree`. -/
theorem PVBStrategy.finalTree_congr_revealed {l₁ r₁ l₂ r₂ : V → ℝ} {π : PVBStrategy V}
    (h : ∀ j ∈ π.revealedVars l₁ r₁, l₁ j = l₂ j ∧ r₁ j = r₂ j) :
    π.finalTree l₁ r₁ = π.finalTree l₂ r₂ := by
  rw [PVBStrategy.finalTree_def, PVBStrategy.finalTree_def, PVBStrategy.run_congr_revealed h]

/-- Non-clairvoyance for `PVBStrategy.nodesUsed`. -/
theorem PVBStrategy.nodesUsed_congr_revealed {l₁ r₁ l₂ r₂ : V → ℝ} {π : PVBStrategy V}
    (h : ∀ j ∈ π.revealedVars l₁ r₁, l₁ j = l₂ j ∧ r₁ j = r₂ j) :
    π.nodesUsed l₁ r₁ = π.nodesUsed l₂ r₂ := by
  rw [PVBStrategy.nodesUsed_def, PVBStrategy.nodesUsed_def, PVBStrategy.run_congr_revealed h]

/-- Non-clairvoyance for `PVBStrategy.revealedVars`. -/
theorem PVBStrategy.revealedVars_congr_revealed {l₁ r₁ l₂ r₂ : V → ℝ} {π : PVBStrategy V}
    (h : ∀ j ∈ π.revealedVars l₁ r₁, l₁ j = l₂ j ∧ r₁ j = r₂ j) :
    π.revealedVars l₁ r₁ = π.revealedVars l₂ r₂ := by
  rw [PVBStrategy.revealedVars_def, PVBStrategy.revealedVars_def,
    PVBStrategy.run_congr_revealed h]

private def graftAt (p : List Bool) : BranchingTree V → PVBStrategy V → PVBStrategy V
  | .leaf, cont => cont
  | .branch j L R, cont =>
    .branch p j (fun _ ↦ graftAt (p ++ [false]) L (graftAt (p ++ [true]) R cont))

private inductive IsLeafContext : List Bool → (BranchingTree V → BranchingTree V) → Prop
  | nil : IsLeafContext [] id
  | cons_false {p C} (k : V) (R : BranchingTree V) :
      IsLeafContext p C → IsLeafContext (false :: p) (fun X ↦ .branch k (C X) R)
  | cons_true {p C} (k : V) (L : BranchingTree V) :
      IsLeafContext p C → IsLeafContext (true :: p) (fun X ↦ .branch k L (C X))

private lemma IsLeafContext.snoc_false {p C} (h : IsLeafContext p C) (j : V)
    (R : BranchingTree V) : IsLeafContext (p ++ [false]) (fun X ↦ C (.branch j X R)) := by
  induction h with
  | nil => exact .cons_false j R .nil
  | cons_false k TR _ ih => exact .cons_false k TR ih
  | cons_true k TL _ ih => exact .cons_true k TL ih

private lemma IsLeafContext.snoc_true {p C} (h : IsLeafContext p C) (j : V)
    (L : BranchingTree V) : IsLeafContext (p ++ [true]) (fun X ↦ C (.branch j L X)) := by
  induction h with
  | nil => exact .cons_true j L .nil
  | cons_false k TR _ ih => exact .cons_false k TR ih
  | cons_true k TL _ ih => exact .cons_true k TL ih

private lemma IsLeafContext.isLeaf {p C} (h : IsLeafContext (V := V) p C) :
    (C .leaf).IsLeaf p := by
  induction h with
  | nil => simp
  | cons_false _ _ _ ih => simpa using ih
  | cons_true _ _ _ ih => simpa using ih

private lemma IsLeafContext.branchAtLeaf {p C} (h : IsLeafContext p C) (j : V) :
    (C .leaf).branchAtLeaf p j = C (.branch j .leaf .leaf) := by
  induction h with
  | nil => simp
  | cons_false _ _ _ ih => simp [ih]
  | cons_true _ _ _ ih => simp [ih]

private lemma runFrom_graftAt (l r : V → ℝ) (S : BranchingTree V) {p C}
    (hC : IsLeafContext p C) (cont : PVBStrategy V) (used : ℕ) (rev : Set V) :
    (graftAt p S cont).runFrom l r (C .leaf) used rev =
      cont.runFrom l r (C S) (used + 2 * S.branchCount) (rev ∪ S.branchVars) := by
  induction S generalizing p C cont used rev with
  | leaf => simp [graftAt]
  | branch j L R ihL ihR =>
    simp only [graftAt]
    rw [PVBStrategy.runFrom_branch_of_isLeaf l r j _ hC.isLeaf, hC.branchAtLeaf j,
        ihL (hC.snoc_false j .leaf) (graftAt (p ++ [true]) R cont) (used + 2) (insert j rev),
        ihR (hC.snoc_true j L) cont (used + 2 + 2 * L.branchCount)
          (insert j rev ∪ L.branchVars)]
    have hcnt : used + 2 + 2 * L.branchCount + 2 * R.branchCount =
        used + 2 * (BranchingTree.branch j L R).branchCount := by
      simp only [branchCount_branch]; omega
    have hset : insert j rev ∪ L.branchVars ∪ R.branchVars =
        rev ∪ (BranchingTree.branch j L R).branchVars := by
      ext v; simp only [Set.mem_union, Set.mem_insert_iff, branchVars_branch]; tauto
    rw [hcnt, hset]

/-- Restart-free PVB strategy that deterministically constructs a fixed branching tree `T`. -/
def PVBStrategy.ofTree (T : BranchingTree V) : PVBStrategy V := graftAt [] T .stop

/-- Running `PVBStrategy.ofTree T` from `(.leaf, used, rev)` builds `T` using `2 * T.branchCount`
additional nodes and revealing `T.branchVars`. -/
theorem PVBStrategy.runFrom_ofTree (l r : V → ℝ) (T : BranchingTree V) (used : ℕ) (rev : Set V) :
    (PVBStrategy.ofTree T).runFrom l r .leaf used rev =
      (T, used + 2 * T.branchCount, rev ∪ T.branchVars) := by
  simpa [PVBStrategy.ofTree] using runFrom_graftAt l r T IsLeafContext.nil .stop used rev

@[simp, grind =] theorem PVBStrategy.run_ofTree (T : BranchingTree V) (l r : V → ℝ) :
    (PVBStrategy.ofTree T).run l r = (T, T.nodeCount, T.branchVars) := by
  rw [PVBStrategy.run_def, PVBStrategy.runFrom_ofTree]
  simp [Nat.add_comm 1 (2 * T.branchCount), nodeCount_eq_two_mul_branchCount_add_one T]

@[simp, grind =] theorem PVBStrategy.finalTree_ofTree (T : BranchingTree V) (l r : V → ℝ) :
    (PVBStrategy.ofTree T).finalTree l r = T := by simp [PVBStrategy.finalTree_def]

@[simp, grind =] theorem PVBStrategy.nodesUsed_ofTree (T : BranchingTree V) (l r : V → ℝ) :
    (PVBStrategy.ofTree T).nodesUsed l r = T.nodeCount := by simp [PVBStrategy.nodesUsed_def]

@[simp, grind =] theorem PVBStrategy.revealedVars_ofTree (T : BranchingTree V) (l r : V → ℝ) :
    (PVBStrategy.ofTree T).revealedVars l r = T.branchVars := by
  simp [PVBStrategy.revealedVars_def]

/-- Single strong-branching probe at `.leaf`: branches on variable `j` at root `[]` to observe
`(l j, r j)`, immediately restarts to `.leaf`, and continues with `next`. -/
def PVBStrategy.sbStep (j : V) (next : ℝ × ℝ → PVBStrategy V) : PVBStrategy V :=
  .branch [] j (fun gains ↦ .restart (next gains))

@[simp, grind =] theorem PVBStrategy.runFrom_sbStep (l r : V → ℝ) (j : V)
    (next : ℝ × ℝ → PVBStrategy V) (used : ℕ) (rev : Set V) :
    (PVBStrategy.sbStep j next).runFrom l r .leaf used rev =
      (next (l j, r j)).runFrom l r .leaf (used + 2) (insert j rev) := by
  simp [PVBStrategy.sbStep, PVBStrategy.runFrom_branch]

/-- Strong-branching simulation strategy: sequentially probes each candidate `j` in `cands` at
the root `[]` followed by a restart, recording `(j, l j, r j)`, and finally runs `build` on the
list of observed variable-gain triples. -/
def PVBStrategy.sbRestartThen : List V → (List (V × ℝ × ℝ) → PVBStrategy V) → PVBStrategy V
  | [], build => build []
  | j :: js, build =>
    PVBStrategy.sbStep j (fun gains ↦ sbRestartThen js (fun rest ↦ build ((j, gains) :: rest)))

@[simp, grind =] theorem PVBStrategy.sbRestartThen_nil
    (build : List (V × ℝ × ℝ) → PVBStrategy V) :
    PVBStrategy.sbRestartThen [] build = build [] := by rfl

/-- Cons unfolding of `PVBStrategy.sbRestartThen`. -/
theorem PVBStrategy.sbRestartThen_cons (j : V) (js : List V)
    (build : List (V × ℝ × ℝ) → PVBStrategy V) :
    PVBStrategy.sbRestartThen (j :: js) build = PVBStrategy.sbStep j (fun gains ↦
      PVBStrategy.sbRestartThen js (fun rest ↦ build ((j, gains) :: rest))) := by rfl

/-- Executing `PVBStrategy.sbRestartThen cands build` from `(.leaf, used, rev)` adds
`2 * cands.length` nodes, reveals all candidates in `cands`, and runs `build` on
`cands.map (fun j ↦ (j, l j, r j))` from `.leaf`. -/
theorem PVBStrategy.runFrom_sbRestartThen (l r : V → ℝ) (cands : List V)
    (build : List (V × ℝ × ℝ) → PVBStrategy V) (used : ℕ) (rev : Set V) :
    (PVBStrategy.sbRestartThen cands build).runFrom l r .leaf used rev =
      (build (cands.map (fun j ↦ (j, l j, r j)))).runFrom l r .leaf
        (used + 2 * cands.length) (rev ∪ {j | j ∈ cands}) := by
  induction cands generalizing build used rev with
  | nil => simp
  | cons j js ih =>
    rw [PVBStrategy.sbRestartThen_cons, PVBStrategy.runFrom_sbStep, ih]
    have hcnt : used + 2 + 2 * js.length = used + 2 * (j :: js).length := by
      simp only [List.length_cons]; omega
    have hset : insert j rev ∪ {k | k ∈ js} = rev ∪ {k | k ∈ j :: js} := by ext v; simp; tauto
    rw [hcnt, hset]; rfl

/-- Full execution of `PVBStrategy.sbRestartThen cands build`. -/
theorem PVBStrategy.run_sbRestartThen (l r : V → ℝ) (cands : List V)
    (build : List (V × ℝ × ℝ) → PVBStrategy V) :
    (PVBStrategy.sbRestartThen cands build).run l r =
      (build (cands.map (fun j ↦ (j, l j, r j)))).runFrom l r .leaf
        (1 + 2 * cands.length) {j | j ∈ cands} := by
  simpa [PVBStrategy.run_def] using PVBStrategy.runFrom_sbRestartThen l r cands build 1 ∅

@[simp] theorem PVBStrategy.finalTree_sbRestartThen_ofTree (cands : List V)
    (chooseTree : List (V × ℝ × ℝ) → BranchingTree V) (l r : V → ℝ) :
    (PVBStrategy.sbRestartThen cands
        (fun obs ↦ PVBStrategy.ofTree (chooseTree obs))).finalTree l r =
      chooseTree (cands.map (fun j ↦ (j, l j, r j))) := by
  rw [PVBStrategy.finalTree_def, PVBStrategy.run_sbRestartThen, PVBStrategy.runFrom_ofTree]

@[simp] theorem PVBStrategy.nodesUsed_sbRestartThen_ofTree (cands : List V)
    (chooseTree : List (V × ℝ × ℝ) → BranchingTree V) (l r : V → ℝ) :
    (PVBStrategy.sbRestartThen cands
        (fun obs ↦ PVBStrategy.ofTree (chooseTree obs))).nodesUsed l r =
      (chooseTree (cands.map (fun j ↦ (j, l j, r j)))).nodeCount + 2 * cands.length := by
  rw [PVBStrategy.nodesUsed_def, PVBStrategy.run_sbRestartThen, PVBStrategy.runFrom_ofTree]
  have h :=
    nodeCount_eq_two_mul_branchCount_add_one (chooseTree (cands.map (fun j ↦ (j, l j, r j))))
  dsimp only; omega

@[simp] theorem PVBStrategy.revealedVars_sbRestartThen_ofTree (cands : List V)
    (chooseTree : List (V × ℝ × ℝ) → BranchingTree V) (l r : V → ℝ) :
    (PVBStrategy.sbRestartThen cands
        (fun obs ↦ PVBStrategy.ofTree (chooseTree obs))).revealedVars l r =
      {j | j ∈ cands} ∪ (chooseTree (cands.map (fun j ↦ (j, l j, r j)))).branchVars := by
  rw [PVBStrategy.revealedVars_def, PVBStrategy.run_sbRestartThen, PVBStrategy.runFrom_ofTree]

/-- Predicate that PVB strategy `π` closes target gap `G` under `(l, r)` using at most `k`
nodes. -/
def PVBStrategy.ClosesWithin (π : PVBStrategy V) (l r : V → ℝ) (G : ℝ) (k : ℕ) : Prop :=
  (π.finalTree l r).ClosesGap l r G ∧ π.nodesUsed l r ≤ k

/-- Definitional unfolding of `PVBStrategy.ClosesWithin`. -/
theorem PVBStrategy.closesWithin_def (π : PVBStrategy V) (l r : V → ℝ) (G : ℝ) (k : ℕ) :
    π.ClosesWithin l r G k = ((π.finalTree l r).ClosesGap l r G ∧ π.nodesUsed l r ≤ k) := by rfl

@[simp, grind =] theorem PVBStrategy.closesWithin_iff {π : PVBStrategy V} {l r : V → ℝ} {G : ℝ}
    {k : ℕ} : π.ClosesWithin l r G k ↔
      (π.finalTree l r).ClosesGap l r G ∧ π.nodesUsed l r ≤ k := Iff.rfl

/-- Monotonicity of `PVBStrategy.ClosesWithin` when lowering target gap or increasing budget. -/
theorem PVBStrategy.ClosesWithin.mono {π : PVBStrategy V} {l r : V → ℝ} {G₁ G₂ : ℝ} {k₁ k₂ : ℕ}
    (h : π.ClosesWithin l r G₂ k₁) (hG : G₁ ≤ G₂) (hk : k₁ ≤ k₂) :
    π.ClosesWithin l r G₁ k₂ := ⟨h.1.mono_gap hG, h.2.trans hk⟩

/-- Almost-everywhere formulation of Pandora's Multi-Variable Branching Problem: there exists a
non-clairvoyant adaptive strategy `π` with restarts that `P`-almost everywhere closes gap `G`
using at most `k` total nodes. -/
def IsAESolvablePVB {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (L R : Fin n → Ω → ℝ) (P : MeasureTheory.Measure Ω) (G : ℝ) (k : ℕ) : Prop :=
  ∃ π : PVBStrategy (Fin n), ∀ᵐ ω ∂P, π.ClosesWithin (fun j ↦ L j ω) (fun j ↦ R j ω) G k

/-- Definitional unfolding of `IsAESolvablePVB`. -/
theorem isAESolvablePVB_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (L R : Fin n → Ω → ℝ) (P : MeasureTheory.Measure Ω) (G : ℝ) (k : ℕ) :
    IsAESolvablePVB L R P G k = ∃ π : PVBStrategy (Fin n),
      ∀ᵐ ω ∂P, π.ClosesWithin (fun j ↦ L j ω) (fun j ↦ R j ω) G k := by rfl

@[simp, grind =] theorem isAESolvablePVB_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L R : Fin n → Ω → ℝ} {P : MeasureTheory.Measure Ω} {G : ℝ} {k : ℕ} :
    IsAESolvablePVB L R P G k ↔ ∃ π : PVBStrategy (Fin n),
      ∀ᵐ ω ∂P, π.ClosesWithin (fun j ↦ L j ω) (fun j ↦ R j ω) G k := Iff.rfl

/-- Budget and gap monotonicity of `IsAESolvablePVB`. -/
theorem IsAESolvablePVB.mono {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L R : Fin n → Ω → ℝ} {P : MeasureTheory.Measure Ω} {G₁ G₂ : ℝ} {k₁ k₂ : ℕ}
    (h : IsAESolvablePVB L R P G₂ k₁) (hG : G₁ ≤ G₂) (hk : k₁ ≤ k₂) :
    IsAESolvablePVB L R P G₁ k₂ :=
  let ⟨π, hπ⟩ := h; ⟨π, hπ.mono fun _ hω ↦ hω.mono hG hk⟩

/-- Expected-cost formulation of Pandora's Multi-Variable Branching Problem: there exists a
non-clairvoyant adaptive strategy `π` with restarts that `P`-almost everywhere closes gap `G`
with integrable total node usage of integral at most `k`. -/
def IsExpectedSolvablePVB {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (L R : Fin n → Ω → ℝ) (P : MeasureTheory.Measure Ω) (G : ℝ) (k : ℕ) : Prop :=
  ∃ π : PVBStrategy (Fin n),
    (∀ᵐ ω ∂P, (π.finalTree (fun j ↦ L j ω) (fun j ↦ R j ω)).ClosesGap
      (fun j ↦ L j ω) (fun j ↦ R j ω) G) ∧
    MeasureTheory.Integrable (fun ω ↦ (π.nodesUsed (fun j ↦ L j ω) (fun j ↦ R j ω) : ℝ)) P ∧
    (∫ ω, (π.nodesUsed (fun j ↦ L j ω) (fun j ↦ R j ω) : ℝ) ∂P) ≤ (k : ℝ)

/-- Definitional unfolding of `IsExpectedSolvablePVB`. -/
theorem isExpectedSolvablePVB_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (L R : Fin n → Ω → ℝ) (P : MeasureTheory.Measure Ω) (G : ℝ) (k : ℕ) :
    IsExpectedSolvablePVB L R P G k = ∃ π : PVBStrategy (Fin n),
      (∀ᵐ ω ∂P, (π.finalTree (fun j ↦ L j ω) (fun j ↦ R j ω)).ClosesGap
        (fun j ↦ L j ω) (fun j ↦ R j ω) G) ∧
      MeasureTheory.Integrable (fun ω ↦ (π.nodesUsed (fun j ↦ L j ω) (fun j ↦ R j ω) : ℝ)) P ∧
      (∫ ω, (π.nodesUsed (fun j ↦ L j ω) (fun j ↦ R j ω) : ℝ) ∂P) ≤ (k : ℝ) := by rfl

@[simp, grind =] theorem isExpectedSolvablePVB_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L R : Fin n → Ω → ℝ} {P : MeasureTheory.Measure Ω} {G : ℝ} {k : ℕ} :
    IsExpectedSolvablePVB L R P G k ↔ ∃ π : PVBStrategy (Fin n),
      (∀ᵐ ω ∂P, (π.finalTree (fun j ↦ L j ω) (fun j ↦ R j ω)).ClosesGap
        (fun j ↦ L j ω) (fun j ↦ R j ω) G) ∧
      MeasureTheory.Integrable (fun ω ↦ (π.nodesUsed (fun j ↦ L j ω) (fun j ↦ R j ω) : ℝ)) P ∧
      (∫ ω, (π.nodesUsed (fun j ↦ L j ω) (fun j ↦ R j ω) : ℝ) ∂P) ≤ (k : ℝ) := Iff.rfl

/-- Budget and gap monotonicity of `IsExpectedSolvablePVB`. -/
theorem IsExpectedSolvablePVB.mono {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {L R : Fin n → Ω → ℝ} {P : MeasureTheory.Measure Ω} {G₁ G₂ : ℝ} {k₁ k₂ : ℕ}
    (h : IsExpectedSolvablePVB L R P G₂ k₁) (hG : G₁ ≤ G₂) (hk : k₁ ≤ k₂) :
    IsExpectedSolvablePVB L R P G₁ k₂ := by
  obtain ⟨π, hclose, hint, hle⟩ := h
  exact ⟨π, hclose.mono fun _ hω ↦ hω.mono_gap hG, hint, hle.trans (Nat.cast_le.mpr hk)⟩

end PVB

end Papers.arxiv_2312_07041
