module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu Besançon,
Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic Abstract Branching
Model", arXiv:2312.07041 (v4), https://arxiv.org/abs/2312.07041v4. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Abstract Branching Trees and MVB/SVB Tree Sizes

This module formalizes the deterministic abstract branch-and-bound tree model of Mexi, Shamsi,
Besançon, and Le Bodic (`arXiv:2312.07041v4`, Section 3.1) under standard Lean axioms:

- Full binary abstract branch-and-bound trees (`BranchingTree`), node/leaf/branch counts, perfect
  single-variable trees (`perfectTree`), binary path addressing (`List Bool`), recursive and
  parent-child tree dual gaps (`BranchingTree.nodeGap`), gap closure (`BranchingTree.ClosesGap`),
  depth lower bounds, and minimum Multi-Variable Branching (MVB) and Single-Variable Branching
  (SVB) tree sizes in `ℕ∞` (`minMVBSize`, `svbSize`).

## Main declarations

- **Abstract trees & counts**: `BranchingTree`, `BranchingTree.nodeCount`,
  `BranchingTree.leafCount`, `BranchingTree.branchCount`, `one_le_nodeCount`, `one_le_leafCount`,
  `leafCount_eq_branchCount_add_one`, `nodeCount_eq_two_mul_branchCount_add_one`,
  `nodeCount_eq_two_mul_leafCount_sub_one`, `BranchingTree.branchVars`, `finite_branchVars`,
  `branchVars_eq_empty_iff`, `BranchingTree.IsSVBTree`, `perfectTree`.
- **Path addressing & tree dual gap**: `BranchingTree.subtreeAt`, `subtreeAt_append_of_eq_some`,
  `BranchingTree.IsNode`, `BranchingTree.IsLeaf`, `exists_isLeaf`,
  `two_pow_le_leafCount_of_forall_isLeaf_length`,
  `two_pow_succ_sub_one_le_nodeCount_of_forall_isLeaf_length`, `BranchingTree.nodeGap`,
  `nodeGap_root`, `nodeGap_append_left`, `nodeGap_append_right`, `nodeGap_symm_of_isSVBTree`,
  `nodeGap_le_length_mul_of_forall_branchVars`.
- **Gap closure & MVB/SVB sizes**: `BranchingTree.ClosesGap`, `closesGap_leaf_iff`,
  `closesGap_branch_iff`, `perfectTree_closesGap_symm_iff`, `minMVBSize`, `svbSize`,
  `minMVBSize_le_iInf_svbSize`, `minMVBSize_eq_one_of_nonpos`.

## Source correspondence

Corresponds to `arXiv:2312.07041v4` (`dynamiclookahead.tex`):
- Section 3.1 (Definition 1, MVB & SVB models): `BranchingTree`, `perfectTree`,
  `BranchingTree.nodeGap`, `nodeGap_append_left`, `nodeGap_append_right`,
  `BranchingTree.ClosesGap`, `minMVBSize`, `svbSize`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

/-! ### Abstract branch-and-bound trees, counts, and SVB trees -/

section Trees

/-- Abstract full binary branch-and-bound tree over branching variable index type `V`. -/
inductive BranchingTree (V : Type*) : Type _
  /-- Unbranched leaf node. -/
  | leaf : BranchingTree V
  /-- Internal node branching on variable `j` with left and right child subtrees. -/
  | branch (j : V) (left right : BranchingTree V) : BranchingTree V

variable {V : Type*}

/-- Total number of nodes (internal branch nodes plus leaves) in an abstract branching tree. -/
def BranchingTree.nodeCount : BranchingTree V → ℕ
  | .leaf => 1
  | .branch _ L R => 1 + L.nodeCount + R.nodeCount

@[simp, grind =] lemma nodeCount_leaf : (.leaf : BranchingTree V).nodeCount = 1 := by rfl
@[simp, grind =] lemma nodeCount_branch (j : V) (L R : BranchingTree V) :
    (BranchingTree.branch j L R).nodeCount = 1 + L.nodeCount + R.nodeCount := by rfl

/-- Number of leaves in an abstract branching tree. -/
def BranchingTree.leafCount : BranchingTree V → ℕ
  | .leaf => 1
  | .branch _ L R => L.leafCount + R.leafCount

@[simp, grind =] lemma leafCount_leaf : (.leaf : BranchingTree V).leafCount = 1 := by rfl
@[simp, grind =] lemma leafCount_branch (j : V) (L R : BranchingTree V) :
    (BranchingTree.branch j L R).leafCount = L.leafCount + R.leafCount := by rfl

/-- Number of internal branching nodes in an abstract branching tree. -/
def BranchingTree.branchCount : BranchingTree V → ℕ
  | .leaf => 0
  | .branch _ L R => 1 + L.branchCount + R.branchCount

@[simp, grind =] lemma branchCount_leaf : (.leaf : BranchingTree V).branchCount = 0 := by rfl
@[simp, grind =] lemma branchCount_branch (j : V) (L R : BranchingTree V) :
    (BranchingTree.branch j L R).branchCount = 1 + L.branchCount + R.branchCount := by rfl

/-- Every abstract branching tree has at least one node. -/
theorem one_le_nodeCount (T : BranchingTree V) : 1 ≤ T.nodeCount := by
  cases T with
  | leaf => simp
  | branch _ _ _ => simp only [nodeCount_branch]; omega

/-- Every abstract branching tree has at least one leaf. -/
theorem one_le_leafCount (T : BranchingTree V) : 1 ≤ T.leafCount := by
  induction T with
  | leaf => simp
  | branch _ _ _ ihL _ => simp only [leafCount_branch]; omega

/-- In any full binary branching tree, `leafCount` equals `branchCount + 1`. -/
theorem leafCount_eq_branchCount_add_one (T : BranchingTree V) :
    T.leafCount = T.branchCount + 1 := by
  induction T with
  | leaf => simp
  | branch _ _ _ ihL ihR => simp only [leafCount_branch, branchCount_branch]; omega

/-- In any full binary branching tree, `nodeCount` equals `2 * branchCount + 1`. -/
theorem nodeCount_eq_two_mul_branchCount_add_one (T : BranchingTree V) :
    T.nodeCount = 2 * T.branchCount + 1 := by
  induction T with
  | leaf => simp
  | branch _ _ _ ihL ihR => simp only [nodeCount_branch, branchCount_branch]; omega

/-- In any full binary branching tree, `nodeCount` equals `2 * leafCount - 1`. -/
theorem nodeCount_eq_two_mul_leafCount_sub_one (T : BranchingTree V) :
    T.nodeCount = 2 * T.leafCount - 1 := by
  have h1 := nodeCount_eq_two_mul_branchCount_add_one T
  have h2 := leafCount_eq_branchCount_add_one T
  omega

/-- Set of variables branched on at internal nodes of `T`. -/
def BranchingTree.branchVars : BranchingTree V → Set V
  | .leaf => ∅
  | .branch j L R => insert j (L.branchVars ∪ R.branchVars)

@[simp, grind =] lemma branchVars_leaf : (.leaf : BranchingTree V).branchVars = ∅ := by rfl
@[simp, grind =] lemma branchVars_branch (j : V) (L R : BranchingTree V) :
    (BranchingTree.branch j L R).branchVars = insert j (L.branchVars ∪ R.branchVars) := by rfl

/-- Every finite branching tree uses only finitely many branching variables. -/
theorem finite_branchVars (T : BranchingTree V) : T.branchVars.Finite := by
  induction T with
  | leaf => simp
  | branch j _ _ ihL ihR => exact (ihL.union ihR).insert j

/-- `T.branchVars` is empty if and only if `T` is a single leaf. -/
@[simp, grind =] theorem branchVars_eq_empty_iff {T : BranchingTree V} :
    T.branchVars = ∅ ↔ T = .leaf := by
  cases T with
  | leaf => simp
  | branch j _ _ =>
    simp only [branchVars_branch, reduceCtorEq, iff_false]
    exact fun h ↦ Set.notMem_empty j (h ▸ Set.mem_insert j _)

/-- Predicate that `T` is a Single-Variable Branching (SVB) tree for variable `j`. -/
def BranchingTree.IsSVBTree (j : V) (T : BranchingTree V) : Prop := T.branchVars ⊆ {j}

/-- Definitional unfolding of `BranchingTree.IsSVBTree`. -/
theorem isSVBTree_def (j : V) (T : BranchingTree V) :
    T.IsSVBTree j = (T.branchVars ⊆ {j}) := by rfl

theorem isSVBTree_iff {j : V} {T : BranchingTree V} :
    T.IsSVBTree j ↔ T.branchVars ⊆ {j} := Iff.rfl

@[simp, grind .] theorem isSVBTree_leaf (j : V) : (.leaf : BranchingTree V).IsSVBTree j := by
  simp [isSVBTree_iff]

@[simp, grind =] theorem isSVBTree_branch_iff {j k : V} {L R : BranchingTree V} :
    (BranchingTree.branch k L R).IsSVBTree j ↔ k = j ∧ L.IsSVBTree j ∧ R.IsSVBTree j := by
  simp only [isSVBTree_iff, branchVars_branch, Set.insert_subset_iff, Set.union_subset_iff,
    Set.mem_singleton_iff]

/-- Perfect full binary SVB tree of depth `d` repeatedly branching on variable `j`. -/
def perfectTree (j : V) : ℕ → BranchingTree V
  | 0 => .leaf
  | d + 1 => .branch j (perfectTree j d) (perfectTree j d)

@[simp, grind =] lemma perfectTree_zero (j : V) : perfectTree j 0 = .leaf := by rfl
@[simp, grind =] lemma perfectTree_succ (j : V) (d : ℕ) :
    perfectTree j (d + 1) = .branch j (perfectTree j d) (perfectTree j d) := by rfl

/-- A perfect binary tree of depth `d` has `2 ^ d` leaves. -/
@[simp, grind =] theorem leafCount_perfectTree (j : V) (d : ℕ) :
    (perfectTree j d).leafCount = 2 ^ d := by
  induction d with
  | zero => simp
  | succ _ ih => simp only [perfectTree_succ, leafCount_branch, ih]; omega

/-- A perfect binary tree of depth `d` has `2 ^ d - 1` internal branch nodes. -/
@[simp, grind =] theorem branchCount_perfectTree (j : V) (d : ℕ) :
    (perfectTree j d).branchCount = 2 ^ d - 1 := by
  have h := leafCount_eq_branchCount_add_one (perfectTree j d)
  rw [leafCount_perfectTree] at h; omega

/-- A perfect binary tree of depth `d` has `2 ^ (d + 1) - 1` total nodes. -/
@[simp, grind =] theorem nodeCount_perfectTree (j : V) (d : ℕ) :
    (perfectTree j d).nodeCount = 2 ^ (d + 1) - 1 := by
  rw [nodeCount_eq_two_mul_leafCount_sub_one, leafCount_perfectTree]; ring_nf

/-- `perfectTree j d` only branches on variable `j`. -/
@[simp, grind .] theorem isSVBTree_perfectTree (j : V) (d : ℕ) :
    (perfectTree j d).IsSVBTree j := by
  induction d with
  | zero => simp
  | succ _ ih => simp [ih]

/-- Branching variables of `perfectTree j d` are contained in `{j}`. -/
theorem branchVars_perfectTree_subset (j : V) (d : ℕ) : (perfectTree j d).branchVars ⊆ {j} :=
  isSVBTree_iff.mp (isSVBTree_perfectTree j d)

end Trees

/-! ### Path addressing, tree dual gap, gap closure, and MVB/SVB sizes -/

section DualGap

variable {V : Type*}

/-- Subtree of `T` reached by following binary path `p` (`false` = left, `true` = right), or
`none` if `p` steps past a leaf. -/
def BranchingTree.subtreeAt : BranchingTree V → List Bool → Option (BranchingTree V)
  | T, [] => some T
  | .leaf, _ :: _ => none
  | .branch _ L _, false :: p => L.subtreeAt p
  | .branch _ _ R, true :: p => R.subtreeAt p

@[simp, grind =] lemma subtreeAt_nil (T : BranchingTree V) : T.subtreeAt [] = some T := by
  cases T <;> rfl

@[simp, grind =] lemma subtreeAt_leaf_cons (b : Bool) (p : List Bool) :
    (.leaf : BranchingTree V).subtreeAt (b :: p) = none := by rfl

@[simp, grind =] lemma subtreeAt_branch_false_cons
    (j : V) (L R : BranchingTree V) (p : List Bool) :
    (BranchingTree.branch j L R).subtreeAt (false :: p) = L.subtreeAt p := by rfl

@[simp, grind =] lemma subtreeAt_branch_true_cons
    (j : V) (L R : BranchingTree V) (p : List Bool) :
    (BranchingTree.branch j L R).subtreeAt (true :: p) = R.subtreeAt p := by rfl

/-- Path concatenation law for `BranchingTree.subtreeAt` when the prefix reaches `some S`. -/
theorem subtreeAt_append_of_eq_some {T S : BranchingTree V} {p : List Bool}
    (h : T.subtreeAt p = some S) (q : List Bool) :
    T.subtreeAt (p ++ q) = S.subtreeAt q := by
  induction p generalizing T with
  | nil => simp only [subtreeAt_nil, Option.some.injEq] at h; subst h; simp
  | cons b _ ih =>
    cases T with
    | leaf => simp at h
    | branch _ _ _ => cases b <;> simpa using ih h

/-- Predicate that binary path `p` addresses a valid node of `T`. -/
def BranchingTree.IsNode (T : BranchingTree V) (p : List Bool) : Prop := (T.subtreeAt p).isSome

/-- Definitional unfolding of `BranchingTree.IsNode`. -/
theorem isNode_def (T : BranchingTree V) (p : List Bool) :
    T.IsNode p = (T.subtreeAt p).isSome := by rfl

theorem isNode_iff {T : BranchingTree V} {p : List Bool} :
    T.IsNode p ↔ (T.subtreeAt p).isSome := Iff.rfl

@[simp, grind .] theorem isNode_nil (T : BranchingTree V) : T.IsNode [] := by simp [isNode_iff]

@[simp, grind .] theorem isNode_leaf_cons (b : Bool) (p : List Bool) :
    ¬ (.leaf : BranchingTree V).IsNode (b :: p) := by simp [isNode_iff]

@[simp, grind =] theorem isNode_branch_false_cons
    (j : V) (L R : BranchingTree V) (p : List Bool) :
    (BranchingTree.branch j L R).IsNode (false :: p) ↔ L.IsNode p := by simp [isNode_iff]

@[simp, grind =] theorem isNode_branch_true_cons
    (j : V) (L R : BranchingTree V) (p : List Bool) :
    (BranchingTree.branch j L R).IsNode (true :: p) ↔ R.IsNode p := by simp [isNode_iff]

/-- Predicate that binary path `p` addresses a leaf node of `T`. -/
def BranchingTree.IsLeaf (T : BranchingTree V) (p : List Bool) : Prop :=
  T.subtreeAt p = some .leaf

/-- Definitional unfolding of `BranchingTree.IsLeaf`. -/
theorem isLeaf_def (T : BranchingTree V) (p : List Bool) :
    T.IsLeaf p = (T.subtreeAt p = some .leaf) := by rfl

theorem isLeaf_iff {T : BranchingTree V} {p : List Bool} :
    T.IsLeaf p ↔ T.subtreeAt p = some .leaf := Iff.rfl

@[simp, grind =] theorem isLeaf_leaf_iff {p : List Bool} :
    (.leaf : BranchingTree V).IsLeaf p ↔ p = [] := by cases p <;> simp [isLeaf_iff]

@[simp, grind .] theorem isLeaf_branch_nil (j : V) (L R : BranchingTree V) :
    ¬ (BranchingTree.branch j L R).IsLeaf [] := by simp [isLeaf_iff]

@[simp, grind =] theorem isLeaf_branch_false_cons
    (j : V) (L R : BranchingTree V) (p : List Bool) :
    (BranchingTree.branch j L R).IsLeaf (false :: p) ↔ L.IsLeaf p := by simp [isLeaf_iff]

@[simp, grind =] theorem isLeaf_branch_true_cons
    (j : V) (L R : BranchingTree V) (p : List Bool) :
    (BranchingTree.branch j L R).IsLeaf (true :: p) ↔ R.IsLeaf p := by simp [isLeaf_iff]

/-- Every leaf path of `T` is a valid node path of `T`. -/
theorem BranchingTree.IsLeaf.isNode {T : BranchingTree V} {p : List Bool} (h : T.IsLeaf p) :
    T.IsNode p := by rw [isNode_iff, isLeaf_iff.mp h]; rfl

/-- Constructive decidability of `BranchingTree.IsLeaf` without `DecidableEq V`. -/
instance BranchingTree.instDecidableIsLeaf (T : BranchingTree V) (p : List Bool) :
    Decidable (T.IsLeaf p) :=
  match T, p with
  | .leaf, [] => isTrue (by simp)
  | .leaf, _ :: _ => isFalse (by simp)
  | .branch _ _ _, [] => isFalse (by simp)
  | .branch _ L _, false :: q =>
    match instDecidableIsLeaf L q with
    | isTrue h => isTrue (by simpa using h)
    | isFalse h => isFalse (by simpa using h)
  | .branch _ _ R, true :: q =>
    match instDecidableIsLeaf R q with
    | isTrue h => isTrue (by simpa using h)
    | isFalse h => isFalse (by simpa using h)

/-- Every abstract branching tree possesses at least one leaf path. -/
theorem exists_isLeaf (T : BranchingTree V) : ∃ p, T.IsLeaf p := by
  induction T with
  | leaf => exact ⟨[], by simp⟩
  | branch _ _ _ ihL _ => obtain ⟨p, hp⟩ := ihL; exact ⟨false :: p, by simpa using hp⟩

/-- If every leaf of a full binary tree `T` has depth at least `d`, then `T` has at least `2 ^ d`
leaves. -/
theorem two_pow_le_leafCount_of_forall_isLeaf_length {T : BranchingTree V} {d : ℕ}
    (h : ∀ p, T.IsLeaf p → d ≤ p.length) : 2 ^ d ≤ T.leafCount := by
  induction T generalizing d with
  | leaf =>
    obtain rfl : d = 0 := Nat.eq_zero_of_le_zero (by simpa using h [] (by simp))
    simp
  | branch j L R ihL ihR =>
    cases d with
    | zero => simpa using one_le_leafCount (BranchingTree.branch j L R)
    | succ d =>
      have hL : 2 ^ d ≤ L.leafCount := ihL fun p hp ↦ by
        simpa using h (false :: p) (by simpa using hp)
      have hR : 2 ^ d ≤ R.leafCount := ihR fun p hp ↦ by
        simpa using h (true :: p) (by simpa using hp)
      simp only [leafCount_branch]; omega

/-- If every leaf of a full binary tree `T` has depth at least `d`, then `T` has at least
`2 ^ (d + 1) - 1` nodes. -/
theorem two_pow_succ_sub_one_le_nodeCount_of_forall_isLeaf_length {T : BranchingTree V} {d : ℕ}
    (h : ∀ p, T.IsLeaf p → d ≤ p.length) : 2 ^ (d + 1) - 1 ≤ T.nodeCount := by
  have hleaf := two_pow_le_leafCount_of_forall_isLeaf_length h
  have hnode := nodeCount_eq_two_mul_leafCount_sub_one T
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
  omega

/-- Tree dual gap accumulated along binary path `p` in `T` under left and right variable dual
gains `l, r : V → ℝ` (`0` at the root `[]` and off the tree). -/
def BranchingTree.nodeGap (l r : V → ℝ) : BranchingTree V → List Bool → ℝ
  | _, [] => 0
  | .leaf, _ :: _ => 0
  | .branch j L _, false :: p => l j + L.nodeGap l r p
  | .branch j _ R, true :: p => r j + R.nodeGap l r p

/-- At the root node `[]`, the accumulated dual gap is `0`. -/
@[simp, grind =] theorem nodeGap_root (l r : V → ℝ) (T : BranchingTree V) :
    T.nodeGap l r [] = 0 := by cases T <;> rfl

@[simp, grind =] lemma nodeGap_leaf (l r : V → ℝ) (p : List Bool) :
    (.leaf : BranchingTree V).nodeGap l r p = 0 := by cases p <;> rfl

@[simp, grind =] lemma nodeGap_branch_false_cons (l r : V → ℝ) (j : V) (L R : BranchingTree V)
    (p : List Bool) : (BranchingTree.branch j L R).nodeGap l r (false :: p) =
      l j + L.nodeGap l r p := by rfl

@[simp, grind =] lemma nodeGap_branch_true_cons (l r : V → ℝ) (j : V) (L R : BranchingTree V)
    (p : List Bool) : (BranchingTree.branch j L R).nodeGap l r (true :: p) =
      r j + R.nodeGap l r p := by rfl

/-- Parent-to-left-child dual gap recurrence: if node `p` in `T` branches on variable `j`, then
its left child `p ++ [false]` has dual gap `T.nodeGap l r p + l j`. -/
theorem nodeGap_append_left {l r : V → ℝ} {T L R : BranchingTree V} {p : List Bool} {j : V}
    (h : T.subtreeAt p = some (.branch j L R)) :
    T.nodeGap l r (p ++ [false]) = T.nodeGap l r p + l j := by
  induction p generalizing T with
  | nil => simp only [subtreeAt_nil, Option.some.injEq] at h; subst h; simp
  | cons b _ ih =>
    cases T with
    | leaf => simp at h
    | branch _ _ _ =>
      cases b with
      | false =>
        simp only [subtreeAt_branch_false_cons] at h; simp [List.cons_append, ih h, add_assoc]
      | true =>
        simp only [subtreeAt_branch_true_cons] at h; simp [List.cons_append, ih h, add_assoc]

/-- Parent-to-right-child dual gap recurrence: if node `p` in `T` branches on variable `j`, then
its right child `p ++ [true]` has dual gap `T.nodeGap l r p + r j`. -/
theorem nodeGap_append_right {l r : V → ℝ} {T L R : BranchingTree V} {p : List Bool} {j : V}
    (h : T.subtreeAt p = some (.branch j L R)) :
    T.nodeGap l r (p ++ [true]) = T.nodeGap l r p + r j := by
  induction p generalizing T with
  | nil => simp only [subtreeAt_nil, Option.some.injEq] at h; subst h; simp
  | cons b _ ih =>
    cases T with
    | leaf => simp at h
    | branch _ _ _ =>
      cases b with
      | false =>
        simp only [subtreeAt_branch_false_cons] at h; simp [List.cons_append, ih h, add_assoc]
      | true =>
        simp only [subtreeAt_branch_true_cons] at h; simp [List.cons_append, ih h, add_assoc]

/-- On any node `p` of an SVB tree for `j` under symmetric gains `(g, g)`, the accumulated dual
gap equals `p.length * g j`. -/
theorem nodeGap_symm_of_isSVBTree {g : V → ℝ} {j : V} {T : BranchingTree V}
    (hT : T.IsSVBTree j) {p : List Bool} (hp : T.IsNode p) :
    T.nodeGap g g p = (p.length : ℝ) * g j := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => simp
    | cons b q => exact False.elim (isNode_leaf_cons b q hp)
  | branch k L R ihL ihR =>
    obtain ⟨rfl, hL, hR⟩ := isSVBTree_branch_iff.mp hT
    cases p with
    | nil => simp
    | cons b q =>
      cases b with
      | false =>
        simp only [nodeGap_branch_false_cons, ihL hL ((isNode_branch_false_cons k L R q).mp hp),
          List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      | true =>
        simp only [nodeGap_branch_true_cons, ihR hR ((isNode_branch_true_cons k L R q).mp hp),
          List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Upper bound on `T.nodeGap l r p` at any node `p` when all variables branched on in `T` have
left and right gains bounded above by `M`. -/
theorem nodeGap_le_length_mul_of_forall_branchVars {l r : V → ℝ} {T : BranchingTree V} {M : ℝ}
    (hl : ∀ j ∈ T.branchVars, l j ≤ M) (hr : ∀ j ∈ T.branchVars, r j ≤ M)
    {p : List Bool} (hp : T.IsNode p) :
    T.nodeGap l r p ≤ (p.length : ℝ) * M := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => simp
    | cons b q => exact False.elim (isNode_leaf_cons b q hp)
  | branch j L R ihL ihR =>
    cases p with
    | nil => simp
    | cons b q =>
      cases b with
      | false =>
        have hsub := ihL (fun v hv ↦ hl v (by simp [hv])) (fun v hv ↦ hr v (by simp [hv]))
          ((isNode_branch_false_cons j L R q).mp hp)
        simp only [nodeGap_branch_false_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hl j (by simp)]
      | true =>
        have hsub := ihR (fun v hv ↦ hl v (by simp [hv])) (fun v hv ↦ hr v (by simp [hv]))
          ((isNode_branch_true_cons j L R q).mp hp)
        simp only [nodeGap_branch_true_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith [hr j (by simp)]

/-- Predicate that branching tree `T` closes target dual gap `G` under variable gains `(l, r)`,
meaning every leaf of `T` has accumulated dual gap at least `G`. -/
def BranchingTree.ClosesGap (l r : V → ℝ) (G : ℝ) (T : BranchingTree V) : Prop :=
  ∀ p, T.IsLeaf p → G ≤ T.nodeGap l r p

/-- Definitional unfolding of `BranchingTree.ClosesGap`. -/
theorem closesGap_def (l r : V → ℝ) (G : ℝ) (T : BranchingTree V) :
    T.ClosesGap l r G = ∀ p, T.IsLeaf p → G ≤ T.nodeGap l r p := by rfl

theorem closesGap_iff {l r : V → ℝ} {G : ℝ} {T : BranchingTree V} :
    T.ClosesGap l r G ↔ ∀ p, T.IsLeaf p → G ≤ T.nodeGap l r p := Iff.rfl

/-- A single leaf closes dual gap `G` if and only if `G ≤ 0`. -/
@[simp, grind =]
theorem closesGap_leaf_iff {l r : V → ℝ} {G : ℝ} :
    (.leaf : BranchingTree V).ClosesGap l r G ↔ G ≤ 0 := by simp [closesGap_iff]

/-- An internal branch node `branch j L R` closes dual gap `G` if and only if `L` closes
`G - l j` and `R` closes `G - r j`. -/
@[simp, grind =]
theorem closesGap_branch_iff {l r : V → ℝ} {G : ℝ} {j : V} {L R : BranchingTree V} :
    (BranchingTree.branch j L R).ClosesGap l r G ↔
      L.ClosesGap l r (G - l j) ∧ R.ClosesGap l r (G - r j) := by
  simp only [closesGap_iff]
  refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun ⟨hL, hR⟩ p hp ↦ ?_⟩
  · have := h (false :: p) (by simpa using hp); simp only [nodeGap_branch_false_cons] at this
    linarith
  · have := h (true :: p) (by simpa using hp); simp only [nodeGap_branch_true_cons] at this
    linarith
  · cases p with
    | nil => exact False.elim (isLeaf_branch_nil j L R hp)
    | cons b q =>
      cases b with
      | false => linarith [hL q ((isLeaf_branch_false_cons j L R q).mp hp),
          nodeGap_branch_false_cons l r j L R q]
      | true => linarith [hR q ((isLeaf_branch_true_cons j L R q).mp hp),
          nodeGap_branch_true_cons l r j L R q]

/-- Antitonicity of `BranchingTree.ClosesGap` in the target gap `G`. -/
theorem BranchingTree.ClosesGap.mono_gap {l r : V → ℝ} {G₁ G₂ : ℝ} {T : BranchingTree V}
    (h : T.ClosesGap l r G₂) (hG : G₁ ≤ G₂) : T.ClosesGap l r G₁ :=
  fun p hp ↦ hG.trans (h p hp)

/-- Monotonicity of `BranchingTree.ClosesGap` in the variable dual gains `(l, r)` on
`T.branchVars`. -/
theorem BranchingTree.ClosesGap.mono_gains {l₁ r₁ l₂ r₂ : V → ℝ} {G : ℝ} {T : BranchingTree V}
    (h : T.ClosesGap l₁ r₁ G) (hl : ∀ j ∈ T.branchVars, l₁ j ≤ l₂ j)
    (hr : ∀ j ∈ T.branchVars, r₁ j ≤ r₂ j) : T.ClosesGap l₂ r₂ G := by
  induction T generalizing G with
  | leaf => simpa using h
  | branch j _ _ ihL ihR =>
    simp only [closesGap_branch_iff] at h ⊢
    exact ⟨(ihL h.1 (fun v hv ↦ hl v (by simp [hv]))
      (fun v hv ↦ hr v (by simp [hv]))).mono_gap (by linarith [hl j (by simp)]),
      (ihR h.2 (fun v hv ↦ hl v (by simp [hv]))
      (fun v hv ↦ hr v (by simp [hv]))).mono_gap (by linarith [hr j (by simp)])⟩

/-- Pointwise monotonicity of `BranchingTree.ClosesGap` in `(l, r)`. -/
theorem closesGap_mono_gains {l₁ r₁ l₂ r₂ : V → ℝ} {G : ℝ} {T : BranchingTree V}
    (h : T.ClosesGap l₁ r₁ G) (hl : ∀ j, l₁ j ≤ l₂ j) (hr : ∀ j, r₁ j ≤ r₂ j) :
    T.ClosesGap l₂ r₂ G :=
  h.mono_gains (fun j _ ↦ hl j) (fun j _ ↦ hr j)

/-- Congruence of `BranchingTree.ClosesGap` when gains agree on `T.branchVars`. -/
theorem BranchingTree.ClosesGap.congr_branchVars {l₁ r₁ l₂ r₂ : V → ℝ} {G : ℝ}
    {T : BranchingTree V} (hl : ∀ j ∈ T.branchVars, l₁ j = l₂ j)
    (hr : ∀ j ∈ T.branchVars, r₁ j = r₂ j) :
    T.ClosesGap l₁ r₁ G ↔ T.ClosesGap l₂ r₂ G :=
  ⟨fun h ↦ h.mono_gains (fun j hj ↦ (hl j hj).le) (fun j hj ↦ (hr j hj).le),
   fun h ↦ h.mono_gains (fun j hj ↦ (hl j hj).ge) (fun j hj ↦ (hr j hj).ge)⟩

/-- Under symmetric dual gains `(g, g)`, `perfectTree j d` closes gap `G` iff `G ≤ d * g j`. -/
theorem perfectTree_closesGap_symm_iff (g : V → ℝ) (j : V) (d : ℕ) (G : ℝ) :
    (perfectTree j d).ClosesGap g g G ↔ G ≤ (d : ℝ) * g j := by
  induction d generalizing G with
  | zero => simp
  | succ _ ih =>
    simp only [perfectTree_succ, closesGap_branch_iff, ih, and_self, Nat.cast_add, Nat.cast_one]
    constructor <;> intro h <;> linarith

/-- Minimum node count in `ℕ∞` among all MVB trees with branching variables in `S` that close
gap `G` under gains `(l, r)` (`⊤` if no such tree exists). -/
def minMVBSize (l r : V → ℝ) (G : ℝ) (S : Set V) : ℕ∞ :=
  ⨅ (T : BranchingTree V) (_ : T.branchVars ⊆ S) (_ : T.ClosesGap l r G), (T.nodeCount : ℕ∞)

/-- Definitional unfolding of `minMVBSize`. -/
theorem minMVBSize_def (l r : V → ℝ) (G : ℝ) (S : Set V) :
    minMVBSize l r G S = ⨅ (T : BranchingTree V) (_ : T.branchVars ⊆ S) (_ : T.ClosesGap l r G),
      (T.nodeCount : ℕ∞) := by rfl

/-- Minimum SVB tree node count in `ℕ∞` for single variable `j` closing gap `G`. -/
def svbSize (l r : V → ℝ) (G : ℝ) (j : V) : ℕ∞ := minMVBSize l r G {j}

/-- Definitional unfolding of `svbSize`. -/
theorem svbSize_def (l r : V → ℝ) (G : ℝ) (j : V) :
    svbSize l r G j = minMVBSize l r G {j} := by rfl

/-- Universal lower-bound characterization of `minMVBSize`. -/
theorem le_minMVBSize_iff {l r : V → ℝ} {G : ℝ} {S : Set V} {m : ℕ∞} :
    m ≤ minMVBSize l r G S ↔
      ∀ T : BranchingTree V, T.branchVars ⊆ S → T.ClosesGap l r G → m ≤ (T.nodeCount : ℕ∞) := by
  simp [minMVBSize_def]

/-- Any tree `T` with `T.branchVars ⊆ S` closing gap `G` upper-bounds `minMVBSize l r G S`. -/
theorem minMVBSize_le_of_closesGap {l r : V → ℝ} {G : ℝ} {S : Set V} {T : BranchingTree V}
    (hS : T.branchVars ⊆ S) (hG : T.ClosesGap l r G) :
    minMVBSize l r G S ≤ (T.nodeCount : ℕ∞) := by
  rw [minMVBSize_def]; exact iInf_le_of_le T (iInf_le_of_le hS (iInf_le _ hG))

/-- Universal lower-bound characterization of `svbSize`. -/
theorem le_svbSize_iff {l r : V → ℝ} {G : ℝ} {j : V} {m : ℕ∞} :
    m ≤ svbSize l r G j ↔
      ∀ T : BranchingTree V, T.IsSVBTree j → T.ClosesGap l r G → m ≤ (T.nodeCount : ℕ∞) := by
  simp [svbSize_def, le_minMVBSize_iff, isSVBTree_iff]

/-- Any SVB tree `T` for `j` closing gap `G` upper-bounds `svbSize l r G j`. -/
theorem svbSize_le_of_closesGap {l r : V → ℝ} {G : ℝ} {j : V} {T : BranchingTree V}
    (hS : T.IsSVBTree j) (hG : T.ClosesGap l r G) :
    svbSize l r G j ≤ (T.nodeCount : ℕ∞) := by
  rw [svbSize_def]; exact minMVBSize_le_of_closesGap (isSVBTree_iff.mp hS) hG

/-- Enlarging the allowed variable set `S` can only decrease `minMVBSize`. -/
theorem minMVBSize_anti_set {l r : V → ℝ} {G : ℝ} {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    minMVBSize l r G S₂ ≤ minMVBSize l r G S₁ :=
  le_minMVBSize_iff.mpr fun _ hT hG ↦ minMVBSize_le_of_closesGap (hT.trans h) hG

/-- Minimum MVB size over `S` is at most the SVB size of any candidate `j ∈ S`. -/
theorem minMVBSize_le_svbSize_of_mem {l r : V → ℝ} {G : ℝ} {S : Set V} {j : V} (hj : j ∈ S) :
    minMVBSize l r G S ≤ svbSize l r G j := by
  rw [svbSize_def]; exact minMVBSize_anti_set (Set.singleton_subset_iff.mpr hj)

/-- Minimum MVB size over `S` is bounded above by the infimum of `svbSize` over `j ∈ S`. -/
theorem minMVBSize_le_iInf_svbSize (l r : V → ℝ) (G : ℝ) (S : Set V) :
    minMVBSize l r G S ≤ ⨅ j ∈ S, svbSize l r G j :=
  le_iInf₂ fun _ hj ↦ minMVBSize_le_svbSize_of_mem hj

/-- Every MVB size (finite or `⊤`) is at least `1`. -/
theorem one_le_minMVBSize (l r : V → ℝ) (G : ℝ) (S : Set V) : 1 ≤ minMVBSize l r G S :=
  le_minMVBSize_iff.mpr fun T _ _ ↦ Nat.cast_le.mpr (one_le_nodeCount T)

/-- When `G ≤ 0`, a single leaf closes `G` using no variables, so `minMVBSize l r G S = 1`. -/
theorem minMVBSize_eq_one_of_nonpos {l r : V → ℝ} {G : ℝ} (hG : G ≤ 0) (S : Set V) :
    minMVBSize l r G S = 1 := by
  refine le_antisymm ?_ (one_le_minMVBSize l r G S)
  simpa using minMVBSize_le_of_closesGap (T := .leaf) (Set.empty_subset S)
    (closesGap_leaf_iff.mpr hG)

/-- `minMVBSize l r G S` depends only on the values of `l` and `r` on `S`. -/
theorem minMVBSize_congr {l₁ r₁ l₂ r₂ : V → ℝ} {G : ℝ} {S : Set V}
    (hl : ∀ j ∈ S, l₁ j = l₂ j) (hr : ∀ j ∈ S, r₁ j = r₂ j) :
    minMVBSize l₁ r₁ G S = minMVBSize l₂ r₂ G S :=
  le_antisymm (le_minMVBSize_iff.mpr fun _ hS hG ↦ minMVBSize_le_of_closesGap hS
    ((BranchingTree.ClosesGap.congr_branchVars
      (fun j hj ↦ hl j (hS hj)) (fun j hj ↦ hr j (hS hj))).mpr hG))
    (le_minMVBSize_iff.mpr fun _ hS hG ↦ minMVBSize_le_of_closesGap hS
    ((BranchingTree.ClosesGap.congr_branchVars
      (fun j hj ↦ hl j (hS hj)) (fun j hj ↦ hr j (hS hj))).mp hG))

/-- `svbSize l r G j` depends only on `l j` and `r j`. -/
theorem svbSize_congr {l₁ r₁ l₂ r₂ : V → ℝ} {G : ℝ} {j : V}
    (hl : l₁ j = l₂ j) (hr : r₁ j = r₂ j) :
    svbSize l₁ r₁ G j = svbSize l₂ r₂ G j := by
  rw [svbSize_def, svbSize_def]; exact minMVBSize_congr (by simpa using hl) (by simpa using hr)

end DualGap

end Papers.arxiv_2312_07041
