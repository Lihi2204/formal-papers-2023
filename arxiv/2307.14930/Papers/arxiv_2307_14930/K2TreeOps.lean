module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arroyuelo, Adrián Gómez-Brandón,
   Gonzalo Navarro, "Evaluating Regular Path Queries on Compressed Adjacency Matrices",
   arXiv:2307.14930, https://arxiv.org/abs/2307.14930. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_14930.K2Tree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k²`-Tree Boolean Matrix Operations, Queue Sum, Multiplication Analysis, and Restrictions

Formalizes Sections 4.1, 4.2, 4.3, and 4.5 of Arroyuelo, Gómez-Brandón, and Navarro
(*Evaluating Regular Path Queries on Compressed Adjacency Matrices*, `arXiv:2307.14930`,
`main.tex:178-280`).

## Main definitions

* `k2Transpose`, `LazyK2Matrix`, `LazyK2Matrix.toggleTranspose`: structural and `O(1)`
  flag-based lazy transposition (`main.tex:178-199`).
* `k2Add`, `SumTask`, `processLevelQueue`, `queueSum`, `queueSumWork`, `LazyK2Matrix.add`:
  tree-level Boolean sum, sequential queue-based single-pass level-order bitvector merge
  without `rank` operations, and transposition-aware sum (`main.tex:201-213`).
* `k2Mul`, `LazyK2Matrix.mul`, `k2MulCalls`, `k2MulCallsAt`, `colZeroTree`, `rowZeroTree`:
  divide-and-conquer quadrant multiplication (Eq. (1)) with zero-block pruning and exact
  recursive-call counting (`main.tex:214-252`).
* `k2RestrictRow`, `k2RestrictCol`, `k2RestrictCell`, `k2AddRestricted`, `k2MulRestricted`:
  pruned recursive restriction operations on `k²`-trees (`main.tex:262-279`).

## Main results

* `toMatrix_k2Transpose`, `LazyK2Matrix.toMatrix_toggleTranspose`: transposition correctness.
* `toMatrix_k2Add`, `queueSum_eq_encode_k2Add`, `queueSumWork_le`, `LazyK2Matrix.toMatrix_add`:
  exact correctness and `O((a + b) log v)` work bound of the queue-based bitvector sum.
* `toMatrix_k2Mul`, `LazyK2Matrix.toMatrix_mul`: divide-and-conquer multiplication correctness.
* `k2MulCalls_le`: true worst-case recursive-call upper bound `≤ ∑ ℓ, min (8^ℓ) (a * b)`.
* `three_mul_k2MulCalls_colZero_rowZero` and `k2MulCalls_worst_case_exceeds_rough_bound`:
  exact counterexample family (`a = b = v = 2^h`) showing `(4^(h+1) - 1) / 3 > v²` calls,
  clarifying Section 4.3's rough analysis (`main.tex:248`).
* `balanced_recurrence_product` and `avg_level_summands_eq`: exact algebraic identities for
  the balanced recurrence (`main.tex:248`) and average-case level summands `ab / v`
  (`main.tex:250`).
* `toMatrix_k2RestrictRow`, `toMatrix_k2RestrictCol`, `toMatrix_k2RestrictCell`,
  `toMatrix_k2AddRestricted`, `toMatrix_k2MulRestricted`: pruned restriction correctness.
-/

public section

namespace Papers.arxiv_2307_14930

open scoped Matrix

/-! ### Section 4.1: Transposition and lazy transposition (`main.tex:178-199`) -/

/-- Structural transposition of a `K2Tree`: swaps children `1` and `2` recursively
(Section 4.1, `main.tex:180, 198`). -/
public def k2Transpose : {h : ℕ} → K2Tree h → K2Tree h
  | _, .empty => .empty
  | _, .one => .one
  | _, .node q0 q1 q2 q3 =>
    .node (k2Transpose q0) (k2Transpose q2) (k2Transpose q1) (k2Transpose q3)

/-- `k2Transpose` is an involution. -/
@[simp]
public theorem k2Transpose_k2Transpose {h : ℕ} (T : K2Tree h) :
    k2Transpose (k2Transpose T) = T := by
  induction T with
  | empty => rfl
  | one => rfl
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    simp [k2Transpose, ih0, ih1, ih2, ih3]

/-- `k2Transpose` preserves emptiness. -/
@[simp]
public theorem k2Transpose_isEmpty {h : ℕ} (T : K2Tree h) :
    (k2Transpose T).isEmpty = T.isEmpty := by
  cases T <;> simp [k2Transpose]

/-- `k2Transpose` preserves canonicality. -/
public theorem k2Transpose_isCanonical {h : ℕ} {T : K2Tree h} (hT : T.IsCanonical) :
    (k2Transpose T).IsCanonical := by
  induction T with
  | empty => exact K2Tree.empty_isCanonical
  | one => exact K2Tree.one_isCanonical
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h'
    rw [K2Tree.isCanonical_node_iff] at hT
    rcases hT with ⟨h0, h1, h2, h3, hne⟩
    rw [k2Transpose, K2Tree.isCanonical_node_iff]
    refine ⟨ih0 h0, ih2 h2, ih1 h1, ih3 h3, ?_⟩
    have hneT : ∀ {t : K2Tree h'}, t ≠ .empty → k2Transpose t ≠ .empty := by
      intro t ht hEq
      have := congrArg K2Tree.isEmpty hEq
      rw [k2Transpose_isEmpty, K2Tree.isEmpty_empty] at this
      exact ht ((K2Tree.isEmpty_eq_true_iff t).mp this)
    rcases hne with c0 | c1 | c2 | c3
    · exact Or.inl (hneT c0)
    · exact Or.inr (Or.inr (Or.inl (hneT c1)))
    · exact Or.inr (Or.inl (hneT c2))
    · exact Or.inr (Or.inr (Or.inr (hneT c3)))

/-- `k2Transpose` computes the exact matrix transpose `Aᵀ` (Section 4.1, `main.tex:180`). -/
public theorem toMatrix_k2Transpose {h : ℕ} (T : K2Tree h) :
    (k2Transpose T).toMatrix = T.toMatrixᵀ := by
  induction T with
  | empty =>
    ext i j
    simp [k2Transpose, K2Tree.toMatrix_apply, Matrix.transpose_apply]
  | one =>
    ext i j
    simp [k2Transpose, K2Tree.toMatrix_apply, Matrix.transpose_apply]
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h
    ext i j
    simp only [k2Transpose, K2Tree.toMatrix_apply, Matrix.transpose_apply, K2Tree.get_node]
    cases (finHalfEquiv h).symm i with
    | inl i' =>
      cases (finHalfEquiv h).symm j with
      | inl j' =>
        have := congrFun (congrFun ih0 i') j'
        simpa [K2Tree.toMatrix_apply, Matrix.transpose_apply] using this
      | inr j' =>
        have := congrFun (congrFun ih2 i') j'
        simpa [K2Tree.toMatrix_apply, Matrix.transpose_apply] using this
    | inr i' =>
      cases (finHalfEquiv h).symm j with
      | inl j' =>
        have := congrFun (congrFun ih1 i') j'
        simpa [K2Tree.toMatrix_apply, Matrix.transpose_apply] using this
      | inr j' =>
        have := congrFun (congrFun ih3 i') j'
        simpa [K2Tree.toMatrix_apply, Matrix.transpose_apply] using this

/-- A `k²`-tree augmented with a lazy `transposed` Boolean flag enabling `O(1)` transposition
(Section 4.1, `main.tex:198`). -/
@[ext]
public structure LazyK2Matrix (h : ℕ) where
  /-- Underlying canonical `k²`-tree. -/
  tree : K2Tree h
  /-- Whether the represented matrix is the transpose of `tree.toMatrix`. -/
  transposed : Bool

/-- Matrix semantics of a `LazyK2Matrix`. -/
public def LazyK2Matrix.toMatrix {h : ℕ} (M : LazyK2Matrix h) : BoolMatrix (Fin (2 ^ h)) :=
  if M.transposed then M.tree.toMatrixᵀ else M.tree.toMatrix

/-- Semantics of an untransposed `LazyK2Matrix`. -/
@[simp]
public theorem LazyK2Matrix.toMatrix_false {h : ℕ} (T : K2Tree h) :
    (⟨T, false⟩ : LazyK2Matrix h).toMatrix = T.toMatrix := by rfl

/-- Semantics of a transposed `LazyK2Matrix`. -/
@[simp]
public theorem LazyK2Matrix.toMatrix_true {h : ℕ} (T : K2Tree h) :
    (⟨T, true⟩ : LazyK2Matrix h).toMatrix = T.toMatrixᵀ := by rfl

/-- `O(1)` lazy transposition by toggling the `transposed` flag (`main.tex:198`). -/
public def LazyK2Matrix.toggleTranspose {h : ℕ} (M : LazyK2Matrix h) : LazyK2Matrix h :=
  ⟨M.tree, !M.transposed⟩

/-- `LazyK2Matrix.toggleTranspose` implements exact matrix transposition (`main.tex:198`). -/
public theorem LazyK2Matrix.toMatrix_toggleTranspose {h : ℕ} (M : LazyK2Matrix h) :
    M.toggleTranspose.toMatrix = M.toMatrixᵀ := by
  cases M with
  | mk tree tr =>
    cases tr <;> simp [LazyK2Matrix.toggleTranspose, LazyK2Matrix.toMatrix]

/-! ### Section 4.2: Tree-level Boolean sum and sequential queue-based bitvector merge
(`main.tex:201-213`) -/

/-- Recursive Boolean sum of two `k²`-trees (`main.tex:201-208`). -/
public def k2Add : {h : ℕ} → K2Tree h → K2Tree h → K2Tree h
  | _, .empty, B => B
  | _, A, .empty => A
  | _, .one, .one => .one
  | _, .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    .node (k2Add a0 b0) (k2Add a1 b1) (k2Add a2 b2) (k2Add a3 b3)

/-- `k2Add` with `.empty` on the left is the identity. -/
@[simp]
public theorem empty_k2Add {h : ℕ} (B : K2Tree h) : k2Add .empty B = B := by rfl

/-- `k2Add` with `.empty` on the right is the identity. -/
@[simp]
public theorem k2Add_empty {h : ℕ} (A : K2Tree h) : k2Add A .empty = A := by
  cases A <;> rfl

/-- `k2Add A B` is empty iff both `A` and `B` are empty. -/
@[simp]
public theorem k2Add_isEmpty {h : ℕ} (A B : K2Tree h) :
    (k2Add A B).isEmpty = (A.isEmpty && B.isEmpty) := by
  cases A <;> cases B <;> simp [k2Add]

/-- `k2Add` preserves canonicality. -/
public theorem k2Add_isCanonical {h : ℕ} {A B : K2Tree h}
    (hA : A.IsCanonical) (hB : B.IsCanonical) : (k2Add A B).IsCanonical := by
  induction A with
  | empty => simpa [k2Add] using hB
  | one =>
    cases B <;> simpa [k2Add] using hA
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    rename_i h'
    cases B with
    | empty => simpa [k2Add] using hA
    | node b0 b1 b2 b3 =>
      rw [K2Tree.isCanonical_node_iff] at hA hB
      rcases hA with ⟨ha0, ha1, ha2, ha3, hneA⟩
      rcases hB with ⟨hb0, hb1, hb2, hb3, _⟩
      rw [k2Add, K2Tree.isCanonical_node_iff]
      refine ⟨ih0 ha0 hb0, ih1 ha1 hb1, ih2 ha2 hb2, ih3 ha3 hb3, ?_⟩
      have hneL : ∀ {x y : K2Tree h'}, x ≠ .empty → k2Add x y ≠ .empty := by
        intro x y hx hEq
        have := congrArg K2Tree.isEmpty hEq
        rw [k2Add_isEmpty, K2Tree.isEmpty_empty, Bool.and_eq_true] at this
        exact hx ((K2Tree.isEmpty_eq_true_iff x).mp this.1)
      rcases hneA with c0 | c1 | c2 | c3
      · exact Or.inl (hneL c0)
      · exact Or.inr (Or.inl (hneL c1))
      · exact Or.inr (Or.inr (Or.inl (hneL c2)))
      · exact Or.inr (Or.inr (Or.inr (hneL c3)))

/-- `k2Add` computes the exact Boolean matrix sum `A + B` (Section 4.2, `main.tex:203-208`). -/
public theorem toMatrix_k2Add {h : ℕ} (A B : K2Tree h) :
    (k2Add A B).toMatrix = bAdd A.toMatrix B.toMatrix := by
  induction A with
  | empty =>
    simp [k2Add]
  | one =>
    cases B with
    | empty => simp [k2Add]
    | one =>
      ext i j
      simp [k2Add, K2Tree.toMatrix_apply, bAdd_apply]
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    rename_i h
    cases B with
    | empty => simp [k2Add]
    | node b0 b1 b2 b3 =>
      ext i j
      simp only [k2Add, K2Tree.toMatrix_apply, bAdd_apply, K2Tree.get_node]
      cases (finHalfEquiv h).symm i with
      | inl i' =>
        cases (finHalfEquiv h).symm j with
        | inl j' =>
          have := congrFun (congrFun (ih0 b0) i') j'
          simpa [K2Tree.toMatrix_apply, bAdd_apply] using this
        | inr j' =>
          have := congrFun (congrFun (ih1 b1) i') j'
          simpa [K2Tree.toMatrix_apply, bAdd_apply] using this
      | inr i' =>
        cases (finHalfEquiv h).symm j with
        | inl j' =>
          have := congrFun (congrFun (ih2 b2) i') j'
          simpa [K2Tree.toMatrix_apply, bAdd_apply] using this
        | inr j' =>
          have := congrFun (congrFun (ih3 b3) i') j'
          simpa [K2Tree.toMatrix_apply, bAdd_apply] using this

/-- Internal-node count of `k2Add A B` is at most `A.internalNodes + B.internalNodes`
(Section 4.2, `main.tex:208`). -/
public theorem internalNodes_k2Add_le {h : ℕ} (A B : K2Tree h) :
    (k2Add A B).internalNodes ≤ A.internalNodes + B.internalNodes := by
  induction A with
  | empty => simp [k2Add]
  | one => cases B <;> simp [k2Add]
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    cases B with
    | empty => simp [k2Add]
    | node b0 b1 b2 b3 =>
      simp only [k2Add, K2Tree.internalNodes_node]
      have h0 := ih0 b0
      have h1 := ih1 b1
      have h2 := ih2 b2
      have h3 := ih3 b3
      omega

/-- Queue task type for the sequential single-pass bitvector sum algorithm
(Section 4.2, `main.tex:205-207`). -/
public inductive SumTask : Type
  /-- Copy the next 4-bit signature from matrix `A`. -/
  | copyA
  /-- Copy the next 4-bit signature from matrix `B`. -/
  | copyB
  /-- Merge (bitwise OR) the next 4-bit signatures of `A` and `B`. -/
  | merge
  deriving DecidableEq

/-- Child tasks generated from a single 4-bit copy signature (`main.tex:207`). -/
private def copyChildTasks (tag : SumTask) (sig : List Bool) : List SumTask :=
  sig.flatMap fun b ↦ if b then [tag] else []

/-- Child tasks generated from merging two 4-bit signatures (`main.tex:207`). -/
private def mergeChildTasks (sigA sigB : List Bool) : List SumTask :=
  (sigA.zip sigB).flatMap fun p ↦
    match p.1, p.2 with
    | true, true => [.merge]
    | true, false => [.copyA]
    | false, true => [.copyB]
    | false, false => []

/-- Process one level of the task queue sequentially from streams `(streamA, streamB)` without
any `rank` operations, returning `(outLevelBits, nextLevelTasks, remA, remB)`
(Section 4.2, `main.tex:205-208`). -/
public def processLevelQueue :
    List SumTask → List Bool → List Bool → List Bool × List SumTask × List Bool × List Bool
  | [], streamA, streamB => ([], [], streamA, streamB)
  | .copyA :: rest, streamA, streamB =>
    let sig := streamA.take 4
    let r := processLevelQueue rest (streamA.drop 4) streamB
    (sig ++ r.1, copyChildTasks .copyA sig ++ r.2.1, r.2.2.1, r.2.2.2)
  | .copyB :: rest, streamA, streamB =>
    let sig := streamB.take 4
    let r := processLevelQueue rest streamA (streamB.drop 4)
    (sig ++ r.1, copyChildTasks .copyB sig ++ r.2.1, r.2.2.1, r.2.2.2)
  | .merge :: rest, streamA, streamB =>
    let sigA := streamA.take 4
    let sigB := streamB.take 4
    let outSig := List.zipWith (· || ·) sigA sigB
    let r := processLevelQueue rest (streamA.drop 4) (streamB.drop 4)
    (outSig ++ r.1, mergeChildTasks sigA sigB ++ r.2.1, r.2.2.1, r.2.2.2)

private theorem processLevelQueue_append (t₁ t₂ : List SumTask) (sA sB : List Bool) :
    let r₁ := processLevelQueue t₁ sA sB
    let r₂ := processLevelQueue t₂ r₁.2.2.1 r₁.2.2.2
    processLevelQueue (t₁ ++ t₂) sA sB =
      (r₁.1 ++ r₂.1, r₁.2.1 ++ r₂.2.1, r₂.2.2.1, r₂.2.2.2) := by
  induction t₁ generalizing sA sB with
  | nil => simp [processLevelQueue]
  | cons task rest ih =>
    cases task <;> simp [processLevelQueue, ih, List.append_assoc]

/-- Specification of the level-`ℓ` task queue for two trees `A, B : K2Tree h`. -/
public def levelTasks : {h : ℕ} → (ℓ : ℕ) → K2Tree h → K2Tree h → List SumTask
  | _, 0, .empty, .empty => []
  | _, 0, .one, .empty => [.copyA]
  | _, 0, .node _ _ _ _, .empty => [.copyA]
  | _, 0, .empty, .one => [.copyB]
  | _, 0, .empty, .node _ _ _ _ => [.copyB]
  | _, 0, .one, .one => [.merge]
  | _, 0, .node _ _ _ _, .node _ _ _ _ => [.merge]
  | _, _ + 1, .empty, .empty => []
  | _, _ + 1, .one, .empty => []
  | _, _ + 1, .empty, .one => []
  | _, _ + 1, .one, .one => []
  | _, ℓ + 1, .node a0 a1 a2 a3, .empty =>
    (levelTasks ℓ a0 .empty ++ levelTasks ℓ a1 .empty) ++
    (levelTasks ℓ a2 .empty ++ levelTasks ℓ a3 .empty)
  | _, ℓ + 1, .empty, .node b0 b1 b2 b3 =>
    (levelTasks ℓ .empty b0 ++ levelTasks ℓ .empty b1) ++
    (levelTasks ℓ .empty b2 ++ levelTasks ℓ .empty b3)
  | _, ℓ + 1, .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    (levelTasks ℓ a0 b0 ++ levelTasks ℓ a1 b1) ++
    (levelTasks ℓ a2 b2 ++ levelTasks ℓ a3 b3)

private theorem copyChildTasks_copyA_eq {h : ℕ} (q : K2Tree h) :
    (if (!q.isEmpty) = true then [SumTask.copyA] else []) = levelTasks 0 q .empty := by
  cases q <;> simp [levelTasks]

private theorem copyChildTasks_copyB_eq {h : ℕ} (q : K2Tree h) :
    (if (!q.isEmpty) = true then [SumTask.copyB] else []) = levelTasks 0 .empty q := by
  cases q <;> simp [levelTasks]

private theorem mergeChildTasks_pair_eq {h : ℕ} (a b : K2Tree h) :
    (match !a.isEmpty, !b.isEmpty with
      | true, true => [SumTask.merge]
      | true, false => [SumTask.copyA]
      | false, true => [SumTask.copyB]
      | false, false => []) = levelTasks 0 a b := by
  cases a <;> cases b <;> simp [levelTasks]

private theorem take_four_cons4 (x0 x1 x2 x3 : Bool) (rem : List Bool) :
    ([x0, x1, x2, x3] ++ rem).take 4 = [x0, x1, x2, x3] := rfl

private theorem drop_four_cons4 (x0 x1 x2 x3 : Bool) (rem : List Bool) :
    ([x0, x1, x2, x3] ++ rem).drop 4 = rem := rfl

/-- Single-level invariant for the sequential queue-based merge: processing `levelTasks ℓ A B`
on `(A.levelBits ℓ ++ remA, B.levelBits ℓ ++ remB)` emits `(k2Add A B).levelBits ℓ`,
produces `levelTasks (ℓ + 1) A B`, and leaves `(remA, remB)` intact (`main.tex:205-208`). -/
public theorem processLevelQueue_levelTasks {h : ℕ} (A B : K2Tree h) (ℓ : ℕ) (hlt : ℓ < h)
    (remA remB : List Bool) :
    processLevelQueue (levelTasks ℓ A B) (A.levelBits ℓ ++ remA) (B.levelBits ℓ ++ remB) =
      ((k2Add A B).levelBits ℓ, levelTasks (ℓ + 1) A B, remA, remB) := by
  induction h generalizing ℓ remA remB with
  | zero => omega
  | succ h ih =>
    cases A with
    | empty =>
      cases B with
      | empty =>
        cases ℓ <;> simp [levelTasks, processLevelQueue, k2Add]
      | node b0 b1 b2 b3 =>
        cases ℓ with
        | zero =>
          simp only [levelTasks, k2Add, K2Tree.levelBits_empty, List.nil_append,
            K2Tree.levelBits_node_zero, processLevelQueue, take_four_cons4, drop_four_cons4,
            List.append_nil, copyChildTasks, List.flatMap_cons, List.flatMap_nil]
          rw [copyChildTasks_copyB_eq b0, copyChildTasks_copyB_eq b1,
            copyChildTasks_copyB_eq b2, copyChildTasks_copyB_eq b3]
          simp [List.append_assoc]
        | succ ℓ' =>
          have hlt' : ℓ' < h := Nat.lt_of_succ_lt_succ hlt
          simp only [levelTasks, k2Add, K2Tree.levelBits_empty, List.nil_append,
            K2Tree.levelBits_node_succ, List.append_assoc]
          rw [processLevelQueue_append, processLevelQueue_append, processLevelQueue_append]
          have r0 := ih .empty b0 ℓ' hlt'
          have r1 := ih .empty b1 ℓ' hlt'
          have r2 := ih .empty b2 ℓ' hlt'
          have r3 := ih .empty b3 ℓ' hlt'
          simp only [K2Tree.levelBits_empty, List.nil_append, empty_k2Add] at r0 r1 r2 r3
          simp only [r0, r1, r2, r3]
    | node a0 a1 a2 a3 =>
      cases B with
      | empty =>
        cases ℓ with
        | zero =>
          simp only [levelTasks, k2Add, K2Tree.levelBits_empty, List.nil_append,
            K2Tree.levelBits_node_zero, processLevelQueue, take_four_cons4, drop_four_cons4,
            List.append_nil, copyChildTasks, List.flatMap_cons, List.flatMap_nil]
          rw [copyChildTasks_copyA_eq a0, copyChildTasks_copyA_eq a1,
            copyChildTasks_copyA_eq a2, copyChildTasks_copyA_eq a3]
          simp [List.append_assoc]
        | succ ℓ' =>
          have hlt' : ℓ' < h := Nat.lt_of_succ_lt_succ hlt
          simp only [levelTasks, k2Add, K2Tree.levelBits_empty, List.nil_append,
            K2Tree.levelBits_node_succ, List.append_assoc]
          rw [processLevelQueue_append, processLevelQueue_append, processLevelQueue_append]
          have r0 := ih a0 .empty ℓ' hlt'
          have r1 := ih a1 .empty ℓ' hlt'
          have r2 := ih a2 .empty ℓ' hlt'
          have r3 := ih a3 .empty ℓ' hlt'
          simp only [K2Tree.levelBits_empty, List.nil_append, k2Add_empty] at r0 r1 r2 r3
          simp only [r0, r1, r2, r3]
      | node b0 b1 b2 b3 =>
        cases ℓ with
        | zero =>
          simp only [levelTasks, k2Add, K2Tree.levelBits_node_zero, processLevelQueue,
            take_four_cons4, drop_four_cons4, List.append_nil, List.zipWith_cons_cons,
            List.zipWith_nil_left, mergeChildTasks, List.zip_cons_cons, List.zip_nil_left,
            List.flatMap_cons, List.flatMap_nil, k2Add_isEmpty, Bool.not_and]
          rw [mergeChildTasks_pair_eq a0 b0, mergeChildTasks_pair_eq a1 b1,
            mergeChildTasks_pair_eq a2 b2, mergeChildTasks_pair_eq a3 b3]
          simp [List.append_assoc]
        | succ ℓ' =>
          have hlt' : ℓ' < h := Nat.lt_of_succ_lt_succ hlt
          simp only [levelTasks, k2Add, K2Tree.levelBits_node_succ, List.append_assoc]
          rw [processLevelQueue_append, processLevelQueue_append, processLevelQueue_append]
          rw [ih a0 b0 ℓ' hlt', ih a1 b1 ℓ' hlt', ih a2 b2 ℓ' hlt', ih a3 b3 ℓ' hlt']

/-- Run `rem` levels of the sequential queue-based bitvector merge (`main.tex:205-208`). -/
public def queueSumLevels : ℕ → List SumTask → List Bool → List Bool → List Bool
  | 0, _, _, _ => []
  | rem + 1, tasks, streamA, streamB =>
    let r := processLevelQueue tasks streamA streamB
    r.1 ++ queueSumLevels rem r.2.1 r.2.2.1 r.2.2.2

/-- Total number of queue tasks processed over `rem` levels. -/
public def queueSumWork : ℕ → List SumTask → List Bool → List Bool → ℕ
  | 0, _, _, _ => 0
  | rem + 1, tasks, streamA, streamB =>
    let r := processLevelQueue tasks streamA streamB
    tasks.length + queueSumWork rem r.2.1 r.2.2.1 r.2.2.2

/-- Full sequential single-pass queue-based bitvector sum of two `K2Tree h` bitvectors
(Section 4.2, `main.tex:205-208`). -/
public def queueSum {h : ℕ} (A B : K2Tree h) : List Bool :=
  queueSumLevels h (levelTasks 0 A B) A.encode B.encode

/-- Length of `levelTasks ℓ A B` equals `(k2Add A B).levelCount ℓ` for every `ℓ < h`. -/
public theorem length_levelTasks_eq {h : ℕ} (A B : K2Tree h) {ℓ : ℕ} (hlt : ℓ < h) :
    (levelTasks ℓ A B).length = (k2Add A B).levelCount ℓ := by
  induction h generalizing ℓ with
  | zero => omega
  | succ h ih =>
    cases A with
    | empty =>
      cases B with
      | empty => cases ℓ <;> simp [levelTasks, k2Add]
      | node b0 b1 b2 b3 =>
        cases ℓ with
        | zero => simp [levelTasks, k2Add]
        | succ ℓ' =>
          have hlt' : ℓ' < h := Nat.lt_of_succ_lt_succ hlt
          simp only [levelTasks, k2Add, List.length_append, K2Tree.levelCount_node_succ]
          rw [ih .empty b0 hlt', ih .empty b1 hlt', ih .empty b2 hlt', ih .empty b3 hlt']
          simp only [k2Add]
          omega
    | node a0 a1 a2 a3 =>
      cases B with
      | empty =>
        cases ℓ with
        | zero => simp [levelTasks, k2Add]
        | succ ℓ' =>
          have hlt' : ℓ' < h := Nat.lt_of_succ_lt_succ hlt
          simp only [levelTasks, k2Add_empty, List.length_append, K2Tree.levelCount_node_succ]
          rw [ih a0 .empty hlt', ih a1 .empty hlt', ih a2 .empty hlt', ih a3 .empty hlt']
          simp only [k2Add_empty]
          omega
      | node b0 b1 b2 b3 =>
        cases ℓ with
        | zero => simp [levelTasks, k2Add]
        | succ ℓ' =>
          have hlt' : ℓ' < h := Nat.lt_of_succ_lt_succ hlt
          simp only [levelTasks, k2Add, List.length_append, K2Tree.levelCount_node_succ]
          rw [ih a0 b0 hlt', ih a1 b1 hlt', ih a2 b2 hlt', ih a3 b3 hlt']
          omega

private theorem queueSumLevels_suffix {h : ℕ} (A B : K2Tree h) (ℓ rem : ℕ) (hle : ℓ + rem ≤ h) :
    queueSumLevels rem (levelTasks ℓ A B)
      (((List.range rem).map (· + ℓ)).flatMap A.levelBits)
      (((List.range rem).map (· + ℓ)).flatMap B.levelBits) =
      (((List.range rem).map (· + ℓ)).flatMap (k2Add A B).levelBits) := by
  induction rem generalizing ℓ with
  | zero => simp [queueSumLevels]
  | succ rem ih =>
    have hlt : ℓ < h := by omega
    have hrange : ∀ (T : K2Tree h),
        (((List.range (rem + 1)).map (· + ℓ)).flatMap T.levelBits) =
        T.levelBits ℓ ++ (((List.range rem).map (· + (ℓ + 1))).flatMap T.levelBits) := by
      intro T
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons, Nat.zero_add]
      congr 2
      apply List.map_congr_left
      intro x _
      dsimp
      omega
    rw [queueSumLevels, hrange A, hrange B, hrange (k2Add A B),
      processLevelQueue_levelTasks A B ℓ hlt]
    exact congrArg ((k2Add A B).levelBits ℓ ++ ·) (ih (ℓ + 1) (by omega))

/-- Correctness of the sequential single-pass queue-based bitvector merge algorithm
(Section 4.2, `main.tex:205-208`): `queueSum A B = (k2Add A B).encode`. -/
public theorem queueSum_eq_encode_k2Add {h : ℕ} (A B : K2Tree h) :
    queueSum A B = (k2Add A B).encode := by
  have h0 := queueSumLevels_suffix A B 0 h (by omega)
  have hmap : ∀ (T : K2Tree h),
      (((List.range h).map (· + 0)).flatMap T.levelBits) = T.encode := by
    intro T
    rw [K2Tree.encode_eq_flatMap]
    simp
  rw [queueSum, ← hmap A, ← hmap B, ← hmap (k2Add A B)]
  exact h0

private theorem queueSumWork_suffix {h : ℕ} (A B : K2Tree h) (ℓ rem : ℕ) (hle : ℓ + rem ≤ h) :
    queueSumWork rem (levelTasks ℓ A B)
      (((List.range rem).map (· + ℓ)).flatMap A.levelBits)
      (((List.range rem).map (· + ℓ)).flatMap B.levelBits) =
      ∑ d ∈ Finset.range rem, (k2Add A B).levelCount (ℓ + d) := by
  induction rem generalizing ℓ with
  | zero => simp [queueSumWork]
  | succ rem ih =>
    have hlt : ℓ < h := by omega
    have hrange : ∀ (T : K2Tree h),
        (((List.range (rem + 1)).map (· + ℓ)).flatMap T.levelBits) =
        T.levelBits ℓ ++ (((List.range rem).map (· + (ℓ + 1))).flatMap T.levelBits) := by
      intro T
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons, Nat.zero_add]
      congr 2
      apply List.map_congr_left
      intro x _
      dsimp
      omega
    rw [queueSumWork, hrange A, hrange B, processLevelQueue_levelTasks A B ℓ hlt,
      length_levelTasks_eq A B hlt, ih (ℓ + 1) (by omega), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have heq : ∀ x, ℓ + 1 + x = ℓ + (x + 1) := fun x ↦ by omega
    simp only [heq]
    omega

/-- Work bound of the sequential queue-based bitvector sum (Section 4.2, `main.tex:208`):
the total number of queue tasks processed is at most `A.internalNodes + B.internalNodes`
(i.e. `(|L_A| + |L_B|) / 4 ≤ (a + b) log₂ v`). -/
public theorem queueSumWork_le {h : ℕ} (A B : K2Tree h) :
    queueSumWork h (levelTasks 0 A B) A.encode B.encode ≤
      A.internalNodes + B.internalNodes := by
  have h0 := queueSumWork_suffix A B 0 h (by omega)
  have hmap : ∀ (T : K2Tree h),
      (((List.range h).map (· + 0)).flatMap T.levelBits) = T.encode := by
    intro T
    rw [K2Tree.encode_eq_flatMap]
    simp
  rw [hmap A, hmap B] at h0
  rw [h0]
  simp only [Nat.zero_add, K2Tree.sum_levelCount_eq_internalNodes]
  exact internalNodes_k2Add_le A B

/-- Transposition-aware sum on `LazyK2Matrix` (Section 4.2, `main.tex:210-212`):
merges directly when both flags match; when mixed, transposes the matrix with fewer internal
nodes via `Aᵀ + B = (A + Bᵀ)ᵀ`. -/
public def LazyK2Matrix.add {h : ℕ} (M₁ M₂ : LazyK2Matrix h) : LazyK2Matrix h :=
  match M₁.transposed, M₂.transposed with
  | false, false => ⟨k2Add M₁.tree M₂.tree, false⟩
  | true, true => ⟨k2Add M₁.tree M₂.tree, true⟩
  | true, false =>
    if M₁.tree.internalNodes ≤ M₂.tree.internalNodes then
      ⟨k2Add (k2Transpose M₁.tree) M₂.tree, false⟩
    else
      ⟨k2Add M₁.tree (k2Transpose M₂.tree), true⟩
  | false, true =>
    if M₂.tree.internalNodes ≤ M₁.tree.internalNodes then
      ⟨k2Add M₁.tree (k2Transpose M₂.tree), false⟩
    else
      ⟨k2Add (k2Transpose M₁.tree) M₂.tree, true⟩

/-- Correctness of transposition-aware `LazyK2Matrix.add` (`main.tex:210-212`). -/
public theorem LazyK2Matrix.toMatrix_add {h : ℕ} (M₁ M₂ : LazyK2Matrix h) :
    (M₁.add M₂).toMatrix = bAdd M₁.toMatrix M₂.toMatrix := by
  rcases M₁ with ⟨t₁, tr₁⟩
  rcases M₂ with ⟨t₂, tr₂⟩
  cases tr₁ <;> cases tr₂
  · simp [LazyK2Matrix.add, LazyK2Matrix.toMatrix, toMatrix_k2Add]
  · unfold LazyK2Matrix.add
    dsimp only
    split_ifs <;> simp [LazyK2Matrix.toMatrix, toMatrix_k2Add, toMatrix_k2Transpose, transpose_bAdd]
  · unfold LazyK2Matrix.add
    dsimp only
    split_ifs <;> simp [LazyK2Matrix.toMatrix, toMatrix_k2Add, toMatrix_k2Transpose, transpose_bAdd]
  · simp [LazyK2Matrix.add, LazyK2Matrix.toMatrix, toMatrix_k2Add, transpose_bAdd]

/-! ### Section 4.3: Divide-and-conquer multiplication and rough analysis (`main.tex:214-252`) -/

/-- Divide-and-conquer Boolean multiplication on `k²`-trees (Eq. (1), Section 4.3,
`main.tex:221-240`), pruning products involving empty submatrices immediately. -/
public def k2Mul : {h : ℕ} → K2Tree h → K2Tree h → K2Tree h
  | _, .empty, _ => .empty
  | _, _, .empty => .empty
  | _, .one, .one => .one
  | _, .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    K2Tree.mkNode
      (k2Add (k2Mul a0 b0) (k2Mul a1 b2))
      (k2Add (k2Mul a0 b1) (k2Mul a1 b3))
      (k2Add (k2Mul a2 b0) (k2Mul a3 b2))
      (k2Add (k2Mul a2 b1) (k2Mul a3 b3))

/-- `k2Mul` preserves canonicality. -/
public theorem k2Mul_isCanonical {h : ℕ} {A B : K2Tree h}
    (hA : A.IsCanonical) (hB : B.IsCanonical) : (k2Mul A B).IsCanonical := by
  induction A with
  | empty => exact K2Tree.empty_isCanonical
  | one =>
    cases B
    · exact K2Tree.empty_isCanonical
    · exact K2Tree.one_isCanonical
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    cases B with
    | empty => exact K2Tree.empty_isCanonical
    | node b0 b1 b2 b3 =>
      rw [K2Tree.isCanonical_node_iff] at hA hB
      rcases hA with ⟨ha0, ha1, ha2, ha3, _⟩
      rcases hB with ⟨hb0, hb1, hb2, hb3, _⟩
      exact K2Tree.mkNode_isCanonical
        (k2Add_isCanonical (ih0 ha0 hb0) (ih1 ha1 hb2))
        (k2Add_isCanonical (ih0 ha0 hb1) (ih1 ha1 hb3))
        (k2Add_isCanonical (ih2 ha2 hb0) (ih3 ha3 hb2))
        (k2Add_isCanonical (ih2 ha2 hb1) (ih3 ha3 hb3))

/-- Exact correctness of divide-and-conquer `k²`-tree multiplication
(Eq. (1), Section 4.3, `main.tex:221-240`). -/
public theorem toMatrix_k2Mul {h : ℕ} (A B : K2Tree h) :
    (k2Mul A B).toMatrix = bMul A.toMatrix B.toMatrix := by
  induction A with
  | empty => simp [k2Mul]
  | one =>
    cases B with
    | empty => simp [k2Mul]
    | one =>
      rw [boolMatrix_ext_iff]
      intro i j
      rw [k2Mul, K2Tree.toMatrix_apply, K2Tree.get_one, bMul_eq_true_iff]
      exact ⟨fun _ ↦ ⟨i, by simp [K2Tree.toMatrix_apply], by simp [K2Tree.toMatrix_apply]⟩,
        fun _ ↦ rfl⟩
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    rename_i h
    cases B with
    | empty => simp [k2Mul]
    | node b0 b1 b2 b3 =>
      rw [boolMatrix_ext_iff]
      intro i j
      rw [k2Mul, K2Tree.toMatrix_apply, K2Tree.get_mkNode, K2Tree.get_node, bMul_eq_true_iff]
      have hsplit : (∃ k : Fin (2 ^ (h + 1)),
            (K2Tree.node a0 a1 a2 a3).toMatrix i k = true ∧
            (K2Tree.node b0 b1 b2 b3).toMatrix k j = true) ↔
          (∃ k' : Fin (2 ^ h),
            (K2Tree.node a0 a1 a2 a3).toMatrix i (finHalfEquiv h (.inl k')) = true ∧
            (K2Tree.node b0 b1 b2 b3).toMatrix (finHalfEquiv h (.inl k')) j = true) ∨
          (∃ k' : Fin (2 ^ h),
            (K2Tree.node a0 a1 a2 a3).toMatrix i (finHalfEquiv h (.inr k')) = true ∧
            (K2Tree.node b0 b1 b2 b3).toMatrix (finHalfEquiv h (.inr k')) j = true) := by
        constructor
        · rintro ⟨k, hA, hB⟩
          cases hk : (finHalfEquiv h).symm k with
          | inl k' =>
            have hk' : finHalfEquiv h (.inl k') = k := by
              rw [← hk]; exact (finHalfEquiv h).apply_symm_apply k
            exact Or.inl ⟨k', hk'.symm ▸ hA, hk'.symm ▸ hB⟩
          | inr k' =>
            have hk' : finHalfEquiv h (.inr k') = k := by
              rw [← hk]; exact (finHalfEquiv h).apply_symm_apply k
            exact Or.inr ⟨k', hk'.symm ▸ hA, hk'.symm ▸ hB⟩
        · rintro (⟨k', hA, hB⟩ | ⟨k', hA, hB⟩)
          · exact ⟨finHalfEquiv h (.inl k'), hA, hB⟩
          · exact ⟨finHalfEquiv h (.inr k'), hA, hB⟩
      rw [hsplit]
      cases hi : (finHalfEquiv h).symm i with
      | inl i' =>
        cases hj : (finHalfEquiv h).symm j with
        | inl j' =>
          dsimp only
          rw [← K2Tree.toMatrix_apply, toMatrix_k2Add, bAdd_eq_true_iff, ih0 b0, ih1 b2,
            bMul_eq_true_iff, bMul_eq_true_iff]
          simp [K2Tree.toMatrix_apply, K2Tree.get_node, hi, hj]
        | inr j' =>
          dsimp only
          rw [← K2Tree.toMatrix_apply, toMatrix_k2Add, bAdd_eq_true_iff, ih0 b1, ih1 b3,
            bMul_eq_true_iff, bMul_eq_true_iff]
          simp [K2Tree.toMatrix_apply, K2Tree.get_node, hi, hj]
      | inr i' =>
        cases hj : (finHalfEquiv h).symm j with
        | inl j' =>
          dsimp only
          rw [← K2Tree.toMatrix_apply, toMatrix_k2Add, bAdd_eq_true_iff, ih2 b0, ih3 b2,
            bMul_eq_true_iff, bMul_eq_true_iff]
          simp [K2Tree.toMatrix_apply, K2Tree.get_node, hi, hj]
        | inr j' =>
          dsimp only
          rw [← K2Tree.toMatrix_apply, toMatrix_k2Add, bAdd_eq_true_iff, ih2 b1, ih3 b3,
            bMul_eq_true_iff, bMul_eq_true_iff]
          simp [K2Tree.toMatrix_apply, K2Tree.get_node, hi, hj]

/-- Transposition-aware `k²`-tree multiplication interpreting quadrants `1` and `2` swapped
on the fly whenever `trA` or `trB` is set (Section 4.3, `main.tex:244`). -/
public def k2MulTrans : {h : ℕ} → Bool → Bool → K2Tree h → K2Tree h → K2Tree h
  | _, _, _, .empty, _ => .empty
  | _, _, _, _, .empty => .empty
  | _, _, _, .one, .one => .one
  | _, trA, trB, .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    let x1 := if trA then a2 else a1
    let x2 := if trA then a1 else a2
    let y1 := if trB then b2 else b1
    let y2 := if trB then b1 else b2
    K2Tree.mkNode
      (k2Add (k2MulTrans trA trB a0 b0) (k2MulTrans trA trB x1 y2))
      (k2Add (k2MulTrans trA trB a0 y1) (k2MulTrans trA trB x1 b3))
      (k2Add (k2MulTrans trA trB x2 b0) (k2MulTrans trA trB a3 y2))
      (k2Add (k2MulTrans trA trB x2 y1) (k2MulTrans trA trB a3 b3))

/-- `k2MulTrans` equals `k2Mul` on the (un)transposed trees (`main.tex:244`). -/
public theorem k2MulTrans_eq_k2Mul {h : ℕ} (trA trB : Bool) (A B : K2Tree h) :
    k2MulTrans trA trB A B =
      k2Mul (if trA then k2Transpose A else A) (if trB then k2Transpose B else B) := by
  induction A with
  | empty =>
    cases trA <;> cases trB <;> simp [k2MulTrans, k2Transpose, k2Mul]
  | one =>
    cases B <;> cases trA <;> cases trB <;> simp [k2MulTrans, k2Transpose, k2Mul]
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    cases B with
    | empty =>
      cases trA <;> cases trB <;> simp [k2MulTrans, k2Transpose, k2Mul]
    | node b0 b1 b2 b3 =>
      cases trA <;> cases trB <;>
        simp [k2MulTrans, k2Transpose, k2Mul, ih0, ih1, ih2, ih3]

/-- Multiplication on `LazyK2Matrix` using on-the-fly quadrant swapping (`main.tex:244`). -/
public def LazyK2Matrix.mul {h : ℕ} (M₁ M₂ : LazyK2Matrix h) : LazyK2Matrix h :=
  ⟨k2MulTrans M₁.transposed M₂.transposed M₁.tree M₂.tree, false⟩

/-- Exact correctness of `LazyK2Matrix.mul` (`main.tex:244`). -/
public theorem LazyK2Matrix.toMatrix_mul {h : ℕ} (M₁ M₂ : LazyK2Matrix h) :
    (M₁.mul M₂).toMatrix = bMul M₁.toMatrix M₂.toMatrix := by
  rcases M₁ with ⟨t₁, tr₁⟩
  rcases M₂ with ⟨t₂, tr₂⟩
  simp only [LazyK2Matrix.mul, LazyK2Matrix.toMatrix, Bool.false_eq_true, ↓reduceIte,
    k2MulTrans_eq_k2Mul, toMatrix_k2Mul]
  cases tr₁ <;> cases tr₂ <;> simp [toMatrix_k2Transpose]

/-! #### Recursive-call count, worst-case bound, counterexample, and average-case analysis
(Section 4.3, `main.tex:246-251`) -/

/-- Total number of nonempty recursive calls executed by `k2Mul A B`. -/
public def k2MulCalls : {h : ℕ} → K2Tree h → K2Tree h → ℕ
  | _, .empty, _ => 0
  | _, _, .empty => 0
  | _, .one, .one => 1
  | _, .node a0 a1 a2 a3, .node b0 b1 b2 b3 =>
    1 + k2MulCalls a0 b0 + k2MulCalls a1 b2 + k2MulCalls a0 b1 + k2MulCalls a1 b3 +
      k2MulCalls a2 b0 + k2MulCalls a3 b2 + k2MulCalls a2 b1 + k2MulCalls a3 b3

/-- Number of nonempty recursive calls executed by `k2Mul A B` at recursion depth `ℓ`. -/
public def k2MulCallsAt : {h : ℕ} → K2Tree h → K2Tree h → ℕ → ℕ
  | _, .empty, _, _ => 0
  | _, _, .empty, _ => 0
  | _, .one, .one, 0 => 1
  | _, .one, .one, _ + 1 => 0
  | _, .node _ _ _ _, .node _ _ _ _, 0 => 1
  | _, .node a0 a1 a2 a3, .node b0 b1 b2 b3, ℓ + 1 =>
    k2MulCallsAt a0 b0 ℓ + k2MulCallsAt a1 b2 ℓ + k2MulCallsAt a0 b1 ℓ + k2MulCallsAt a1 b3 ℓ +
      k2MulCallsAt a2 b0 ℓ + k2MulCallsAt a3 b2 ℓ + k2MulCallsAt a2 b1 ℓ + k2MulCallsAt a3 b3 ℓ

/-- `k2MulCalls A B` equals the sum of `k2MulCallsAt A B ℓ` over levels `0 ≤ ℓ ≤ h`. -/
public theorem k2MulCalls_eq_sum_at {h : ℕ} (A B : K2Tree h) :
    k2MulCalls A B = ∑ ℓ ∈ Finset.range (h + 1), k2MulCallsAt A B ℓ := by
  induction A with
  | empty => simp [k2MulCalls, k2MulCallsAt]
  | one =>
    cases B with
    | empty => simp [k2MulCalls, k2MulCallsAt]
    | one => simp [k2MulCalls, k2MulCallsAt]
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    cases B with
    | empty => simp [k2MulCalls, k2MulCallsAt]
    | node b0 b1 b2 b3 =>
      rw [Finset.sum_range_succ']
      simp only [k2MulCalls, k2MulCallsAt, Finset.sum_add_distrib, ← ih0, ← ih1, ← ih2, ← ih3]
      omega

/-- At depth `ℓ`, `k2Mul` makes at most `8^ℓ` recursive calls (`T(v²) = 8 T(v²/4)`,
`main.tex:247-248`). -/
public theorem k2MulCallsAt_le_eight_pow {h : ℕ} (A B : K2Tree h) (ℓ : ℕ) :
    k2MulCallsAt A B ℓ ≤ 8 ^ ℓ := by
  induction A generalizing ℓ with
  | empty => simp [k2MulCallsAt]
  | one =>
    cases B with
    | empty => simp [k2MulCallsAt]
    | one => cases ℓ <;> simp [k2MulCallsAt]
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    cases B with
    | empty => simp [k2MulCallsAt]
    | node b0 b1 b2 b3 =>
      cases ℓ with
      | zero => simp [k2MulCallsAt]
      | succ ℓ' =>
        simp only [k2MulCallsAt]
        have h1 := ih0 b0 ℓ'
        have h2 := ih1 b2 ℓ'
        have h3 := ih0 b1 ℓ'
        have h4 := ih1 b3 ℓ'
        have h5 := ih2 b0 ℓ'
        have h6 := ih3 b2 ℓ'
        have h7 := ih2 b1 ℓ'
        have h8 := ih3 b3 ℓ'
        rw [Nat.pow_succ]
        omega

/-- At every depth `ℓ`, `k2Mul` makes at most `a * b` recursive calls for canonical `A, B`. -/
public theorem k2MulCallsAt_le_mul_onesCount {h : ℕ} {A B : K2Tree h}
    (hA : A.IsCanonical) (hB : B.IsCanonical) (ℓ : ℕ) :
    k2MulCallsAt A B ℓ ≤ A.onesCount * B.onesCount := by
  induction A generalizing ℓ with
  | empty => simp [k2MulCallsAt]
  | one =>
    cases B with
    | empty => simp [k2MulCallsAt]
    | one => cases ℓ <;> simp [k2MulCallsAt]
  | node a0 a1 a2 a3 ih0 ih1 ih2 ih3 =>
    cases B with
    | empty => simp [k2MulCallsAt]
    | node b0 b1 b2 b3 =>
      rw [K2Tree.isCanonical_node_iff] at hA hB
      rcases hA with ⟨ha0, ha1, ha2, ha3, hneA⟩
      rcases hB with ⟨hb0, hb1, hb2, hb3, hneB⟩
      cases ℓ with
      | zero =>
        have h1A := K2Tree.one_le_onesCount (T := K2Tree.node a0 a1 a2 a3)
          ((K2Tree.isCanonical_node_iff ..).mpr ⟨ha0, ha1, ha2, ha3, hneA⟩) (fun h ↦ by cases h)
        have h1B := K2Tree.one_le_onesCount (T := K2Tree.node b0 b1 b2 b3)
          ((K2Tree.isCanonical_node_iff ..).mpr ⟨hb0, hb1, hb2, hb3, hneB⟩) (fun h ↦ by cases h)
        simp only [k2MulCallsAt]
        nlinarith
      | succ ℓ' =>
        simp only [k2MulCallsAt, K2Tree.onesCount_node]
        have h1 := ih0 ha0 hb0 ℓ'
        have h2 := ih1 ha1 hb2 ℓ'
        have h3 := ih0 ha0 hb1 ℓ'
        have h4 := ih1 ha1 hb3 ℓ'
        have h5 := ih2 ha2 hb0 ℓ'
        have h6 := ih3 ha3 hb2 ℓ'
        have h7 := ih2 ha2 hb1 ℓ'
        have h8 := ih3 ha3 hb3 ℓ'
        nlinarith

/-- General worst-case upper bound on the number of `k2Mul` recursive calls:
`k2MulCalls A B ≤ ∑_{ℓ=0}^h min(8^ℓ, a * b) ≤ (h + 1) * a * b`. -/
public theorem k2MulCalls_le {h : ℕ} {A B : K2Tree h}
    (hA : A.IsCanonical) (hB : B.IsCanonical) :
    k2MulCalls A B ≤ ∑ ℓ ∈ Finset.range (h + 1), min (8 ^ ℓ) (nnz A.toMatrix * nnz B.toMatrix) ∧
    k2MulCalls A B ≤ (h + 1) * (nnz A.toMatrix * nnz B.toMatrix) := by
  rw [k2MulCalls_eq_sum_at, K2Tree.nnz_toMatrix_eq_onesCount, K2Tree.nnz_toMatrix_eq_onesCount]
  constructor
  · exact Finset.sum_le_sum fun ℓ _ ↦
      le_min (k2MulCallsAt_le_eight_pow A B ℓ) (k2MulCallsAt_le_mul_onesCount hA hB ℓ)
  · calc
      ∑ ℓ ∈ Finset.range (h + 1), k2MulCallsAt A B ℓ
          ≤ ∑ _ℓ ∈ Finset.range (h + 1), (A.onesCount * B.onesCount) :=
        Finset.sum_le_sum fun ℓ _ ↦ k2MulCallsAt_le_mul_onesCount hA hB ℓ
      _ = (h + 1) * (A.onesCount * B.onesCount) := by simp

/-- Sparse `2^h × 2^h` tree whose `2^h` ones all lie in column `0`. -/
public def colZeroTree : (h : ℕ) → K2Tree h
  | 0 => .one
  | h + 1 => .node (colZeroTree h) .empty (colZeroTree h) .empty

/-- Sparse `2^h × 2^h` tree whose `2^h` ones all lie in row `0`. -/
public def rowZeroTree : (h : ℕ) → K2Tree h
  | 0 => .one
  | h + 1 => .node (rowZeroTree h) (rowZeroTree h) .empty .empty

/-- `colZeroTree h` is canonical and has exactly `2^h` ones. -/
public theorem colZeroTree_spec (h : ℕ) :
    (colZeroTree h).IsCanonical ∧ nnz (colZeroTree h).toMatrix = 2 ^ h := by
  rw [K2Tree.nnz_toMatrix_eq_onesCount]
  induction h with
  | zero => exact ⟨K2Tree.one_isCanonical, by simp [colZeroTree]⟩
  | succ h ih =>
    constructor
    · rw [colZeroTree, K2Tree.isCanonical_node_iff]
      refine ⟨ih.1, K2Tree.empty_isCanonical, ih.1, K2Tree.empty_isCanonical, Or.inl ?_⟩
      cases h <;> exact fun hc ↦ by cases hc
    · simp only [colZeroTree, K2Tree.onesCount_node, K2Tree.onesCount_empty, ih.2]
      rw [Nat.pow_succ]
      omega

/-- `rowZeroTree h` is canonical and has exactly `2^h` ones. -/
public theorem rowZeroTree_spec (h : ℕ) :
    (rowZeroTree h).IsCanonical ∧ nnz (rowZeroTree h).toMatrix = 2 ^ h := by
  rw [K2Tree.nnz_toMatrix_eq_onesCount]
  induction h with
  | zero => exact ⟨K2Tree.one_isCanonical, by simp [rowZeroTree]⟩
  | succ h ih =>
    constructor
    · rw [rowZeroTree, K2Tree.isCanonical_node_iff]
      refine ⟨ih.1, ih.1, K2Tree.empty_isCanonical, K2Tree.empty_isCanonical, Or.inl ?_⟩
      cases h <;> exact fun hc ↦ by cases hc
    · simp only [rowZeroTree, K2Tree.onesCount_node, K2Tree.onesCount_empty, ih.2]
      rw [Nat.pow_succ]
      omega

/-- Exact recursive-call count on `(colZeroTree h, rowZeroTree h)`:
`3 * k2MulCalls (colZeroTree h) (rowZeroTree h) = 4^(h + 1) - 1` (hence `> 4^h = a * b`). -/
public theorem three_mul_k2MulCalls_colZero_rowZero (h : ℕ) :
    3 * k2MulCalls (colZeroTree h) (rowZeroTree h) = 4 ^ (h + 1) - 1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hstep : k2MulCalls (colZeroTree (h + 1)) (rowZeroTree (h + 1)) =
        1 + 4 * k2MulCalls (colZeroTree h) (rowZeroTree h) := by
      simp only [colZeroTree, rowZeroTree, k2MulCalls]
      omega
    have hpos : 1 ≤ 4 ^ (h + 1) := Nat.one_le_pow (h + 1) 4 (by decide)
    rw [hstep, Nat.mul_add, Nat.mul_left_comm, ih, Nat.pow_succ]
    omega

/-- Counterexample clarifying the worst-case claim in Section 4.3's rough analysis
(`main.tex:248`): for every constant `C : ℝ`, there exist canonical `2^h × 2^h` trees
`A = colZeroTree h` and `B = rowZeroTree h` with `a = b = v = 2^h` ones whose actual
recursive-call count strictly exceeds `C * min(a, b) * √(max(a, b)) * log₂(v² / max(a, b))`
(which equals `C * (2^h)^(3/2) * h`), because `k2MulCalls ≥ 4^h = v²`. -/
public theorem k2MulCalls_worst_case_exceeds_rough_bound (C : ℝ) :
    ∃ h : ℕ, 1 ≤ h ∧
      let A := colZeroTree h
      let B := rowZeroTree h
      A.IsCanonical ∧ B.IsCanonical ∧
      nnz A.toMatrix = 2 ^ h ∧ nnz B.toMatrix = 2 ^ h ∧
      C * (((2 ^ h : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * (h : ℝ)) < (k2MulCalls A B : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
  let h : ℕ := 2 * (k + 4)
  refine ⟨h, by omega, (colZeroTree_spec h).1, (rowZeroTree_spec h).1,
    (colZeroTree_spec h).2, (rowZeroTree_spec h).2, ?_⟩
  have hcalls_ge : (4 ^ h : ℕ) ≤ k2MulCalls (colZeroTree h) (rowZeroTree h) := by
    have h3 := three_mul_k2MulCalls_colZero_rowZero h
    have h4 : 4 ^ (h + 1) = 4 * 4 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 4 ^ h := Nat.one_le_pow h 4 (by decide)
    omega
  have hcallsR : (4 : ℝ) ^ h ≤ (k2MulCalls (colZeroTree h) (rowZeroTree h) : ℝ) := by
    exact_mod_cast hcalls_ge
  have hpow32 : ((2 ^ h : ℕ) : ℝ) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ (3 * (k + 4)) := by
    have hbase : ((2 ^ h : ℕ) : ℝ) = ((2 : ℝ) ^ (k + 4)) ^ (2 : ℕ) := by
      push_cast
      rw [← pow_mul]
      congr 1
      omega
    rw [hbase, ← Real.rpow_natCast ((2 : ℝ) ^ (k + 4)) 2,
      ← Real.rpow_mul (by positivity)]
    have hexp : ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = (3 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast, ← pow_mul, Nat.mul_comm]
  have h4h : (4 : ℝ) ^ h = (2 : ℝ) ^ (3 * (k + 4)) * (2 : ℝ) ^ (k + 4) := by
    have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h42, ← pow_mul, ← pow_add]
    congr 1
    omega
  have hnat_bound : k * h < 2 ^ (k + 4) := by
    have hlin : ∀ m : ℕ, 2 * m * (m + 4) < 2 ^ (m + 4) := by
      intro m
      induction m with
      | zero => decide
      | succ m ihm =>
        cases m with
        | zero => decide
        | succ m' =>
          cases m' with
          | zero => decide
          | succ m'' =>
            have hih : 2 * (m'' + 2) * (m'' + 6) < 2 ^ (m'' + 6) := ihm
            have hpow : 2 ^ (m'' + 7) = 2 * 2 ^ (m'' + 6) := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have hgoal : 2 * (m'' + 3) * (m'' + 7) < 2 ^ (m'' + 7) := by
              have hstep : 2 * (m'' + 3) * (m'' + 7) ≤ 2 * (2 * (m'' + 2) * (m'' + 6)) := by
                nlinarith
              omega
            simpa [Nat.add_assoc] using hgoal
    have := hlin k
    have hh : k * h = 2 * k * (k + 4) := by dsimp [h]; ring
    omega
  have hC_lt : C < (k : ℝ) := lt_of_le_of_lt (le_max_left C 0) hk
  have hk_mul : C * (h : ℝ) < (2 : ℝ) ^ (k + 4) := by
    have hnatR : (k : ℝ) * (h : ℝ) < (2 : ℝ) ^ (k + 4) := by exact_mod_cast hnat_bound
    have hh_pos : (0 : ℝ) < (h : ℝ) := by
      have : 0 < h := by omega
      exact_mod_cast this
    nlinarith
  rw [hpow32]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (3 * (k + 4)) := by positivity
  calc
    C * ((2 : ℝ) ^ (3 * (k + 4)) * (h : ℝ)) = (2 : ℝ) ^ (3 * (k + 4)) * (C * (h : ℝ)) := by ring
    _ < (2 : ℝ) ^ (3 * (k + 4)) * (2 : ℝ) ^ (k + 4) := mul_lt_mul_of_pos_left hk_mul hpos2
    _ = (4 : ℝ) ^ h := h4h.symm
    _ ≤ (k2MulCalls (colZeroTree h) (rowZeroTree h) : ℝ) := hcallsR

/-- Exact algebraic identity for the balanced/uniform recurrence of Section 4.3 (`main.tex:248`):
`8^ℓ * 2^{ℓ'} = m^(3/2) * (M / m)^(1/2) = m * √M` for `0 < m ≤ M`. -/
public theorem balanced_recurrence_product {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) :
    m ^ ((3 : ℝ) / 2) * (M / m) ^ ((1 : ℝ) / 2) = m * Real.sqrt M := by
  rw [Real.div_rpow hM hm.le, ← Real.sqrt_eq_rpow, ← mul_div_assoc, mul_comm (m ^ ((3 : ℝ) / 2)),
    mul_div_assoc, ← Real.rpow_sub hm]
  have h1 : (3 : ℝ) / 2 - (1 : ℝ) / 2 = 1 := by norm_num
  rw [h1, Real.rpow_one, mul_comm]

/-- Exact average-case summand identity at level `ℓ` in Section 4.3 (`main.tex:250`):
`8^ℓ * (a / 4^ℓ) * (b / 4^ℓ) * (2^ℓ / v) = ab / v` for any `v ≠ 0`. -/
public theorem avg_level_summands_eq (a b v : ℝ) (ℓ : ℕ) :
    (8 : ℝ) ^ ℓ * (a / (4 : ℝ) ^ ℓ) * (b / (4 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ / v) = a * b / v := by
  have h4 : (4 : ℝ) ^ ℓ ≠ 0 := by positivity
  have hnum : (8 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (4 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  calc
    (8 : ℝ) ^ ℓ * (a / (4 : ℝ) ^ ℓ) * (b / (4 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ / v)
        = ((8 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ) / ((4 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ) * (a * b / v) := by ring
    _ = ((4 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ) / ((4 : ℝ) ^ ℓ * (4 : ℝ) ^ ℓ) * (a * b / v) := by rw [hnum]
    _ = a * b / v := by rw [div_self (mul_ne_zero h4 h4), one_mul]

/-- Exact expected matching-witness count over independent `v × v` Boolean matrices with
marginal entry probabilities `a / v²` and `b / v²` (`main.tex:250, 460`):
`∑_{i, k, j ∈ Fin v} (a / v²) * (b / v²) = ab / v`. -/
public theorem expected_matching_triples_eq (v : ℕ) (hv : v ≠ 0) (a b : ℝ) :
    ∑ _i : Fin v, ∑ _k : Fin v, ∑ _j : Fin v, (a / ((v : ℝ) ^ 2)) * (b / ((v : ℝ) ^ 2)) =
      a * b / (v : ℝ) := by
  have hvR : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hvR]

/-! ### Section 4.5: Pruned restricted `k²`-tree operations (`main.tex:262-279`) -/

/-- Recursive row restriction `⟨r⟩T` on a `k²`-tree, pruning the two quadrants not
intersecting row `r` (Section 4.5, `main.tex:266`). -/
public def k2RestrictRow : {h : ℕ} → Fin (2 ^ h) → K2Tree h → K2Tree h
  | _, _, .empty => .empty
  | _, _, .one => .one
  | h + 1, r, .node q0 q1 q2 q3 =>
    match (finHalfEquiv h).symm r with
    | .inl r' => K2Tree.mkNode (k2RestrictRow r' q0) (k2RestrictRow r' q1) .empty .empty
    | .inr r' => K2Tree.mkNode .empty .empty (k2RestrictRow r' q2) (k2RestrictRow r' q3)

/-- Recursive column restriction `T⟨c⟩` on a `k²`-tree, pruning the two quadrants not
intersecting column `c` (Section 4.5, `main.tex:266`). -/
public def k2RestrictCol : {h : ℕ} → Fin (2 ^ h) → K2Tree h → K2Tree h
  | _, _, .empty => .empty
  | _, _, .one => .one
  | h + 1, c, .node q0 q1 q2 q3 =>
    match (finHalfEquiv h).symm c with
    | .inl c' => K2Tree.mkNode (k2RestrictCol c' q0) .empty (k2RestrictCol c' q2) .empty
    | .inr c' => K2Tree.mkNode .empty (k2RestrictCol c' q1) .empty (k2RestrictCol c' q3)

/-- Recursive cell restriction `⟨r⟩T⟨c⟩` on a `k²`-tree (`main.tex:266`). -/
public def k2RestrictCell {h : ℕ} (r c : Fin (2 ^ h)) (T : K2Tree h) : K2Tree h :=
  k2RestrictCol c (k2RestrictRow r T)

/-- Optional row/column restriction on a `k²`-tree. -/
public def k2OptRestrict {h : ℕ} (r? c? : Option (Fin (2 ^ h))) (T : K2Tree h) : K2Tree h :=
  let T₁ := match r? with | none => T | some r => k2RestrictRow r T
  match c? with | none => T₁ | some c => k2RestrictCol c T₁

/-- Pruned restricted Boolean sum `⟨r?⟩(A + B)⟨c?⟩` implemented as
`⟨r?⟩A⟨c?⟩ + ⟨r?⟩B⟨c?⟩` (Section 4.5, `main.tex:266`). -/
public def k2AddRestricted {h : ℕ} (r? c? : Option (Fin (2 ^ h))) (A B : K2Tree h) : K2Tree h :=
  k2Add (k2OptRestrict r? c? A) (k2OptRestrict r? c? B)

/-- Pruned restricted Boolean product `⟨r?⟩(A × B)⟨c?⟩` implemented as
`(⟨r?⟩A) × (B⟨c?⟩)` (Section 4.5, `main.tex:270`). -/
public def k2MulRestricted {h : ℕ} (r? c? : Option (Fin (2 ^ h))) (A B : K2Tree h) : K2Tree h :=
  k2Mul (k2OptRestrict r? none A) (k2OptRestrict none c? B)

/-- `k2RestrictRow` preserves canonicality. -/
public theorem k2RestrictRow_isCanonical {h : ℕ} (r : Fin (2 ^ h)) {T : K2Tree h}
    (hT : T.IsCanonical) : (k2RestrictRow r T).IsCanonical := by
  induction T with
  | empty => exact K2Tree.empty_isCanonical
  | one => exact K2Tree.one_isCanonical
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h
    rw [K2Tree.isCanonical_node_iff] at hT
    rcases hT with ⟨h0, h1, h2, h3, _⟩
    dsimp [k2RestrictRow]
    cases (finHalfEquiv h).symm r with
    | inl r' =>
      exact K2Tree.mkNode_isCanonical (ih0 r' h0) (ih1 r' h1)
        K2Tree.empty_isCanonical K2Tree.empty_isCanonical
    | inr r' =>
      exact K2Tree.mkNode_isCanonical K2Tree.empty_isCanonical K2Tree.empty_isCanonical
        (ih2 r' h2) (ih3 r' h3)

/-- `k2RestrictCol` preserves canonicality. -/
public theorem k2RestrictCol_isCanonical {h : ℕ} (c : Fin (2 ^ h)) {T : K2Tree h}
    (hT : T.IsCanonical) : (k2RestrictCol c T).IsCanonical := by
  induction T with
  | empty => exact K2Tree.empty_isCanonical
  | one => exact K2Tree.one_isCanonical
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h
    rw [K2Tree.isCanonical_node_iff] at hT
    rcases hT with ⟨h0, h1, h2, h3, _⟩
    dsimp [k2RestrictCol]
    cases (finHalfEquiv h).symm c with
    | inl c' =>
      exact K2Tree.mkNode_isCanonical (ih0 c' h0) K2Tree.empty_isCanonical
        (ih2 c' h2) K2Tree.empty_isCanonical
    | inr c' =>
      exact K2Tree.mkNode_isCanonical K2Tree.empty_isCanonical (ih1 c' h1)
        K2Tree.empty_isCanonical (ih3 c' h3)

/-- Correctness of pruned row restriction on `k²`-trees (`main.tex:266`). -/
public theorem toMatrix_k2RestrictRow {h : ℕ} (r : Fin (2 ^ h)) (T : K2Tree h) :
    (k2RestrictRow r T).toMatrix = rowRestrict r T.toMatrix := by
  induction T with
  | empty =>
    rw [boolMatrix_ext_iff]
    intro i j
    simp [k2RestrictRow, rowRestrict_eq_true_iff]
  | one =>
    rw [boolMatrix_ext_iff]
    intro i j
    have hir : i = r := Fin.ext (by have := i.isLt; have := r.isLt; omega)
    simp [k2RestrictRow, rowRestrict_eq_true_iff, K2Tree.toMatrix_apply, hir]
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h
    rw [boolMatrix_ext_iff]
    intro i j
    rw [rowRestrict_eq_true_iff, K2Tree.toMatrix_apply, K2Tree.toMatrix_apply]
    dsimp [k2RestrictRow]
    have hsymm_eq : i = r ↔ (finHalfEquiv h).symm i = (finHalfEquiv h).symm r :=
      (finHalfEquiv h).symm.injective.eq_iff.symm
    rw [hsymm_eq]
    cases hr : (finHalfEquiv h).symm r with
    | inl r' =>
      rw [K2Tree.get_mkNode, K2Tree.get_node, K2Tree.get_node]
      cases hi : (finHalfEquiv h).symm i with
      | inl i' =>
        cases hj : (finHalfEquiv h).symm j with
        | inl j' =>
          have h0 := (boolMatrix_ext_iff.mp (ih0 r')) i' j'
          simpa [K2Tree.toMatrix_apply, rowRestrict_eq_true_iff] using h0
        | inr j' =>
          have h1 := (boolMatrix_ext_iff.mp (ih1 r')) i' j'
          simpa [K2Tree.toMatrix_apply, rowRestrict_eq_true_iff] using h1
      | inr i' =>
        cases hj : (finHalfEquiv h).symm j <;> simp
    | inr r' =>
      rw [K2Tree.get_mkNode, K2Tree.get_node, K2Tree.get_node]
      cases hi : (finHalfEquiv h).symm i with
      | inl i' =>
        cases hj : (finHalfEquiv h).symm j <;> simp
      | inr i' =>
        cases hj : (finHalfEquiv h).symm j with
        | inl j' =>
          have h2 := (boolMatrix_ext_iff.mp (ih2 r')) i' j'
          simpa [K2Tree.toMatrix_apply, rowRestrict_eq_true_iff] using h2
        | inr j' =>
          have h3 := (boolMatrix_ext_iff.mp (ih3 r')) i' j'
          simpa [K2Tree.toMatrix_apply, rowRestrict_eq_true_iff] using h3

/-- Correctness of pruned column restriction on `k²`-trees (`main.tex:266`). -/
public theorem toMatrix_k2RestrictCol {h : ℕ} (c : Fin (2 ^ h)) (T : K2Tree h) :
    (k2RestrictCol c T).toMatrix = colRestrict c T.toMatrix := by
  induction T with
  | empty =>
    rw [boolMatrix_ext_iff]
    intro i j
    simp [k2RestrictCol, colRestrict_eq_true_iff]
  | one =>
    rw [boolMatrix_ext_iff]
    intro i j
    have hjc : j = c := Fin.ext (by have := j.isLt; have := c.isLt; omega)
    simp [k2RestrictCol, colRestrict_eq_true_iff, K2Tree.toMatrix_apply, hjc]
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h
    rw [boolMatrix_ext_iff]
    intro i j
    rw [colRestrict_eq_true_iff, K2Tree.toMatrix_apply, K2Tree.toMatrix_apply]
    dsimp [k2RestrictCol]
    have hsymm_eq : j = c ↔ (finHalfEquiv h).symm j = (finHalfEquiv h).symm c :=
      (finHalfEquiv h).symm.injective.eq_iff.symm
    rw [hsymm_eq]
    cases hc : (finHalfEquiv h).symm c with
    | inl c' =>
      rw [K2Tree.get_mkNode, K2Tree.get_node, K2Tree.get_node]
      cases hi : (finHalfEquiv h).symm i with
      | inl i' =>
        cases hj : (finHalfEquiv h).symm j with
        | inl j' =>
          have h0 := (boolMatrix_ext_iff.mp (ih0 c')) i' j'
          simpa [K2Tree.toMatrix_apply, colRestrict_eq_true_iff] using h0
        | inr j' => simp
      | inr i' =>
        cases hj : (finHalfEquiv h).symm j with
        | inl j' =>
          have h2 := (boolMatrix_ext_iff.mp (ih2 c')) i' j'
          simpa [K2Tree.toMatrix_apply, colRestrict_eq_true_iff] using h2
        | inr j' => simp
    | inr c' =>
      rw [K2Tree.get_mkNode, K2Tree.get_node, K2Tree.get_node]
      cases hi : (finHalfEquiv h).symm i with
      | inl i' =>
        cases hj : (finHalfEquiv h).symm j with
        | inl j' => simp
        | inr j' =>
          have h1 := (boolMatrix_ext_iff.mp (ih1 c')) i' j'
          simpa [K2Tree.toMatrix_apply, colRestrict_eq_true_iff] using h1
      | inr i' =>
        cases hj : (finHalfEquiv h).symm j with
        | inl j' => simp
        | inr j' =>
          have h3 := (boolMatrix_ext_iff.mp (ih3 c')) i' j'
          simpa [K2Tree.toMatrix_apply, colRestrict_eq_true_iff] using h3

/-- Correctness of pruned cell restriction on `k²`-trees (`main.tex:266`). -/
public theorem toMatrix_k2RestrictCell {h : ℕ} (r c : Fin (2 ^ h)) (T : K2Tree h) :
    (k2RestrictCell r c T).toMatrix = cellRestrict r c T.toMatrix := by
  rw [k2RestrictCell, toMatrix_k2RestrictCol, toMatrix_k2RestrictRow,
    cellRestrict_eq_colRestrict_rowRestrict]

/-- Correctness of optional `k²`-tree restriction. -/
public theorem toMatrix_k2OptRestrict {h : ℕ} (r? c? : Option (Fin (2 ^ h))) (T : K2Tree h) :
    (k2OptRestrict r? c? T).toMatrix = optRestrict r? c? T.toMatrix := by
  cases r? <;> cases c? <;>
    simp [k2OptRestrict, toMatrix_k2RestrictRow, toMatrix_k2RestrictCol,
      cellRestrict_eq_colRestrict_rowRestrict]

/-- Correctness of pruned restricted Boolean sum on `k²`-trees (Section 4.5, `main.tex:266`). -/
public theorem toMatrix_k2AddRestricted {h : ℕ} (r? c? : Option (Fin (2 ^ h))) (A B : K2Tree h) :
    (k2AddRestricted r? c? A B).toMatrix = optRestrict r? c? (bAdd A.toMatrix B.toMatrix) := by
  rw [k2AddRestricted, toMatrix_k2Add, toMatrix_k2OptRestrict, toMatrix_k2OptRestrict,
    optRestrict_bAdd]

/-- Correctness of pruned restricted Boolean product on `k²`-trees
(Section 4.5, `main.tex:270`). -/
public theorem toMatrix_k2MulRestricted {h : ℕ} (r? c? : Option (Fin (2 ^ h))) (A B : K2Tree h) :
    (k2MulRestricted r? c? A B).toMatrix = optRestrict r? c? (bMul A.toMatrix B.toMatrix) := by
  rw [k2MulRestricted, toMatrix_k2Mul, toMatrix_k2OptRestrict, toMatrix_k2OptRestrict,
    optRestrict_bMul]

end Papers.arxiv_2307_14930
