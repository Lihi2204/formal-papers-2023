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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2307_14930.BooleanMatrix

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k²`-Trees, Level-Order Bitvectors, `rank₁` Navigation, and Space Bounds

Formalizes Section 2.3 of Arroyuelo, Gómez-Brandón, and Navarro
(*Evaluating Regular Path Queries on Compressed Adjacency Matrices*, `arXiv:2307.14930`,
`main.tex:134-145`).

## Main definitions

* `K2Tree h`: height-`h` quadtree (`k = 2`) representing a `2^h × 2^h` Boolean matrix
  in z-order (`0` = top-left, `1` = top-right, `2` = bottom-left, `3` = bottom-right),
  with canonicality predicate `IsCanonical` (`main.tex:138`).
* `K2Tree.toMatrix`, `K2Tree.ofMatrix`: exact bijection between canonical `K2Tree h` and
  `BoolMatrix (Fin (2 ^ h))`.
* `K2Tree.levelBits`, `K2Tree.levelCount`, `K2Tree.encode`, `rank1`, `k2ChildPos`:
  level-order bitvector `L[1..4n]`, `rank₁(L, i)`, and child-position navigation
  (`main.tex:140`).

## Main results

* `K2Tree.toMatrix_ofMatrix`, `K2Tree.ofMatrix_toMatrix`, `K2Tree.nnz_toMatrix_eq_onesCount`:
  exact matrix correspondence and support-size equality.
* `K2Tree.length_encode`: `|L| = 4n` where `n` is the number of internal nodes (`main.tex:140`).
* `K2Tree.k2ChildPos_eq_nodePos`: repaired child-navigation theorem proving that child `j`
  of an internal node starting at 1-based position `i` (with `L[i + j] = 1`) starts at
  1-based position `4 * rank₁(L, i + j) + 1`, paired with `literal_rank_formula_counterexample`
  showing that `main.tex:140`'s literal `4 * rank₁(L, i) + 1` fails on its own `0110` example.
* `K2Tree.length_encode_le_coarse`: `|L| ≤ 4 a log₂ v` (`main.tex:142`).
* `K2Tree.length_encode_le_tight`: exact space bound
  `|L| ≤ 4 a log₄(v² / a) + 4a / 3 - 4 / 3` for every `1 ≤ a ≤ v²` (`main.tex:143`).
-/

public section

namespace Papers.arxiv_2307_14930

/-! ### Height-indexed `k²`-tree structure and matrix bijection (`main.tex:138`) -/

/-- A `k²`-tree (with `k = 2`) of height `h` representing a `2^h × 2^h` Boolean matrix
in z-order (Section 2.3, `main.tex:138`). -/
public inductive K2Tree : ℕ → Type
  /-- Empty (all-zero) submatrix leaf at height `h`. -/
  | empty {h : ℕ} : K2Tree h
  /-- Nonempty `1 × 1` cell (`1`) at height `0`. -/
  | one : K2Tree 0
  /-- Internal node splitting a `2^{h+1} × 2^{h+1}` matrix into 4 quadrants in z-order:
  `q0` (top-left), `q1` (top-right), `q2` (bottom-left), `q3` (bottom-right). -/
  | node {h : ℕ} (q0 q1 q2 q3 : K2Tree h) : K2Tree (h + 1)
  deriving DecidableEq

/-- Boolean emptiness test for a `K2Tree`. -/
public def K2Tree.isEmpty {h : ℕ} : K2Tree h → Bool
  | .empty => true
  | .one => false
  | .node _ _ _ _ => false

/-- Smart node constructor pruning an all-empty quadruple to `.empty` (`main.tex:138`). -/
public def K2Tree.mkNode {h : ℕ} (q0 q1 q2 q3 : K2Tree h) : K2Tree (h + 1) :=
  if q0.isEmpty && q1.isEmpty && q2.isEmpty && q3.isEmpty then .empty else .node q0 q1 q2 q3

/-- Canonicality invariant: no internal node has all four children empty (`main.tex:138`). -/
public def K2Tree.IsCanonical : {h : ℕ} → K2Tree h → Prop
  | _, .empty => True
  | _, .one => True
  | _, .node q0 q1 q2 q3 =>
    q0.IsCanonical ∧ q1.IsCanonical ∧ q2.IsCanonical ∧ q3.IsCanonical ∧
    (q0 ≠ .empty ∨ q1 ≠ .empty ∨ q2 ≠ .empty ∨ q3 ≠ .empty)

/-- `.empty` is canonical. -/
public theorem K2Tree.empty_isCanonical {h : ℕ} : (K2Tree.empty : K2Tree h).IsCanonical := by
  trivial

/-- `.one` is canonical. -/
public theorem K2Tree.one_isCanonical : K2Tree.one.IsCanonical := by trivial

/-- Number of `1`-entries stored in a `K2Tree`. -/
public def K2Tree.onesCount : {h : ℕ} → K2Tree h → ℕ
  | _, .empty => 0
  | _, .one => 1
  | _, .node q0 q1 q2 q3 => q0.onesCount + q1.onesCount + q2.onesCount + q3.onesCount

/-- Number of internal nodes `n` in a `K2Tree` (each contributes one 4-bit signature to `L`). -/
public def K2Tree.internalNodes : {h : ℕ} → K2Tree h → ℕ
  | _, .empty => 0
  | _, .one => 0
  | _, .node q0 q1 q2 q3 =>
    1 + q0.internalNodes + q1.internalNodes + q2.internalNodes + q3.internalNodes

/-- Equivalence `Fin (2^h) ⊕ Fin (2^h) ≃ Fin (2^(h+1))` splitting indices into upper/lower
halves (`main.tex:138`). -/
public def finHalfEquiv (h : ℕ) : Fin (2 ^ h) ⊕ Fin (2 ^ h) ≃ Fin (2 ^ (h + 1)) where
  toFun
    | .inl i => ⟨i.val, by rw [Nat.pow_succ]; omega⟩
    | .inr i => ⟨2 ^ h + i.val, by rw [Nat.pow_succ]; omega⟩
  invFun i :=
    if hi : i.val < 2 ^ h then
      .inl ⟨i.val, hi⟩
    else
      .inr ⟨i.val - 2 ^ h, by
        have hiLt : i.val < 2 ^ h * 2 := by simpa [Nat.pow_succ] using i.isLt
        omega⟩
  left_inv
    | .inl i => by simp [i.isLt]
    | .inr i => by
      have hnot : ¬ (2 ^ h + i.val < 2 ^ h) := by omega
      simp [hnot]
  right_inv i := by
    by_cases hi : i.val < 2 ^ h
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      ext
      dsimp
      omega

/-- Extract one of the four `2^h × 2^h` quadrants of a `2^{h+1} × 2^{h+1}` Boolean matrix
(`0`: top-left, `1`: top-right, `2`: bottom-left, `3`: bottom-right). -/
public def subquadrant {h : ℕ} (A : BoolMatrix (Fin (2 ^ (h + 1)))) (q : Fin 4) :
    BoolMatrix (Fin (2 ^ h)) :=
  Matrix.of fun i j ↦
    let ri : Fin (2 ^ (h + 1)) :=
      if q.val < 2 then finHalfEquiv h (.inl i) else finHalfEquiv h (.inr i)
    let cj : Fin (2 ^ (h + 1)) :=
      if q.val % 2 = 0 then finHalfEquiv h (.inl j) else finHalfEquiv h (.inr j)
    A ri cj

/-- Entry lookup in a `K2Tree h` at coordinates `(i, j) : Fin (2^h) × Fin (2^h)`. -/
public def K2Tree.get : {h : ℕ} → K2Tree h → Fin (2 ^ h) → Fin (2 ^ h) → Bool
  | _, .empty, _, _ => false
  | _, .one, _, _ => true
  | h + 1, .node q0 q1 q2 q3, i, j =>
    match (finHalfEquiv h).symm i, (finHalfEquiv h).symm j with
    | .inl i', .inl j' => q0.get i' j'
    | .inl i', .inr j' => q1.get i' j'
    | .inr i', .inl j' => q2.get i' j'
    | .inr i', .inr j' => q3.get i' j'

/-- Convert a `K2Tree h` to the `2^h × 2^h` Boolean matrix it represents (`main.tex:138`). -/
public def K2Tree.toMatrix {h : ℕ} (T : K2Tree h) : BoolMatrix (Fin (2 ^ h)) :=
  Matrix.of fun i j ↦ T.get i j

/-- Build the canonical `K2Tree h` representing a `2^h × 2^h` Boolean matrix (`main.tex:138`). -/
public def K2Tree.ofMatrix : {h : ℕ} → BoolMatrix (Fin (2 ^ h)) → K2Tree h
  | 0, A => if A ⟨0, by decide⟩ ⟨0, by decide⟩ then .one else .empty
  | _ + 1, A =>
    K2Tree.mkNode
      (K2Tree.ofMatrix (subquadrant A 0))
      (K2Tree.ofMatrix (subquadrant A 1))
      (K2Tree.ofMatrix (subquadrant A 2))
      (K2Tree.ofMatrix (subquadrant A 3))

/-- Entrywise characterization of `K2Tree.toMatrix`. -/
public theorem K2Tree.toMatrix_apply {h : ℕ} (T : K2Tree h) (i j : Fin (2 ^ h)) :
    T.toMatrix i j = T.get i j := by rfl

/-- `get` on `.empty` is `false`. -/
@[simp]
public theorem K2Tree.get_empty {h : ℕ} (i j : Fin (2 ^ h)) :
    (K2Tree.empty : K2Tree h).get i j = false := by rfl

/-- `get` on `.one` is `true`. -/
@[simp]
public theorem K2Tree.get_one (i j : Fin (2 ^ 0)) :
    K2Tree.one.get i j = true := by rfl

/-- `get` on `.node` dispatches to the four quadrants via `finHalfEquiv`. -/
public theorem K2Tree.get_node {h : ℕ} (q0 q1 q2 q3 : K2Tree h) (i j : Fin (2 ^ (h + 1))) :
    (K2Tree.node q0 q1 q2 q3).get i j =
      match (finHalfEquiv h).symm i, (finHalfEquiv h).symm j with
      | .inl i', .inl j' => q0.get i' j'
      | .inl i', .inr j' => q1.get i' j'
      | .inr i', .inl j' => q2.get i' j'
      | .inr i', .inr j' => q3.get i' j' := by rfl

/-- Characterization of canonicality for an internal `.node`. -/
public theorem K2Tree.isCanonical_node_iff {h : ℕ} (q0 q1 q2 q3 : K2Tree h) :
    (K2Tree.node q0 q1 q2 q3).IsCanonical ↔
      q0.IsCanonical ∧ q1.IsCanonical ∧ q2.IsCanonical ∧ q3.IsCanonical ∧
      (q0 ≠ .empty ∨ q1 ≠ .empty ∨ q2 ≠ .empty ∨ q3 ≠ .empty) := by rfl

/-- `onesCount` on `.empty` is `0`. -/
@[simp]
public theorem K2Tree.onesCount_empty {h : ℕ} : (K2Tree.empty : K2Tree h).onesCount = 0 := by rfl

/-- `onesCount` on `.one` is `1`. -/
@[simp]
public theorem K2Tree.onesCount_one : K2Tree.one.onesCount = 1 := by rfl

/-- `onesCount` on `.node` sums the four quadrants. -/
@[simp]
public theorem K2Tree.onesCount_node {h : ℕ} (q0 q1 q2 q3 : K2Tree h) :
    (K2Tree.node q0 q1 q2 q3).onesCount =
      q0.onesCount + q1.onesCount + q2.onesCount + q3.onesCount := by rfl

/-- `internalNodes` on `.empty` is `0`. -/
@[simp]
public theorem K2Tree.internalNodes_empty {h : ℕ} :
    (K2Tree.empty : K2Tree h).internalNodes = 0 := by rfl

/-- `internalNodes` on `.one` is `0`. -/
@[simp]
public theorem K2Tree.internalNodes_one : K2Tree.one.internalNodes = 0 := by rfl

/-- `internalNodes` on `.node` is `1` plus the sum of its four quadrants. -/
@[simp]
public theorem K2Tree.internalNodes_node {h : ℕ} (q0 q1 q2 q3 : K2Tree h) :
    (K2Tree.node q0 q1 q2 q3).internalNodes =
      1 + q0.internalNodes + q1.internalNodes + q2.internalNodes + q3.internalNodes := by rfl

/-- `isEmpty` on `.empty` is `true`. -/
@[simp]
public theorem K2Tree.isEmpty_empty {h : ℕ} : (K2Tree.empty : K2Tree h).isEmpty = true := by rfl

/-- `isEmpty` on `.one` is `false`. -/
@[simp]
public theorem K2Tree.isEmpty_one : K2Tree.one.isEmpty = false := by rfl

/-- `isEmpty` on `.node` is `false`. -/
@[simp]
public theorem K2Tree.isEmpty_node {h : ℕ} (q0 q1 q2 q3 : K2Tree h) :
    (K2Tree.node q0 q1 q2 q3).isEmpty = false := by rfl

/-- `isEmpty` is `true` iff the tree is `.empty`. -/
@[simp]
public theorem K2Tree.isEmpty_eq_true_iff {h : ℕ} (T : K2Tree h) :
    T.isEmpty = true ↔ T = .empty := by
  cases T <;> simp [K2Tree.isEmpty]

/-- `isEmpty` is `false` iff the tree is not `.empty`. -/
@[simp]
public theorem K2Tree.isEmpty_eq_false_iff {h : ℕ} (T : K2Tree h) :
    T.isEmpty = false ↔ T ≠ .empty := by
  cases T <;> simp [K2Tree.isEmpty]

/-- `mkNode` preserves canonicality. -/
public theorem K2Tree.mkNode_isCanonical {h : ℕ} {q0 q1 q2 q3 : K2Tree h}
    (h0 : q0.IsCanonical) (h1 : q1.IsCanonical) (h2 : q2.IsCanonical) (h3 : q3.IsCanonical) :
    (K2Tree.mkNode q0 q1 q2 q3).IsCanonical := by
  unfold K2Tree.mkNode
  split_ifs with hempty
  · exact K2Tree.empty_isCanonical
  · refine ⟨h0, h1, h2, h3, ?_⟩
    simp only [Bool.and_eq_true, K2Tree.isEmpty_eq_true_iff, not_and] at hempty
    by_cases c0 : q0 = .empty
    · by_cases c1 : q1 = .empty
      · by_cases c2 : q2 = .empty
        · exact Or.inr (Or.inr (Or.inr (hempty ⟨⟨c0, c1⟩, c2⟩)))
        · exact Or.inr (Or.inr (Or.inl c2))
      · exact Or.inr (Or.inl c1)
    · exact Or.inl c0

/-- `ofMatrix` always produces a canonical `K2Tree`. -/
public theorem K2Tree.ofMatrix_isCanonical {h : ℕ} (A : BoolMatrix (Fin (2 ^ h))) :
    (K2Tree.ofMatrix A).IsCanonical := by
  induction h with
  | zero =>
    dsimp [K2Tree.ofMatrix]
    split_ifs
    · exact K2Tree.one_isCanonical
    · exact K2Tree.empty_isCanonical
  | succ h ih =>
    exact K2Tree.mkNode_isCanonical (ih _) (ih _) (ih _) (ih _)

/-- `mkNode` has the same `get` lookup as `.node`. -/
public theorem K2Tree.get_mkNode {h : ℕ} (q0 q1 q2 q3 : K2Tree h)
    (i j : Fin (2 ^ (h + 1))) :
    (K2Tree.mkNode q0 q1 q2 q3).get i j = (K2Tree.node q0 q1 q2 q3).get i j := by
  unfold K2Tree.mkNode
  split_ifs with hempty
  · simp only [Bool.and_eq_true, K2Tree.isEmpty_eq_true_iff] at hempty
    rcases hempty with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    simp only [K2Tree.get]
    cases (finHalfEquiv h).symm i <;> cases (finHalfEquiv h).symm j <;> rfl
  · rfl

/-- `toMatrix` on `.empty` is `bZero`. -/
@[simp]
public theorem K2Tree.toMatrix_empty {h : ℕ} :
    (K2Tree.empty : K2Tree h).toMatrix = bZero := by
  ext i j
  simp [K2Tree.toMatrix_apply, K2Tree.get]

/-- `toMatrix` is a left inverse to `ofMatrix`: every `2^h × 2^h` Boolean matrix is
faithfully represented by its `k²`-tree (`main.tex:138`). -/
public theorem K2Tree.toMatrix_ofMatrix {h : ℕ} (A : BoolMatrix (Fin (2 ^ h))) :
    (K2Tree.ofMatrix A).toMatrix = A := by
  induction h with
  | zero =>
    ext i j
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
    subst hi; subst hj
    rw [K2Tree.toMatrix_apply]
    dsimp [K2Tree.ofMatrix]
    split_ifs with hA
    · simp [K2Tree.get, hA]
    · simp [K2Tree.get, Bool.eq_false_of_not_eq_true hA]
  | succ h ih =>
    ext i j
    rw [K2Tree.toMatrix_apply]
    dsimp [K2Tree.ofMatrix]
    rw [K2Tree.get_mkNode, K2Tree.get]
    cases hi : (finHalfEquiv h).symm i with
    | inl i' =>
      cases hj : (finHalfEquiv h).symm j with
      | inl j' =>
        have h0 := congrFun (congrFun (ih (subquadrant A 0)) i') j'
        rw [K2Tree.toMatrix_apply] at h0
        dsimp only
        rw [h0]
        have hi' : finHalfEquiv h (.inl i') = i := by
          rw [← hi]; exact (finHalfEquiv h).apply_symm_apply i
        have hj' : finHalfEquiv h (.inl j') = j := by
          rw [← hj]; exact (finHalfEquiv h).apply_symm_apply j
        simp [subquadrant, hi', hj']
      | inr j' =>
        have h1 := congrFun (congrFun (ih (subquadrant A 1)) i') j'
        rw [K2Tree.toMatrix_apply] at h1
        dsimp only
        rw [h1]
        have hi' : finHalfEquiv h (.inl i') = i := by
          rw [← hi]; exact (finHalfEquiv h).apply_symm_apply i
        have hj' : finHalfEquiv h (.inr j') = j := by
          rw [← hj]; exact (finHalfEquiv h).apply_symm_apply j
        simp [subquadrant, hi', hj']
    | inr i' =>
      cases hj : (finHalfEquiv h).symm j with
      | inl j' =>
        have h2 := congrFun (congrFun (ih (subquadrant A 2)) i') j'
        rw [K2Tree.toMatrix_apply] at h2
        dsimp only
        rw [h2]
        have hi' : finHalfEquiv h (.inr i') = i := by
          rw [← hi]; exact (finHalfEquiv h).apply_symm_apply i
        have hj' : finHalfEquiv h (.inl j') = j := by
          rw [← hj]; exact (finHalfEquiv h).apply_symm_apply j
        simp [subquadrant, hi', hj']
      | inr j' =>
        have h3 := congrFun (congrFun (ih (subquadrant A 3)) i') j'
        rw [K2Tree.toMatrix_apply] at h3
        dsimp only
        rw [h3]
        have hi' : finHalfEquiv h (.inr i') = i := by
          rw [← hi]; exact (finHalfEquiv h).apply_symm_apply i
        have hj' : finHalfEquiv h (.inr j') = j := by
          rw [← hj]; exact (finHalfEquiv h).apply_symm_apply j
        simp [subquadrant, hi', hj']

/-- Extracting quadrant `q` from `(node q0 q1 q2 q3).toMatrix` recovers `q_i.toMatrix`. -/
public theorem K2Tree.subquadrant_toMatrix_node {h : ℕ} (q0 q1 q2 q3 : K2Tree h) :
    subquadrant (K2Tree.node q0 q1 q2 q3).toMatrix 0 = q0.toMatrix ∧
    subquadrant (K2Tree.node q0 q1 q2 q3).toMatrix 1 = q1.toMatrix ∧
    subquadrant (K2Tree.node q0 q1 q2 q3).toMatrix 2 = q2.toMatrix ∧
    subquadrant (K2Tree.node q0 q1 q2 q3).toMatrix 3 = q3.toMatrix := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; simp [subquadrant, K2Tree.toMatrix_apply, K2Tree.get])

/-- `ofMatrix` is a left inverse to `toMatrix` on canonical `k²`-trees: canonical `k²`-trees
are in exact bijection with `2^h × 2^h` Boolean matrices (`main.tex:138`). -/
public theorem K2Tree.ofMatrix_toMatrix {h : ℕ} {T : K2Tree h} (hT : T.IsCanonical) :
    K2Tree.ofMatrix T.toMatrix = T := by
  induction T with
  | empty =>
    rename_i h
    induction h with
    | zero => simp [K2Tree.ofMatrix, K2Tree.toMatrix_apply, K2Tree.get]
    | succ h ih =>
      dsimp [K2Tree.ofMatrix]
      have hq : ∀ q : Fin 4, subquadrant (K2Tree.empty : K2Tree (h + 1)).toMatrix q =
          (K2Tree.empty : K2Tree h).toMatrix := by
        intro q
        ext i j
        simp [subquadrant, K2Tree.toMatrix_apply, K2Tree.get]
      rw [hq 0, hq 1, hq 2, hq 3, ih K2Tree.empty_isCanonical]
      rfl
  | one =>
    simp [K2Tree.ofMatrix, K2Tree.toMatrix_apply, K2Tree.get]
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rcases hT with ⟨h0, h1, h2, h3, hne⟩
    have hsub := K2Tree.subquadrant_toMatrix_node q0 q1 q2 q3
    dsimp [K2Tree.ofMatrix]
    rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2, ih0 h0, ih1 h1, ih2 h2, ih3 h3]
    unfold K2Tree.mkNode
    have hnot : ¬ ((q0.isEmpty && q1.isEmpty && q2.isEmpty && q3.isEmpty) = true) := by
      simp only [Bool.and_eq_true, K2Tree.isEmpty_eq_true_iff]
      tauto
    simp [hnot]

/-- A canonical `K2Tree` is `.empty` iff its represented matrix is `bZero`. -/
public theorem K2Tree.eq_empty_iff_toMatrix_eq_bZero {h : ℕ} {T : K2Tree h} (hT : T.IsCanonical) :
    T = .empty ↔ T.toMatrix = bZero := by
  constructor
  · rintro rfl; simp
  · intro hZ
    rw [← K2Tree.ofMatrix_toMatrix hT, hZ, ← K2Tree.toMatrix_empty (h := h),
      K2Tree.ofMatrix_toMatrix K2Tree.empty_isCanonical]

/-- Every canonical nonempty `K2Tree` contains at least one `1`-entry. -/
public theorem K2Tree.one_le_onesCount {h : ℕ} {T : K2Tree h} (hT : T.IsCanonical)
    (hne : T ≠ .empty) : 1 ≤ T.onesCount := by
  induction T with
  | empty => exact absurd rfl hne
  | one => exact le_rfl
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rcases hT with ⟨h0, h1, h2, h3, hne'⟩
    dsimp [K2Tree.onesCount]
    rcases hne' with c0 | c1 | c2 | c3
    · have := ih0 h0 c0; omega
    · have := ih1 h1 c1; omega
    · have := ih2 h2 c2; omega
    · have := ih3 h3 c3; omega

/-- `onesCount` equals the support cardinality `nnz` of the represented Boolean matrix. -/
public theorem K2Tree.nnz_toMatrix_eq_onesCount {h : ℕ} (T : K2Tree h) :
    nnz T.toMatrix = T.onesCount := by
  induction T with
  | empty => simp [K2Tree.onesCount]
  | one =>
    rw [nnz_eq_card_filter]
    have hfilt : (Finset.univ.filter fun p : Fin (2 ^ 0) × Fin (2 ^ 0) ↦
        K2Tree.one.toMatrix p.1 p.2 = true) = Finset.univ := by
      ext p
      simp [K2Tree.toMatrix_apply, K2Tree.get]
    rw [hfilt, Finset.card_univ]
    rfl
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h
    dsimp [K2Tree.onesCount]
    rw [← ih0, ← ih1, ← ih2, ← ih3]
    simp only [nnz_eq_card_filter]
    let e : (Fin (2 ^ h) ⊕ Fin (2 ^ h)) × (Fin (2 ^ h) ⊕ Fin (2 ^ h)) ≃
        Fin (2 ^ (h + 1)) × Fin (2 ^ (h + 1)) :=
      Equiv.prodCongr (finHalfEquiv h) (finHalfEquiv h)
    have hcard_eq :
        (Finset.univ.filter fun p : Fin (2 ^ (h + 1)) × Fin (2 ^ (h + 1)) ↦
          (K2Tree.node q0 q1 q2 q3).toMatrix p.1 p.2 = true).card =
        (Finset.univ.filter fun p : (Fin (2 ^ h) ⊕ Fin (2 ^ h)) × (Fin (2 ^ h) ⊕ Fin (2 ^ h)) ↦
          (K2Tree.node q0 q1 q2 q3).toMatrix (finHalfEquiv h p.1) (finHalfEquiv h p.2) =
            true).card := by
      refine Finset.card_bij (fun p _ ↦ e.symm p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa [e] using hp
      · intro p₁ _ p₂ _ hEq
        exact e.symm.injective hEq
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨e p, by simpa [e] using hp, e.symm_apply_apply p⟩
    rw [hcard_eq]
    have hcard_prod : ∀ q : K2Tree h,
        (Finset.univ.filter fun p : Fin (2 ^ h) × Fin (2 ^ h) ↦ q.toMatrix p.1 p.2 = true).card =
        ∑ i : Fin (2 ^ h), ∑ j : Fin (2 ^ h), if q.get i j = true then 1 else 0 := by
      intro q
      rw [Finset.card_filter, Fintype.sum_prod_type]
      rfl
    rw [hcard_prod q0, hcard_prod q1, hcard_prod q2, hcard_prod q3,
      Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, K2Tree.toMatrix_apply, K2Tree.get,
      Equiv.symm_apply_apply, Finset.sum_add_distrib]
    ring

/-- Upper bound `onesCount T ≤ 4 ^ h` since a `2^h × 2^h` matrix has `4^h` entries. -/
public theorem K2Tree.onesCount_le_four_pow {h : ℕ} (T : K2Tree h) :
    T.onesCount ≤ 4 ^ h := by
  induction T with
  | empty => exact Nat.zero_le _
  | one => decide
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h
    dsimp [K2Tree.onesCount]
    rw [Nat.pow_succ]
    omega

/-! ### Level-order traversal, bitvector `L`, and `rank₁` navigation (`main.tex:140`) -/

/-- Level-`ℓ` bits of a `K2Tree h`: concatenation of the 4-bit signatures of all internal
nodes at depth `ℓ`, in left-to-right z-order (Section 2.3, `main.tex:140`). -/
public def K2Tree.levelBits : {h : ℕ} → K2Tree h → ℕ → List Bool
  | _, .empty, _ => []
  | _, .one, _ => []
  | _, .node q0 q1 q2 q3, 0 => [!q0.isEmpty, !q1.isEmpty, !q2.isEmpty, !q3.isEmpty]
  | _, .node q0 q1 q2 q3, ℓ + 1 =>
    (q0.levelBits ℓ ++ q1.levelBits ℓ) ++ (q2.levelBits ℓ ++ q3.levelBits ℓ)

/-- Number of internal nodes at depth `ℓ` in a `K2Tree h`. -/
public def K2Tree.levelCount : {h : ℕ} → K2Tree h → ℕ → ℕ
  | _, .empty, _ => 0
  | _, .one, _ => 0
  | _, .node _ _ _ _, 0 => 1
  | _, .node q0 q1 q2 q3, ℓ + 1 =>
    q0.levelCount ℓ + q1.levelCount ℓ + q2.levelCount ℓ + q3.levelCount ℓ

/-- The level-order bitvector `L[1..4n]` representing a `K2Tree h` (`main.tex:140`). -/
public def K2Tree.encode {h : ℕ} (T : K2Tree h) : List Bool :=
  (List.range h).flatMap (K2Tree.levelBits T)

/-- Total number of internal nodes strictly above level `ℓ` in `T`. -/
public def K2Tree.nodesBefore {h : ℕ} (T : K2Tree h) (ℓ : ℕ) : ℕ :=
  ∑ r ∈ Finset.range ℓ, T.levelCount r

/-- 1-based `rank₁(L, i)` counting the number of `true` bits in the prefix `L[1..i]`
(`main.tex:140`). -/
public def rank1 (L : List Bool) (i : ℕ) : ℕ :=
  (L.take i).count true

/-- `levelBits` on `.empty` is empty. -/
@[simp]
public theorem K2Tree.levelBits_empty {h : ℕ} (ℓ : ℕ) :
    (K2Tree.empty : K2Tree h).levelBits ℓ = [] := by rfl

/-- `levelBits` on `.one` is empty. -/
@[simp]
public theorem K2Tree.levelBits_one (ℓ : ℕ) : K2Tree.one.levelBits ℓ = [] := by rfl

/-- `levelBits` at depth `0` of `.node` is its 4-bit signature. -/
@[simp]
public theorem K2Tree.levelBits_node_zero {h : ℕ} (q0 q1 q2 q3 : K2Tree h) :
    (K2Tree.node q0 q1 q2 q3).levelBits 0 =
      [!q0.isEmpty, !q1.isEmpty, !q2.isEmpty, !q3.isEmpty] := by rfl

/-- `levelBits` at depth `ℓ + 1` of `.node` concatenates the four quadrants in z-order. -/
@[simp]
public theorem K2Tree.levelBits_node_succ {h : ℕ} (q0 q1 q2 q3 : K2Tree h) (ℓ : ℕ) :
    (K2Tree.node q0 q1 q2 q3).levelBits (ℓ + 1) =
      (q0.levelBits ℓ ++ q1.levelBits ℓ) ++ (q2.levelBits ℓ ++ q3.levelBits ℓ) := by rfl

/-- `levelCount` on `.empty` is `0`. -/
@[simp]
public theorem K2Tree.levelCount_empty {h : ℕ} (ℓ : ℕ) :
    (K2Tree.empty : K2Tree h).levelCount ℓ = 0 := by rfl

/-- `levelCount` on `.one` is `0`. -/
@[simp]
public theorem K2Tree.levelCount_one (ℓ : ℕ) : K2Tree.one.levelCount ℓ = 0 := by rfl

/-- `levelCount` at depth `0` of `.node` is `1`. -/
@[simp]
public theorem K2Tree.levelCount_node_zero {h : ℕ} (q0 q1 q2 q3 : K2Tree h) :
    (K2Tree.node q0 q1 q2 q3).levelCount 0 = 1 := by rfl

/-- `levelCount` at depth `ℓ + 1` of `.node` sums its four quadrants. -/
@[simp]
public theorem K2Tree.levelCount_node_succ {h : ℕ} (q0 q1 q2 q3 : K2Tree h) (ℓ : ℕ) :
    (K2Tree.node q0 q1 q2 q3).levelCount (ℓ + 1) =
      q0.levelCount ℓ + q1.levelCount ℓ + q2.levelCount ℓ + q3.levelCount ℓ := by rfl

/-- Expansion of `encode` as levelwise concatenation of `levelBits`. -/
public theorem K2Tree.encode_eq_flatMap {h : ℕ} (T : K2Tree h) :
    T.encode = (List.range h).flatMap (K2Tree.levelBits T) := by rfl

/-- `levelBits T ℓ` has length `4 * levelCount T ℓ` for every `ℓ`. -/
public theorem K2Tree.length_levelBits {h : ℕ} (T : K2Tree h) (ℓ : ℕ) :
    (T.levelBits ℓ).length = 4 * T.levelCount ℓ := by
  induction T generalizing ℓ with
  | empty => simp [K2Tree.levelBits, K2Tree.levelCount]
  | one => simp [K2Tree.levelBits, K2Tree.levelCount]
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    cases ℓ with
    | zero => rfl
    | succ ℓ' =>
      simp only [K2Tree.levelBits, K2Tree.levelCount, List.length_append,
        ih0 ℓ', ih1 ℓ', ih2 ℓ', ih3 ℓ']
      omega

/-- Sum of `levelCount T ℓ` over all internal levels `0 ≤ ℓ < h` equals `internalNodes T`. -/
public theorem K2Tree.sum_levelCount_eq_internalNodes {h : ℕ} (T : K2Tree h) :
    ∑ ℓ ∈ Finset.range h, T.levelCount ℓ = T.internalNodes := by
  induction T with
  | empty => simp [K2Tree.levelCount, K2Tree.internalNodes]
  | one => simp [K2Tree.internalNodes]
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rw [Finset.sum_range_succ']
    simp only [K2Tree.levelCount, Finset.sum_add_distrib, ih0, ih1, ih2, ih3, K2Tree.internalNodes]
    omega

/-- Exact bitvector length `|L| = 4n` where `n` is the number of internal nodes
(Section 2.3, `main.tex:140`). -/
public theorem K2Tree.length_encode {h : ℕ} (T : K2Tree h) :
    T.encode.length = 4 * T.internalNodes := by
  unfold K2Tree.encode
  have hflat : ∀ (k : ℕ),
      ((List.range k).flatMap (K2Tree.levelBits T)).length =
        4 * ∑ ℓ ∈ Finset.range k, T.levelCount ℓ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        ih, K2Tree.length_levelBits T k, Finset.sum_range_succ]
      ring
  rw [hflat h, K2Tree.sum_levelCount_eq_internalNodes]

/-- For a tree of height `m + 1`, `(!T.isEmpty).toNat = T.levelCount 0`. -/
private theorem K2Tree.not_isEmpty_toNat_eq_levelCount_zero {m : ℕ} (T : K2Tree (m + 1)) :
    (if (!T.isEmpty) = true then 1 else 0) = T.levelCount 0 := by
  cases T <;> rfl

/-- Number of `true` bits in `levelBits T ℓ` equals `levelCount T (ℓ + 1)` whenever `ℓ + 1 < h`. -/
public theorem K2Tree.count_levelBits_eq_levelCount_succ {h ℓ : ℕ} (hlt : ℓ + 1 < h)
    (T : K2Tree h) :
    (T.levelBits ℓ).count true = T.levelCount (ℓ + 1) := by
  induction T generalizing ℓ with
  | empty => simp [K2Tree.levelBits, K2Tree.levelCount]
  | one => omega
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rename_i h'
    cases ℓ with
    | zero =>
      cases h' with
      | zero => omega
      | succ m =>
        simp only [K2Tree.levelBits, K2Tree.levelCount, List.count_cons, List.count_nil]
        have h0 := K2Tree.not_isEmpty_toNat_eq_levelCount_zero q0
        have h1 := K2Tree.not_isEmpty_toNat_eq_levelCount_zero q1
        have h2 := K2Tree.not_isEmpty_toNat_eq_levelCount_zero q2
        have h3 := K2Tree.not_isEmpty_toNat_eq_levelCount_zero q3
        cases q0 <;> cases q1 <;> cases q2 <;> cases q3 <;>
          simp [K2Tree.isEmpty, K2Tree.levelCount]
    | succ ℓ' =>
      have hlt' : ℓ' + 1 < h' := by omega
      simp only [K2Tree.levelBits, K2Tree.levelCount, List.count_append,
        ih0 hlt', ih1 hlt', ih2 hlt', ih3 hlt']
      omega

/-- Exact 1-based start position of the `k`-th node at level `ℓ` in `T.encode`. -/
public def K2Tree.nodePos {h : ℕ} (T : K2Tree h) (ℓ k : ℕ) : ℕ :=
  4 * (T.nodesBefore ℓ + k) + 1

/-- Repaired `rank₁`-based child navigation formula (`main.tex:140`):
for a node starting at 1-based position `i`, child `j ∈ {0, 1, 2, 3}` (when `L[i + j] = 1`)
starts at 1-based position `4 * rank₁(L, i + j) + 1`. -/
public def k2ChildPos (L : List Bool) (i j : ℕ) : ℕ :=
  4 * rank1 L (i + j) + 1

/-- Child-index offset within level `ℓ + 1` of the `j`-th child of the `k`-th node at level `ℓ`. -/
public def K2Tree.childIndexInNextLevel {h : ℕ} (T : K2Tree h) (ℓ k : ℕ) (j : Fin 4) : ℕ :=
  ((T.levelBits ℓ).take (4 * k + j.val)).count true

private theorem range_split_three {h ℓ : ℕ} (hlt : ℓ + 1 < h) :
    List.range h =
      List.range ℓ ++ [ℓ] ++ (List.range (h - (ℓ + 1))).map (fun x ↦ (ℓ + 1) + x) := by
  have h1 : h = (ℓ + 1) + (h - (ℓ + 1)) := by omega
  conv_lhs => rw [h1, List.range_add, List.range_succ]

/-- Repaired `rank₁` child-navigation theorem (`main.tex:140`):
for any nonempty `K2Tree h`, any internal level `ℓ` with `ℓ + 1 < h`, any node index
`k < levelCount T ℓ`, and any quadrant `j : Fin 4` whose signature bit is `true`,
the `j`-th child's 4-bit signature starts at 1-based position `4 * rank₁(L, i + j) + 1`,
where `i = T.nodePos ℓ k`. -/
public theorem K2Tree.k2ChildPos_eq_nodePos {h ℓ k : ℕ} (hlt : ℓ + 1 < h)
    {T : K2Tree h} (hne : T ≠ .empty) (hk : k < T.levelCount ℓ) (j : Fin 4)
    (hbit : (T.levelBits ℓ)[4 * k + j.val]'(by rw [K2Tree.length_levelBits]; omega) = true) :
    k2ChildPos T.encode (T.nodePos ℓ k) j.val =
      T.nodePos (ℓ + 1) (T.childIndexInNextLevel ℓ k j) := by
  have hsplit : T.encode =
      (List.range ℓ).flatMap (K2Tree.levelBits T) ++
      (T.levelBits ℓ ++
      ((List.range (h - (ℓ + 1))).map (fun x ↦ (ℓ + 1) + x)).flatMap (K2Tree.levelBits T)) := by
    unfold K2Tree.encode
    rw [range_split_three hlt, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
  have hlenPrevAll : ∀ r, ((List.range r).flatMap (K2Tree.levelBits T)).length =
      4 * T.nodesBefore r := by
    intro r
    unfold K2Tree.nodesBefore
    induction r with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
        ih, K2Tree.length_levelBits T r, Finset.sum_range_succ]
      ring
  have hlenPrev := hlenPrevAll ℓ
  have h0 : T.levelCount 0 = 1 := by
    cases T with
    | empty => exact absurd rfl hne
    | one => omega
    | node _ _ _ _ => rfl
  have hcountPrev : ((List.range ℓ).flatMap (K2Tree.levelBits T)).count true =
      T.nodesBefore (ℓ + 1) - 1 := by
    have hsum : ∀ r, r ≤ ℓ →
        ((List.range r).flatMap (K2Tree.levelBits T)).count true =
          ∑ s ∈ Finset.range r, T.levelCount (s + 1) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.flatMap_append, List.count_append, List.flatMap_singleton,
          ih (Nat.le_of_succ_le hr), K2Tree.count_levelBits_eq_levelCount_succ (by omega) T,
          Finset.sum_range_succ]
    rw [hsum ℓ le_rfl]
    unfold K2Tree.nodesBefore
    rw [Finset.sum_range_succ', h0]
    omega
  have hnodesPos : 1 ≤ T.nodesBefore (ℓ + 1) := by
    unfold K2Tree.nodesBefore
    rw [Finset.sum_range_succ', h0]
    omega
  have hpos : T.nodePos ℓ k + j.val =
      ((List.range ℓ).flatMap (K2Tree.levelBits T)).length + (4 * k + j.val + 1) := by
    rw [hlenPrev]
    unfold K2Tree.nodePos
    omega
  have htake : T.encode.take (T.nodePos ℓ k + j.val) =
      (List.range ℓ).flatMap (K2Tree.levelBits T) ++
      (T.levelBits ℓ).take (4 * k + j.val + 1) := by
    rw [hsplit, hpos, List.take_append, List.take_of_length_le (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.take_append_of_le_length]
    rw [K2Tree.length_levelBits]
    omega
  have htake_succ : (T.levelBits ℓ).take (4 * k + j.val + 1) =
      (T.levelBits ℓ).take (4 * k + j.val) ++ [true] := by
    have hidx : 4 * k + j.val < (T.levelBits ℓ).length := by
      rw [K2Tree.length_levelBits]
      omega
    rw [List.take_succ_eq_append_getElem hidx, hbit]
  unfold k2ChildPos rank1 K2Tree.childIndexInNextLevel
  rw [htake, List.count_append, hcountPrev, htake_succ, List.count_append]
  unfold K2Tree.nodePos
  simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte]
  omega

/-- Concrete counterexample showing that the literal child-position formula
`4 * rank₁(L, i) + 1` in Section 2.3 (`main.tex:140`) fails on the paper's own `0110`
root-signature example (`4 × 4` matrix with nonempty quadrants `A₁` and `A₂`):
at root position `i = 1`, `4 * rank₁(L, 1) + 1 = 1` (pointing back to the root) instead of
position `5` (child `j = 1`) and position `9` (child `j = 2`), whereas `k2ChildPos L 1 j`
(`4 * rank₁(L, 1 + j) + 1`) yields exact positions `5` and `9`. -/
public theorem literal_rank_formula_counterexample :
    ∃ (T : K2Tree 2), T.IsCanonical ∧
      T.levelBits 0 = [false, true, true, false] ∧
      4 * rank1 T.encode (T.nodePos 0 0) + 1 = 1 ∧
      T.nodePos 1 0 = 5 ∧
      T.nodePos 1 1 = 9 ∧
      k2ChildPos T.encode (T.nodePos 0 0) 1 = 5 ∧
      k2ChildPos T.encode (T.nodePos 0 0) 2 = 9 := by
  let q1 : K2Tree 1 := .node .one .empty .empty .empty
  let q2 : K2Tree 1 := .node .empty .empty .empty .one
  let T : K2Tree 2 := .node .empty q1 q2 .empty
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨K2Tree.empty_isCanonical,
      ⟨K2Tree.one_isCanonical, K2Tree.empty_isCanonical, K2Tree.empty_isCanonical,
        K2Tree.empty_isCanonical, Or.inl (by decide)⟩,
      ⟨K2Tree.empty_isCanonical, K2Tree.empty_isCanonical, K2Tree.empty_isCanonical,
        K2Tree.one_isCanonical, Or.inr (Or.inr (Or.inr (by decide)))⟩,
      K2Tree.empty_isCanonical, Or.inr (Or.inl (by decide))⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-! ### Exact `k²`-tree space bounds (`main.tex:142-143`) -/

/-- At every depth `ℓ`, the number of internal nodes is at most `4^ℓ`. -/
public theorem K2Tree.levelCount_le_four_pow {h : ℕ} (T : K2Tree h) (ℓ : ℕ) :
    T.levelCount ℓ ≤ 4 ^ ℓ := by
  induction T generalizing ℓ with
  | empty => simp [K2Tree.levelCount]
  | one => simp [K2Tree.levelCount]
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    cases ℓ with
    | zero => simp [K2Tree.levelCount]
    | succ ℓ' =>
      simp only [K2Tree.levelCount]
      have h0 := ih0 ℓ'
      have h1 := ih1 ℓ'
      have h2 := ih2 ℓ'
      have h3 := ih3 ℓ'
      rw [Nat.pow_succ]
      omega

/-- At every depth `ℓ`, a canonical `K2Tree` has at most `a = T.onesCount` internal nodes
(`main.tex:142-143`). -/
public theorem K2Tree.levelCount_le_onesCount {h : ℕ} {T : K2Tree h} (hT : T.IsCanonical)
    (ℓ : ℕ) : T.levelCount ℓ ≤ T.onesCount := by
  induction T generalizing ℓ with
  | empty => simp [K2Tree.levelCount, K2Tree.onesCount]
  | one => simp [K2Tree.levelCount, K2Tree.onesCount]
  | node q0 q1 q2 q3 ih0 ih1 ih2 ih3 =>
    rcases hT with ⟨h0, h1, h2, h3, hne⟩
    cases ℓ with
    | zero =>
      exact K2Tree.one_le_onesCount ⟨h0, h1, h2, h3, hne⟩ (fun h ↦ by cases h)
    | succ ℓ' =>
      simp only [K2Tree.levelCount, K2Tree.onesCount]
      have b0 := ih0 h0 ℓ'
      have b1 := ih1 h1 ℓ'
      have b2 := ih2 h2 ℓ'
      have b3 := ih3 h3 ℓ'
      omega

/-- Coarse worst-case space bound `|L| ≤ 4 a log₂ v` (Section 2.3, `main.tex:142`). -/
public theorem K2Tree.length_encode_le_coarse {h : ℕ} {T : K2Tree h} (hT : T.IsCanonical) :
    T.encode.length ≤ 4 * nnz T.toMatrix * h := by
  rw [K2Tree.length_encode, ← K2Tree.sum_levelCount_eq_internalNodes,
    K2Tree.nnz_toMatrix_eq_onesCount]
  have hsum : ∑ ℓ ∈ Finset.range h, T.levelCount ℓ ≤ ∑ _ℓ ∈ Finset.range h, T.onesCount :=
    Finset.sum_le_sum fun ℓ _ ↦ K2Tree.levelCount_le_onesCount hT ℓ
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  nlinarith

/-- Geometric sum identity `3 * ∑_{ℓ=0}^{m-1} 4^ℓ = 4^m - 1`. -/
private theorem three_mul_sum_four_pow (m : ℕ) :
    3 * ∑ ℓ ∈ Finset.range m, 4 ^ ℓ = 4 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, Nat.pow_succ]
    have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    omega

/-- Convexity bound `log₄(x) + 4 / (3x) ≤ 4/3` for all `x ∈ [1, 4]`. -/
private theorem log_four_add_inv_le {x : ℝ} (hx1 : 1 ≤ x) (hx4 : x ≤ 4) :
    Real.log x / Real.log 4 + 4 / (3 * x) ≤ 4 / 3 := by
  have hxpos : 0 < x := by linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set t : ℝ := Real.log x / Real.log 4
  have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg hx1) hlog4.le
  have ht1 : t ≤ 1 := (div_le_one hlog4).mpr (Real.log_le_log hxpos hx4)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 4))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  have harg : (1 - t) • (0 : ℝ) + t • (-Real.log 4) = -Real.log x := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    field_simp [hlog4.ne']
  rw [harg, Real.exp_neg, Real.exp_log hxpos, Real.exp_zero, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 4)] at hconv
  simp only [smul_eq_mul, mul_one] at hconv
  have hinv : 4 / (3 * x) = (4 / 3) * x⁻¹ := by ring
  rw [hinv]
  linarith

/-- Exact tight worst-case space bound (Section 2.3, `main.tex:143`):
for every canonical `K2Tree h` with `a = nnz T.toMatrix ≥ 1` ones (and matrix side `v = 2^h`),
`|L| ≤ 4 a log₄(v² / a) + 4a / 3 - 4 / 3` (hence `≤ 4 a log₄(v² / a) + 4a / 3`, with
no positive `O(1)` additive error needed). -/
public theorem K2Tree.length_encode_le_tight {h : ℕ} {T : K2Tree h} (hT : T.IsCanonical)
    (ha : 1 ≤ nnz T.toMatrix) :
    (T.encode.length : ℝ) ≤
      4 * (nnz T.toMatrix : ℝ) *
        (Real.log (((2 ^ h : ℕ) : ℝ) ^ 2 / (nnz T.toMatrix : ℝ)) / Real.log 4) +
      4 * (nnz T.toMatrix : ℝ) / 3 - 4 / 3 := by
  rw [K2Tree.length_encode, ← K2Tree.sum_levelCount_eq_internalNodes,
    K2Tree.nnz_toMatrix_eq_onesCount]
  rw [K2Tree.nnz_toMatrix_eq_onesCount] at ha
  set a : ℕ := T.onesCount
  set N : ℕ := ∑ ℓ ∈ Finset.range h, T.levelCount ℓ
  have ha_le : a ≤ 4 ^ h := K2Tree.onesCount_le_four_pow T
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ha
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hsq : (((2 ^ h : ℕ) : ℝ) ^ 2) = (4 : ℝ) ^ h := by
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hsq, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hfull : a = 4 ^ h
  · have hsum_le : N ≤ ∑ ℓ ∈ Finset.range h, 4 ^ ℓ :=
      Finset.sum_le_sum fun ℓ _ ↦ K2Tree.levelCount_le_four_pow T ℓ
    have hgeom : (3 : ℝ) * ((∑ ℓ ∈ Finset.range h, 4 ^ ℓ : ℕ) : ℝ) = (4 : ℝ) ^ h - 1 := by
      have hnat := three_mul_sum_four_pow h
      have h1 : 1 ≤ 4 ^ h := Nat.one_le_pow h 4 (by decide)
      have hr : ((3 * ∑ ℓ ∈ Finset.range h, 4 ^ ℓ : ℕ) : ℝ) = ((4 ^ h - 1 : ℕ) : ℝ) :=
        congrArg Nat.cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at hr
      exact hr
    have haR : (a : ℝ) = (4 : ℝ) ^ h := by exact_mod_cast hfull
    rw [haR, div_self (by positivity), Real.log_one, zero_div, mul_zero, zero_add]
    have hsumR : (N : ℝ) ≤ ((∑ ℓ ∈ Finset.range h, 4 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast hsum_le
    linarith
  · have ha_lt : a < 4 ^ h := lt_of_le_of_ne ha_le hfull
    set d : ℕ := Nat.log 4 a
    have hd_le : 4 ^ d ≤ a := Nat.pow_log_le_self 4 (by omega)
    have ha_lt_succ : a < 4 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) a
    have hd_lt_h : d < h := by
      by_contra hge
      push Not at hge
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hge
      omega
    have hsplit : N =
        ∑ ℓ ∈ Finset.range (d + 1), T.levelCount ℓ +
        ∑ ℓ ∈ Finset.Ico (d + 1) h, T.levelCount ℓ := by
      unfold N
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
      congr 1
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hpart1 : ∑ ℓ ∈ Finset.range (d + 1), T.levelCount ℓ ≤
        ∑ ℓ ∈ Finset.range (d + 1), 4 ^ ℓ :=
      Finset.sum_le_sum fun ℓ _ ↦ K2Tree.levelCount_le_four_pow T ℓ
    have hpart2 : ∑ ℓ ∈ Finset.Ico (d + 1) h, T.levelCount ℓ ≤ (h - (d + 1)) * a := by
      calc
        ∑ ℓ ∈ Finset.Ico (d + 1) h, T.levelCount ℓ
            ≤ ∑ _ℓ ∈ Finset.Ico (d + 1) h, a :=
          Finset.sum_le_sum fun ℓ _ ↦ K2Tree.levelCount_le_onesCount hT ℓ
        _ = (h - (d + 1)) * a := by simp [Nat.card_Ico]
    have hgeom : (3 : ℝ) * ((∑ ℓ ∈ Finset.range (d + 1), 4 ^ ℓ : ℕ) : ℝ) =
        (4 : ℝ) ^ (d + 1) - 1 := by
      have hnat := three_mul_sum_four_pow (d + 1)
      have h1 : 1 ≤ 4 ^ (d + 1) := Nat.one_le_pow (d + 1) 4 (by decide)
      have hr : ((3 * ∑ ℓ ∈ Finset.range (d + 1), 4 ^ ℓ : ℕ) : ℝ) =
          ((4 ^ (d + 1) - 1 : ℕ) : ℝ) := congrArg Nat.cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at hr
      exact hr
    have hN_nat : N ≤ (∑ ℓ ∈ Finset.range (d + 1), 4 ^ ℓ) + (h - (d + 1)) * a := by
      rw [hsplit]
      exact Nat.add_le_add hpart1 hpart2
    have hsumR : (N : ℝ) ≤
        ((4 : ℝ) ^ (d + 1) - 1) / 3 + ((h - (d + 1) : ℕ) : ℝ) * (a : ℝ) := by
      have h1 : (N : ℝ) ≤
          ((∑ ℓ ∈ Finset.range (d + 1), 4 ^ ℓ : ℕ) : ℝ) + ((h - (d + 1) : ℕ) : ℝ) * (a : ℝ) := by
        exact_mod_cast hN_nat
      linarith
    have hd_sub : ((h - (d + 1) : ℕ) : ℝ) = (h : ℝ) - (d : ℝ) - 1 := by
      have : d + 1 ≤ h := hd_lt_h
      rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
      ring
    set x : ℝ := (a : ℝ) / (4 : ℝ) ^ d
    have h4d_pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    have hx1 : 1 ≤ x := (one_le_div h4d_pos).mpr (by exact_mod_cast hd_le)
    have hx4 : x ≤ 4 := (div_le_iff₀ h4d_pos).mpr (by
      have hle' : (a : ℝ) ≤ (4 : ℝ) ^ (d + 1) := by exact_mod_cast Nat.le_of_lt ha_lt_succ
      rw [pow_succ] at hle'
      linarith)
    have hconv := log_four_add_inv_le hx1 hx4
    have hlog_eq : Real.log ((4 : ℝ) ^ h / (a : ℝ)) / Real.log 4 =
        (h : ℝ) - (d : ℝ) - Real.log x / Real.log 4 := by
      have ha_eq : (a : ℝ) = x * (4 : ℝ) ^ d := by
        simp only [x]
        field_simp [h4d_pos.ne']
      have hdiv_eq : (4 : ℝ) ^ h / (a : ℝ) = (4 : ℝ) ^ h / (4 : ℝ) ^ d / x := by
        rw [ha_eq]
        ring
      have hxpos : 0 < x := by linarith
      rw [hdiv_eq, Real.log_div (by positivity) hxpos.ne',
        Real.log_div (by positivity) h4d_pos.ne', Real.log_pow, Real.log_pow]
      field_simp [hlog4.ne']
    have hpow_x : (4 : ℝ) ^ (d + 1) / 3 = (a : ℝ) * (4 / (3 * x)) := by
      simp only [x]
      rw [pow_succ]
      field_simp [h4d_pos.ne', ha_pos.ne']
    rw [hlog_eq]
    rw [hd_sub] at hsumR
    have hmul : (a : ℝ) * (Real.log x / Real.log 4 + 4 / (3 * x)) ≤ (a : ℝ) * (4 / 3) :=
      mul_le_mul_of_nonneg_left hconv ha_pos.le
    linarith

end Papers.arxiv_2307_14930
