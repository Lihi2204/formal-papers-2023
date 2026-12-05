module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rikio Ichishima, Francesc A.
   Muntaner-Batle, "On the super edge-magicness of graphs with a specific degree sequence",
   arXiv:2308.10661, https://arxiv.org/abs/2308.10661. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Basic
public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2308_10661.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Cycle One-Point Unions `C(m, n)`, Degrees, and Odd-Sum Obstruction

Formalizes the two-cycle one-point union $C(m, n)$ for $m, n \ge 3$ (the simple graph obtained by
identifying one vertex of $C_m$ with one vertex of $C_n$), its computable finiteness and
adjacency instances, its isomorphism-invariant predicate, its vertex degrees, degree sequence,
edge count, and connectivity, and its non-super-edge-magicness when $m + n$ is odd
(`arXiv:2308.10661`), under standard Lean axioms.

## Main declarations

- **Canonical two-cycle one-point union**: `CycleOnePointUnionVertex`, `cycleOnePointUnion`,
  `cycleOnePointUnion_def`, `cycleOnePointUnionCenter`, `cycleOnePointUnionCenter_def`,
  `cycleOnePointUnionLeft`, `cycleOnePointUnionLeft_def`, `cycleOnePointUnionRight`,
  `cycleOnePointUnionRight_def`, and their adjacency and injectivity API.
- **Computable finiteness and decidability**: `cycleOnePointUnionVertexEquiv`,
  `instDecidableEqCycleOnePointUnionVertex`, `instFintypeCycleOnePointUnionVertex`,
  `instDecidableRelCycleOnePointUnionAdj`, `card_cycleOnePointUnionVertex`.
- **Isomorphism-invariant predicate**: `IsTwoCycleOnePointUnion`,
  `isTwoCycleOnePointUnion_def`, `isTwoCycleOnePointUnion_iff`,
  `isTwoCycleOnePointUnion_cycleOnePointUnion`,
  `isTwoCycleOnePointUnion_onePointUnionPair_cycleGraph`, `cycleOnePointUnionComm`,
  `isTwoCycleOnePointUnion_comm`, `Iso.isTwoCycleOnePointUnion_iff`.
- **Degrees, degree sequence, edge count, and connectivity**: `degree_cycleOnePointUnion_center`,
  `degree_cycleOnePointUnion_left_ne`, `degree_cycleOnePointUnion_right_ne`,
  `degree_cycleOnePointUnion_ne_center`, `hasSpecificDegreeSequence_cycleOnePointUnion`,
  `card_edgeFinset_cycleOnePointUnion`, `connected_cycleOnePointUnion`.
- **Odd-sum super edge-magic obstruction and witnesses**:
  `not_isSuperEdgeMagic_cycleOnePointUnion_of_odd`,
  `IsTwoCycleOnePointUnion.not_isSuperEdgeMagic_of_odd`,
  `isTwoCycleOnePointUnion_cycleOnePointUnion_three_four`,
  `not_isSuperEdgeMagic_cycleOnePointUnion_three_four`.

## Source correspondence

Corresponds to `main.tex` (`\label{main_2}` and the Section 1
definition of $C(m, n)$).

## Formalization Notes

None in the definitions and results formalized in this module.
-/

public section

open scoped Finset

namespace Papers.arxiv_2308_10661

/-! ### 1. Canonical Two-Cycle One-Point Union `C(m, n)` -/

/-- Canonical vertex type of the two-cycle one-point union `C(m, n)`, obtained by identifying
vertex `0` of `cycleGraph m` with vertex `0` of `cycleGraph n`. -/
abbrev CycleOnePointUnionVertex (m n : ℕ) [NeZero m] [NeZero n] : Type :=
  SimpleGraph.GluingVertex
    (SimpleGraph.onePointUnionPairIso (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0)

/-- The two-cycle one-point union `C(m, n)`, formed by gluing `cycleGraph m` and `cycleGraph n` at
vertex `0`. -/
def cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n] :
    SimpleGraph (CycleOnePointUnionVertex m n) :=
  SimpleGraph.onePointUnionPair (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0

/-- Definitional characterization of `cycleOnePointUnion`. -/
theorem cycleOnePointUnion_def (m n : ℕ) [NeZero m] [NeZero n] :
    cycleOnePointUnion m n =
      SimpleGraph.onePointUnionPair (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0 :=
  by rfl

/-- The shared center vertex of `cycleOnePointUnion m n`. -/
def cycleOnePointUnionCenter (m n : ℕ) [NeZero m] [NeZero n] : CycleOnePointUnionVertex m n :=
  SimpleGraph.gluingInl
    (SimpleGraph.onePointUnionPairIso (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0) 0

/-- Definitional characterization of `cycleOnePointUnionCenter`. -/
theorem cycleOnePointUnionCenter_def (m n : ℕ) [NeZero m] [NeZero n] :
    cycleOnePointUnionCenter m n =
      SimpleGraph.gluingInl
        (SimpleGraph.onePointUnionPairIso
          (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0)
        0 :=
  by rfl

/-- Canonical injection of the `m`-cycle vertices into `cycleOnePointUnion m n`. -/
def cycleOnePointUnionLeft (m n : ℕ) [NeZero m] [NeZero n] (i : Fin m) :
    CycleOnePointUnionVertex m n :=
  SimpleGraph.gluingInl
    (SimpleGraph.onePointUnionPairIso (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0) i

/-- Definitional characterization of `cycleOnePointUnionLeft`. -/
theorem cycleOnePointUnionLeft_def (m n : ℕ) [NeZero m] [NeZero n] (i : Fin m) :
    cycleOnePointUnionLeft m n i =
      SimpleGraph.gluingInl
        (SimpleGraph.onePointUnionPairIso
          (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0)
        i :=
  by rfl

/-- Canonical injection of the `n`-cycle vertices into `cycleOnePointUnion m n`. -/
def cycleOnePointUnionRight (m n : ℕ) [NeZero m] [NeZero n] (j : Fin n) :
    CycleOnePointUnionVertex m n :=
  SimpleGraph.gluingInr
    (SimpleGraph.onePointUnionPairIso (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0) j

/-- Definitional characterization of `cycleOnePointUnionRight`. -/
theorem cycleOnePointUnionRight_def (m n : ℕ) [NeZero m] [NeZero n] (j : Fin n) :
    cycleOnePointUnionRight m n j =
      SimpleGraph.gluingInr
        (SimpleGraph.onePointUnionPairIso
          (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0)
        j :=
  by rfl

/-- Left basepoint `0` maps to `cycleOnePointUnionCenter m n`. -/
@[simp]
theorem cycleOnePointUnionLeft_zero (m n : ℕ) [NeZero m] [NeZero n] :
    cycleOnePointUnionLeft m n 0 = cycleOnePointUnionCenter m n := by
  rfl

/-- Right basepoint `0` maps to `cycleOnePointUnionCenter m n`. -/
@[simp]
theorem cycleOnePointUnionRight_zero (m n : ℕ) [NeZero m] [NeZero n] :
    cycleOnePointUnionRight m n 0 = cycleOnePointUnionCenter m n :=
  (SimpleGraph.gluingInl_onePointUnionPair_basepoint
    (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0).symm

/-- Injectivity of `cycleOnePointUnionLeft m n`. -/
@[simp]
theorem cycleOnePointUnionLeft_inj (m n : ℕ) [NeZero m] [NeZero n] {i₁ i₂ : Fin m} :
    cycleOnePointUnionLeft m n i₁ = cycleOnePointUnionLeft m n i₂ ↔ i₁ = i₂ :=
  SimpleGraph.gluingInl_inj _

/-- Injectivity of `cycleOnePointUnionRight m n`. -/
@[simp]
theorem cycleOnePointUnionRight_inj (m n : ℕ) [NeZero m] [NeZero n] {j₁ j₂ : Fin n} :
    cycleOnePointUnionRight m n j₁ = cycleOnePointUnionRight m n j₂ ↔ j₁ = j₂ :=
  SimpleGraph.gluingInr_inj _

/-- Left and right images coincide if and only if both indices are `0`. -/
@[simp]
theorem cycleOnePointUnionLeft_eq_right_iff (m n : ℕ) [NeZero m] [NeZero n]
    {i : Fin m} {j : Fin n} :
    cycleOnePointUnionLeft m n i = cycleOnePointUnionRight m n j ↔ i = 0 ∧ j = 0 :=
  SimpleGraph.gluingInl_onePointUnionPair_eq_gluingInr_iff
    (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0 i j

/-- Adjacency inside the left `m`-cycle of `cycleOnePointUnion m n`. -/
@[simp]
theorem cycleOnePointUnion_adj_left_left (m n : ℕ) [NeZero m] [NeZero n] {i₁ i₂ : Fin m} :
    (cycleOnePointUnion m n).Adj
        (cycleOnePointUnionLeft m n i₁) (cycleOnePointUnionLeft m n i₂) ↔
      (SimpleGraph.cycleGraph m).Adj i₁ i₂ :=
  SimpleGraph.glue_adj_inl_inl _ i₁ i₂

/-- Adjacency inside the right `n`-cycle of `cycleOnePointUnion m n`. -/
@[simp]
theorem cycleOnePointUnion_adj_right_right (m n : ℕ) [NeZero m] [NeZero n] {j₁ j₂ : Fin n} :
    (cycleOnePointUnion m n).Adj
        (cycleOnePointUnionRight m n j₁) (cycleOnePointUnionRight m n j₂) ↔
      (SimpleGraph.cycleGraph n).Adj j₁ j₂ :=
  SimpleGraph.glue_adj_inr_inr _ j₁ j₂

/-- Non-center vertices from distinct cycles are never adjacent in `cycleOnePointUnion m n`. -/
@[simp]
theorem not_cycleOnePointUnion_adj_left_right_of_ne (m n : ℕ) [NeZero m] [NeZero n]
    {i : Fin m} {j : Fin n} (hi : i ≠ 0) (hj : j ≠ 0) :
    ¬(cycleOnePointUnion m n).Adj
        (cycleOnePointUnionLeft m n i) (cycleOnePointUnionRight m n j) :=
  SimpleGraph.not_onePointUnionPair_adj_inl_inr
    (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) hi hj

/-- Adjacency between the center and a left-cycle vertex in `cycleOnePointUnion m n`. -/
@[simp]
theorem cycleOnePointUnion_adj_center_left (m n : ℕ) [NeZero m] [NeZero n] {i : Fin m} :
    (cycleOnePointUnion m n).Adj (cycleOnePointUnionCenter m n) (cycleOnePointUnionLeft m n i) ↔
      (SimpleGraph.cycleGraph m).Adj 0 i := by
  rw [← cycleOnePointUnionLeft_zero, cycleOnePointUnion_adj_left_left]

/-- Adjacency between the center and a right-cycle vertex in `cycleOnePointUnion m n`. -/
@[simp]
theorem cycleOnePointUnion_adj_center_right (m n : ℕ) [NeZero m] [NeZero n] {j : Fin n} :
    (cycleOnePointUnion m n).Adj
        (cycleOnePointUnionCenter m n) (cycleOnePointUnionRight m n j) ↔
      (SimpleGraph.cycleGraph n).Adj 0 j := by
  rw [← cycleOnePointUnionRight_zero, cycleOnePointUnion_adj_right_right]

/-- Every vertex of `cycleOnePointUnion m n` lies in the left or right cycle image. -/
@[simp]
theorem cycleOnePointUnionVertex_eq_left_or_right (m n : ℕ) [NeZero m] [NeZero n]
    (v : CycleOnePointUnionVertex m n) :
    (∃ i : Fin m, cycleOnePointUnionLeft m n i = v) ∨
      (∃ j : Fin n, cycleOnePointUnionRight m n j = v) :=
  SimpleGraph.gluingVertex_eq_inl_or_inr _ v

/-- Characterization of cross-cycle adjacency in `cycleOnePointUnion m n`. -/
theorem cycleOnePointUnion_adj_left_right_iff (m n : ℕ) [NeZero m] [NeZero n]
    (i : Fin m) (j : Fin n) :
    (cycleOnePointUnion m n).Adj
        (cycleOnePointUnionLeft m n i) (cycleOnePointUnionRight m n j) ↔
      (i = 0 ∧ (SimpleGraph.cycleGraph n).Adj 0 j) ∨
        (j = 0 ∧ (SimpleGraph.cycleGraph m).Adj i 0) :=
  SimpleGraph.onePointUnionPair_adj_inl_inr_iff
    (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0 i j

/-! ### 2. Computable `Equiv`, `Fintype`, `DecidableEq`, and `DecidableRel` Instances -/

/-- Computable equivalence between `CycleOnePointUnionVertex m n` and `Fin (m + n - 1)`. -/
def cycleOnePointUnionVertexEquiv (m n : ℕ) [NeZero m] [NeZero n] :
    CycleOnePointUnionVertex m n ≃ Fin (m + n - 1) :=
  let toFin : Fin m ⊕ Fin n → Fin (m + n - 1)
    | .inl i => ⟨i.val, by have hn := NeZero.pos n; omega⟩
    | .inr j =>
      if hj : j.val = 0 then ⟨0, by have hm := NeZero.pos m; have hn := NeZero.pos n; omega⟩
      else ⟨m + j.val - 1, by have hlt := j.isLt; omega⟩
  let ofFin : Fin (m + n - 1) → CycleOnePointUnionVertex m n := fun k ↦
    if hk : k.val < m then
      cycleOnePointUnionLeft m n ⟨k.val, hk⟩
    else
      cycleOnePointUnionRight m n ⟨k.val - m + 1, by have hk := k.isLt; omega⟩
  { toFun := Quotient.lift toFin fun p q h ↦ by
      change (SimpleGraph.gluingSetoid _).r p q at h
      rcases p with i₁ | j₁ <;> rcases q with i₂ | j₂
      · simp only [SimpleGraph.gluingSetoid_inl_inl] at h; rw [h]
      · simp only [SimpleGraph.gluingSetoid_inl_inr, Set.mem_singleton_iff] at h
        obtain ⟨rfl, rfl, -⟩ := h; rfl
      · simp only [SimpleGraph.gluingSetoid_inr_inl, Set.mem_singleton_iff] at h
        obtain ⟨rfl, rfl, -⟩ := h; rfl
      · simp only [SimpleGraph.gluingSetoid_inr_inr] at h; rw [h]
    invFun := ofFin
    left_inv := fun u ↦ by
      obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := cycleOnePointUnionVertex_eq_left_or_right m n u
      · change ofFin ⟨i.val, _⟩ = cycleOnePointUnionLeft m n i
        simp [ofFin, i.isLt]
      · rw [cycleOnePointUnionRight_def, SimpleGraph.gluingInr_def, Quotient.lift_mk]
        change ofFin (if hj : j.val = 0 then ⟨0, _⟩ else ⟨m + j.val - 1, _⟩) =
          cycleOnePointUnionRight m n j
        by_cases hj : j.val = 0
        · obtain rfl : j = 0 := Fin.ext hj
          simp [ofFin, NeZero.pos m]
        · have hnot : ¬(m + j.val - 1 < m) := by omega
          simp only [hj, ofFin, hnot, ↓reduceDIte]
          exact congrArg (cycleOnePointUnionRight m n) (Fin.ext (by dsimp; omega))
    right_inv := fun k ↦ by
      dsimp only [ofFin]
      split_ifs with hk
      · simp [cycleOnePointUnionLeft_def, SimpleGraph.gluingInl_def, toFin]
      · rw [cycleOnePointUnionRight_def, SimpleGraph.gluingInr_def, Quotient.lift_mk]
        dsimp only [toFin]
        rw [dite_eq_right (by omega)]
        exact Fin.ext (by dsimp; omega) }

/-- Evaluation of `cycleOnePointUnionVertexEquiv` on `cycleOnePointUnionLeft`. -/
@[simp]
theorem cycleOnePointUnionVertexEquiv_left (m n : ℕ) [NeZero m] [NeZero n] (i : Fin m) :
    cycleOnePointUnionVertexEquiv m n (cycleOnePointUnionLeft m n i) =
      ⟨i.val, by have := NeZero.pos n; omega⟩ := by
  simp [cycleOnePointUnionVertexEquiv, cycleOnePointUnionLeft_def, SimpleGraph.gluingInl_def]

/-- Evaluation of `cycleOnePointUnionVertexEquiv` on `cycleOnePointUnionCenter`. -/
@[simp]
theorem cycleOnePointUnionVertexEquiv_center (m n : ℕ) [NeZero m] [NeZero n] :
    cycleOnePointUnionVertexEquiv m n (cycleOnePointUnionCenter m n) =
      ⟨0, by have hm := NeZero.pos m; have hn := NeZero.pos n; omega⟩ := by
  simp [cycleOnePointUnionVertexEquiv, cycleOnePointUnionCenter_def, SimpleGraph.gluingInl_def]

/-- Evaluation of `cycleOnePointUnionVertexEquiv` on non-center `cycleOnePointUnionRight`. -/
@[simp]
theorem cycleOnePointUnionVertexEquiv_right_of_ne (m n : ℕ) [NeZero m] [NeZero n]
    {j : Fin n} (hj : j ≠ 0) :
    cycleOnePointUnionVertexEquiv m n (cycleOnePointUnionRight m n j) =
      ⟨m + j.val - 1, by have := j.isLt; omega⟩ := by
  simp [cycleOnePointUnionVertexEquiv, cycleOnePointUnionRight_def, SimpleGraph.gluingInr_def, hj]

/-- Evaluation of `(cycleOnePointUnionVertexEquiv m n).symm` on indices `< m`. -/
@[simp]
theorem cycleOnePointUnionVertexEquiv_symm_of_lt (m n : ℕ) [NeZero m] [NeZero n]
    {k : Fin (m + n - 1)} (hk : k.val < m) :
    (cycleOnePointUnionVertexEquiv m n).symm k = cycleOnePointUnionLeft m n ⟨k.val, hk⟩ := by
  simp [cycleOnePointUnionVertexEquiv, hk]

/-- Evaluation of `(cycleOnePointUnionVertexEquiv m n).symm` on indices `≥ m`. -/
@[simp]
theorem cycleOnePointUnionVertexEquiv_symm_of_le (m n : ℕ) [NeZero m] [NeZero n]
    {k : Fin (m + n - 1)} (hk : m ≤ k.val) :
    (cycleOnePointUnionVertexEquiv m n).symm k =
      cycleOnePointUnionRight m n ⟨k.val - m + 1, by have := k.isLt; omega⟩ := by
  have hnot : ¬(k.val < m) := by omega
  simp [cycleOnePointUnionVertexEquiv, hnot]

/-- Computable decidable equality on `CycleOnePointUnionVertex m n`. -/
instance instDecidableEqCycleOnePointUnionVertex (m n : ℕ) [NeZero m] [NeZero n] :
    DecidableEq (CycleOnePointUnionVertex m n) :=
  Equiv.decidableEq (cycleOnePointUnionVertexEquiv m n)

/-- Computable `Fintype` instance on `CycleOnePointUnionVertex m n`. -/
instance instFintypeCycleOnePointUnionVertex (m n : ℕ) [NeZero m] [NeZero n] :
    Fintype (CycleOnePointUnionVertex m n) :=
  Fintype.ofEquiv (Fin (m + n - 1)) (cycleOnePointUnionVertexEquiv m n).symm

/-- Computable decidable adjacency instance for `cycleOnePointUnion m n`. -/
instance instDecidableRelCycleOnePointUnionAdj (m n : ℕ) [NeZero m] [NeZero n] :
    DecidableRel (cycleOnePointUnion m n).Adj :=
  let adjBool : Fin m ⊕ Fin n → Fin m ⊕ Fin n → Bool
    | .inl i₁, .inl i₂ => decide ((SimpleGraph.cycleGraph m).Adj i₁ i₂)
    | .inr j₁, .inr j₂ => decide ((SimpleGraph.cycleGraph n).Adj j₁ j₂)
    | .inl i, .inr j =>
      (decide (i = 0) && decide ((SimpleGraph.cycleGraph n).Adj 0 j)) ||
        (decide (j = 0) && decide ((SimpleGraph.cycleGraph m).Adj i 0))
    | .inr j, .inl i =>
      (decide (i = 0) && decide ((SimpleGraph.cycleGraph n).Adj 0 j)) ||
        (decide (j = 0) && decide ((SimpleGraph.cycleGraph m).Adj i 0))
  have hadjBool : ∀ p q : Fin m ⊕ Fin n,
      adjBool p q = true ↔
        (cycleOnePointUnion m n).Adj (Quotient.mk _ p) (Quotient.mk _ q) := by
    intro p q
    rcases p with i₁ | j₁ <;> rcases q with i₂ | j₂
    · change decide ((SimpleGraph.cycleGraph m).Adj i₁ i₂) = true ↔
        (cycleOnePointUnion m n).Adj
          (cycleOnePointUnionLeft m n i₁) (cycleOnePointUnionLeft m n i₂)
      rw [cycleOnePointUnion_adj_left_left, decide_eq_true_iff]
    · change ((decide (i₁ = 0) && decide ((SimpleGraph.cycleGraph n).Adj 0 j₂)) ||
          (decide (j₂ = 0) && decide ((SimpleGraph.cycleGraph m).Adj i₁ 0))) = true ↔
        (cycleOnePointUnion m n).Adj
          (cycleOnePointUnionLeft m n i₁) (cycleOnePointUnionRight m n j₂)
      rw [cycleOnePointUnion_adj_left_right_iff]
      simp
    · change ((decide (i₂ = 0) && decide ((SimpleGraph.cycleGraph n).Adj 0 j₁)) ||
          (decide (j₁ = 0) && decide ((SimpleGraph.cycleGraph m).Adj i₂ 0))) = true ↔
        (cycleOnePointUnion m n).Adj
          (cycleOnePointUnionRight m n j₁) (cycleOnePointUnionLeft m n i₂)
      rw [SimpleGraph.adj_comm (G := cycleOnePointUnion m n),
        cycleOnePointUnion_adj_left_right_iff]
      simp
    · change decide ((SimpleGraph.cycleGraph n).Adj j₁ j₂) = true ↔
        (cycleOnePointUnion m n).Adj
          (cycleOnePointUnionRight m n j₁) (cycleOnePointUnionRight m n j₂)
      rw [cycleOnePointUnion_adj_right_right, decide_eq_true_iff]
  fun u v ↦
    decidable_of_iff
      (Quotient.liftOn₂ u v adjBool (fun p₁ p₂ q₁ q₂ hp hq ↦ by
        rw [Bool.eq_iff_iff, hadjBool, hadjBool, Quotient.sound hp, Quotient.sound hq]) = true)
      (Quotient.inductionOn₂ u v fun p q ↦ hadjBool p q)

/-- The two-cycle one-point union `C(m, n)` has `m + n - 1` vertices. -/
theorem card_cycleOnePointUnionVertex (m n : ℕ) [NeZero m] [NeZero n] :
    Fintype.card (CycleOnePointUnionVertex m n) = m + n - 1 := by
  rw [Fintype.card_congr (cycleOnePointUnionVertexEquiv m n), Fintype.card_fin]

/-! ### 3. General Isomorphism-Invariant Predicate `IsTwoCycleOnePointUnion` -/

/-- A simple graph `G` is a two-cycle one-point union `C(m, n)` if `3 ≤ m`, `3 ≤ n`, and `G` is
isomorphic to `cycleOnePointUnion m n`. -/
def IsTwoCycleOnePointUnion {V : Type*} (G : SimpleGraph V) (m n : ℕ) : Prop :=
  3 ≤ m ∧ 3 ≤ n ∧ ∃ (_hm : NeZero m) (_hn : NeZero n), Nonempty (G ≃g cycleOnePointUnion m n)

/-- Definitional characterization of `IsTwoCycleOnePointUnion`. -/
theorem isTwoCycleOnePointUnion_def {V : Type*} (G : SimpleGraph V) (m n : ℕ) :
    IsTwoCycleOnePointUnion G m n =
      (3 ≤ m ∧ 3 ≤ n ∧
        ∃ (_hm : NeZero m) (_hn : NeZero n), Nonempty (G ≃g cycleOnePointUnion m n)) := by
  rfl

/-- Characterization of `IsTwoCycleOnePointUnion`. -/
@[simp, grind =]
theorem isTwoCycleOnePointUnion_iff {V : Type*} (G : SimpleGraph V) (m n : ℕ) :
    IsTwoCycleOnePointUnion G m n ↔
      3 ≤ m ∧ 3 ≤ n ∧
        ∃ (_hm : NeZero m) (_hn : NeZero n), Nonempty (G ≃g cycleOnePointUnion m n) := by
  exact Iff.rfl

/-- The canonical graph `cycleOnePointUnion m n` satisfies `IsTwoCycleOnePointUnion` whenever
`3 ≤ m` and `3 ≤ n`. -/
theorem isTwoCycleOnePointUnion_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    IsTwoCycleOnePointUnion (cycleOnePointUnion m n) m n :=
  ⟨hm, hn, ‹_›, ‹_›, ⟨SimpleGraph.Iso.refl⟩⟩

private def cycleGraphShiftIso (k : ℕ) [NeZero k] (c : Fin k) :
    SimpleGraph.cycleGraph k ≃g SimpleGraph.cycleGraph k :=
  { toFun := fun v ↦ v + c
    invFun := fun v ↦ v - c
    left_inv := fun v ↦ add_sub_cancel_right v c
    right_inv := fun v ↦ sub_add_cancel v c
    map_rel_iff' := fun {u v} ↦ by
      rw [SimpleGraph.cycleGraph_adj', SimpleGraph.cycleGraph_adj']
      simp only [Equiv.coe_fn_mk]
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] }

/-- Gluing `cycleGraph m` and `cycleGraph n` at arbitrary vertices `x₁ : Fin m` and `x₂ : Fin n`
satisfies `IsTwoCycleOnePointUnion` when `3 ≤ m` and `3 ≤ n`. -/
theorem isTwoCycleOnePointUnion_onePointUnionPair_cycleGraph (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (x₁ : Fin m) (x₂ : Fin n) :
    IsTwoCycleOnePointUnion
      (SimpleGraph.onePointUnionPair (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) x₁ x₂)
      m n := by
  refine ⟨hm, hn, ‹_›, ‹_›, ⟨?_⟩⟩
  let eL := SimpleGraph.onePointUnionPairIsoOnePointUnion
    (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) x₁ x₂
  let eR := SimpleGraph.onePointUnionPairIsoOnePointUnion
    (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0
  let eBool : ∀ b : Bool,
      Bool.rec (motive := fun b ↦ SimpleGraph (Bool.rec (Fin m) (Fin n) b))
        (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) b ≃g
      Bool.rec (motive := fun b ↦ SimpleGraph (Bool.rec (Fin m) (Fin n) b))
        (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) b
    | false => cycleGraphShiftIso m (-x₁)
    | true => cycleGraphShiftIso n (-x₂)
  have hx : ∀ b : Bool,
      eBool b (Bool.rec (motive := fun b ↦ Bool.rec (Fin m) (Fin n) b) x₁ x₂ b) =
        Bool.rec (motive := fun b ↦ Bool.rec (Fin m) (Fin n) b) 0 0 b := by
    rintro (_ | _)
    · exact add_neg_cancel x₁
    · exact add_neg_cancel x₂
  exact eL.trans ((SimpleGraph.Iso.onePointUnion eBool hx).trans eR.symm)

/-- Canonical commutativity isomorphism `cycleOnePointUnion m n ≃g cycleOnePointUnion n m`. -/
def cycleOnePointUnionComm (m n : ℕ) [NeZero m] [NeZero n] :
    cycleOnePointUnion m n ≃g cycleOnePointUnion n m :=
  SimpleGraph.onePointUnionPairComm (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0

/-- Symmetry of `IsTwoCycleOnePointUnion` in `m` and `n`. -/
theorem isTwoCycleOnePointUnion_comm {V : Type*} (G : SimpleGraph V) (m n : ℕ) :
    IsTwoCycleOnePointUnion G m n ↔ IsTwoCycleOnePointUnion G n m := by
  refine ⟨fun ⟨hm, hn, hm0, hn0, ⟨e⟩⟩ ↦
      ⟨hn, hm, hn0, hm0, ⟨e.trans (cycleOnePointUnionComm m n)⟩⟩,
    fun ⟨hn, hm, hn0, hm0, ⟨e⟩⟩ ↦
      ⟨hm, hn, hm0, hn0, ⟨e.trans (cycleOnePointUnionComm n m)⟩⟩⟩

/-- Graph isomorphisms preserve and reflect `IsTwoCycleOnePointUnion`. -/
theorem Iso.isTwoCycleOnePointUnion_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (m n : ℕ) :
    IsTwoCycleOnePointUnion H m n ↔ IsTwoCycleOnePointUnion G m n := by
  refine ⟨fun ⟨hm, hn, hm0, hn0, ⟨φ⟩⟩ ↦ ⟨hm, hn, hm0, hn0, ⟨e.trans φ⟩⟩,
    fun ⟨hm, hn, hm0, hn0, ⟨φ⟩⟩ ↦ ⟨hm, hn, hm0, hn0, ⟨e.symm.trans φ⟩⟩⟩

/-! ### 4. Degrees, Edge Count, and Connectivity for `3 ≤ m` and `3 ≤ n` -/

private lemma degree_eq_ncard_neighborSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← G.card_neighborFinset_eq_degree v, ← Set.ncard_coe_finset (G.neighborFinset v),
    G.coe_neighborFinset v]

private lemma degree_cycleGraph_of_three_le {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    (SimpleGraph.cycleGraph k).degree v = 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

/-- The shared center vertex of `C(m, n)` has degree `4` when `3 ≤ m` and `3 ≤ n`. -/
theorem degree_cycleOnePointUnion_center (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (cycleOnePointUnion m n).degree (cycleOnePointUnionCenter m n) = 4 := by
  rw [degree_eq_ncard_neighborSet, cycleOnePointUnion_def, cycleOnePointUnionCenter_def,
    SimpleGraph.neighborSet_onePointUnionPair_basepoint,
    Set.ncard_union_eq
      (SimpleGraph.disjoint_neighborSet_onePointUnionPair_basepoint
        (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 0)
      (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (SimpleGraph.gluingInl_injective _),
    Set.ncard_image_of_injective _ (SimpleGraph.gluingInr_injective _),
    ← degree_eq_ncard_neighborSet, ← degree_eq_ncard_neighborSet,
    degree_cycleGraph_of_three_le hm 0, degree_cycleGraph_of_three_le hn 0]

/-- Every non-center vertex in the `m`-cycle of `C(m, n)` has degree `2` when `3 ≤ m`. -/
theorem degree_cycleOnePointUnion_left_ne (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) {i : Fin m} (hi : i ≠ 0) :
    (cycleOnePointUnion m n).degree (cycleOnePointUnionLeft m n i) = 2 := by
  rw [degree_eq_ncard_neighborSet, cycleOnePointUnion_def, cycleOnePointUnionLeft_def,
    SimpleGraph.neighborSet_onePointUnionPair_inl_ne
      (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 hi,
    Set.ncard_image_of_injective _ (SimpleGraph.gluingInl_injective _),
    ← degree_eq_ncard_neighborSet, degree_cycleGraph_of_three_le hm i]

/-- Every non-center vertex in the `n`-cycle of `C(m, n)` has degree `2` when `3 ≤ n`. -/
theorem degree_cycleOnePointUnion_right_ne (m n : ℕ) [NeZero m] [NeZero n]
    (hn : 3 ≤ n) {j : Fin n} (hj : j ≠ 0) :
    (cycleOnePointUnion m n).degree (cycleOnePointUnionRight m n j) = 2 := by
  rw [degree_eq_ncard_neighborSet, cycleOnePointUnion_def, cycleOnePointUnionRight_def,
    SimpleGraph.neighborSet_onePointUnionPair_inr_ne
      (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph n) 0 hj,
    Set.ncard_image_of_injective _ (SimpleGraph.gluingInr_injective _),
    ← degree_eq_ncard_neighborSet, degree_cycleGraph_of_three_le hn j]

/-- Every vertex of `C(m, n)` other than the center has degree `2` when `3 ≤ m` and `3 ≤ n`. -/
theorem degree_cycleOnePointUnion_ne_center (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {v : CycleOnePointUnionVertex m n}
    (hv : v ≠ cycleOnePointUnionCenter m n) :
    (cycleOnePointUnion m n).degree v = 2 := by
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := cycleOnePointUnionVertex_eq_left_or_right m n v
  · exact degree_cycleOnePointUnion_left_ne m n hm (fun hi ↦ hv (by simp [hi]))
  · exact degree_cycleOnePointUnion_right_ne m n hn (fun hj ↦ hv (by simp [hj]))

/-- For `3 ≤ m` and `3 ≤ n`, `cycleOnePointUnion m n` has the degree sequence
$4, 2, 2, \ldots, 2$. -/
theorem hasSpecificDegreeSequence_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    HasSpecificDegreeSequence (cycleOnePointUnion m n) :=
  (hasSpecificDegreeSequence_iff).mpr
    ⟨cycleOnePointUnionCenter m n, degree_cycleOnePointUnion_center m n hm hn,
      fun _ hv ↦ degree_cycleOnePointUnion_ne_center m n hm hn hv⟩

/-- The two-cycle one-point union `C(m, n)` has `m + n` edges when `3 ≤ m` and `3 ≤ n`. -/
theorem card_edgeFinset_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    #(cycleOnePointUnion m n).edgeFinset = m + n := by
  have hhand := (cycleOnePointUnion m n).sum_degrees_eq_twice_card_edges
  have hsplit : (cycleOnePointUnion m n).degree (cycleOnePointUnionCenter m n) +
      ∑ v ∈ Finset.univ.erase (cycleOnePointUnionCenter m n),
        (cycleOnePointUnion m n).degree v =
      ∑ v : CycleOnePointUnionVertex m n, (cycleOnePointUnion m n).degree v :=
    Finset.add_sum_erase Finset.univ (fun v ↦ (cycleOnePointUnion m n).degree v)
      (Finset.mem_univ (cycleOnePointUnionCenter m n))
  have hrest : ∑ v ∈ Finset.univ.erase (cycleOnePointUnionCenter m n),
      (cycleOnePointUnion m n).degree v = (m + n - 2) * 2 := by
    have hcongr : ∑ v ∈ Finset.univ.erase (cycleOnePointUnionCenter m n),
        (cycleOnePointUnion m n).degree v =
        ∑ _v ∈ Finset.univ.erase (cycleOnePointUnionCenter m n), 2 :=
      Finset.sum_congr rfl fun v hv ↦
        degree_cycleOnePointUnion_ne_center m n hm hn (Finset.mem_erase.mp hv).1
    rw [hcongr, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      card_cycleOnePointUnionVertex, show m + n - 1 - 1 = m + n - 2 from by omega]
  rw [← hsplit, degree_cycleOnePointUnion_center m n hm hn, hrest] at hhand
  omega

private lemma connected_cycleGraph_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).Connected := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- The two-cycle one-point union `C(m, n)` is connected when `3 ≤ m` and `3 ≤ n`. -/
theorem connected_cycleOnePointUnion (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (cycleOnePointUnion m n).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨cycleOnePointUnionCenter m n, fun v ↦ ?_⟩
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := cycleOnePointUnionVertex_eq_left_or_right m n v
  · rw [← cycleOnePointUnionLeft_zero]
    exact ((connected_cycleGraph_of_three_le hm).preconnected 0 i).map
      (SimpleGraph.gluingInlEmb _).toHom
  · rw [← cycleOnePointUnionRight_zero]
    exact ((connected_cycleGraph_of_three_le hn).preconnected 0 j).map
      (SimpleGraph.gluingInrEmb _).toHom

/-! ### 5. Odd-Sum Non-Super-Edge-Magicness and Non-Vacuity Witnesses -/

/-- For `3 ≤ m` and `3 ≤ n`, `cycleOnePointUnion m n` is not super edge-magic when `m + n` is
odd. -/
theorem not_isSuperEdgeMagic_cycleOnePointUnion_of_odd (m n : ℕ) [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hodd : Odd (m + n)) :
    ¬(cycleOnePointUnion m n).IsSuperEdgeMagic := by
  have heven : Even (Fintype.card (CycleOnePointUnionVertex m n)) := by
    rw [card_cycleOnePointUnionVertex]
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  exact theorem_main_1 (cycleOnePointUnion m n) heven
    (hasSpecificDegreeSequence_cycleOnePointUnion m n hm hn)

/-- Any graph isomorphic to `C(m, n)` (`3 ≤ m`, `3 ≤ n`) is not super edge-magic when `m + n` is
odd. -/
theorem IsTwoCycleOnePointUnion.not_isSuperEdgeMagic_of_odd {V : Type*} [Fintype V]
    {G : SimpleGraph V} {m n : ℕ} (hG : IsTwoCycleOnePointUnion G m n) (hodd : Odd (m + n)) :
    ¬G.IsSuperEdgeMagic := by
  obtain ⟨hm, hn, hm0, hn0, ⟨e⟩⟩ := (isTwoCycleOnePointUnion_iff _ _ _).mp hG
  rw [e.isSuperEdgeMagic_iff]
  exact not_isSuperEdgeMagic_cycleOnePointUnion_of_odd m n hm hn hodd

/-- Non-vacuity witness: `cycleOnePointUnion 3 4` satisfies `IsTwoCycleOnePointUnion` with
parameters `3` and `4`. -/
theorem isTwoCycleOnePointUnion_cycleOnePointUnion_three_four :
    IsTwoCycleOnePointUnion (cycleOnePointUnion 3 4) 3 4 :=
  isTwoCycleOnePointUnion_cycleOnePointUnion 3 4 (by omega) (by omega)

/-- Concrete witness: `C(3, 4)` is not super edge-magic. -/
theorem not_isSuperEdgeMagic_cycleOnePointUnion_three_four :
    ¬(cycleOnePointUnion 3 4).IsSuperEdgeMagic :=
  not_isSuperEdgeMagic_cycleOnePointUnion_of_odd 3 4 (by omega) (by omega) (by decide)

end Papers.arxiv_2308_10661
