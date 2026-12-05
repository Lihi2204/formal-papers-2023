module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Modular Robot Collision Detection Model

This module formalizes Section 2 of `arXiv:2305.01015`
("Collision Detection for Modular Robots -- it is easy to cause collisions and hard to avoid them",
Gupta, van Kreveld, Michail, Padalkin):

- Connected 2D unit-square grid shapes `Shape` with distinct integer cell coordinates and
  orthogonal adjacency edges.
- Expansion and contraction edge operations `OpSystem` grouped into a coupling partition where
  every node participates in at most one operation.
- Continuous schedules `ContinuousSchedule` and discrete schedules `DiscreteSchedule`, unit-speed
  operation progress `progress`, 1-cochain edge/walk displacements, and cycle collisions.
- Exact physical entity boxes (original unit squares, shrinking contracting nodes, and widening
  expansion nodes), proved equivalent to the anchor-independent full-square + expansion-box
  characterization via the contracting-pair union identity.
- The four decision problems: `HasCollidingSchedule`, `HasDiscreteCollidingSchedule`,
  `HasCollisionFreeSchedule`, and `HasDiscreteCollisionFreeSchedule`.
- A transparent unit-cost step-counting container `Timed` for exact algorithmic time bounds.

## Main definitions

- `Papers.arxiv_2305_01015.GridPos`, `GridAdj`, `Shape`, `OpKind`, `OpSystem`
- `Papers.arxiv_2305_01015.ContinuousSchedule`, `DiscreteSchedule`, `progress`
- `Papers.arxiv_2305_01015.edgeDelta`, `walkCouplingDelta`, `walkDisp`
- `Papers.arxiv_2305_01015.HasCycleCollisionAt`, `HasCycleCollision`, `CycleCanCauseCollision`
- `Papers.arxiv_2305_01015.Box`, `Box.Overlaps`, `Entity`, `HasNodeCollisionAt`, `HasCollision`
- `Papers.arxiv_2305_01015.HasCollidingSchedule`, `HasDiscreteCollidingSchedule`
- `Papers.arxiv_2305_01015.HasCollisionFreeSchedule`, `HasDiscreteCollisionFreeSchedule`
- `Papers.arxiv_2305_01015.Timed`

## Main results

- `Papers.arxiv_2305_01015.Shape.card_neighbors_le_four`: every node of a grid shape has degree
  at most 4.
- `Papers.arxiv_2305_01015.hasCycleCollision_exists_iff`: cycle collision can occur under some
  (continuous or discrete) schedule iff some closed walk has nonzero net coupling vector.
- `Papers.arxiv_2305_01015.hasNodeCollisionAtAnchor_indep`: node collisions are independent of
  the choice of stationary anchor node.
- `Papers.arxiv_2305_01015.union_contracting_overlaps_iff`: exact equivalence between the
  shrinking-node physical model and the full-square (excluding contracting edge pairs) +
  widening-expansion-node model.
- `Papers.arxiv_2305_01015.nonvacuity_model_witness`: concrete non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2305_01015

/-! ### Grid coordinates and integer vectors -/

/-- A cell position or integer displacement vector `(x, y)` on the 2D integer grid `ℤ²`. -/
abbrev GridPos : Type := ℤ × ℤ

/-- Componentwise addition of 2D integer vectors. -/
@[expose] def vecAdd (u v : GridPos) : GridPos := (u.1 + v.1, u.2 + v.2)

/-- First coordinate of `vecAdd`. -/
@[simp] theorem vecAdd_fst (u v : GridPos) : (vecAdd u v).1 = u.1 + v.1 := rfl
/-- Second coordinate of `vecAdd`. -/
@[simp] theorem vecAdd_snd (u v : GridPos) : (vecAdd u v).2 = u.2 + v.2 := rfl
/-- Left identity for `vecAdd`. -/
@[simp] theorem vecAdd_zero_left (u : GridPos) : vecAdd (0, 0) u = u := by ext <;> simp
/-- Right identity for `vecAdd`. -/
@[simp] theorem vecAdd_zero_right (u : GridPos) : vecAdd u (0, 0) = u := by ext <;> simp
/-- Pair formula for `vecAdd`. -/
theorem vecAdd_pair (u v : GridPos) : vecAdd u v = (u.1 + v.1, u.2 + v.2) := rfl

/-- Componentwise subtraction of 2D integer vectors. -/
@[expose] def vecSub (u v : GridPos) : GridPos := (u.1 - v.1, u.2 - v.2)

/-- First coordinate of `vecSub`. -/
@[simp] theorem vecSub_fst (u v : GridPos) : (vecSub u v).1 = u.1 - v.1 := rfl
/-- Second coordinate of `vecSub`. -/
@[simp] theorem vecSub_snd (u v : GridPos) : (vecSub u v).2 = u.2 - v.2 := rfl
/-- Self subtraction is zero. -/
@[simp] theorem vecSub_self (u : GridPos) : vecSub u u = (0, 0) := by ext <;> simp
/-- Pair formula for `vecSub`. -/
theorem vecSub_pair (u v : GridPos) : vecSub u v = (u.1 - v.1, u.2 - v.2) := rfl

/-- Negation of a 2D integer vector. -/
@[expose] def vecNeg (u : GridPos) : GridPos := (-u.1, -u.2)

/-- First coordinate of `vecNeg`. -/
@[simp] theorem vecNeg_fst (u : GridPos) : (vecNeg u).1 = -u.1 := rfl
/-- Second coordinate of `vecNeg`. -/
@[simp] theorem vecNeg_snd (u : GridPos) : (vecNeg u).2 = -u.2 := rfl
/-- Negation of zero vector. -/
@[simp] theorem vecNeg_zero : vecNeg (0, 0) = (0, 0) := rfl
/-- Pair formula for `vecNeg`. -/
theorem vecNeg_pair (u : GridPos) : vecNeg u = (-u.1, -u.2) := rfl

/-- Integer scalar multiplication of a 2D integer vector. -/
@[expose] def vecSMul (c : ℤ) (u : GridPos) : GridPos := (c * u.1, c * u.2)

/-- First coordinate of `vecSMul`. -/
@[simp] theorem vecSMul_fst (c : ℤ) (u : GridPos) : (vecSMul c u).1 = c * u.1 := rfl
/-- Second coordinate of `vecSMul`. -/
@[simp] theorem vecSMul_snd (c : ℤ) (u : GridPos) : (vecSMul c u).2 = c * u.2 := rfl
/-- Scalar multiplication by `0`. -/
@[simp] theorem vecSMul_zero_left (u : GridPos) : vecSMul 0 u = (0, 0) := by ext <;> simp
/-- Scalar multiplication of zero vector. -/
@[simp] theorem vecSMul_zero_right (c : ℤ) : vecSMul c (0, 0) = (0, 0) := by ext <;> simp
/-- Scalar multiplication by `1`. -/
@[simp] theorem vecSMul_one_left (u : GridPos) : vecSMul 1 u = u := by ext <;> simp
/-- Pair formula for `vecSMul`. -/
theorem vecSMul_pair (c : ℤ) (u : GridPos) : vecSMul c u = (c * u.1, c * u.2) := rfl

/-- The `L¹` (Manhattan) norm of a 2D integer vector. -/
@[expose] def l1Norm (u : GridPos) : ℕ := u.1.natAbs + u.2.natAbs

/-- Formula for `l1Norm`. -/
theorem l1Norm_eq (u : GridPos) : l1Norm u = u.1.natAbs + u.2.natAbs := rfl
/-- `l1Norm` of zero. -/
@[simp] theorem l1Norm_zero : l1Norm (0, 0) = 0 := rfl

/-- The dot product of two 2D integer vectors. -/
@[expose] def vecDot (u v : GridPos) : ℤ := u.1 * v.1 + u.2 * v.2

/-- Coordinate formula for `vecDot`. -/
theorem vecDot_eq (u v : GridPos) : vecDot u v = u.1 * v.1 + u.2 * v.2 := rfl

/-- The 2D determinant (signed cross product) `u_x v_y - u_y v_x`. -/
@[expose] def vecCross (u v : GridPos) : ℤ := u.1 * v.2 - u.2 * v.1

/-- Coordinate formula for `vecCross`. -/
theorem vecCross_eq (u v : GridPos) : vecCross u v = u.1 * v.2 - u.2 * v.1 := rfl

/-- Two integer grid cells are orthogonally adjacent iff their Manhattan distance is `1`. -/
@[expose] def GridAdj (p q : GridPos) : Prop :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

/-- Characterization of orthogonal grid adjacency. -/
theorem gridAdj_iff (p q : GridPos) :
    GridAdj p q ↔ (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 := Iff.rfl

instance instDecidableRelGridAdj : DecidableRel GridAdj := fun p q =>
  inferInstanceAs (Decidable ((p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1))

/-- Orthogonal grid adjacency is symmetric. -/
theorem GridAdj.symm {p q : GridPos} (h : GridAdj p q) : GridAdj q p := by
  unfold GridAdj at h ⊢
  rw [show q.1 - p.1 = -(p.1 - q.1) by omega, show q.2 - p.2 = -(p.2 - q.2) by omega,
    Int.natAbs_neg, Int.natAbs_neg]
  exact h

/-- Orthogonally adjacent cells are distinct. -/
theorem GridAdj.ne {p q : GridPos} (h : GridAdj p q) : p ≠ q := by
  intro heq
  subst heq
  simp [GridAdj] at h

/-- Orthogonally adjacent cells differ by `±1` in one coordinate and `0` in the other. -/
theorem gridAdj_cases {p q : GridPos} (h : GridAdj p q) :
    (q.1 - p.1 = 1 ∧ q.2 - p.2 = 0) ∨ (q.1 - p.1 = -1 ∧ q.2 - p.2 = 0) ∨
    (q.1 - p.1 = 0 ∧ q.2 - p.2 = 1) ∨ (q.1 - p.1 = 0 ∧ q.2 - p.2 = -1) := by
  unfold GridAdj at h
  omega

/-- Every grid cell has at most four orthogonally adjacent neighbors. -/
theorem gridAdj_mem_four {p q : GridPos} (h : GridAdj p q) :
    q ∈ ({(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)} : Finset GridPos) := by
  rcases gridAdj_cases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  · left; exact ⟨by omega, by omega⟩
  · right; left; exact ⟨by omega, by omega⟩
  · right; right; left; exact ⟨by omega, by omega⟩
  · right; right; right; exact ⟨by omega, by omega⟩

/-! ### Shapes and operation systems -/

/-- A connected 2D modular robot shape `S = (V, E)` consisting of `n` unit-square modules
occupying distinct integer grid cells, with connectivity edges only between orthogonally adjacent
cells (`arXiv:2305.01015`, Section 2). -/
structure Shape where
  /-- Number of modules `n = |V|`. -/
  n : ℕ
  /-- Initial grid coordinates of each module. -/
  pos : Fin n → GridPos
  /-- Distinct modules occupy distinct integer grid cells. -/
  pos_injective : Function.Injective pos
  /-- Connectivity graph `E` on `V`. -/
  adj : SimpleGraph (Fin n)
  /-- Only orthogonally adjacent modules can be connected by an edge. -/
  adj_grid : ∀ ⦃u v : Fin n⦄, adj.Adj u v → GridAdj (pos u) (pos v)
  /-- The shape is connected (in particular nonempty). -/
  connected : adj.Connected

namespace Shape

/-- Every shape has at least one module. -/
theorem n_pos (S : Shape) : 0 < S.n := by
  have ⟨v⟩ := S.connected.nonempty
  exact Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ v))

/-- A canonical anchor module `u₀ ∈ V` (all collision predicates are proved anchor-independent). -/
@[expose] def anchor (S : Shape) : Fin S.n := ⟨0, S.n_pos⟩

/-- A shape is a tree iff its connectivity graph is a tree. -/
@[expose] def IsTree (S : Shape) : Prop := S.adj.IsTree

/-- Every module in a grid shape has at most four neighbors in `S`. -/
theorem card_neighbors_le_four (S : Shape) [DecidableRel S.adj.Adj] (u : Fin S.n) :
    (Finset.univ.filter (S.adj.Adj u)).card ≤ 4 := by
  have hsub : (Finset.univ.filter (S.adj.Adj u)).image S.pos ⊆
      ({((S.pos u).1 + 1, (S.pos u).2), ((S.pos u).1 - 1, (S.pos u).2),
        ((S.pos u).1, (S.pos u).2 + 1), ((S.pos u).1, (S.pos u).2 - 1)} : Finset GridPos) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
    exact gridAdj_mem_four (S.adj_grid (Finset.mem_filter.mp hv).2)
  calc
    (Finset.univ.filter (S.adj.Adj u)).card
        = ((Finset.univ.filter (S.adj.Adj u)).image S.pos).card :=
          (Finset.card_image_of_injective _ S.pos_injective).symm
    _ ≤ ({((S.pos u).1 + 1, (S.pos u).2), ((S.pos u).1 - 1, (S.pos u).2),
          ((S.pos u).1, (S.pos u).2 + 1), ((S.pos u).1, (S.pos u).2 - 1)} : Finset GridPos).card :=
          Finset.card_le_card hsub
    _ ≤ 4 := by
          exact le_trans (Finset.card_insert_le _ _) (by
            have h1 := Finset.card_insert_le ((S.pos u).1 - 1, (S.pos u).2)
              {((S.pos u).1, (S.pos u).2 + 1), ((S.pos u).1, (S.pos u).2 - 1)}
            have h2 := Finset.card_insert_le ((S.pos u).1, (S.pos u).2 + 1)
              ({((S.pos u).1, (S.pos u).2 - 1)} : Finset GridPos)
            simp only [Finset.card_singleton] at h2
            omega)

/-- The bounding box of any connected shape on `n` modules has width and height at most `n - 1`. -/
theorem pos_dist_le_n (S : Shape) (u v : Fin S.n) :
    ((S.pos u).1 - (S.pos v).1).natAbs + ((S.pos u).2 - (S.pos v).2).natAbs ≤ S.n - 1 := by
  classical
  obtain ⟨p⟩ := S.connected u v
  let q := p.toPath
  have hlen : q.1.length ≤ S.n - 1 := by
    have hnd := q.2.support_nodup
    have hcard : q.1.support.length ≤ Fintype.card (Fin S.n) := by
      have := List.Nodup.length_le_card hnd
      simpa using this
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
    omega
  have hwalk : ∀ {a b : Fin S.n} (w : S.adj.Walk a b),
      ((S.pos a).1 - (S.pos b).1).natAbs + ((S.pos a).2 - (S.pos b).2).natAbs ≤ w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons x y z hxy rest ih =>
      have h1 : GridAdj (S.pos x) (S.pos y) := S.adj_grid hxy
      unfold GridAdj at h1
      simp only [SimpleGraph.Walk.length_cons]
      omega
  exact (hwalk q.1).trans hlen

end Shape

/-- Type of linear-strength edge operation: expansion or contraction. -/
inductive OpKind where
  /-- Expansion on an edge `uv`, inserting a widening module between `u` and `v`. -/
  | expand
  /-- Contraction on an edge `uv`, merging the child module into its parent. -/
  | contract
  deriving DecidableEq, Repr

/-- An assignment of edge operations and a coupling partition `{Q₁, …, Q_k}` on a shape `S`,
subject to the paper's assumption that no node is involved in more than one operation
(`arXiv:2305.01015`, Section 2, line 163). -/
structure OpSystem (S : Shape) where
  /-- Number of coupled operation groups `k`. -/
  numCouplings : ℕ
  /-- Operation assigned to each oriented edge `(u, v)`, if any. -/
  op : Fin S.n → Fin S.n → Option OpKind
  /-- Coupling group index of the operation on `(u, v)`, if any. -/
  coupling : Fin S.n → Fin S.n → Option (Fin numCouplings)
  /-- Operations are undirected. -/
  op_symm : ∀ u v, op u v = op v u
  /-- Coupling assignments are undirected. -/
  coupling_symm : ∀ u v, coupling u v = coupling v u
  /-- Operations act only along edges of `S`. -/
  op_adj : ∀ u v, (op u v).isSome → S.adj.Adj u v
  /-- Every operation belongs to a unique coupling group and vice versa. -/
  coupling_isSome_iff : ∀ u v, (coupling u v).isSome ↔ (op u v).isSome
  /-- Every module participates in at most one operation. -/
  node_disjoint : ∀ u v w, (op u v).isSome → (op u w).isSome → v = w

namespace OpSystem

variable {S : Shape}

/-- All operations are horizontal (act between modules in the same row). -/
@[expose] def AllHorizontal (ops : OpSystem S) : Prop :=
  ∀ u v, (ops.op u v).isSome → (S.pos u).2 = (S.pos v).2

/-- All operations are expansions (no contractions). -/
@[expose] def AllExpansions (ops : OpSystem S) : Prop :=
  ∀ u v k, ops.op u v = some k → k = .expand

/-- No two distinct undirected operation edges share a coupling group. -/
@[expose] def Uncoupled (ops : OpSystem S) : Prop :=
  ∀ u₁ v₁ u₂ v₂ c, ops.coupling u₁ v₁ = some c → ops.coupling u₂ v₂ = some c →
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)

/-- Each coupling group contains at most `B` undirected operation edges. -/
@[expose] def CouplingSizeLe (ops : OpSystem S) (B : ℕ) : Prop :=
  ∀ c : Fin ops.numCouplings,
    (Finset.univ.filter fun p : Fin S.n × Fin S.n =>
      p.1 < p.2 ∧ ops.coupling p.1 p.2 = some c).card ≤ B

/-- Characterization of `OpSystem.AllHorizontal`. -/
theorem allHorizontal_iff (ops : OpSystem S) :
    ops.AllHorizontal ↔ ∀ u v, (ops.op u v).isSome → (S.pos u).2 = (S.pos v).2 := Iff.rfl
/-- Characterization of `OpSystem.AllExpansions`. -/
theorem allExpansions_iff (ops : OpSystem S) :
    ops.AllExpansions ↔ ∀ u v k, ops.op u v = some k → k = .expand := Iff.rfl
/-- Characterization of `OpSystem.CouplingSizeLe`. -/
theorem couplingSizeLe_iff (ops : OpSystem S) (B : ℕ) :
    ops.CouplingSizeLe B ↔ ∀ c : Fin ops.numCouplings,
      (Finset.univ.filter fun p : Fin S.n × Fin S.n =>
        p.1 < p.2 ∧ ops.coupling p.1 p.2 = some c).card ≤ B := Iff.rfl

/-- Each coupling group is either horizontal-only or vertical-only. -/
@[expose] def CouplingAxisAligned (ops : OpSystem S) : Prop :=
  ∀ c : Fin ops.numCouplings,
    (∀ u v, ops.coupling u v = some c → (S.pos u).2 = (S.pos v).2) ∨
    (∀ u v, ops.coupling u v = some c → (S.pos u).1 = (S.pos v).1)

/-- If an edge carries an operation, its endpoints are distinct. -/
theorem ne_of_op_isSome (ops : OpSystem S) {u v : Fin S.n} (h : (ops.op u v).isSome) : u ≠ v :=
  (ops.op_adj u v h).ne

/-- Oriented edge displacement `δ(u, v) ∈ {(±1, 0), (0, ±1), (0, 0)}`:
an expansion on `uv` moves `v` by `+(pos v - pos u)` relative to `u`, while a contraction moves
`v` by `-(pos v - pos u)` relative to `u`. -/
@[expose] def edgeDelta (ops : OpSystem S) (u v : Fin S.n) : GridPos :=
  match ops.op u v with
  | some .expand => ((S.pos v).1 - (S.pos u).1, (S.pos v).2 - (S.pos u).2)
  | some .contract => ((S.pos u).1 - (S.pos v).1, (S.pos u).2 - (S.pos v).2)
  | none => (0, 0)

/-- `edgeDelta` on an inactive edge is `(0, 0)`. -/
theorem edgeDelta_of_none {ops : OpSystem S} {u v : Fin S.n} (h : ops.op u v = none) :
    ops.edgeDelta u v = (0, 0) := by unfold edgeDelta; rw [h]
/-- `edgeDelta` on an expansion edge. -/
theorem edgeDelta_of_expand {ops : OpSystem S} {u v : Fin S.n} (h : ops.op u v = some .expand) :
    ops.edgeDelta u v = ((S.pos v).1 - (S.pos u).1, (S.pos v).2 - (S.pos u).2) := by
  unfold edgeDelta; rw [h]
/-- `edgeDelta` on a contraction edge. -/
theorem edgeDelta_of_contract {ops : OpSystem S} {u v : Fin S.n} (h : ops.op u v = some .contract) :
    ops.edgeDelta u v = ((S.pos u).1 - (S.pos v).1, (S.pos u).2 - (S.pos v).2) := by
  unfold edgeDelta; rw [h]
/-- Explicit match equation for `edgeDelta`. -/
theorem edgeDelta_eq (ops : OpSystem S) (u v : Fin S.n) :
    ops.edgeDelta u v = match ops.op u v with
      | some .expand => ((S.pos v).1 - (S.pos u).1, (S.pos v).2 - (S.pos u).2)
      | some .contract => ((S.pos u).1 - (S.pos v).1, (S.pos u).2 - (S.pos v).2)
      | none => (0, 0) := rfl

/-- `edgeDelta` is antisymmetric: `δ(v, u) = -δ(u, v)`. -/
theorem edgeDelta_symm (ops : OpSystem S) (u v : Fin S.n) :
    ops.edgeDelta v u = vecNeg (ops.edgeDelta u v) := by
  unfold edgeDelta vecNeg
  rw [ops.op_symm v u]
  cases ops.op u v with
  | none => simp
  | some k =>
    cases k <;> simp

/-- Every edge displacement has Manhattan norm at most `1`. -/
theorem l1Norm_edgeDelta_le_one (ops : OpSystem S) (u v : Fin S.n) :
    l1Norm (ops.edgeDelta u v) ≤ 1 := by
  unfold edgeDelta l1Norm
  cases hop : ops.op u v with
  | none => simp
  | some k =>
    have hadj := S.adj_grid (ops.op_adj u v (by simp [hop]))
    unfold GridAdj at hadj
    cases k with
    | expand =>
      have hsym := hadj.symm
      dsimp only
      omega
    | contract =>
      dsimp only
      omega

/-- Edge displacement restricted to a single coupling group `c`. -/
@[expose] def couplingEdgeDelta (ops : OpSystem S) (c : Fin ops.numCouplings)
    (u v : Fin S.n) : GridPos :=
  if ops.coupling u v = some c then ops.edgeDelta u v else (0, 0)

/-- Explicit `if`-formula for `couplingEdgeDelta`. -/
theorem couplingEdgeDelta_eq (ops : OpSystem S) (c : Fin ops.numCouplings) (u v : Fin S.n) :
    ops.couplingEdgeDelta c u v =
      if ops.coupling u v = some c then ops.edgeDelta u v else (0, 0) := rfl
/-- `couplingEdgeDelta` on a matching coupling edge. -/
theorem couplingEdgeDelta_of_eq {ops : OpSystem S} {c : Fin ops.numCouplings} {u v : Fin S.n}
    (h : ops.coupling u v = some c) : ops.couplingEdgeDelta c u v = ops.edgeDelta u v := by
  unfold couplingEdgeDelta; simp [h]
/-- `couplingEdgeDelta` on a non-matching edge. -/
theorem couplingEdgeDelta_of_ne {ops : OpSystem S} {c : Fin ops.numCouplings} {u v : Fin S.n}
    (h : ops.coupling u v ≠ some c) : ops.couplingEdgeDelta c u v = (0, 0) := by
  unfold couplingEdgeDelta; simp [h]

/-- `couplingEdgeDelta` is antisymmetric. -/
theorem couplingEdgeDelta_symm (ops : OpSystem S) (c : Fin ops.numCouplings) (u v : Fin S.n) :
    ops.couplingEdgeDelta c v u = vecNeg (ops.couplingEdgeDelta c u v) := by
  unfold couplingEdgeDelta
  rw [ops.coupling_symm v u]
  split_ifs
  · exact ops.edgeDelta_symm u v
  · simp [vecNeg]

/-- Sum of all `couplingEdgeDelta` over coupling groups recovers `edgeDelta`. -/
theorem sum_couplingEdgeDelta (ops : OpSystem S) (u v : Fin S.n) :
    (∑ c : Fin ops.numCouplings, (ops.couplingEdgeDelta c u v).1) = (ops.edgeDelta u v).1 ∧
    (∑ c : Fin ops.numCouplings, (ops.couplingEdgeDelta c u v).2) = (ops.edgeDelta u v).2 := by
  cases hc : ops.coupling u v with
  | none =>
    have hop : ops.op u v = none := by
      cases h : ops.op u v with
      | none => rfl
      | some k =>
        have h1 := (ops.coupling_isSome_iff u v).mpr (by simp [h])
        simp [hc] at h1
    simp [couplingEdgeDelta, hc, edgeDelta, hop]
  | some c₀ =>
    constructor
    · rw [Finset.sum_eq_single c₀]
      · simp [couplingEdgeDelta, hc]
      · intro c _ hne
        simp [couplingEdgeDelta, hc, hne.symm]
      · intro h; exact absurd (Finset.mem_univ c₀) h
    · rw [Finset.sum_eq_single c₀]
      · simp [couplingEdgeDelta, hc]
      · intro c _ hne
        simp [couplingEdgeDelta, hc, hne.symm]
      · intro h; exact absurd (Finset.mem_univ c₀) h

/-- Net displacement vector contributed by coupling group `c` along a walk `p`. -/
@[expose] def walkCouplingDelta (ops : OpSystem S) (c : Fin ops.numCouplings) :
    ∀ {u v : Fin S.n}, S.adj.Walk u v → GridPos
  | _, _, .nil => (0, 0)
  | u, _, .cons (v := w) _ rest =>
    vecAdd (ops.couplingEdgeDelta c u w) (ops.walkCouplingDelta c rest)

/-- `walkCouplingDelta` of the empty walk is `(0, 0)`. -/
@[simp] theorem walkCouplingDelta_nil (ops : OpSystem S) (c : Fin ops.numCouplings) (u : Fin S.n) :
    ops.walkCouplingDelta c (.nil : S.adj.Walk u u) = (0, 0) := rfl
/-- `walkCouplingDelta` along a `cons` walk. -/
@[simp] theorem walkCouplingDelta_cons (ops : OpSystem S) (c : Fin ops.numCouplings)
    {u w v : Fin S.n} (h : S.adj.Adj u w) (rest : S.adj.Walk w v) :
    ops.walkCouplingDelta c (.cons h rest) =
      vecAdd (ops.couplingEdgeDelta c u w) (ops.walkCouplingDelta c rest) := rfl

/-- `walkCouplingDelta` is additive under walk concatenation. -/
theorem walkCouplingDelta_append (ops : OpSystem S) (c : Fin ops.numCouplings)
    {u v w : Fin S.n} (p : S.adj.Walk u v) (q : S.adj.Walk v w) :
    ops.walkCouplingDelta c (p.append q) =
      vecAdd (ops.walkCouplingDelta c p) (ops.walkCouplingDelta c q) := by
  induction p with
  | nil => simp [walkCouplingDelta, vecAdd]
  | cons h rest ih =>
    simp only [SimpleGraph.Walk.cons_append, walkCouplingDelta, ih, vecAdd, Prod.ext_iff]
    exact ⟨by ring, by ring⟩

/-- `walkCouplingDelta` negates under walk reversal. -/
theorem walkCouplingDelta_reverse (ops : OpSystem S) (c : Fin ops.numCouplings)
    {u v : Fin S.n} (p : S.adj.Walk u v) :
    ops.walkCouplingDelta c p.reverse = vecNeg (ops.walkCouplingDelta c p) := by
  induction p with
  | nil => simp [walkCouplingDelta, vecNeg]
  | @cons a b d h rest ih =>
    rw [SimpleGraph.Walk.reverse_cons, ops.walkCouplingDelta_append, ih]
    simp only [walkCouplingDelta, vecAdd, vecNeg, ops.couplingEdgeDelta_symm c a b, Prod.ext_iff]
    exact ⟨by ring, by ring⟩

/-- Total displacement vector along a walk `p` when all operations execute completely. -/
@[expose] def walkTotalDelta (ops : OpSystem S) : ∀ {u v : Fin S.n}, S.adj.Walk u v → GridPos
  | _, _, .nil => (0, 0)
  | u, _, .cons (v := w) _ rest => vecAdd (ops.edgeDelta u w) (ops.walkTotalDelta rest)

/-- `walkTotalDelta` equals the sum of `walkCouplingDelta` over all coupling groups. -/
theorem walkTotalDelta_eq_sum (ops : OpSystem S) {u v : Fin S.n} (p : S.adj.Walk u v) :
    (∑ c : Fin ops.numCouplings, (ops.walkCouplingDelta c p).1) = (ops.walkTotalDelta p).1 ∧
    (∑ c : Fin ops.numCouplings, (ops.walkCouplingDelta c p).2) = (ops.walkTotalDelta p).2 := by
  induction p with
  | nil => simp [walkCouplingDelta, walkTotalDelta]
  | @cons a b d _ rest ih =>
    have h1 := ops.sum_couplingEdgeDelta a b
    simp only [walkCouplingDelta, walkTotalDelta, vecAdd, Finset.sum_add_distrib, ih.1, ih.2,
      h1.1, h1.2, and_self]

/-- `walkTotalDelta` is additive under walk concatenation. -/
theorem walkTotalDelta_append (ops : OpSystem S) {u v w : Fin S.n}
    (p : S.adj.Walk u v) (q : S.adj.Walk v w) :
    ops.walkTotalDelta (p.append q) = vecAdd (ops.walkTotalDelta p) (ops.walkTotalDelta q) := by
  induction p with
  | nil => simp [walkTotalDelta, vecAdd]
  | cons _ rest ih =>
    simp only [SimpleGraph.Walk.cons_append, walkTotalDelta, ih, vecAdd, Prod.ext_iff]
    exact ⟨by ring, by ring⟩

/-- `walkTotalDelta` negates under walk reversal. -/
theorem walkTotalDelta_reverse (ops : OpSystem S) {u v : Fin S.n} (p : S.adj.Walk u v) :
    ops.walkTotalDelta p.reverse = vecNeg (ops.walkTotalDelta p) := by
  induction p with
  | nil => simp [walkTotalDelta, vecNeg]
  | @cons a b d _ rest ih =>
    rw [SimpleGraph.Walk.reverse_cons, ops.walkTotalDelta_append, ih]
    simp only [walkTotalDelta, vecAdd, vecNeg, ops.edgeDelta_symm a b, Prod.ext_iff]
    exact ⟨by ring, by ring⟩

end OpSystem

/-! ### Continuous and discrete schedules -/

/-- A continuous schedule assigns a real starting time `t₀(Q_i) ∈ ℝ` to each coupling group. -/
abbrev ContinuousSchedule (k : ℕ) : Type := Fin k → ℝ

/-- A discrete schedule assigns unique integer starting times `t₀(Q_i) ∈ ℤ` to each coupling group
(`arXiv:2305.01015`, Section 2, line 196). -/
abbrev DiscreteSchedule (k : ℕ) : Type := { t₀ : Fin k → ℤ // Function.Injective t₀ }

/-- Embed a discrete schedule into the continuous schedules. -/
@[expose] def DiscreteSchedule.toContinuous {k : ℕ} (d : DiscreteSchedule k) :
    ContinuousSchedule k :=
  fun c => (d.1 c : ℝ)

/-- Evaluation of an embedded discrete schedule. -/
@[simp] theorem DiscreteSchedule.toContinuous_apply {k : ℕ} (d : DiscreteSchedule k) (c : Fin k) :
    d.toContinuous c = (d.1 c : ℝ) := rfl

/-- Unit-duration constant-speed execution progress `α(t) ∈ [0, 1]` of an operation starting at
time `start`. -/
@[expose] def progress (start t : ℝ) : ℝ := max 0 (min 1 (t - start))

/-- Clamped linear formula for `progress`. -/
theorem progress_eq_max (start t : ℝ) : progress start t = max 0 (min 1 (t - start)) := rfl

/-- `progress` is always nonnegative. -/
theorem progress_nonneg (start t : ℝ) : 0 ≤ progress start t := le_max_left _ _

/-- `progress` is at most `1`. -/
theorem progress_le_one (start t : ℝ) : progress start t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

/-- Before or at its start time, an operation has progress `0`. -/
theorem progress_eq_zero_of_le {start t : ℝ} (h : t ≤ start) : progress start t = 0 := by
  unfold progress
  have h1 : t - start ≤ 0 := by linarith
  have h2 : min 1 (t - start) = t - start := min_eq_right (by linarith)
  rw [h2, max_eq_left h1]

/-- At or after `start + 1`, an operation has completed with progress `1`. -/
theorem progress_eq_one_of_le {start t : ℝ} (h : start + 1 ≤ t) : progress start t = 1 := by
  unfold progress
  have h1 : 1 ≤ t - start := by linarith
  rw [min_eq_left h1, max_eq_right (by norm_num)]

/-- During `[start, start + 1]`, progress increases linearly as `t - start`. -/
theorem progress_of_mem {start t : ℝ} (h₁ : start ≤ t) (h₂ : t ≤ start + 1) :
    progress start t = t - start := by
  unfold progress
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Progress is continuous in `t`. -/
@[fun_prop]
theorem continuous_progress (start : ℝ) : Continuous (progress start) := by
  unfold progress
  fun_prop

/-- Progress is monotonically nondecreasing in `t`. -/
theorem progress_mono_right (start : ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    progress start t₁ ≤ progress start t₂ := by
  unfold progress
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

/-- Progress is monotonically nonincreasing in `start`. -/
theorem progress_antitone_left {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (t : ℝ) :
    progress s₂ t ≤ progress s₁ t := by
  unfold progress
  exact max_le_max_left 0 (min_le_min_left 1 (by linarith))

/-- Progress is strictly positive iff `start < t`. -/
theorem progress_pos_iff (start t : ℝ) : 0 < progress start t ↔ start < t := by
  unfold progress
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := progress_eq_zero_of_le hle
    unfold progress at this
    linarith
  · intro h
    have : 0 < min 1 (t - start) := lt_min (by norm_num) (by linarith)
    exact lt_of_lt_of_le this (le_max_right _ _)

/-- Progress is strictly less than `1` iff `t < start + 1`. -/
theorem progress_lt_one_iff (start t : ℝ) : progress start t < 1 ↔ t < start + 1 := by
  unfold progress
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have := progress_eq_one_of_le hle
    unfold progress at this
    linarith
  · intro h
    exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by linarith))

/-! ### Walk displacements and cycle collisions -/

/-- Continuous displacement along a walk `p` at time `t` under schedule `t₀`. -/
@[expose] def walkDisp {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    {u v : Fin S.n} (p : S.adj.Walk u v) : ℝ × ℝ :=
  (∑ c : Fin ops.numCouplings, progress (t₀ c) t * ((ops.walkCouplingDelta c p).1 : ℝ),
   ∑ c : Fin ops.numCouplings, progress (t₀ c) t * ((ops.walkCouplingDelta c p).2 : ℝ))

/-- Horizontal component of `walkDisp`. -/
@[simp] theorem walkDisp_fst {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) {u v : Fin S.n} (p : S.adj.Walk u v) :
    (walkDisp ops t₀ t p).1 =
      ∑ c : Fin ops.numCouplings, progress (t₀ c) t * ((ops.walkCouplingDelta c p).1 : ℝ) := rfl
/-- Vertical component of `walkDisp`. -/
@[simp] theorem walkDisp_snd {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) {u v : Fin S.n} (p : S.adj.Walk u v) :
    (walkDisp ops t₀ t p).2 =
      ∑ c : Fin ops.numCouplings, progress (t₀ c) t * ((ops.walkCouplingDelta c p).2 : ℝ) := rfl

/-- `walkDisp` is additive under walk concatenation. -/
theorem walkDisp_append {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    {u v w : Fin S.n} (p : S.adj.Walk u v) (q : S.adj.Walk v w) :
    walkDisp ops t₀ t (p.append q) =
      ((walkDisp ops t₀ t p).1 + (walkDisp ops t₀ t q).1,
       (walkDisp ops t₀ t p).2 + (walkDisp ops t₀ t q).2) := by
  simp only [walkDisp, ops.walkCouplingDelta_append, vecAdd, Int.cast_add, mul_add,
    Finset.sum_add_distrib]

/-- `walkDisp` negates under walk reversal. -/
theorem walkDisp_reverse {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    {u v : Fin S.n} (p : S.adj.Walk u v) :
    walkDisp ops t₀ t p.reverse = (-(walkDisp ops t₀ t p).1, -(walkDisp ops t₀ t p).2) := by
  simp only [walkDisp, ops.walkCouplingDelta_reverse, vecNeg, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib]

/-- `walkDisp` is continuous in `t`. -/
@[fun_prop]
theorem continuous_walkDisp {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) {u v : Fin S.n} (p : S.adj.Walk u v) :
    Continuous (fun t => walkDisp ops t₀ t p) := by
  unfold walkDisp
  fun_prop

/-- A cycle collision occurs at time `t` under `t₀` iff some closed walk has nonzero net
displacement (equivalently, two paths between some pair of vertices disagree on relative
displacement). -/
@[expose] def HasCycleCollisionAt {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) : Prop :=
  ∃ (u : Fin S.n) (p : S.adj.Walk u u), walkDisp ops t₀ t p ≠ (0, 0)

/-- Equivalent two-path formulation of cycle collision at time `t`. -/
theorem hasCycleCollisionAt_iff_two_paths {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) :
    HasCycleCollisionAt ops t₀ t ↔
      ∃ (u v : Fin S.n) (p₁ p₂ : S.adj.Walk u v), walkDisp ops t₀ t p₁ ≠ walkDisp ops t₀ t p₂ := by
  constructor
  · rintro ⟨u, p, hp⟩
    refine ⟨u, u, p, .nil, ?_⟩
    simpa [walkDisp, OpSystem.walkCouplingDelta] using hp
  · rintro ⟨u, v, p₁, p₂, hne⟩
    refine ⟨u, p₁.append p₂.reverse, ?_⟩
    rw [walkDisp_append, walkDisp_reverse]
    intro hzero
    apply hne
    have hx : (walkDisp ops t₀ t p₁).1 + -(walkDisp ops t₀ t p₂).1 = 0 :=
      congrArg Prod.fst hzero
    have hy : (walkDisp ops t₀ t p₁).2 + -(walkDisp ops t₀ t p₂).2 = 0 :=
      congrArg Prod.snd hzero
    exact Prod.ext (by linarith) (by linarith)

/-- A schedule causes a cycle collision iff a cycle collision occurs at some time `t ∈ ℝ`. -/
@[expose] def HasCycleCollision {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) : Prop :=
  ∃ t : ℝ, HasCycleCollisionAt ops t₀ t

/-- A closed walk `p` can cause a cycle collision iff some coupling group has nonzero net
displacement along `p`. -/
@[expose] def CycleCanCauseCollision {S : Shape} (ops : OpSystem S)
    {u : Fin S.n} (p : S.adj.Walk u u) : Prop :=
  ∃ c : Fin ops.numCouplings, ops.walkCouplingDelta c p ≠ (0, 0)

/-- A closed walk can cause a cycle collision under some continuous schedule iff it can under some
discrete schedule iff some coupling group has nonzero net displacement along it. -/
theorem hasCycleCollision_exists_iff {S : Shape} (ops : OpSystem S) :
    (∃ t₀ : ContinuousSchedule ops.numCouplings, HasCycleCollision ops t₀) ↔
      ∃ (u : Fin S.n) (p : S.adj.Walk u u), CycleCanCauseCollision ops p := by
  constructor
  · rintro ⟨t₀, t, u, p, hp⟩
    by_contra h
    push Not at h
    apply hp
    have hall : ∀ c, ops.walkCouplingDelta c p = (0, 0) := fun c => by
      by_contra hc
      exact h u p ⟨c, hc⟩
    simp [walkDisp, hall]
  · rintro ⟨u, p, c₀, hc₀⟩
    let t₀ : ContinuousSchedule ops.numCouplings := fun c => if c = c₀ then 0 else 2
    refine ⟨t₀, 1, u, p, ?_⟩
    have hval : walkDisp ops t₀ 1 p =
        (((ops.walkCouplingDelta c₀ p).1 : ℝ), ((ops.walkCouplingDelta c₀ p).2 : ℝ)) := by
      unfold walkDisp
      have h1 : progress 0 1 = 1 := progress_eq_one_of_le (by norm_num)
      have h0 : progress 2 1 = 0 := progress_eq_zero_of_le (by norm_num)
      refine Prod.ext ?_ ?_
      · calc ∑ c : Fin ops.numCouplings,
              progress (t₀ c) 1 * ((ops.walkCouplingDelta c p).1 : ℝ)
            = progress (t₀ c₀) 1 * ((ops.walkCouplingDelta c₀ p).1 : ℝ) :=
              Finset.sum_eq_single c₀ (fun c _ hne => by simp [t₀, hne, h0])
                (fun h => absurd (Finset.mem_univ c₀) h)
          _ = ((ops.walkCouplingDelta c₀ p).1 : ℝ) := by simp [t₀, h1]
      · calc ∑ c : Fin ops.numCouplings,
              progress (t₀ c) 1 * ((ops.walkCouplingDelta c p).2 : ℝ)
            = progress (t₀ c₀) 1 * ((ops.walkCouplingDelta c₀ p).2 : ℝ) :=
              Finset.sum_eq_single c₀ (fun c _ hne => by simp [t₀, hne, h0])
                (fun h => absurd (Finset.mem_univ c₀) h)
          _ = ((ops.walkCouplingDelta c₀ p).2 : ℝ) := by simp [t₀, h1]
    rw [hval]
    intro h0
    apply hc₀
    have hx : ((ops.walkCouplingDelta c₀ p).1 : ℝ) = 0 := congrArg Prod.fst h0
    have hy : ((ops.walkCouplingDelta c₀ p).2 : ℝ) = 0 := congrArg Prod.snd h0
    exact Prod.ext (Int.cast_eq_zero.mp hx) (Int.cast_eq_zero.mp hy)

/-- The discrete version of `hasCycleCollision_exists_iff`: any unbalanced cycle can be triggered
by a discrete schedule. -/
theorem hasCycleCollision_exists_discrete_iff {S : Shape} (ops : OpSystem S) :
    (∃ d : DiscreteSchedule ops.numCouplings, HasCycleCollision ops d.toContinuous) ↔
      ∃ (u : Fin S.n) (p : S.adj.Walk u u), CycleCanCauseCollision ops p := by
  constructor
  · rintro ⟨d, hd⟩
    exact (hasCycleCollision_exists_iff ops).mp ⟨d.toContinuous, hd⟩
  · rintro ⟨u, p, c₀, hc₀⟩
    let f : Fin ops.numCouplings → ℤ := fun c => if c = c₀ then 0 else (c.val : ℤ) + 2
    have hfinj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      split_ifs at hab with ha hb hb
      · rw [ha, hb]
      · omega
      · omega
      · exact Fin.ext (by omega)
    let d : DiscreteSchedule ops.numCouplings := ⟨f, hfinj⟩
    refine ⟨d, 1, u, p, ?_⟩
    have hval : walkDisp ops d.toContinuous 1 p =
        (((ops.walkCouplingDelta c₀ p).1 : ℝ), ((ops.walkCouplingDelta c₀ p).2 : ℝ)) := by
      unfold walkDisp
      have h1 : progress 0 1 = 1 := progress_eq_one_of_le (by norm_num)
      have h0 : ∀ c : Fin ops.numCouplings, progress ((c.val : ℝ) + 2) 1 = 0 := fun c =>
        progress_eq_zero_of_le (by linarith [Nat.cast_nonneg (α := ℝ) c.val])
      refine Prod.ext ?_ ?_
      · calc ∑ c : Fin ops.numCouplings,
              progress (d.toContinuous c) 1 * ((ops.walkCouplingDelta c p).1 : ℝ)
            = progress (d.toContinuous c₀) 1 * ((ops.walkCouplingDelta c₀ p).1 : ℝ) :=
              Finset.sum_eq_single c₀
                (fun c _ hne => by simp [d, DiscreteSchedule.toContinuous, f, hne, h0 c])
                (fun h => absurd (Finset.mem_univ c₀) h)
          _ = ((ops.walkCouplingDelta c₀ p).1 : ℝ) := by
              simp [d, DiscreteSchedule.toContinuous, f, h1]
      · calc ∑ c : Fin ops.numCouplings,
              progress (d.toContinuous c) 1 * ((ops.walkCouplingDelta c p).2 : ℝ)
            = progress (d.toContinuous c₀) 1 * ((ops.walkCouplingDelta c₀ p).2 : ℝ) :=
              Finset.sum_eq_single c₀
                (fun c _ hne => by simp [d, DiscreteSchedule.toContinuous, f, hne, h0 c])
                (fun h => absurd (Finset.mem_univ c₀) h)
          _ = ((ops.walkCouplingDelta c₀ p).2 : ℝ) := by
              simp [d, DiscreteSchedule.toContinuous, f, h1]
    rw [hval]
    intro h0
    apply hc₀
    have hx : ((ops.walkCouplingDelta c₀ p).1 : ℝ) = 0 := congrArg Prod.fst h0
    have hy : ((ops.walkCouplingDelta c₀ p).2 : ℝ) = 0 := congrArg Prod.snd h0
    exact Prod.ext (Int.cast_eq_zero.mp hx) (Int.cast_eq_zero.mp hy)

/-! ### Tree path potentials and cycle-freedom -/

/-- Canonical unique path between `u` and `v` in a tree shape `S`. -/
noncomputable def Shape.treePath {S : Shape} (ht : S.IsTree) (u v : Fin S.n) : S.adj.Walk u v :=
  (ht.existsUnique_path u v).choose

/-- The canonical `treePath` is indeed a simple path. -/
theorem Shape.treePath_isPath {S : Shape} (ht : S.IsTree) (u v : Fin S.n) :
    (S.treePath ht u v).IsPath :=
  (ht.existsUnique_path u v).choose_spec.1

/-- Any simple path in a tree equals `Shape.treePath`. -/
theorem Shape.eq_treePath_of_isPath {S : Shape} (ht : S.IsTree) {u v : Fin S.n}
    {p : S.adj.Walk u v} (hp : p.IsPath) : p = S.treePath ht u v :=
  (ht.existsUnique_path u v).unique hp (S.treePath_isPath ht u v)

/-- On a tree, the canonical potential `Φ(v) = walkCouplingDelta c (treePath u₀ v)` satisfies
`Φ(v) - Φ(u) = couplingEdgeDelta c u v` along every edge `uv`. -/
theorem walkCouplingDelta_treePath_edge {S : Shape} (ht : S.IsTree) (ops : OpSystem S)
    (c : Fin ops.numCouplings) (u₀ u v : Fin S.n) (huv : S.adj.Adj u v) :
    ops.walkCouplingDelta c (S.treePath ht u₀ v) =
      vecAdd (ops.walkCouplingDelta c (S.treePath ht u₀ u)) (ops.couplingEdgeDelta c u v) := by
  let pu := S.treePath ht u₀ u
  let pv := S.treePath ht u₀ v
  have hpu : pu.IsPath := S.treePath_isPath ht u₀ u
  have hpv : pv.IsPath := S.treePath_isPath ht u₀ v
  by_cases hv : v ∈ pu.support
  · have hu : u ∉ pv.support := by
      intro hu
      have hEq1 : pu.takeUntil v hv = pv := S.eq_treePath_of_isPath ht (hpu.takeUntil hv)
      have hEq2 : pv.takeUntil u hu = pu := S.eq_treePath_of_isPath ht (hpv.takeUntil hu)
      have hlen2 : pu.length ≤ pv.length := by
        rw [← hEq2]; exact SimpleGraph.Walk.length_takeUntil_le_length pv hu
      have hlt : (pu.takeUntil v hv).length < pu.length := by
        have hspec := SimpleGraph.Walk.take_spec pu hv
        have hadd := congrArg SimpleGraph.Walk.length hspec
        rw [SimpleGraph.Walk.length_append] at hadd
        have hpos : 0 < (pu.dropUntil v hv).length := by
          cases pu.dropUntil v hv with
          | nil => exact absurd rfl huv.ne
          | cons _ _ => simp
        omega
      rw [hEq1] at hlt
      omega
    have hpath : (pv.append (.cons huv.symm .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_append]
      refine ⟨hpv.support_nodup, by simp, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxy
      exact hu (hxy ▸ hx)
    have hEq : pv.append (.cons huv.symm .nil) = pu := S.eq_treePath_of_isPath ht hpath
    have hdelta : ops.walkCouplingDelta c pu =
        vecAdd (ops.walkCouplingDelta c pv) (ops.couplingEdgeDelta c v u) := by
      rw [← hEq, ops.walkCouplingDelta_append]
      simp [OpSystem.walkCouplingDelta, vecAdd]
    change ops.walkCouplingDelta c pv =
      vecAdd (ops.walkCouplingDelta c pu) (ops.couplingEdgeDelta c u v)
    rw [hdelta, ops.couplingEdgeDelta_symm c u v]
    simp only [vecAdd, vecNeg, Prod.ext_iff]
    exact ⟨by ring, by ring⟩
  · have hpath : (pu.append (.cons huv .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_append]
      refine ⟨hpu.support_nodup, by simp, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxy
      exact hv (hxy ▸ hx)
    have hEq : pu.append (.cons huv .nil) = pv := S.eq_treePath_of_isPath ht hpath
    change ops.walkCouplingDelta c pv =
      vecAdd (ops.walkCouplingDelta c pu) (ops.couplingEdgeDelta c u v)
    rw [← hEq, ops.walkCouplingDelta_append]
    simp [OpSystem.walkCouplingDelta, vecAdd]

/-- On a tree, `walkCouplingDelta` depends only on the endpoints of a walk. -/
theorem walkCouplingDelta_eq_treePath {S : Shape} (ht : S.IsTree) (ops : OpSystem S)
    (c : Fin ops.numCouplings) {u v : Fin S.n} (p : S.adj.Walk u v) :
    ops.walkCouplingDelta c p = ops.walkCouplingDelta c (S.treePath ht u v) := by
  have hpot : ∀ {a b : Fin S.n} (w : S.adj.Walk a b),
      ops.walkCouplingDelta c w =
        vecSub (ops.walkCouplingDelta c (S.treePath ht S.anchor b))
          (ops.walkCouplingDelta c (S.treePath ht S.anchor a)) := by
    intro a b w
    induction w with
    | nil => simp [OpSystem.walkCouplingDelta, vecSub]
    | @cons x y z hxy rest ih =>
      have hedge := walkCouplingDelta_treePath_edge ht ops c S.anchor x y hxy
      simp only [OpSystem.walkCouplingDelta, ih, hedge, vecAdd, vecSub, Prod.ext_iff]
      exact ⟨by ring, by ring⟩
  rw [hpot p, hpot (S.treePath ht u v)]

/-- Closed walks in a tree always have zero coupling displacement. -/
theorem walkCouplingDelta_closed_tree {S : Shape} (ht : S.IsTree) (ops : OpSystem S)
    (c : Fin ops.numCouplings) {u : Fin S.n} (p : S.adj.Walk u u) :
    ops.walkCouplingDelta c p = (0, 0) := by
  rw [walkCouplingDelta_eq_treePath ht ops c p]
  have hnil : S.treePath ht u u = .nil :=
    (S.eq_treePath_of_isPath ht SimpleGraph.Walk.IsPath.nil).symm
  rw [hnil]
  rfl

/-- Trees never suffer a cycle collision at any time under any schedule. -/
theorem not_hasCycleCollisionAt_tree {S : Shape} (ht : S.IsTree) (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) : ¬ HasCycleCollisionAt ops t₀ t := by
  rintro ⟨u, p, hp⟩
  apply hp
  simp [walkDisp, walkCouplingDelta_closed_tree ht ops _ p]

/-! ### Axis-aligned boxes, node positions, and node collisions -/

/-- A closed axis-aligned rectangle `[xMin, xMax] × [yMin, yMax]` in `ℝ²`. -/
@[ext]
structure Box where
  /-- Left `x`-coordinate. -/
  xMin : ℝ
  /-- Right `x`-coordinate. -/
  xMax : ℝ
  /-- Bottom `y`-coordinate. -/
  yMin : ℝ
  /-- Top `y`-coordinate. -/
  yMax : ℝ

namespace Box

/-- Two boxes collide (overlap with positive area) iff their open interiors intersect. -/
@[expose] def Overlaps (a b : Box) : Prop :=
  a.xMin < a.xMax ∧ b.xMin < b.xMax ∧ a.yMin < a.yMax ∧ b.yMin < b.yMax ∧
    a.xMin < b.xMax ∧ b.xMin < a.xMax ∧ a.yMin < b.yMax ∧ b.yMin < a.yMax

/-- Coordinate characterization of open-interior box overlap. -/
theorem overlaps_iff (a b : Box) :
    a.Overlaps b ↔
      a.xMin < a.xMax ∧ b.xMin < b.xMax ∧ a.yMin < a.yMax ∧ b.yMin < b.yMax ∧
        a.xMin < b.xMax ∧ b.xMin < a.xMax ∧ a.yMin < b.yMax ∧ b.yMin < a.yMax := Iff.rfl

/-- Overlap is symmetric. -/
theorem Overlaps.symm {a b : Box} (h : a.Overlaps b) : b.Overlaps a :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩

/-- Open-interior overlap is equivalent to the existence of a common interior point. -/
theorem overlaps_iff_exists_point (a b : Box) :
    a.Overlaps b ↔
      ∃ x y : ℝ, a.xMin < x ∧ x < a.xMax ∧ b.xMin < x ∧ x < b.xMax ∧
        a.yMin < y ∧ y < a.yMax ∧ b.yMin < y ∧ y < b.yMax := by
  constructor
  · intro h
    refine ⟨(max a.xMin b.xMin + min a.xMax b.xMax) / 2,
      (max a.yMin b.yMin + min a.yMax b.yMax) / 2, ?_⟩
    have hx : max a.xMin b.xMin < min a.xMax b.xMax :=
      max_lt (lt_min h.1 h.2.2.2.2.1) (lt_min h.2.2.2.2.2.1 h.2.1)
    have hy : max a.yMin b.yMin < min a.yMax b.yMax :=
      max_lt (lt_min h.2.2.1 h.2.2.2.2.2.2.1) (lt_min h.2.2.2.2.2.2.2 h.2.2.2.1)
    have hx1 : a.xMin ≤ max a.xMin b.xMin := le_max_left _ _
    have hx2 : b.xMin ≤ max a.xMin b.xMin := le_max_right _ _
    have hx3 : min a.xMax b.xMax ≤ a.xMax := min_le_left _ _
    have hx4 : min a.xMax b.xMax ≤ b.xMax := min_le_right _ _
    have hy1 : a.yMin ≤ max a.yMin b.yMin := le_max_left _ _
    have hy2 : b.yMin ≤ max a.yMin b.yMin := le_max_right _ _
    have hy3 : min a.yMax b.yMax ≤ a.yMax := min_le_left _ _
    have hy4 : min a.yMax b.yMax ≤ b.yMax := min_le_right _ _
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

/-- Translate a box by `(dx, dy)`. -/
@[expose] def translate (b : Box) (dx dy : ℝ) : Box :=
  ⟨b.xMin + dx, b.xMax + dx, b.yMin + dy, b.yMax + dy⟩

/-- Left boundary of a translated box. -/
@[simp] theorem translate_xMin (b : Box) (dx dy : ℝ) : (b.translate dx dy).xMin = b.xMin + dx := rfl
/-- Right boundary of a translated box. -/
@[simp] theorem translate_xMax (b : Box) (dx dy : ℝ) : (b.translate dx dy).xMax = b.xMax + dx := rfl
/-- Bottom boundary of a translated box. -/
@[simp] theorem translate_yMin (b : Box) (dx dy : ℝ) : (b.translate dx dy).yMin = b.yMin + dy := rfl
/-- Top boundary of a translated box. -/
@[simp] theorem translate_yMax (b : Box) (dx dy : ℝ) : (b.translate dx dy).yMax = b.yMax + dy := rfl

/-- Box overlap is invariant under simultaneous translation. -/
theorem overlaps_translate_iff (a b : Box) (dx dy : ℝ) :
    (a.translate dx dy).Overlaps (b.translate dx dy) ↔ a.Overlaps b := by
  unfold Overlaps translate
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1,
    h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

/-- The unit square `[p.1, p.1 + 1] × [p.2, p.2 + 1]` at lower-left corner `p`. -/
@[expose] def unitSquare (p : ℝ × ℝ) : Box :=
  ⟨p.1, p.1 + 1, p.2, p.2 + 1⟩

/-- Left boundary of `unitSquare`. -/
@[simp] theorem unitSquare_xMin (p : ℝ × ℝ) : (unitSquare p).xMin = p.1 := rfl
/-- Right boundary of `unitSquare`. -/
@[simp] theorem unitSquare_xMax (p : ℝ × ℝ) : (unitSquare p).xMax = p.1 + 1 := rfl
/-- Bottom boundary of `unitSquare`. -/
@[simp] theorem unitSquare_yMin (p : ℝ × ℝ) : (unitSquare p).yMin = p.2 := rfl
/-- Top boundary of `unitSquare`. -/
@[simp] theorem unitSquare_yMax (p : ℝ × ℝ) : (unitSquare p).yMax = p.2 + 1 := rfl

/-- Two unit squares overlap in area iff their coordinates differ by strictly less than `1` in
both `x` and `y`. -/
theorem unitSquare_overlaps_iff (p q : ℝ × ℝ) :
    (unitSquare p).Overlaps (unitSquare q) ↔ |p.1 - q.1| < 1 ∧ |p.2 - q.2| < 1 := by
  unfold Overlaps unitSquare
  rw [abs_lt, abs_lt]
  constructor
  · intro h
    exact ⟨⟨by linarith [h.2.2.2.2.1], by linarith [h.2.2.2.2.2.1]⟩,
      ⟨by linarith [h.2.2.2.2.2.2.1], by linarith [h.2.2.2.2.2.2.2]⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩

end Box

/-- Relative position of node `v` with respect to anchor `u₀` along a chosen walk in `S`.
When no cycle collision occurs at time `t`, this value is independent of the chosen walk. -/
noncomputable def nodePosAt {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) (u₀ v : Fin S.n) : ℝ × ℝ :=
  let d := walkDisp ops t₀ t (S.connected u₀ v).some
  (((S.pos v).1 : ℝ) + d.1, ((S.pos v).2 : ℝ) + d.2)

/-- When no cycle collision occurs at time `t`, `nodePosAt` agrees with every walk from `u₀` to
`v`. -/
theorem nodePosAt_eq_of_walk {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (u₀ v : Fin S.n) (p : S.adj.Walk u₀ v) :
    nodePosAt ops t₀ t u₀ v =
      (((S.pos v).1 : ℝ) + (walkDisp ops t₀ t p).1,
       ((S.pos v).2 : ℝ) + (walkDisp ops t₀ t p).2) := by
  unfold nodePosAt
  have heq : walkDisp ops t₀ t (S.connected u₀ v).some = walkDisp ops t₀ t p := by
    by_contra hne
    exact hnc ((hasCycleCollisionAt_iff_two_paths ops t₀ t).mpr ⟨u₀, v, _, p, hne⟩)
  rw [heq]

/-- Changing the anchor node translates every `nodePosAt` by the same rigid vector when there is
no cycle collision at time `t`. -/
theorem nodePosAt_change_anchor {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (u₀ u₁ v : Fin S.n) :
    nodePosAt ops t₀ t u₁ v =
      ((nodePosAt ops t₀ t u₀ v).1 - (walkDisp ops t₀ t (S.connected u₀ u₁).some).1,
       (nodePosAt ops t₀ t u₀ v).2 - (walkDisp ops t₀ t (S.connected u₀ u₁).some).2) := by
  let p₀₁ := (S.connected u₀ u₁).some
  let p₁v := (S.connected u₁ v).some
  have hv₀ := nodePosAt_eq_of_walk ops t₀ t hnc u₀ v (p₀₁.append p₁v)
  have hv₁ := nodePosAt_eq_of_walk ops t₀ t hnc u₁ v p₁v
  rw [hv₀, hv₁, walkDisp_append]
  ext <;> dsimp <;> ring

/-- Relative displacement `nodePosAt v - nodePosAt u` equals initial offset plus `walkDisp` along
any walk from `u` to `v`. -/
theorem nodePosAt_sub_eq {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (u₀ u v : Fin S.n) (p : S.adj.Walk u v) :
    (nodePosAt ops t₀ t u₀ v).1 - (nodePosAt ops t₀ t u₀ u).1 =
      (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ) + (walkDisp ops t₀ t p).1 ∧
    (nodePosAt ops t₀ t u₀ v).2 - (nodePosAt ops t₀ t u₀ u).2 =
      (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ) + (walkDisp ops t₀ t p).2 := by
  let p₀u := (S.connected u₀ u).some
  rw [nodePosAt_eq_of_walk ops t₀ t hnc u₀ u p₀u,
    nodePosAt_eq_of_walk ops t₀ t hnc u₀ v (p₀u.append p), walkDisp_append]
  push_cast
  exact ⟨by ring, by ring⟩

/-- The widening box of a newly created expansion module on an oriented expansion edge `(u, v)`
at time `t`, given the positions `pu`, `pv` of `u` and `v`. When `v` is right of `u`
(`pos v = pos u + (1, 0)`), the box is `[pu.1 + 1, pv.1] × [pu.2, pu.2 + 1]`; the other three
cardinal directions are analogous. -/
@[expose] def expansionBox (p₀u p₀v : GridPos) (pu pv : ℝ × ℝ) : Box :=
  if p₀v.1 = p₀u.1 + 1 then ⟨pu.1 + 1, pv.1, pu.2, pu.2 + 1⟩
  else if p₀u.1 = p₀v.1 + 1 then ⟨pv.1 + 1, pu.1, pu.2, pu.2 + 1⟩
  else if p₀v.2 = p₀u.2 + 1 then ⟨pu.1, pu.1 + 1, pu.2 + 1, pv.2⟩
  else ⟨pu.1, pu.1 + 1, pv.2 + 1, pu.2⟩

/-- Explicit case formula for `expansionBox`. -/
theorem expansionBox_eq (p₀u p₀v : GridPos) (pu pv : ℝ × ℝ) :
    expansionBox p₀u p₀v pu pv =
      if p₀v.1 = p₀u.1 + 1 then ⟨pu.1 + 1, pv.1, pu.2, pu.2 + 1⟩
      else if p₀u.1 = p₀v.1 + 1 then ⟨pv.1 + 1, pu.1, pu.2, pu.2 + 1⟩
      else if p₀v.2 = p₀u.2 + 1 then ⟨pu.1, pu.1 + 1, pu.2 + 1, pv.2⟩
      else ⟨pu.1, pu.1 + 1, pv.2 + 1, pu.2⟩ := rfl

/-- `expansionBox` is symmetric when swapping endpoints `u` and `v` on an adjacent edge whose
displaced endpoints preserve the orthogonal alignment (`pu.2 = pv.2` for horizontal edges,
`pu.1 = pv.1` for vertical edges). -/
theorem expansionBox_symm {p₀u p₀v : GridPos} {pu pv : ℝ × ℝ}
    (hadj : GridAdj p₀u p₀v)
    (halign : (p₀u.2 = p₀v.2 → pu.2 = pv.2) ∧ (p₀u.1 = p₀v.1 → pu.1 = pv.1)) :
    expansionBox p₀v p₀u pv pu = expansionBox p₀u p₀v pu pv := by
  rcases gridAdj_cases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hy' : pu.2 = pv.2 := halign.1 (by omega)
    unfold expansionBox
    split_ifs <;> first | omega | (ext <;> dsimp <;> linarith)
  · have hy' : pu.2 = pv.2 := halign.1 (by omega)
    unfold expansionBox
    split_ifs <;> first | omega | (ext <;> dsimp <;> linarith)
  · have hx' : pu.1 = pv.1 := halign.2 (by omega)
    unfold expansionBox
    split_ifs <;> first | omega | (ext <;> dsimp <;> linarith)
  · have hx' : pu.1 = pv.1 := halign.2 (by omega)
    unfold expansionBox
    split_ifs <;> first | omega | (ext <;> dsimp <;> linarith)

/-- `expansionBox` commutes with rigid translation. -/
theorem expansionBox_translate (p₀u p₀v : GridPos) (pu pv : ℝ × ℝ) (dx dy : ℝ) :
    expansionBox p₀u p₀v (pu.1 + dx, pu.2 + dy) (pv.1 + dx, pv.2 + dy) =
      (expansionBox p₀u p₀v pu pv).translate dx dy := by
  unfold expansionBox Box.translate
  split_ifs <;> ext <;> dsimp <;> ring

/-- The set of moving entities in `(S, ops)`: original modules `Fin S.n` together with canonical
undirected expansion edges `(u, v)` with `u < v` and `ops.op u v = some .expand`. -/
inductive Entity {S : Shape} (ops : OpSystem S) where
  /-- An original module `v ∈ V`. -/
  | orig (v : Fin S.n)
  /-- The widening module inserted along an expansion edge `(u, v)` with `u < v`. -/
  | exp (u v : Fin S.n) (hlt : u < v) (hexp : ops.op u v = some .expand)
  deriving DecidableEq

/-- Two distinct entities are exempt from colliding with each other iff they are the two endpoints
of a contraction edge (which intentionally merge into one module). -/
@[expose] def Entity.IsContractingPair {S : Shape} {ops : OpSystem S} :
    Entity ops → Entity ops → Prop
  | .orig u, .orig v => ops.op u v = some .contract
  | _, _ => False

/-- Two original modules form a contracting pair iff their connecting edge contracts. -/
@[simp] theorem Entity.isContractingPair_orig_orig {S : Shape} {ops : OpSystem S} (u v : Fin S.n) :
    (Entity.orig u : Entity ops).IsContractingPair (.orig v) ↔ ops.op u v = some .contract :=
  Iff.rfl
/-- An original module and an expansion entity never form a contracting pair. -/
@[simp] theorem Entity.isContractingPair_orig_exp {S : Shape} {ops : OpSystem S}
    (u a b : Fin S.n) (hlt : a < b) (hexp : ops.op a b = some .expand) :
    ¬ (Entity.orig u : Entity ops).IsContractingPair (.exp a b hlt hexp) := id
/-- An expansion entity and an original module never form a contracting pair. -/
@[simp] theorem Entity.isContractingPair_exp_orig {S : Shape} {ops : OpSystem S}
    (a b v : Fin S.n) (hlt : a < b) (hexp : ops.op a b = some .expand) :
    ¬ (Entity.exp a b hlt hexp : Entity ops).IsContractingPair (.orig v) := id
/-- Two expansion entities never form a contracting pair. -/
@[simp] theorem Entity.isContractingPair_exp_exp {S : Shape} {ops : OpSystem S}
    (a b c d : Fin S.n) (h1 : a < b) (he1 : ops.op a b = some .expand)
    (h2 : c < d) (he2 : ops.op c d = some .expand) :
    ¬ (Entity.exp a b h1 he1 : Entity ops).IsContractingPair (.exp c d h2 he2) := id

/-- The box occupied by an entity at time `t` relative to anchor `u₀` (using full unit squares for
original nodes and widening boxes for expansion edges). -/
noncomputable def entityBox {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) (u₀ : Fin S.n) : Entity ops → Box
  | .orig v => Box.unitSquare (nodePosAt ops t₀ t u₀ v)
  | .exp u v _ _ =>
      expansionBox (S.pos u) (S.pos v) (nodePosAt ops t₀ t u₀ u) (nodePosAt ops t₀ t u₀ v)

/-- The box of an original module `v` is the unit square at `nodePosAt`. -/
@[simp] theorem entityBox_orig {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) (u₀ v : Fin S.n) :
    entityBox ops t₀ t u₀ (.orig v) = Box.unitSquare (nodePosAt ops t₀ t u₀ v) := by rfl

/-- The box of an expansion entity on `(u, v)` is its `expansionBox`. -/
@[simp] theorem entityBox_exp {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) (u₀ u v : Fin S.n)
    (hlt : u < v) (hexp : ops.op u v = some .expand) :
    entityBox ops t₀ t u₀ (.exp u v hlt hexp) =
      expansionBox (S.pos u) (S.pos v) (nodePosAt ops t₀ t u₀ u) (nodePosAt ops t₀ t u₀ v) := by
  rfl

/-- A node collision occurs at time `t` relative to anchor `u₀` iff two distinct non-contracting
entities have overlapping open boxes. -/
@[expose] def HasNodeCollisionAtAnchor {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) (u₀ : Fin S.n) : Prop :=
  ∃ e₁ e₂ : Entity ops, e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ ∧
    (entityBox ops t₀ t u₀ e₁).Overlaps (entityBox ops t₀ t u₀ e₂)

/-- Node collision is independent of the choice of anchor whenever no cycle collision occurs at
time `t`. -/
theorem hasNodeCollisionAtAnchor_indep {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t) (u₀ u₁ : Fin S.n) :
    HasNodeCollisionAtAnchor ops t₀ t u₀ ↔ HasNodeCollisionAtAnchor ops t₀ t u₁ := by
  let dx := -(walkDisp ops t₀ t (S.connected u₀ u₁).some).1
  let dy := -(walkDisp ops t₀ t (S.connected u₀ u₁).some).2
  have htr : ∀ e : Entity ops,
      entityBox ops t₀ t u₁ e = (entityBox ops t₀ t u₀ e).translate dx dy := by
    intro e
    cases e with
    | orig v =>
      simp only [entityBox, nodePosAt_change_anchor ops t₀ t hnc u₀ u₁ v, Box.unitSquare,
        Box.translate, dx, dy]
      ext <;> dsimp <;> ring
    | exp u v hlt hexp =>
      simp only [entityBox, nodePosAt_change_anchor ops t₀ t hnc u₀ u₁ u,
        nodePosAt_change_anchor ops t₀ t hnc u₀ u₁ v]
      have h1 : ((nodePosAt ops t₀ t u₀ u).1 - (walkDisp ops t₀ t (S.connected u₀ u₁).some).1,
                 (nodePosAt ops t₀ t u₀ u).2 - (walkDisp ops t₀ t (S.connected u₀ u₁).some).2) =
                ((nodePosAt ops t₀ t u₀ u).1 + dx, (nodePosAt ops t₀ t u₀ u).2 + dy) := by
        ext <;> dsimp [dx, dy] <;> ring
      have h2 : ((nodePosAt ops t₀ t u₀ v).1 - (walkDisp ops t₀ t (S.connected u₀ u₁).some).1,
                 (nodePosAt ops t₀ t u₀ v).2 - (walkDisp ops t₀ t (S.connected u₀ u₁).some).2) =
                ((nodePosAt ops t₀ t u₀ v).1 + dx, (nodePosAt ops t₀ t u₀ v).2 + dy) := by
        ext <;> dsimp [dx, dy] <;> ring
      rw [h1, h2, expansionBox_translate]
  unfold HasNodeCollisionAtAnchor
  constructor <;> rintro ⟨e₁, e₂, hne, hncp, hov⟩ <;> refine ⟨e₁, e₂, hne, hncp, ?_⟩
  · rw [htr e₁, htr e₂, Box.overlaps_translate_iff]; exact hov
  · rw [htr e₁, htr e₂, Box.overlaps_translate_iff] at hov; exact hov

/-- The canonical node-collision predicate at time `t` (using `S.anchor`, proved anchor-independent
above). -/
@[expose] def HasNodeCollisionAt {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) : Prop :=
  HasNodeCollisionAtAnchor ops t₀ t S.anchor

/-- Union identity for a contracting pair `(u, v)`: for any third open box `w`, `w` overlaps the
union of `u` and the shrinking child box `v_shrink` iff `w` overlaps `u` or the full unit square
`v_full`. This justifies using full unit squares for all original nodes while exempting
`IsContractingPair`. -/
theorem union_contracting_overlaps_iff (x_u y_u α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (w : Box) :
    ((Box.unitSquare (x_u, y_u)).Overlaps w ∨
        (Box.mk (x_u + 1) (x_u + 2 - α) y_u (y_u + 1)).Overlaps w) ↔
      ((Box.unitSquare (x_u, y_u)).Overlaps w ∨
        (Box.unitSquare (x_u + 1 - α, y_u)).Overlaps w) := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      unfold Box.Overlaps at h ⊢
      unfold Box.unitSquare
      refine ⟨by linarith, h.2.1, by linarith, h.2.2.2.1, by linarith [h.2.2.2.2.1],
        by linarith [h.2.2.2.2.2.1], h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hx : w.xMin < x_u + 1
      · left
        unfold Box.Overlaps Box.unitSquare at h ⊢
        refine ⟨by linarith, h.2.1, by linarith, h.2.2.2.1, by linarith [h.2.2.2.2.1],
          hx, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
      · right
        push Not at hx
        unfold Box.Overlaps at h ⊢
        unfold Box.unitSquare at h
        refine ⟨by linarith [h.2.2.2.2.2.1], h.2.1, by linarith, h.2.2.2.1,
          by linarith [h.2.1], by linarith [h.2.2.2.2.2.1],
          h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- A collision (cycle or node collision) occurs at time `t` under schedule `t₀`. -/
@[expose] def HasCollisionAt {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ) : Prop :=
  HasCycleCollisionAt ops t₀ t ∨ HasNodeCollisionAt ops t₀ t

/-- A schedule `t₀` causes a collision iff a collision occurs at some time `t ∈ ℝ`. -/
@[expose] def HasCollision {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) : Prop :=
  ∃ t : ℝ, HasCollisionAt ops t₀ t

/-! ### The four decision problems (`arXiv:2305.01015`, Section 2) -/

/-- **Colliding Schedule** (continuous time): there exists a continuous schedule `t₀ : Fin k → ℝ`
that causes a collision. -/
@[expose] def HasCollidingSchedule {S : Shape} (ops : OpSystem S) : Prop :=
  ∃ t₀ : ContinuousSchedule ops.numCouplings, HasCollision ops t₀

/-- **Discrete Colliding Schedule**: there exists a discrete schedule (unique integer starting
times) that causes a collision. -/
@[expose] def HasDiscreteCollidingSchedule {S : Shape} (ops : OpSystem S) : Prop :=
  ∃ d : DiscreteSchedule ops.numCouplings, HasCollision ops d.toContinuous

/-- **Collision-free Schedule** (continuous time): there exists a continuous schedule
`t₀ : Fin k → ℝ` that causes no collision at any time `t ∈ ℝ`. -/
@[expose] def HasCollisionFreeSchedule {S : Shape} (ops : OpSystem S) : Prop :=
  ∃ t₀ : ContinuousSchedule ops.numCouplings, ¬ HasCollision ops t₀

/-- **Discrete Collision-free Schedule**: there exists a discrete schedule (unique integer starting
times) that causes no collision at any time `t ∈ ℝ`. -/
@[expose] def HasDiscreteCollisionFreeSchedule {S : Shape} (ops : OpSystem S) : Prop :=
  ∃ d : DiscreteSchedule ops.numCouplings, ¬ HasCollision ops d.toContinuous

/-- Any discrete colliding schedule is also a continuous colliding schedule. -/
theorem HasDiscreteCollidingSchedule.toContinuous {S : Shape} {ops : OpSystem S}
    (h : HasDiscreteCollidingSchedule ops) : HasCollidingSchedule ops :=
  let ⟨d, hd⟩ := h
  ⟨d.toContinuous, hd⟩

/-- Any discrete collision-free schedule is also a continuous collision-free schedule. -/
theorem HasDiscreteCollisionFreeSchedule.toContinuous {S : Shape} {ops : OpSystem S}
    (h : HasDiscreteCollisionFreeSchedule ops) : HasCollisionFreeSchedule ops :=
  let ⟨d, hd⟩ := h
  ⟨d.toContinuous, hd⟩

/-! ### Unit-cost step-counted computation container -/

/-- A value of type `α` paired with the exact count of elementary unit-cost RAM steps executed to
compute it. -/
@[ext]
structure Timed (α : Type*) where
  /-- Computed result. -/
  val : α
  /-- Number of elementary unit-cost steps charged. -/
  steps : ℕ

namespace Timed

/-- Return a value at zero additional step cost. -/
@[expose] def pure {α : Type*} (a : α) : Timed α := ⟨a, 0⟩

/-- Return a value charging `k` elementary steps. -/
@[expose] def tick {α : Type*} (k : ℕ) (a : α) : Timed α := ⟨a, k⟩

/-- Sequence two step-counted computations, summing their step counts. -/
@[expose] def bind {α β : Type*} (x : Timed α) (f : α → Timed β) : Timed β :=
  ⟨(f x.val).val, x.steps + (f x.val).steps⟩

/-- Map a zero-cost projection over a timed result. -/
@[expose] def map {α β : Type*} (f : α → β) (x : Timed α) : Timed β :=
  ⟨f x.val, x.steps⟩

/-- Charge `k` additional steps to a timed computation. -/
@[expose] def charge {α : Type*} (k : ℕ) (x : Timed α) : Timed α :=
  ⟨x.val, x.steps + k⟩

@[simp] theorem val_pure {α : Type*} (a : α) : (pure a).val = a := rfl
@[simp] theorem steps_pure {α : Type*} (a : α) : (pure a).steps = 0 := rfl
@[simp] theorem val_tick {α : Type*} (k : ℕ) (a : α) : (tick k a).val = a := rfl
@[simp] theorem steps_tick {α : Type*} (k : ℕ) (a : α) : (tick k a).steps = k := rfl
@[simp] theorem val_bind {α β : Type*} (x : Timed α) (f : α → Timed β) :
    (bind x f).val = (f x.val).val := rfl
@[simp] theorem steps_bind {α β : Type*} (x : Timed α) (f : α → Timed β) :
    (bind x f).steps = x.steps + (f x.val).steps := rfl
@[simp] theorem val_map {α β : Type*} (f : α → β) (x : Timed α) : (map f x).val = f x.val := rfl
@[simp] theorem steps_map {α β : Type*} (f : α → β) (x : Timed α) : (map f x).steps = x.steps := rfl
@[simp] theorem val_charge {α : Type*} (k : ℕ) (x : Timed α) : (charge k x).val = x.val := rfl
@[simp] theorem steps_charge {α : Type*} (k : ℕ) (x : Timed α) :
    (charge k x).steps = x.steps + k := rfl

end Timed

/-! ### Non-vacuity witness on a concrete 3-module tree shape -/

private abbrev witnessPos : Fin 3 → GridPos := ![((0 : ℤ), (0 : ℤ)), (1, 0), (1, 1)]

private abbrev witnessAdj : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u => by fin_cases u <;> simp⟩

private theorem witnessAdj_connected : witnessAdj.Connected := by
  refine ⟨fun u v => ?_⟩
  have h01 : witnessAdj.Adj 0 1 := by simp
  have h12 : witnessAdj.Adj 1 2 := by simp
  fin_cases u <;> fin_cases v
  · exact ⟨.nil⟩
  · exact ⟨.cons h01 .nil⟩
  · exact ⟨.cons h01 (.cons h12 .nil)⟩
  · exact ⟨.cons h01.symm .nil⟩
  · exact ⟨.nil⟩
  · exact ⟨.cons h12 .nil⟩
  · exact ⟨.cons h12.symm (.cons h01.symm .nil)⟩
  · exact ⟨.cons h12.symm .nil⟩
  · exact ⟨.nil⟩

private abbrev witnessShape : Shape where
  n := 3
  pos := witnessPos
  pos_injective := by
    intro a b h; fin_cases a <;> fin_cases b <;> simp [witnessPos] at h ⊢
  adj := witnessAdj
  adj_grid := by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [witnessPos, GridAdj] at h ⊢
  connected := witnessAdj_connected

private theorem witnessShape_isTree : witnessShape.IsTree := by
  refine ⟨witnessAdj_connected, fun u p hp => ?_⟩
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnd := hp.support_nodup
  cases p with
  | nil => simp at hlen
  | @cons _ v _ huv rest =>
    cases rest with
    | nil => simp at hlen
    | @cons _ w _ hvw rest2 =>
      cases rest2 with
      | nil => simp at hlen
      | @cons _ z _ hwz rest3 =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
          List.mem_cons] at hnd
        have hvne := hvw.ne; have hwne := hwz.ne; have huvne := huv.ne
        have hvz : v ≠ z := fun h => hnd.1 (Or.inr (h ▸ SimpleGraph.Walk.start_mem_support rest3))
        have huw : u ≠ w := fun h => hnd.2.1 (h ▸ SimpleGraph.Walk.end_mem_support rest3)
        fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases z <;>
          simp at huv hvw hwz huvne hvne hwne hvz huw

private abbrev witnessOps : OpSystem witnessShape where
  numCouplings := 1
  op u v := if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then some .expand else none
  coupling u v := if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then some 0 else none
  op_symm := by intro u v; fin_cases u <;> fin_cases v <;> rfl
  coupling_symm := by intro u v; fin_cases u <;> fin_cases v <;> rfl
  op_adj := by intro u v h; fin_cases u <;> fin_cases v <;> simp at h ⊢
  coupling_isSome_iff := by intro u v; fin_cases u <;> fin_cases v <;> simp
  node_disjoint := by
    intro u v w hv hw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> simp at hv hw ⊢

/-- A concrete 3-module L-shaped tree `(0,0) - (1,0) - (1,1)` with one expansion on `(0,0)-(1,0)`,
inhabiting `Shape`, `Shape.IsTree`, `OpSystem`, `OpSystem.AllHorizontal`, and
`OpSystem.AllExpansions` non-degenerately (`n = 3`). -/
theorem nonvacuity_model_witness :
    ∃ (S : Shape) (ops : OpSystem S),
      S.n = 3 ∧ S.IsTree ∧ ops.numCouplings = 1 ∧ ops.AllHorizontal ∧ ops.AllExpansions ∧
        HasDiscreteCollisionFreeSchedule ops ∧ ¬ HasCollidingSchedule ops := by
  have hnocoll : ∀ t₀ : ContinuousSchedule 1, ¬ HasCollision witnessOps t₀ := by
    intro t₀ ⟨t, hcol⟩
    rcases hcol with hcyc | hnode
    · exact not_hasCycleCollisionAt_tree witnessShape_isTree witnessOps t₀ t hcyc
    · have hnc := not_hasCycleCollisionAt_tree witnessShape_isTree witnessOps t₀ t
      set α : ℝ := progress (t₀ 0) t
      have hα0 : 0 ≤ α := progress_nonneg _ _
      have hα1 : α ≤ 1 := progress_le_one _ _
      have hp0 : nodePosAt witnessOps t₀ t witnessShape.anchor (0 : Fin 3) = (0, 0) := by
        rw [show witnessShape.anchor = (0 : Fin 3) from rfl,
          nodePosAt_eq_of_walk witnessOps t₀ t hnc 0 0 .nil]
        simp [witnessPos, walkDisp, OpSystem.walkCouplingDelta]
      have hp1 : nodePosAt witnessOps t₀ t witnessShape.anchor (1 : Fin 3) = (1 + α, 0) := by
        rw [show witnessShape.anchor = (0 : Fin 3) from rfl,
          nodePosAt_eq_of_walk witnessOps t₀ t hnc 0 1 (.cons (by simp : witnessAdj.Adj 0 1) .nil)]
        simp [witnessPos, walkDisp, OpSystem.walkCouplingDelta,
          OpSystem.couplingEdgeDelta, OpSystem.edgeDelta, α]
      have hp2 : nodePosAt witnessOps t₀ t witnessShape.anchor (2 : Fin 3) = (1 + α, 1) := by
        rw [show witnessShape.anchor = (0 : Fin 3) from rfl,
          nodePosAt_eq_of_walk witnessOps t₀ t hnc 0 2
            (.cons (by simp : witnessAdj.Adj 0 1) (.cons (by simp : witnessAdj.Adj 1 2) .nil))]
        simp [witnessPos, walkDisp, OpSystem.walkCouplingDelta,
          OpSystem.couplingEdgeDelta, OpSystem.edgeDelta, α]
      rcases hnode with ⟨e₁, e₂, hne, _, hov⟩
      have hbox : ∀ e : Entity witnessOps,
          (e = .orig 0 ∧ entityBox witnessOps t₀ t witnessShape.anchor e = ⟨0, 1, 0, 1⟩) ∨
          (e = .orig 1 ∧
            entityBox witnessOps t₀ t witnessShape.anchor e = ⟨1 + α, 2 + α, 0, 1⟩) ∨
          (e = .orig 2 ∧
            entityBox witnessOps t₀ t witnessShape.anchor e = ⟨1 + α, 2 + α, 1, 2⟩) ∨
          (entityBox witnessOps t₀ t witnessShape.anchor e = ⟨1, 1 + α, 0, 1⟩ ∧
            ∃ hlt hexp, e = .exp 0 1 hlt hexp) := by
        intro e
        cases e with
        | orig v =>
          fin_cases v
          · left; exact ⟨rfl, by simp [entityBox, hp0, Box.unitSquare]⟩
          · right; left; refine ⟨rfl, ?_⟩
            change Box.unitSquare (nodePosAt witnessOps t₀ t witnessShape.anchor 1) = _
            rw [hp1]; ext <;> simp; ring
          · right; right; left; refine ⟨rfl, ?_⟩
            change Box.unitSquare (nodePosAt witnessOps t₀ t witnessShape.anchor 2) = _
            rw [hp2]; ext <;> simp <;> ring
        | exp u v hlt hexp =>
          have huv : u = 0 ∧ v = 1 := by
            fin_cases u <;> fin_cases v <;> simp at hexp hlt ⊢
          rcases huv with ⟨rfl, rfl⟩
          right; right; right
          exact ⟨by simp [entityBox, hp0, hp1, expansionBox, witnessPos], hlt, hexp, rfl⟩
      rcases hbox e₁ with ⟨rfl, hb₁⟩ | ⟨rfl, hb₁⟩ | ⟨rfl, hb₁⟩ | ⟨hb₁, _, _, rfl⟩ <;>
        rcases hbox e₂ with ⟨rfl, hb₂⟩ | ⟨rfl, hb₂⟩ | ⟨rfl, hb₂⟩ | ⟨hb₂, _, _, rfl⟩ <;>
        try exact hne rfl
      all_goals
        rw [hb₁, hb₂] at hov
        unfold Box.Overlaps at hov
        linarith [hov.1, hov.2.1, hov.2.2.1, hov.2.2.2.1,
          hov.2.2.2.2.1, hov.2.2.2.2.2.1, hov.2.2.2.2.2.2.1, hov.2.2.2.2.2.2.2]
  refine ⟨witnessShape, witnessOps, rfl, witnessShape_isTree, rfl, ?_, ?_, ?_, ?_⟩
  · intro u v h; fin_cases u <;> fin_cases v <;> simp [witnessPos] at h ⊢
  · intro u v k h; dsimp only at h; split_ifs at h; exact (Option.some.inj h).symm
  · exact ⟨⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩, hnocoll _⟩
  · rintro ⟨t₀, ht₀⟩; exact hnocoll t₀ ht₀

end Papers.arxiv_2305_01015
