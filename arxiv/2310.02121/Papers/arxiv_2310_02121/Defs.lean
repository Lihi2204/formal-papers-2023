module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Crnković, Stefan Ivić, Mila Zovko,
   "Fast algorithm for centralized multi-agent maze exploration", arXiv:2310.02121 (v2),
   https://arxiv.org/abs/2310.02121, DOI: https://doi.org/10.3390/math14193613. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Maze Domain, Coverage Field, and Neumann HEDAC Discretization

This module formalizes the discrete maze domain, cumulative multi-agent coverage and source fields,
second-order central-difference Neumann boundary weights across maze walls, the discrete Heat
Equation-Driven Area Coverage (HEDAC) linear system, and the point Jacobi iteration operator from
Sections 2 and 3 of Bojan Crnković, Stefan Ivić, and Mila Zovko, *Fast algorithm for centralized
multi-agent maze exploration* (`arXiv:2310.02121v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_02121.IsGridMaze`, `Papers.arxiv_2310_02121.IsPerfectMaze`: discrete
  orthogonal maze graphs on finite node sets `V : Finset (ℤ × ℤ)` modeled as subgraphs of
  `Combinatorics.Grid.polyominoGraph V`, and acyclic connected (perfect) mazes.
- `Papers.arxiv_2310_02121.coverageCount`, `Papers.arxiv_2310_02121.IsVisitedBy`,
  `Papers.arxiv_2310_02121.hedacSourceFromCoverage`,
  `Papers.arxiv_2310_02121.hedacTrajectorySource`: discrete cumulative visit counts
  $c(x_{i,j}, t_k)$ and non-negative source field $s(x_{i,j}, t_k) = \max(0, 1 - c) \cdot S(t_k)$.
- `Papers.arxiv_2310_02121.HasOpenNeighborAt`, `Papers.arxiv_2310_02121.axisInterfaceWeight`,
  `Papers.arxiv_2310_02121.neumannWeight`, `Papers.arxiv_2310_02121.neumannDegree`:
  second-order central-difference Neumann interface weights $a_{i,j}(l) \in \{0, 1, 2\}$ and total
  stencil weight $\sum_{l \in L} a_{i,j}(l) \in \{0, 2, 4\}$ (with
  $2 \le \sum_{l \in L} a_{i,j}(l) \le 4$ on non-isolated maze nodes).
- `Papers.arxiv_2310_02121.hedacMatrix`, `Papers.arxiv_2310_02121.hedacJacobiStep`: the
  discrete modified Helmholtz / stationary heat matrix $A$ and its finite-difference
  specializations, together with the point Jacobi iteration operator.

## Source correspondence

- `arXiv:2310.02121v2`, Section 2 and Section 3.1–3.2 (Figures 1 and 2):
  - Maze grid domain and perfect mazes: `IsGridMaze`, `IsPerfectMaze`.
  - Cumulative coverage and discrete source field: `coverageCount`,
    `IsVisitedBy`, `hedacSourceFromCoverage`, `hedacTrajectorySource`.
  - Interface weights and stencil degree bounds $0 \le \sum_{l \in L} a_{i,j}(l) \le 4$ and
    $2 \le \sum_{l \in L} a_{i,j}(l) \le 4$: `neumannWeight`, `neumannDegree`,
    `neumannWeight_mem_zero_one_two`, `neumannDegree_le_four`,
    `two_le_neumannDegree_of_exists_adj`.
  - Equation (4): `hedacMatrix_mulVec_four_neighbors`.
  - Equation (5): `ghost_neumann_top_stencil_eq`, `hedacMatrix_mulVec_top_wall`.
  - Equation (6) (Figure 2b; see `README.md` for right-hand-side subscript note):
    `hedacMatrix_mulVec_three_walls`.
  - Equation (7): `hedacMatrix`, `hedacMatrix_mulVec_eq_generalStencil`.
  - Equation (8): `hedacJacobiStep`, `hedacJacobiStep_apply_gridNeighbors`.
-/

public section

namespace Papers.arxiv_2310_02121

open Combinatorics.Grid
open scoped Matrix

section MazeDomain

/-- A discrete orthogonal maze on a finite lattice domain `V : Finset (ℤ × ℤ)` is a simple graph
on `V` whose passable edges are orthogonal unit-step grid adjacencies (no diagonal or long-range
edges), i.e. a subgraph of `Combinatorics.Grid.polyominoGraph V`. -/
def IsGridMaze {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) : Prop :=
  G ≤ polyominoGraph V

/-- Definitional unfolding of `IsGridMaze`. -/
theorem isGridMaze_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) :
    IsGridMaze G ↔ G ≤ polyominoGraph V := by rfl

/-- Adjacency characterization of `IsGridMaze` via `Combinatorics.Grid.gridGraphZ2`. -/
theorem isGridMaze_iff {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} :
    IsGridMaze G ↔ ∀ ⦃u w : V⦄, G.Adj u w → gridGraphZ2.Adj u.1 w.1 := by
  simp [IsGridMaze, SimpleGraph.le_iff_adj, polyominoGraph_adj]

/-- Every passable edge of a grid maze is a unit-step adjacency in `gridGraphZ2`. -/
theorem IsGridMaze.adj_gridGraphZ2 {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {u w : V} (hadj : G.Adj u w) : gridGraphZ2.Adj u.1 w.1 :=
  isGridMaze_iff.mp hG hadj

/-- Every neighbor in a grid maze lies in the 4-element cardinal neighborhood `gridNeighbors`. -/
theorem IsGridMaze.mem_gridNeighbors {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {u w : V} (hadj : G.Adj u w) : w.1 ∈ gridNeighbors u.1 :=
  (Combinatorics.Grid.mem_gridNeighbors).mpr (hG.adj_gridGraphZ2 hadj)

/-- The induced obstacle-free grid graph `polyominoGraph V` is itself a grid maze. -/
theorem isGridMaze_polyominoGraph (V : Finset (ℤ × ℤ)) : IsGridMaze (polyominoGraph V) :=
  le_rfl

/-- A perfect maze on `V : Finset (ℤ × ℤ)` is an orthogonal grid maze in which every pair of nodes
is connected by a unique simple path (`G.IsTree`). -/
def IsPerfectMaze {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) : Prop :=
  IsGridMaze G ∧ G.IsTree

/-- Definitional unfolding of `IsPerfectMaze`. -/
theorem isPerfectMaze_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) :
    IsPerfectMaze G ↔ IsGridMaze G ∧ G.IsTree := by rfl

/-- Characterization of `IsPerfectMaze` as a tree subgraph of `polyominoGraph V`. -/
theorem isPerfectMaze_iff {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} :
    IsPerfectMaze G ↔ IsGridMaze G ∧ G.IsTree := by rfl

/-- Every perfect maze is a grid maze. -/
theorem IsPerfectMaze.isGridMaze {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsPerfectMaze G) : IsGridMaze G :=
  hG.1

/-- Every perfect maze is connected and acyclic. -/
theorem IsPerfectMaze.isTree {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsPerfectMaze G) : G.IsTree :=
  hG.2

end MazeDomain

section CoverageAndSource

/-- Cumulative discrete coverage count $c(x, t_k)$ at grid coordinate `x` up to discrete time step
`k`: each agent `p : Fin N` visiting `x` at step `m ∈ {0, …, k}` contributes `1` to the sum. -/
def coverageCount {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (x : ℤ × ℤ) (k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (k + 1), ((Finset.univ : Finset (Fin N)).filter fun p ↦ z p m = x).card

/-- Definitional formula for `coverageCount`. -/
theorem coverageCount_def {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (x : ℤ × ℤ) (k : ℕ) :
    coverageCount z x k =
      ∑ m ∈ Finset.range (k + 1),
        ((Finset.univ : Finset (Fin N)).filter fun p ↦ z p m = x).card := by rfl

/-- At initial time step `0`, `coverageCount` counts agents starting at `x`. -/
@[simp]
theorem coverageCount_zero {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (x : ℤ × ℤ) :
    coverageCount z x 0 = ((Finset.univ : Finset (Fin N)).filter fun p ↦ z p 0 = x).card := by
  simp [coverageCount]

/-- One-step recurrence for `coverageCount` at time step `k + 1`. -/
@[simp]
theorem coverageCount_succ {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (x : ℤ × ℤ) (k : ℕ) :
    coverageCount z x (k + 1) =
      coverageCount z x k +
        ((Finset.univ : Finset (Fin N)).filter fun p ↦ z p (k + 1) = x).card := by
  simp [coverageCount, Finset.sum_range_succ]

/-- Cumulative coverage is monotone non-decreasing with respect to the discrete time step. -/
theorem coverageCount_mono {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (x : ℤ × ℤ) :
    Monotone (coverageCount z x) := by
  intro i j hij
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hij 1))

/-- Predicate recording that lattice location `x` was visited by at least one agent at or before
discrete time step `k`. -/
def IsVisitedBy {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (x : ℤ × ℤ) (k : ℕ) : Prop :=
  ∃ m ≤ k, ∃ p : Fin N, z p m = x

/-- Definitional unfolding of `IsVisitedBy`. -/
theorem isVisitedBy_def {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (x : ℤ × ℤ) (k : ℕ) :
    IsVisitedBy z x k ↔ ∃ m ≤ k, ∃ p : Fin N, z p m = x := by rfl

/-- Characterization of `IsVisitedBy` via an agent trajectory hit at step `m ≤ k`. -/
@[simp]
theorem isVisitedBy_iff {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ} {x : ℤ × ℤ} {k : ℕ} :
    IsVisitedBy z x k ↔ ∃ m ≤ k, ∃ p : Fin N, z p m = x := by rfl

/-- Cumulative coverage is strictly positive if and only if `x` has been visited up to step `k`. -/
@[simp]
theorem coverageCount_pos_iff {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ} {x : ℤ × ℤ} {k : ℕ} :
    0 < coverageCount z x k ↔ IsVisitedBy z x k := by
  rw [coverageCount_def, Finset.sum_pos_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff, Finset.card_pos, Finset.Nonempty,
    Finset.mem_filter, Finset.mem_univ, true_and, isVisitedBy_iff]

/-- Cumulative coverage is zero if and only if `x` has not been visited up to step `k`. -/
@[simp]
theorem coverageCount_eq_zero_iff {N : ℕ} {z : Fin N → ℕ → ℤ × ℤ} {x : ℤ × ℤ} {k : ℕ} :
    coverageCount z x k = 0 ↔ ¬ IsVisitedBy z x k := by
  rw [← not_iff_not]
  push Not
  simpa [Nat.pos_iff_ne_zero] using (coverageCount_pos_iff (z := z) (x := x) (k := k))

/-- Discrete HEDAC source field $s(x) = \max(0, 1 - c(x)) \cdot S$ associated with an integer
visit-count function `c : ℤ × ℤ → ℕ` and scaling factor `S : ℝ`. -/
def hedacSourceFromCoverage (c : ℤ × ℤ → ℕ) (S : ℝ) (x : ℤ × ℤ) : ℝ :=
  max 0 (1 - (c x : ℝ)) * S

/-- Definitional formula for `hedacSourceFromCoverage`. -/
theorem hedacSourceFromCoverage_def (c : ℤ × ℤ → ℕ) (S : ℝ) :
    hedacSourceFromCoverage c S = fun x ↦ max 0 (1 - (c x : ℝ)) * S := by rfl

/-- Pointwise evaluation of `hedacSourceFromCoverage`. -/
@[simp]
theorem hedacSourceFromCoverage_apply (c : ℤ × ℤ → ℕ) (S : ℝ) (x : ℤ × ℤ) :
    hedacSourceFromCoverage c S x = max 0 (1 - (c x : ℝ)) * S := by rfl

/-- At any unvisited node (`c x = 0`), the discrete source equals the scaling factor `S`. -/
theorem hedacSourceFromCoverage_of_eq_zero {c : ℤ × ℤ → ℕ} {S : ℝ} {x : ℤ × ℤ}
    (hx : c x = 0) : hedacSourceFromCoverage c S x = S := by
  simp [hedacSourceFromCoverage, hx]

/-- At any visited node (`1 ≤ c x`), the discrete source vanishes identically. -/
theorem hedacSourceFromCoverage_of_pos {c : ℤ × ℤ → ℕ} {S : ℝ} {x : ℤ × ℤ}
    (hx : 0 < c x) : hedacSourceFromCoverage c S x = 0 := by
  have hle : (1 : ℝ) ≤ (c x : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hx
  have hsub : 1 - (c x : ℝ) ≤ 0 := sub_nonpos.mpr hle
  simp [hedacSourceFromCoverage, max_eq_left hsub]

/-- Binary indicator form of `hedacSourceFromCoverage` for integer visit counts. -/
theorem hedacSourceFromCoverage_eq_ite (c : ℤ × ℤ → ℕ) (S : ℝ) (x : ℤ × ℤ) :
    hedacSourceFromCoverage c S x = if c x = 0 then S else 0 := by
  by_cases hx : c x = 0
  · rw [hedacSourceFromCoverage_of_eq_zero hx]; simp [hx]
  · rw [hedacSourceFromCoverage_of_pos (Nat.pos_of_ne_zero hx)]; simp [hx]

/-- For non-negative scaling `0 ≤ S`, the discrete HEDAC source field is everywhere non-negative. -/
theorem hedacSourceFromCoverage_nonneg {c : ℤ × ℤ → ℕ} {S : ℝ} (hS : 0 ≤ S) (x : ℤ × ℤ) :
    0 ≤ hedacSourceFromCoverage c S x :=
  mul_nonneg (le_max_left 0 _) hS

/-- For positive scaling `0 < S`, the discrete source vanishes at `x` if and only if `x` has been
visited (`0 < c x`). -/
theorem hedacSourceFromCoverage_eq_zero_iff {c : ℤ × ℤ → ℕ} {S : ℝ} (hS : 0 < S)
    {x : ℤ × ℤ} : hedacSourceFromCoverage c S x = 0 ↔ 0 < c x := by
  rw [hedacSourceFromCoverage_eq_ite]
  by_cases hx : c x = 0
  · simp [hx, hS.ne']
  · simp [hx, Nat.pos_of_ne_zero hx]

/-- For positive scaling `0 < S`, the discrete source is strictly positive at `x` if and only if
`x` is unvisited (`c x = 0`). -/
theorem hedacSourceFromCoverage_pos_iff {c : ℤ × ℤ → ℕ} {S : ℝ} (hS : 0 < S)
    {x : ℤ × ℤ} : 0 < hedacSourceFromCoverage c S x ↔ c x = 0 := by
  rw [hedacSourceFromCoverage_eq_ite]
  by_cases hx : c x = 0
  · simp [hx, hS]
  · simp [hx]

/-- Time-indexed discrete HEDAC source field $s(x_{i,j}, t_k) = \max(0, 1 - c(x_{i,j}, t_k))
\cdot S(t_k)$ induced by agent trajectories `z` and scaling sequence `S`. -/
def hedacTrajectorySource {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ)
    (S : ℕ → ℝ) (x : ℤ × ℤ) (k : ℕ) : ℝ :=
  hedacSourceFromCoverage (fun y ↦ coverageCount z y k) (S k) x

/-- Definitional formula for `hedacTrajectorySource`. -/
theorem hedacTrajectorySource_def {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (S : ℕ → ℝ)
    (x : ℤ × ℤ) (k : ℕ) :
    hedacTrajectorySource z S x k =
      hedacSourceFromCoverage (fun y ↦ coverageCount z y k) (S k) x := by rfl

/-- Pointwise evaluation of `hedacTrajectorySource`. -/
@[simp]
theorem hedacTrajectorySource_apply {N : ℕ} (z : Fin N → ℕ → ℤ × ℤ) (S : ℕ → ℝ)
    (x : ℤ × ℤ) (k : ℕ) :
    hedacTrajectorySource z S x k = max 0 (1 - (coverageCount z x k : ℝ)) * S k := by rfl

end CoverageAndSource

section NeumannWeightsAndStencil

/-- Predicate asserting that lattice coordinate `p : ℤ × ℤ` lies in `V` and is connected to maze
node `v : V` by a passable (non-walled) edge of `G`. -/
def HasOpenNeighborAt {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) (p : ℤ × ℤ) : Prop :=
  ∃ w : V, w.1 = p ∧ G.Adj v w

/-- Definitional unfolding of `HasOpenNeighborAt`. -/
theorem hasOpenNeighborAt_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) (p : ℤ × ℤ) :
    HasOpenNeighborAt G v p ↔ ∃ w : V, w.1 = p ∧ G.Adj v w := by rfl

/-- For `w : V`, `HasOpenNeighborAt G v w.1` reduces directly to graph adjacency `G.Adj v w`. -/
@[simp]
theorem hasOpenNeighborAt_coe {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v w : V) :
    HasOpenNeighborAt G v w.1 ↔ G.Adj v w := by
  constructor
  · rintro ⟨u, hu, hadj⟩
    have huw : u = w := Subtype.ext hu
    exact huw ▸ hadj
  · exact fun hadj ↦ ⟨w, rfl, hadj⟩

/-- Any open neighbor coordinate of `v` belongs to the underlying lattice domain `V`. -/
theorem HasOpenNeighborAt.mem {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} {v : V} {p : ℤ × ℤ}
    (h : HasOpenNeighborAt G v p) : p ∈ V := by
  rcases h with ⟨w, rfl, _⟩
  exact w.2

/-- In a grid maze, any open neighbor coordinate of `v` belongs to `gridNeighbors v.1`. -/
theorem HasOpenNeighborAt.mem_gridNeighbors {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {v : V} {p : ℤ × ℤ} (h : HasOpenNeighborAt G v p) :
    p ∈ gridNeighbors v.1 := by
  rcases h with ⟨w, rfl, hadj⟩
  exact hG.mem_gridNeighbors hadj

/-- One-dimensional Neumann interface weight along a single coordinate axis: `0` if the target
direction is walled, `1` if both directions along the axis are open, and `2` if the target
direction is open while the opposite direction has an insulating Neumann wall. -/
noncomputable def axisInterfaceWeight (openDir openOpp : Prop) : ℕ := by
  classical
  exact if openDir then (if openOpp then 1 else 2) else 0

/-- If a direction is walled (`¬ openDir`), its Neumann interface weight is `0`. -/
@[simp]
theorem axisInterfaceWeight_of_not {openDir : Prop} (openOpp : Prop) (h : ¬ openDir) :
    axisInterfaceWeight openDir openOpp = 0 := by
  classical
  simp [axisInterfaceWeight, h]

/-- If both directions along an axis are open, each receives Neumann interface weight `1`. -/
@[simp]
theorem axisInterfaceWeight_of_both {openDir openOpp : Prop} (h1 : openDir) (h2 : openOpp) :
    axisInterfaceWeight openDir openOpp = 1 := by
  classical
  simp [axisInterfaceWeight, h1, h2]

/-- If `openDir` holds and the opposite direction is walled, ghost-node reflection doubles the
interface weight to `2`. -/
@[simp]
theorem axisInterfaceWeight_of_not_opp {openDir openOpp : Prop} (h1 : openDir) (h2 : ¬ openOpp) :
    axisInterfaceWeight openDir openOpp = 2 := by
  classical
  simp [axisInterfaceWeight, h1, h2]

/-- Every axis interface weight lies in `{0, 1, 2}`. -/
theorem axisInterfaceWeight_mem_zero_one_two (openDir openOpp : Prop) :
    axisInterfaceWeight openDir openOpp ∈ ({0, 1, 2} : Finset ℕ) := by
  by_cases h1 : openDir <;> by_cases h2 : openOpp <;> simp [h1, h2]

/-- `axisInterfaceWeight openDir openOpp` is strictly positive if and only if `openDir` holds. -/
@[simp]
theorem axisInterfaceWeight_pos_iff (openDir openOpp : Prop) :
    0 < axisInterfaceWeight openDir openOpp ↔ openDir := by
  by_cases h1 : openDir <;> by_cases h2 : openOpp <;> simp [h1, h2]

/-- Along any coordinate axis, the two opposite interface weights sum to `2` when at least one side
is open, and to `0` when both sides are walled. -/
theorem axisInterfaceWeight_add_swap_mem (openDir openOpp : Prop) :
    (openDir ∨ openOpp → axisInterfaceWeight openDir openOpp +
      axisInterfaceWeight openOpp openDir = 2) ∧
    (¬ openDir ∧ ¬ openOpp → axisInterfaceWeight openDir openOpp +
      axisInterfaceWeight openOpp openDir = 0) := by
  by_cases h1 : openDir <;> by_cases h2 : openOpp <;> simp [h1, h2]

/-- Second-order central-difference Neumann interface weight $a_{i,j}(l) \in \{0, 1, 2\}$ for maze
node `v = (i, j)` and neighbor coordinate `l : ℤ × ℤ`. Along each coordinate axis:
- if `l` is walled (not an open neighbor of `v`), $a_{i,j}(l) = 0$;
- if both `l` and the opposite neighbor along the same axis are open, $a_{i,j}(l) = 1$;
- if `l` is open and the opposite neighbor along the same axis has an insulating Neumann wall,
  eliminating the ghost node via $(\tilde{u}_{\mathrm{wall}} - u_l) / 2 = 0$ doubles the weight to
  $a_{i,j}(l) = 2$. -/
noncomputable def neumannWeight {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V)
    (l : ℤ × ℤ) : ℕ :=
  if l = (v.1.1 + 1, v.1.2) then
    axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1 + 1, v.1.2))
      (HasOpenNeighborAt G v (v.1.1 - 1, v.1.2))
  else if l = (v.1.1 - 1, v.1.2) then
    axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1 - 1, v.1.2))
      (HasOpenNeighborAt G v (v.1.1 + 1, v.1.2))
  else if l = (v.1.1, v.1.2 + 1) then
    axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1, v.1.2 + 1))
      (HasOpenNeighborAt G v (v.1.1, v.1.2 - 1))
  else if l = (v.1.1, v.1.2 - 1) then
    axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1, v.1.2 - 1))
      (HasOpenNeighborAt G v (v.1.1, v.1.2 + 1))
  else 0

/-- Definitional formula for `neumannWeight`. -/
theorem neumannWeight_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) (l : ℤ × ℤ) :
    neumannWeight G v l =
      if l = (v.1.1 + 1, v.1.2) then
        axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1 + 1, v.1.2))
          (HasOpenNeighborAt G v (v.1.1 - 1, v.1.2))
      else if l = (v.1.1 - 1, v.1.2) then
        axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1 - 1, v.1.2))
          (HasOpenNeighborAt G v (v.1.1 + 1, v.1.2))
      else if l = (v.1.1, v.1.2 + 1) then
        axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1, v.1.2 + 1))
          (HasOpenNeighborAt G v (v.1.1, v.1.2 - 1))
      else if l = (v.1.1, v.1.2 - 1) then
        axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1, v.1.2 - 1))
          (HasOpenNeighborAt G v (v.1.1, v.1.2 + 1))
      else 0 := by rfl

/-- Evaluation of `neumannWeight` at the right neighbor `(v.1.1 + 1, v.1.2)`. -/
@[simp]
theorem neumannWeight_right {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannWeight G v (v.1.1 + 1, v.1.2) =
      axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1 + 1, v.1.2))
        (HasOpenNeighborAt G v (v.1.1 - 1, v.1.2)) := by
  simp [neumannWeight]

/-- Evaluation of `neumannWeight` at the left neighbor `(v.1.1 - 1, v.1.2)`. -/
@[simp]
theorem neumannWeight_left {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannWeight G v (v.1.1 - 1, v.1.2) =
      axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1 - 1, v.1.2))
        (HasOpenNeighborAt G v (v.1.1 + 1, v.1.2)) := by
  have h1 : (v.1.1 - 1, v.1.2) ≠ (v.1.1 + 1, v.1.2) := by
    intro h; injection h with h _; omega
  simp [neumannWeight, h1]

/-- Evaluation of `neumannWeight` at the top neighbor `(v.1.1, v.1.2 + 1)`. -/
@[simp]
theorem neumannWeight_up {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannWeight G v (v.1.1, v.1.2 + 1) =
      axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1, v.1.2 + 1))
        (HasOpenNeighborAt G v (v.1.1, v.1.2 - 1)) := by
  have h1 : (v.1.1, v.1.2 + 1) ≠ (v.1.1 + 1, v.1.2) := by
    intro h; injection h with h _; omega
  have h2 : (v.1.1, v.1.2 + 1) ≠ (v.1.1 - 1, v.1.2) := by
    intro h; injection h with h _; omega
  simp [neumannWeight, h1, h2]

/-- Evaluation of `neumannWeight` at the bottom neighbor `(v.1.1, v.1.2 - 1)`. -/
@[simp]
theorem neumannWeight_down {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannWeight G v (v.1.1, v.1.2 - 1) =
      axisInterfaceWeight (HasOpenNeighborAt G v (v.1.1, v.1.2 - 1))
        (HasOpenNeighborAt G v (v.1.1, v.1.2 + 1)) := by
  have h1 : (v.1.1, v.1.2 - 1) ≠ (v.1.1 + 1, v.1.2) := by
    intro h; injection h with h _; omega
  have h2 : (v.1.1, v.1.2 - 1) ≠ (v.1.1 - 1, v.1.2) := by
    intro h; injection h with h _; omega
  have h3 : (v.1.1, v.1.2 - 1) ≠ (v.1.1, v.1.2 + 1) := by
    intro h; injection h with _ h; omega
  simp [neumannWeight, h1, h2, h3]

/-- Outside the 4-element orthogonal neighborhood `gridNeighbors v.1`, `neumannWeight` vanishes. -/
theorem neumannWeight_eq_zero_of_notMem_gridNeighbors {V : Finset (ℤ × ℤ)} (G : SimpleGraph V)
    (v : V) {l : ℤ × ℤ} (hl : l ∉ gridNeighbors v.1) : neumannWeight G v l = 0 := by
  rw [mem_gridNeighbors_iff] at hl
  push Not at hl
  rcases hl with ⟨h1, h2, h3, h4⟩
  simp [neumannWeight, h1, h2, h3, h4]

/-- Every interface weight takes values in $\{0, 1, 2\}$. -/
theorem neumannWeight_mem_zero_one_two {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V)
    (l : ℤ × ℤ) : neumannWeight G v l ∈ ({0, 1, 2} : Finset ℕ) := by
  by_cases hl : l ∈ gridNeighbors v.1
  · rw [mem_gridNeighbors_iff] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · rw [neumannWeight_right]; exact axisInterfaceWeight_mem_zero_one_two _ _
    · rw [neumannWeight_left]; exact axisInterfaceWeight_mem_zero_one_two _ _
    · rw [neumannWeight_up]; exact axisInterfaceWeight_mem_zero_one_two _ _
    · rw [neumannWeight_down]; exact axisInterfaceWeight_mem_zero_one_two _ _
  · rw [neumannWeight_eq_zero_of_notMem_gridNeighbors G v hl]
    simp

/-- Upper bound `neumannWeight G v l ≤ 2` at every lattice coordinate. -/
theorem neumannWeight_le_two {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) (l : ℤ × ℤ) :
    neumannWeight G v l ≤ 2 := by
  have h := neumannWeight_mem_zero_one_two G v l
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-- Self-interface weight `neumannWeight G v v.1` is always `0`. -/
@[simp]
theorem neumannWeight_self {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannWeight G v v.1 = 0 := by
  apply neumannWeight_eq_zero_of_notMem_gridNeighbors
  rw [Combinatorics.Grid.mem_gridNeighbors]
  exact gridGraphZ2.loopless.irrefl v.1

/-- For any grid maze `G` on `V`, `0 < neumannWeight G v l` holds if and only if `l` is an open
neighbor of `v` in `G`. -/
theorem neumannWeight_pos_iff_hasOpenNeighborAt {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) (v : V) (l : ℤ × ℤ) :
    0 < neumannWeight G v l ↔ HasOpenNeighborAt G v l := by
  by_cases hl : l ∈ gridNeighbors v.1
  · rw [mem_gridNeighbors_iff] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp
  · rw [neumannWeight_eq_zero_of_notMem_gridNeighbors G v hl]
    simp only [lt_self_iff_false, false_iff]
    exact fun hopen ↦ hl (hopen.mem_gridNeighbors hG)

/-- On vertices `v w : V` of a grid maze `G`, `0 < neumannWeight G v w.1` holds if and only if
`G.Adj v w`. -/
theorem neumannWeight_pos_iff_adj {V : Finset (ℤ × ℤ)} {G : SimpleGraph V} (hG : IsGridMaze G)
    (v w : V) : 0 < neumannWeight G v w.1 ↔ G.Adj v w := by
  rw [neumannWeight_pos_iff_hasOpenNeighborAt hG, hasOpenNeighborAt_coe]

/-- Outside the domain `V`, `neumannWeight G v l` vanishes because open neighbors must belong to
`V`. -/
theorem neumannWeight_eq_zero_of_notMem {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V)
    {l : ℤ × ℤ} (hl : l ∉ V) : neumannWeight G v l = 0 := by
  by_cases hgrid : l ∈ gridNeighbors v.1
  · rw [mem_gridNeighbors_iff] at hgrid
    rcases hgrid with rfl | rfl | rfl | rfl
    · rw [neumannWeight_right]; exact axisInterfaceWeight_of_not _ fun h ↦ hl h.mem
    · rw [neumannWeight_left]; exact axisInterfaceWeight_of_not _ fun h ↦ hl h.mem
    · rw [neumannWeight_up]; exact axisInterfaceWeight_of_not _ fun h ↦ hl h.mem
    · rw [neumannWeight_down]; exact axisInterfaceWeight_of_not _ fun h ↦ hl h.mem
  · exact neumannWeight_eq_zero_of_notMem_gridNeighbors G v hgrid

/-- Total Neumann stencil weight $\sum_{l \in L} a_{i,j}(l)$ at maze node `v`. -/
noncomputable def neumannDegree {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ l ∈ gridNeighbors v.1, neumannWeight G v l

/-- Definitional formula for `neumannDegree`. -/
theorem neumannDegree_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannDegree G v = ∑ l ∈ gridNeighbors v.1, neumannWeight G v l := by rfl

private lemma sum_gridNeighbors_apply {M : Type*} [AddCommMonoid M] (p : ℤ × ℤ) (f : ℤ × ℤ → M) :
    ∑ l ∈ gridNeighbors p, f l =
      f (p.1 + 1, p.2) + f (p.1 - 1, p.2) + f (p.1, p.2 + 1) + f (p.1, p.2 - 1) := by
  have h12 : (p.1 + 1, p.2) ≠ (p.1 - 1, p.2) := by intro h; injection h with h _; omega
  have h13 : (p.1 + 1, p.2) ≠ (p.1, p.2 + 1) := by intro h; injection h with h _; omega
  have h14 : (p.1 + 1, p.2) ≠ (p.1, p.2 - 1) := by intro h; injection h with h _; omega
  have h23 : (p.1 - 1, p.2) ≠ (p.1, p.2 + 1) := by intro h; injection h with h _; omega
  have h24 : (p.1 - 1, p.2) ≠ (p.1, p.2 - 1) := by intro h; injection h with h _; omega
  have h34 : (p.1, p.2 + 1) ≠ (p.1, p.2 - 1) := by intro h; injection h with _ h; omega
  rw [gridNeighbors_def]
  simp [h12, h13, h14, h23, h24, h34, add_assoc]

/-- Expanding `neumannDegree` over the four cardinal neighbors of `v`. -/
theorem neumannDegree_eq_add_four {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannDegree G v =
      neumannWeight G v (v.1.1 + 1, v.1.2) + neumannWeight G v (v.1.1 - 1, v.1.2) +
        neumannWeight G v (v.1.1, v.1.2 + 1) + neumannWeight G v (v.1.1, v.1.2 - 1) :=
  sum_gridNeighbors_apply v.1 (neumannWeight G v)

/-- Summing `neumannWeight G v` over `gridNeighbors v.1` agrees with summing over all nodes
`w : V` of the maze domain. -/
theorem sum_univ_neumannWeight_eq_neumannDegree {V : Finset (ℤ × ℤ)} (G : SimpleGraph V)
    (v : V) : ∑ w : V, neumannWeight G v w.1 = neumannDegree G v := by
  have hmap : ∑ w : V, neumannWeight G v w.1 = ∑ l ∈ V, neumannWeight G v l := by
    simpa using (Finset.sum_attach V fun l ↦ neumannWeight G v l)
  rw [hmap, neumannDegree_def]
  apply Finset.sum_congr_of_eq_on_inter
  · intro l _ hnotin
    exact neumannWeight_eq_zero_of_notMem_gridNeighbors G v hnotin
  · intro l _ hnotin
    exact neumannWeight_eq_zero_of_notMem G v hnotin
  · intro _ _ _; rfl

/-- Total Neumann stencil weight always lies in $\{0, 2, 4\}$. -/
theorem neumannDegree_mem_zero_two_four {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannDegree G v ∈ ({0, 2, 4} : Finset ℕ) := by
  have heq : neumannDegree G v =
      (neumannWeight G v (v.1.1 + 1, v.1.2) + neumannWeight G v (v.1.1 - 1, v.1.2)) +
      (neumannWeight G v (v.1.1, v.1.2 + 1) + neumannWeight G v (v.1.1, v.1.2 - 1)) := by
    rw [neumannDegree_eq_add_four, add_assoc]
  rw [heq, neumannWeight_right, neumannWeight_left, neumannWeight_up, neumannWeight_down]
  have hh := axisInterfaceWeight_add_swap_mem
    (HasOpenNeighborAt G v (v.1.1 + 1, v.1.2)) (HasOpenNeighborAt G v (v.1.1 - 1, v.1.2))
  have hv := axisInterfaceWeight_add_swap_mem
    (HasOpenNeighborAt G v (v.1.1, v.1.2 + 1)) (HasOpenNeighborAt G v (v.1.1, v.1.2 - 1))
  by_cases h1 : HasOpenNeighborAt G v (v.1.1 + 1, v.1.2) ∨
      HasOpenNeighborAt G v (v.1.1 - 1, v.1.2) <;>
    by_cases h2 : HasOpenNeighborAt G v (v.1.1, v.1.2 + 1) ∨
      HasOpenNeighborAt G v (v.1.1, v.1.2 - 1)
  · rw [hh.1 h1, hv.1 h2]; simp
  · push Not at h2; rw [hh.1 h1, hv.2 h2]; simp
  · push Not at h1; rw [hh.2 h1, hv.1 h2]; simp
  · push Not at h1 h2; rw [hh.2 h1, hv.2 h2]; simp

/-- General stencil sum upper bound $0 \le \sum_{l \in L} a_{i,j}(l) \le 4$. -/
theorem neumannDegree_le_four {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (v : V) :
    neumannDegree G v ≤ 4 := by
  have h := neumannDegree_mem_zero_two_four G v
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

/-- Non-isolated maze node stencil bound $2 \le \sum_{l \in L} a_{i,j}(l) \le 4$ whenever `v` has
at least one open neighbor in the grid maze `G`. -/
theorem two_le_neumannDegree_of_exists_adj {V : Finset (ℤ × ℤ)} {G : SimpleGraph V}
    (hG : IsGridMaze G) {v : V} (hv : ∃ w : V, G.Adj v w) :
    2 ≤ neumannDegree G v ∧ neumannDegree G v ≤ 4 := by
  rcases hv with ⟨w, hadj⟩
  have hpos : 0 < neumannWeight G v w.1 := (neumannWeight_pos_iff_adj hG v w).mpr hadj
  have hsum_pos : 0 < neumannDegree G v := by
    rw [← sum_univ_neumannWeight_eq_neumannDegree]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨w, Finset.mem_univ w, hpos⟩
  have hmem := neumannDegree_mem_zero_two_four G v
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

end NeumannWeightsAndStencil

section HedacLinearSystem

/-- Zero-extended lookup of a discrete field `u : V → ℝ` on ambient lattice coordinates
`ℤ × ℤ`. Because `neumannWeight G v l = 0` outside `V`, weighted stencil sums over
`gridNeighbors v.1` are independent of values outside `V`. -/
def extendZero {V : Finset (ℤ × ℤ)} (u : V → ℝ) (l : ℤ × ℤ) : ℝ :=
  if hl : l ∈ V then u ⟨l, hl⟩ else 0

/-- Definitional formula for `extendZero`. -/
theorem extendZero_def {V : Finset (ℤ × ℤ)} (u : V → ℝ) (l : ℤ × ℤ) :
    extendZero u l = if hl : l ∈ V then u ⟨l, hl⟩ else 0 := by rfl

/-- Evaluating `extendZero u` at any domain node `w : V` recovers `u w`. -/
@[simp]
theorem extendZero_coe {V : Finset (ℤ × ℤ)} (u : V → ℝ) (w : V) :
    extendZero u w.1 = u w := by
  simp [extendZero, w.2]

/-- Weighted stencil sum over `gridNeighbors v.1` equals the weighted sum over all domain nodes
`w : V`. -/
theorem sum_gridNeighbors_neumannWeight_mul_eq_sum_univ {V : Finset (ℤ × ℤ)} (G : SimpleGraph V)
    (v : V) (u : V → ℝ) :
    ∑ l ∈ gridNeighbors v.1, (neumannWeight G v l : ℝ) * extendZero u l =
      ∑ w : V, (neumannWeight G v w.1 : ℝ) * u w := by
  have hmap : ∑ w : V, (neumannWeight G v w.1 : ℝ) * u w =
      ∑ l ∈ V, (neumannWeight G v l : ℝ) * extendZero u l := by
    rw [← Finset.sum_attach V fun l ↦ (neumannWeight G v l : ℝ) * extendZero u l]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [extendZero_coe]
  rw [hmap]
  symm
  apply Finset.sum_congr_of_eq_on_inter
  · intro l _ hnotin
    rw [neumannWeight_eq_zero_of_notMem_gridNeighbors G v hnotin, Nat.cast_zero, zero_mul]
  · intro l _ hnotin
    rw [neumannWeight_eq_zero_of_notMem G v hnotin, Nat.cast_zero, zero_mul]
  · intro _ _ _; rfl

/-- Discrete modified Helmholtz / stationary heat matrix $A$ on maze nodes `V`:
$$A_{v,v} = \sum_{l \in L(v)} a_G(v, l) + \alpha, \qquad A_{v,w} = -a_G(v, w) \quad (v \ne w).$$ -/
noncomputable def hedacMatrix {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) : Matrix V V ℝ :=
  Matrix.of fun v w ↦
    if v = w then (neumannDegree G v : ℝ) + α else -(neumannWeight G v w.1 : ℝ)

/-- Definitional formula for `hedacMatrix`. -/
theorem hedacMatrix_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) :
    hedacMatrix G α =
      Matrix.of fun v w ↦
        if v = w then (neumannDegree G v : ℝ) + α else -(neumannWeight G v w.1 : ℝ) := by rfl

/-- Diagonal entries of `hedacMatrix` equal `(neumannDegree G v : ℝ) + α`. -/
@[simp]
theorem hedacMatrix_apply_diag {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) (v : V) :
    hedacMatrix G α v v = (neumannDegree G v : ℝ) + α := by
  simp [hedacMatrix]

/-- Off-diagonal entries of `hedacMatrix` equal `-(neumannWeight G v w.1 : ℝ)`. -/
theorem hedacMatrix_apply_of_ne {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) {v w : V}
    (hvw : v ≠ w) : hedacMatrix G α v w = -(neumannWeight G v w.1 : ℝ) := by
  simp [hedacMatrix, hvw]

/-- Action of `hedacMatrix` on a node vector `u : V → ℝ` summed over `w : V`. -/
theorem hedacMatrix_mulVec_apply {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (u : V → ℝ) (v : V) :
    (hedacMatrix G α *ᵥ u) v =
      ((neumannDegree G v : ℝ) + α) * u v - ∑ w : V, (neumannWeight G v w.1 : ℝ) * u w := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v),
    hedacMatrix_apply_diag]
  have herase : ∑ w ∈ Finset.univ.erase v, hedacMatrix G α v w * u w =
      -(∑ w : V, (neumannWeight G v w.1 : ℝ) * u w) := by
    rw [← Finset.add_sum_erase Finset.univ (fun w : V ↦ (neumannWeight G v w.1 : ℝ) * u w)
      (Finset.mem_univ v), neumannWeight_self, Nat.cast_zero, zero_mul, zero_add,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hedacMatrix_apply_of_ne G α (Finset.ne_of_mem_erase hw).symm, neg_mul]
  rw [herase, sub_eq_add_neg]

/-- General finite-difference stencil identity expressing `(hedacMatrix G α *ᵥ u) v` as
$\left(\sum_{l \in L} a_{i,j}(l) + \alpha\right) u_{i,j} - \sum_{l \in L} a_{i,j}(l) u_l$ over
the four cardinal neighbors `L = gridNeighbors v.1`. -/
theorem hedacMatrix_mulVec_eq_generalStencil {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (u : V → ℝ) (v : V) :
    (hedacMatrix G α *ᵥ u) v =
      ((∑ l ∈ gridNeighbors v.1, (neumannWeight G v l : ℝ)) + α) * u v -
        ∑ l ∈ gridNeighbors v.1, (neumannWeight G v l : ℝ) * extendZero u l := by
  rw [hedacMatrix_mulVec_apply, sum_gridNeighbors_neumannWeight_mul_eq_sum_univ,
    neumannDegree_def, Nat.cast_sum]

/-- Interior four-neighbor finite-difference specialization: when all four cardinal neighbors of
`v` are open, `(hedacMatrix G α *ᵥ u) v = (4 + α) * u v - u wL - u wR - u wD - u wU`. -/
theorem hedacMatrix_mulVec_four_neighbors {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (u : V → ℝ) (v : V) {wL wR wD wU : V}
    (hL_eq : wL.1 = (v.1.1 - 1, v.1.2)) (hR_eq : wR.1 = (v.1.1 + 1, v.1.2))
    (hD_eq : wD.1 = (v.1.1, v.1.2 - 1)) (hU_eq : wU.1 = (v.1.1, v.1.2 + 1))
    (hL : G.Adj v wL) (hR : G.Adj v wR) (hD : G.Adj v wD) (hU : G.Adj v wU) :
    (hedacMatrix G α *ᵥ u) v = (4 + α) * u v - u wL - u wR - u wD - u wU := by
  have hoL : HasOpenNeighborAt G v (v.1.1 - 1, v.1.2) := ⟨wL, hL_eq, hL⟩
  have hoR : HasOpenNeighborAt G v (v.1.1 + 1, v.1.2) := ⟨wR, hR_eq, hR⟩
  have hoD : HasOpenNeighborAt G v (v.1.1, v.1.2 - 1) := ⟨wD, hD_eq, hD⟩
  have hoU : HasOpenNeighborAt G v (v.1.1, v.1.2 + 1) := ⟨wU, hU_eq, hU⟩
  rw [hedacMatrix_mulVec_apply, ← sum_gridNeighbors_neumannWeight_mul_eq_sum_univ,
    neumannDegree_eq_add_four, sum_gridNeighbors_apply]
  simp only [neumannWeight_right, neumannWeight_left, neumannWeight_up, neumannWeight_down,
    axisInterfaceWeight_of_both hoR hoL, axisInterfaceWeight_of_both hoL hoR,
    axisInterfaceWeight_of_both hoU hoD, axisInterfaceWeight_of_both hoD hoU]
  simp only [← hL_eq, ← hR_eq, ← hD_eq, ← hU_eq, extendZero_coe]
  push_cast
  ring

/-- Second-order ghost-node Neumann identity: eliminating a top ghost value `uGhost` via the
central-difference zero-flux relation `(uGhost - uD) / 2 = 0` transforms the five-point discrete
modified Helmholtz operator into `(4 + α) * uC - uL - uR - 2 * uD`. -/
theorem ghost_neumann_top_stencil_eq {α uC uL uR uD uGhost : ℝ}
    (hbc : (uGhost - uD) / 2 = 0) :
    -((uL - 2 * uC + uR) + (uD - 2 * uC + uGhost)) + α * uC =
      (4 + α) * uC - uL - uR - 2 * uD := by
  have hEq : uGhost = uD := by linarith
  rw [hEq]
  ring

/-- Single-wall finite-difference specialization: when the left, right, and bottom neighbors of `v`
are open and the top side is an insulating Neumann wall, `(hedacMatrix G α *ᵥ u) v` simplifies to
`(4 + α) * u v - u wL - u wR - 2 * u wD`. -/
theorem hedacMatrix_mulVec_top_wall {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (u : V → ℝ) (v : V) {wL wR wD : V}
    (hL_eq : wL.1 = (v.1.1 - 1, v.1.2)) (hR_eq : wR.1 = (v.1.1 + 1, v.1.2))
    (hD_eq : wD.1 = (v.1.1, v.1.2 - 1))
    (hL : G.Adj v wL) (hR : G.Adj v wR) (hD : G.Adj v wD)
    (hU_wall : ¬ HasOpenNeighborAt G v (v.1.1, v.1.2 + 1)) :
    (hedacMatrix G α *ᵥ u) v = (4 + α) * u v - u wL - u wR - 2 * u wD := by
  have hoL : HasOpenNeighborAt G v (v.1.1 - 1, v.1.2) := ⟨wL, hL_eq, hL⟩
  have hoR : HasOpenNeighborAt G v (v.1.1 + 1, v.1.2) := ⟨wR, hR_eq, hR⟩
  have hoD : HasOpenNeighborAt G v (v.1.1, v.1.2 - 1) := ⟨wD, hD_eq, hD⟩
  rw [hedacMatrix_mulVec_apply, ← sum_gridNeighbors_neumannWeight_mul_eq_sum_univ,
    neumannDegree_eq_add_four, sum_gridNeighbors_apply]
  simp only [neumannWeight_right, neumannWeight_left, neumannWeight_up, neumannWeight_down,
    axisInterfaceWeight_of_both hoR hoL, axisInterfaceWeight_of_both hoL hoR,
    axisInterfaceWeight_of_not _ hU_wall, axisInterfaceWeight_of_not_opp hoD hU_wall]
  simp only [← hL_eq, ← hR_eq, ← hD_eq, extendZero_coe]
  push_cast
  ring

/-- Three-wall dead-end finite-difference specialization: when the top, bottom, and left sides of
`v` have insulating Neumann walls and only the right neighbor `wR` is open, the stencil reduces to
the one-dimensional relation `(2 + α) * u v - 2 * u wR`. -/
theorem hedacMatrix_mulVec_three_walls {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (u : V → ℝ) (v : V) {wR : V}
    (hR_eq : wR.1 = (v.1.1 + 1, v.1.2)) (hR : G.Adj v wR)
    (hL_wall : ¬ HasOpenNeighborAt G v (v.1.1 - 1, v.1.2))
    (hU_wall : ¬ HasOpenNeighborAt G v (v.1.1, v.1.2 + 1))
    (hD_wall : ¬ HasOpenNeighborAt G v (v.1.1, v.1.2 - 1)) :
    (hedacMatrix G α *ᵥ u) v = (2 + α) * u v - 2 * u wR := by
  have hoR : HasOpenNeighborAt G v (v.1.1 + 1, v.1.2) := ⟨wR, hR_eq, hR⟩
  rw [hedacMatrix_mulVec_apply, ← sum_gridNeighbors_neumannWeight_mul_eq_sum_univ,
    neumannDegree_eq_add_four, sum_gridNeighbors_apply]
  simp only [neumannWeight_right, neumannWeight_left, neumannWeight_up, neumannWeight_down,
    axisInterfaceWeight_of_not_opp hoR hL_wall, axisInterfaceWeight_of_not _ hL_wall,
    axisInterfaceWeight_of_not _ hU_wall, axisInterfaceWeight_of_not _ hD_wall]
  simp only [← hR_eq, extendZero_coe]
  push_cast
  ring

/-- Point Jacobi iteration operator updating each maze node `v : V` by weighted averaging over its
open neighbors plus source `s v` divided by `(neumannDegree G v : ℝ) + α`. -/
noncomputable def hedacJacobiStep {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (s u : V → ℝ) : V → ℝ :=
  fun v ↦ ((∑ w : V, (neumannWeight G v w.1 : ℝ) * u w) + s v) /
    ((neumannDegree G v : ℝ) + α)

/-- Definitional formula for `hedacJacobiStep`. -/
theorem hedacJacobiStep_def {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ) (s u : V → ℝ) :
    hedacJacobiStep G α s u =
      fun v ↦ ((∑ w : V, (neumannWeight G v w.1 : ℝ) * u w) + s v) /
        ((neumannDegree G v : ℝ) + α) := by rfl

/-- Pointwise evaluation of `hedacJacobiStep`. -/
@[simp]
theorem hedacJacobiStep_apply {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (s u : V → ℝ) (v : V) :
    hedacJacobiStep G α s u v =
      ((∑ w : V, (neumannWeight G v w.1 : ℝ) * u w) + s v) /
        ((neumannDegree G v : ℝ) + α) := by rfl

/-- Cardinal-neighborhood stencil form of `hedacJacobiStep` over `gridNeighbors v.1`. -/
theorem hedacJacobiStep_apply_gridNeighbors {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) (α : ℝ)
    (s u : V → ℝ) (v : V) :
    hedacJacobiStep G α s u v =
      ((∑ l ∈ gridNeighbors v.1, (neumannWeight G v l : ℝ) * extendZero u l) + s v) /
        ((∑ l ∈ gridNeighbors v.1, (neumannWeight G v l : ℝ)) + α) := by
  rw [hedacJacobiStep_apply, sum_gridNeighbors_neumannWeight_mul_eq_sum_univ,
    neumannDegree_def, Nat.cast_sum]

/-- For positive cooling parameter `0 < α`, every diagonal entry `(neumannDegree G v : ℝ) + α` is
strictly positive. -/
theorem hedacDiag_pos {V : Finset (ℤ × ℤ)} (G : SimpleGraph V) {α : ℝ} (hα : 0 < α) (v : V) :
    0 < (neumannDegree G v : ℝ) + α :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hα

end HedacLinearSystem

end Papers.arxiv_2310_02121
