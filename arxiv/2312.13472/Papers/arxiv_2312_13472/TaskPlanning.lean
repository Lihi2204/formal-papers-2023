module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Zheng, "Task Planning for Multiple
   Item Insertion using ADMM", arXiv:2312.13472 (v1, 2023-12-20),
   https://arxiv.org/abs/2312.13472. Original paper copyright (c) 2023 Gavin Zheng, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2312_13472.AdmmSplitting
public import Papers.arxiv_2312_13472.ItemGeometry
public import Papers.arxiv_2312_13472.StaticEquilibrium

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Multi-Item Bookshelf Insertion Task-Planning MINLP and ADMM Problem Embedding

This module unifies the geometric kinematics, separating-hyperplane collision avoidance, static
force-moment equilibrium, Big-$M$ upright robustness, and consensus ADMM splitting problem carrier
formalized under standard Lean axioms for Gavin Zheng, *Task Planning for Multiple Item Insertion
using ADMM*, `arXiv:2312.13472v1`.

## Main declarations

* `Papers.arxiv_2312_13472.ShelfTaskSpec`, `Papers.arxiv_2312_13472.ShelfTrajectoryPlan`,
  `Papers.arxiv_2312_13472.IsShelfStepFeasible`, `Papers.arxiv_2312_13472.IsShelfPlanFeasible`,
  `Papers.arxiv_2312_13472.shelfPlanObjective`: multi-step multi-item bookshelf task
  specification, trajectory decision carrier, feasibility predicates, pose-tracking objective, and
  geometric/physical guarantees (`IsShelfPlanFeasible.itemShape_subset_bookShelf`,
  `IsShelfPlanFeasible.disjoint_interior_itemShape`,
  `IsShelfPlanFeasible.two_mul_delta_le_norm_sub_of_zPair_eq_zero`,
  `IsShelfPlanFeasible.disjoint_itemShape_of_zPair_eq_zero`,
  `IsShelfPlanFeasible.isUprightRobustLinear`).
* `Papers.arxiv_2312_13472.ShelfContIdx`, `Papers.arxiv_2312_13472.ShelfBinIdx`,
  `Papers.arxiv_2312_13472.shelfContDim`, `Papers.arxiv_2312_13472.shelfBinDim`,
  `Papers.arxiv_2312_13472.encodeShelfPlan`, `Papers.arxiv_2312_13472.decodeShelfPlan`,
  `Papers.arxiv_2312_13472.shelfPlanEquiv`: exact bijection and coordinate-linear flattening of
  `ShelfTrajectoryPlan N T` into `PrimalVec (shelfContDim N T) (shelfBinDim N T)`, with quadratic
  dimension scaling (`card_shelfContIdx`, `card_shelfBinIdx`).
* `Papers.arxiv_2312_13472.ShelfConvConstraintIdx`,
  `Papers.arxiv_2312_13472.ShelfNonlinConstraintIdx`,
  `Papers.arxiv_2312_13472.shelfConvCount`, `Papers.arxiv_2312_13472.shelfNonlinCount`,
  `Papers.arxiv_2312_13472.shelfMinlpProblem`: exact embedding into `MinlpProblem`, proving
  feasibility equivalence (`isMinlpFeasible_shelfMinlpProblem_iff`,
  `isMinlpFeasible_encodeShelfPlan_iff`, `isMpccFeasible_shelfMinlpProblem_iff`), the MICP
  convexity property (`isMicpProperty_shelfMinlpProblem`, `convex_shelfMicpRelaxSet`), objective
  convexity (`convexOn_shelfMinlpProblem_fObj`), and empty MPCC strict Slater interior
  (`shelf_mpcc_strict_slater_empty`).

## Source correspondence

* Section III (`sect_task_planning.tex`, lines 1–63), Equations (1)–(7): `ShelfTaskSpec`,
  `ShelfTrajectoryPlan`, `IsShelfStepFeasible`, `IsShelfPlanFeasible`, and `shelfPlanObjective`.
* Section III-C (`sect_task_planning.tex`, line 62) and Section IV (`sect_learning_algorithm.tex`,
  lines 3–13, Equation (8)): `encodeShelfPlan`, `decodeShelfPlan`, `shelfMinlpProblem`,
  `isMinlpFeasible_shelfMinlpProblem_iff`, `isMicpProperty_shelfMinlpProblem`,
  `convex_shelfMicpRelaxSet`, and `convexOn_shelfMinlpProblem_fObj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_13472

open Matrix
open scoped InnerProductSpace

/-! ### Section 1: Multi-Step Bookshelf Task Specification and Trajectory Feasibility -/

/-- Problem parameters specifying an `N`-item 2D bookshelf insertion task: shelf dimensions
`(W, H)`, item widths and heights, minimal half-clearance `δ`, gravity vectors `grav`, initial
stored poses `(x₀, R₀)`, and translational/rotational objective weights `(Wx, Wθ)`. -/
@[ext]
structure ShelfTaskSpec (N : ℕ) where
  /-- Horizontal width of the rectangular bookshelf interior. -/
  W : ℝ
  /-- Vertical height of the rectangular bookshelf interior. -/
  H : ℝ
  /-- Rectangular width of item `i`. -/
  itemWidth : Fin N → ℝ
  /-- Rectangular height of item `i`. -/
  itemHeight : Fin N → ℝ
  /-- Minimal Euclidean half-clearance margin enforced when `zPair = 0`. -/
  δ : ℝ
  /-- External gravitational force target vector acting on item `i`. -/
  grav : Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Initial stored centroid position of item `i`. -/
  x₀ : Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Initial stored `2 × 2` orientation matrix of item `i`. -/
  R₀ : Fin N → Matrix (Fin 2) (Fin 2) ℝ
  /-- Translational pose-displacement weight matrix. -/
  Wx : Matrix (Fin 2) (Fin 2) ℝ
  /-- Rotational pose-displacement weight matrix. -/
  Wθ : Matrix (Fin 2) (Fin 2) ℝ

/-- Multi-step trajectory decision variables across horizon `Fin T` and items `Fin N`, bundling
centroids, angles, rotation matrices, corner vertices, separating hyperplanes, contact lever arms
and forces, and binary collision/contact indicators. -/
@[ext]
structure ShelfTrajectoryPlan (N T : ℕ) where
  /-- Planar centroid position of item `i` at trajectory step `t`. -/
  x : Fin T → Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Planar rotation angle of item `i` about its centroid at trajectory step `t`. -/
  θ : Fin T → Fin N → ℝ
  /-- Planar `2 × 2` orientation matrix of item `i` at trajectory step `t`. -/
  R : Fin T → Fin N → Matrix (Fin 2) (Fin 2) ℝ
  /-- World-frame coordinates of corner vertex `k` of item `i` at step `t`. -/
  v : Fin T → Fin N → Fin 4 → EuclideanSpace ℝ (Fin 2)
  /-- Separating-hyperplane normal vector between items `i` and `j` at step `t`. -/
  sepNormal : Fin T → Fin N → Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Separating-hyperplane scalar offset between items `i` and `j` at step `t`. -/
  sepOffset : Fin T → Fin N → Fin N → ℝ
  /-- Outgoing-indexed inter-item contact lever arm on item `i` from pair `(i, j)` at step `t`. -/
  rOut : Fin T → Fin N → Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Outgoing-indexed inter-item contact force on item `i` from pair `(i, j)` at step `t`. -/
  fOut : Fin T → Fin N → Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Incoming-indexed inter-item contact lever arm on item `i` from pair `(j, i)` at step `t`. -/
  rIn : Fin T → Fin N → Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Incoming-indexed inter-item contact force on item `i` from pair `(j, i)` at step `t`. -/
  fIn : Fin T → Fin N → Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Shelf floor/wall contact lever arm on item `i` at step `t`. -/
  rGround : Fin T → Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Shelf floor/wall contact force on item `i` at step `t`. -/
  fGround : Fin T → Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Binary pairwise collision/contact indicator for item pair `(i, j)` at step `t`. -/
  zPair : Fin T → Fin N → Fin N → ℝ
  /-- Binary shelf floor/wall contact indicator for item `i` at step `t`. -/
  zGround : Fin T → Fin N → ℝ

/-- Single-step bookshelf task-planning feasibility at step `t : Fin T`, combining binary
integrality, rigid-body vertex kinematics, shelf containment, proper right-side-up rotation
parameterization, pairwise separating hyperplanes for distinct items, static force-moment
equilibrium, and upright robustness. -/
def IsShelfStepFeasible {N T : ℕ} (S : ShelfTaskSpec N) (plan : ShelfTrajectoryPlan N T)
    (t : Fin T) : Prop :=
  ((∀ i j : Fin N, Optimization.IsBinary (plan.zPair t i j)) ∧
      ∀ i : Fin N, Optimization.IsBinary (plan.zGround t i)) ∧
    (∀ (i : Fin N) (k : Fin 4),
      plan.v t i k = rectVertex (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i) k) ∧
    (∀ i : Fin N, VerticesInShelf S.W S.H (plan.v t i)) ∧
    ((∀ i : Fin N, IsProperRotation (plan.R t i)) ∧
      (∀ i : Fin N, IsRightSideUp (plan.R t i)) ∧
      (∀ i : Fin N, plan.θ t i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
      ∀ i : Fin N, plan.R t i = rotMat (plan.θ t i)) ∧
    (∀ i j : Fin N, i ≠ j → AreRectsSeparated
        (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i)
        (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j)
        (plan.sepNormal t i j) (plan.sepOffset t i j) S.δ (plan.zPair t i j)) ∧
    IsSingleEnvEquilibrium (plan.rOut t) (plan.fOut t) (plan.rIn t) (plan.fIn t)
      (plan.rGround t) (plan.fGround t) S.grav ∧
    IsUprightRobust (plan.zPair t) (plan.zGround t) (plan.θ t)

theorem isShelfStepFeasible_def {N T : ℕ} (S : ShelfTaskSpec N) (plan : ShelfTrajectoryPlan N T)
    (t : Fin T) :
    IsShelfStepFeasible S plan t =
      (((∀ i j : Fin N, Optimization.IsBinary (plan.zPair t i j)) ∧
          ∀ i : Fin N, Optimization.IsBinary (plan.zGround t i)) ∧
        (∀ (i : Fin N) (k : Fin 4),
          plan.v t i k = rectVertex (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i) k) ∧
        (∀ i : Fin N, VerticesInShelf S.W S.H (plan.v t i)) ∧
        ((∀ i : Fin N, IsProperRotation (plan.R t i)) ∧
          (∀ i : Fin N, IsRightSideUp (plan.R t i)) ∧
          (∀ i : Fin N, plan.θ t i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
          ∀ i : Fin N, plan.R t i = rotMat (plan.θ t i)) ∧
        (∀ i j : Fin N, i ≠ j → AreRectsSeparated
            (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i)
            (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j)
            (plan.sepNormal t i j) (plan.sepOffset t i j) S.δ (plan.zPair t i j)) ∧
        IsSingleEnvEquilibrium (plan.rOut t) (plan.fOut t) (plan.rIn t) (plan.fIn t)
          (plan.rGround t) (plan.fGround t) S.grav ∧
        IsUprightRobust (plan.zPair t) (plan.zGround t) (plan.θ t)) := rfl

@[simp, grind =]
theorem isShelfStepFeasible_iff {N T : ℕ} {S : ShelfTaskSpec N} {plan : ShelfTrajectoryPlan N T}
    {t : Fin T} :
    IsShelfStepFeasible S plan t ↔
      ((∀ i j : Fin N, Optimization.IsBinary (plan.zPair t i j)) ∧
          ∀ i : Fin N, Optimization.IsBinary (plan.zGround t i)) ∧
        (∀ (i : Fin N) (k : Fin 4),
          plan.v t i k = rectVertex (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i) k) ∧
        (∀ i : Fin N, VerticesInShelf S.W S.H (plan.v t i)) ∧
        ((∀ i : Fin N, IsProperRotation (plan.R t i)) ∧
          (∀ i : Fin N, IsRightSideUp (plan.R t i)) ∧
          (∀ i : Fin N, plan.θ t i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
          ∀ i : Fin N, plan.R t i = rotMat (plan.θ t i)) ∧
        (∀ i j : Fin N, i ≠ j → AreRectsSeparated
            (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i)
            (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j)
            (plan.sepNormal t i j) (plan.sepOffset t i j) S.δ (plan.zPair t i j)) ∧
        IsSingleEnvEquilibrium (plan.rOut t) (plan.fOut t) (plan.rIn t) (plan.fIn t)
          (plan.rGround t) (plan.fGround t) S.grav ∧
        IsUprightRobust (plan.zPair t) (plan.zGround t) (plan.θ t) := Iff.rfl

/-- Full-horizon bookshelf trajectory feasibility requiring `IsShelfStepFeasible` at all `t`. -/
def IsShelfPlanFeasible {N T : ℕ} (S : ShelfTaskSpec N) (plan : ShelfTrajectoryPlan N T) : Prop :=
  ∀ t : Fin T, IsShelfStepFeasible S plan t

theorem isShelfPlanFeasible_def {N T : ℕ} (S : ShelfTaskSpec N) (plan : ShelfTrajectoryPlan N T) :
    IsShelfPlanFeasible S plan = ∀ t : Fin T, IsShelfStepFeasible S plan t := rfl

@[simp, grind =]
theorem isShelfPlanFeasible_iff {N T : ℕ} {S : ShelfTaskSpec N} {plan : ShelfTrajectoryPlan N T} :
    IsShelfPlanFeasible S plan ↔ ∀ t : Fin T, IsShelfStepFeasible S plan t := Iff.rfl

/-- When `R = rotMat θ` with principal angle `θ ∈ [-π, π]`, `IsProperRotation R` holds
automatically and `IsRightSideUp R` is equivalent to `θ ∈ [-(π / 2), π / 2]`. -/
theorem isProperRotation_and_isRightSideUp_of_eq_rotMat {R : Matrix (Fin 2) (Fin 2) ℝ} {θ : ℝ}
    (hR : R = rotMat θ) (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    IsProperRotation R ∧ (IsRightSideUp R ↔ θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  subst hR; exact ⟨isProperRotation_rotMat θ, isRightSideUp_rotMat_iff_mem_Icc hθ⟩

/-- Weighted multi-step pose-displacement objective of `plan` under task specification `S`. -/
noncomputable def shelfPlanObjective {N T : ℕ} (S : ShelfTaskSpec N)
    (plan : ShelfTrajectoryPlan N T) : ℝ :=
  totalInsertionCost S.Wx S.Wθ S.x₀ S.R₀ plan.x plan.R

theorem shelfPlanObjective_def {N T : ℕ} (S : ShelfTaskSpec N) (plan : ShelfTrajectoryPlan N T) :
    shelfPlanObjective S plan = totalInsertionCost S.Wx S.Wθ S.x₀ S.R₀ plan.x plan.R := rfl

/-- Nonnegativity of `shelfPlanObjective` for positive semidefinite pose weights `Wx` and `Wθ`. -/
theorem shelfPlanObjective_nonneg {N T : ℕ} {S : ShelfTaskSpec N}
    (hWx : S.Wx.PosSemidef) (hWθ : S.Wθ.PosSemidef) (plan : ShelfTrajectoryPlan N T) :
    0 ≤ shelfPlanObjective S plan :=
  totalInsertionCost_nonneg hWx hWθ S.x₀ S.R₀ plan.x plan.R

/-- Zero-cost characterization of `shelfPlanObjective` for positive definite weights `Wx, Wθ`. -/
theorem shelfPlanObjective_eq_zero_iff {N T : ℕ} {S : ShelfTaskSpec N}
    (hWx : S.Wx.PosDef) (hWθ : S.Wθ.PosDef) {plan : ShelfTrajectoryPlan N T} :
    shelfPlanObjective S plan = 0 ↔
      ∀ (t : Fin T) (i : Fin N), plan.x t i = S.x₀ i ∧ plan.R t i = S.R₀ i :=
  totalInsertionCost_eq_zero_iff hWx hWθ

/-- **Full-body shelf containment**: at every step `t` of a feasible plan, the entire solid
rectangular shape of any item with nonnegative dimensions lies inside `bookShelf S.W S.H`. -/
theorem IsShelfPlanFeasible.itemShape_subset_bookShelf {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan) (t : Fin T)
    {i : Fin N} (hw : 0 ≤ S.itemWidth i) (hh : 0 ≤ S.itemHeight i) :
    itemShape (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i) ⊆ bookShelf S.W S.H := by
  have hvEq : plan.v t i = rectVertex (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i) :=
    funext ((hFeas t).2.1 i)
  rw [itemShape_subset_bookShelf_iff hw hh, ← hvEq]; exact (hFeas t).2.2.1 i

/-- Every feasible item centroid with nonnegative width and height lies in `bookShelf S.W S.H`. -/
theorem IsShelfPlanFeasible.centroid_mem_bookShelf {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan) (t : Fin T)
    {i : Fin N} (hw : 0 ≤ S.itemWidth i) (hh : 0 ≤ S.itemHeight i) :
    plan.x t i ∈ bookShelf S.W S.H :=
  hFeas.itemShape_subset_bookShelf t hw hh (mem_itemShape_self (plan.x t i) (plan.R t i) hw hh)

/-- **Pairwise interior non-overlap**: under nonnegative clearance `0 ≤ S.δ` and positive item
widths and heights, any two distinct items `i ≠ j` in a feasible plan have disjoint topological
interiors regardless of whether `plan.zPair t i j = 0` or `plan.zPair t i j = 1`. -/
theorem IsShelfPlanFeasible.disjoint_interior_itemShape {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan) (hδ : 0 ≤ S.δ)
    (t : Fin T) {i j : Fin N} (hij : i ≠ j)
    (hwi : 0 < S.itemWidth i) (hhi : 0 < S.itemHeight i)
    (hwj : 0 < S.itemWidth j) (hhj : 0 < S.itemHeight j) :
    Disjoint
      (interior (itemShape (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i)))
      (interior (itemShape (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j))) := by
  have hstep := hFeas t; have hsep := hstep.2.2.2.2.1 i j hij
  have hsep1 : AreRectsSeparated
      (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i)
      (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j)
      (plan.sepNormal t i j) (plan.sepOffset t i j) S.δ 1 := by
    rcases (Optimization.isBinary_iff _).mp (hstep.1.1 i j) with hz0 | hz1
    · rw [hz0] at hsep; rw [areRectsSeparated_iff] at hsep ⊢
      exact ⟨hsep.1, fun k ↦ by linarith [hsep.2.1 k], fun k ↦ by linarith [hsep.2.2 k]⟩
    · rwa [hz1] at hsep
  exact (disjoint_interior_itemShape_iff_exists_areRectsSeparated_one hwi hhi hwj hhj
    (hstep.2.2.2.1.1 i) (hstep.2.2.2.1.1 j) S.δ).mpr
    ⟨plan.sepNormal t i j, plan.sepOffset t i j, hsep1⟩

/-- **Minimal Euclidean separation under `zPair = 0`**: when `plan.zPair t i j = 0` for `i ≠ j`,
every pair of points in the two rectangular item shapes is separated by at least `2 * S.δ`. -/
theorem IsShelfPlanFeasible.two_mul_delta_le_norm_sub_of_zPair_eq_zero {N T : ℕ}
    {S : ShelfTaskSpec N} {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan)
    (t : Fin T) {i j : Fin N} (hij : i ≠ j) (hz0 : plan.zPair t i j = 0)
    (hwi : 0 ≤ S.itemWidth i) (hhi : 0 ≤ S.itemHeight i)
    (hwj : 0 ≤ S.itemWidth j) (hhj : 0 ≤ S.itemHeight j) :
    ∀ p₁ ∈ itemShape (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i),
      ∀ p₂ ∈ itemShape (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j),
        2 * S.δ ≤ ‖p₁ - p₂‖ := by
  have hsep := (hFeas t).2.2.2.2.1 i j hij; rw [hz0] at hsep
  exact two_mul_delta_le_norm_sub_of_areRectsSeparated_zero hwi hhi hwj hhj hsep

/-- **Strict compact-shape disjointness under `zPair = 0` and `0 < S.δ`**: distinct items with
`plan.zPair t i j = 0` and positive margin `0 < S.δ` are completely disjoint (including boundaries).
-/
theorem IsShelfPlanFeasible.disjoint_itemShape_of_zPair_eq_zero {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan) (hδ : 0 < S.δ)
    (t : Fin T) {i j : Fin N} (hij : i ≠ j) (hz0 : plan.zPair t i j = 0)
    (hwi : 0 ≤ S.itemWidth i) (hhi : 0 ≤ S.itemHeight i)
    (hwj : 0 ≤ S.itemWidth j) (hhj : 0 ≤ S.itemHeight j) :
    Disjoint
      (itemShape (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i))
      (itemShape (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j)) := by
  have hsep := (hFeas t).2.2.2.2.1 i j hij; rw [hz0] at hsep
  exact disjoint_of_separated_zero_of_pos
    ((isSeparatedByHyperplane_itemShape_iff_areRectsSeparated hwi hhi hwj hhj _ _ _ _).mpr hsep) hδ

/-- Every step of a feasible plan satisfies the Big-$M$ linearized upright robustness bounds. -/
theorem IsShelfPlanFeasible.isUprightRobustLinear {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} (hFeas : IsShelfPlanFeasible S plan) (t : Fin T) :
    IsUprightRobustLinear (plan.zPair t) (plan.zGround t) (plan.θ t) := by
  have h := hFeas t
  exact (isUprightRobust_iff_isUprightRobustLinear h.2.2.2.1.2.2.1 h.1.1 h.1.2).mp h.2.2.2.2.2.2

/-! ### Section 2: Primal Flattening Equivalence and Exact Embedding into `MinlpProblem` -/

/-- Index type enumerating all scalar continuous decision variables of `ShelfTrajectoryPlan N T`. -/
inductive ShelfContIdx (N T : ℕ) where
  | x (t : Fin T) (i : Fin N) (c : Fin 2)
  | θ (t : Fin T) (i : Fin N)
  | R (t : Fin T) (i : Fin N) (r c : Fin 2)
  | v (t : Fin T) (i : Fin N) (k : Fin 4) (c : Fin 2)
  | sepNormal (t : Fin T) (i j : Fin N) (c : Fin 2)
  | sepOffset (t : Fin T) (i j : Fin N)
  | rOut (t : Fin T) (i j : Fin N) (c : Fin 2)
  | fOut (t : Fin T) (i j : Fin N) (c : Fin 2)
  | rIn (t : Fin T) (i j : Fin N) (c : Fin 2)
  | fIn (t : Fin T) (i j : Fin N) (c : Fin 2)
  | rGround (t : Fin T) (i : Fin N) (c : Fin 2)
  | fGround (t : Fin T) (i : Fin N) (c : Fin 2)
  deriving DecidableEq

/-- Per-step per-item sum-product fiber equivalent to `ShelfContIdx N T`. -/
abbrev ShelfContLocal (N : ℕ) : Type :=
  (((Fin 2 ⊕ Unit) ⊕ ((Fin 2 × Fin 2) ⊕ (Fin 4 × Fin 2))) ⊕ (Fin 2 ⊕ Fin 2)) ⊕
    ((Fin 5 × Fin N × Fin 2) ⊕ Fin N)

/-- Equivalence between `ShelfContIdx N T` and `(Fin T × Fin N) × ShelfContLocal N`. -/
def shelfContIdxEquiv (N T : ℕ) :
    ShelfContIdx N T ≃ (Fin T × Fin N) × ShelfContLocal N where
  toFun
    | .x t i c => ((t, i), Sum.inl (Sum.inl (Sum.inl (Sum.inl c))))
    | .θ t i => ((t, i), Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))))
    | .R t i r c => ((t, i), Sum.inl (Sum.inl (Sum.inr (Sum.inl (r, c)))))
    | .v t i k c => ((t, i), Sum.inl (Sum.inl (Sum.inr (Sum.inr (k, c)))))
    | .rGround t i c => ((t, i), Sum.inl (Sum.inr (Sum.inl c)))
    | .fGround t i c => ((t, i), Sum.inl (Sum.inr (Sum.inr c)))
    | .sepNormal t i j c => ((t, i), Sum.inr (Sum.inl (0, j, c)))
    | .rOut t i j c => ((t, i), Sum.inr (Sum.inl (1, j, c)))
    | .fOut t i j c => ((t, i), Sum.inr (Sum.inl (2, j, c)))
    | .rIn t i j c => ((t, i), Sum.inr (Sum.inl (3, j, c)))
    | .fIn t i j c => ((t, i), Sum.inr (Sum.inl (4, j, c)))
    | .sepOffset t i j => ((t, i), Sum.inr (Sum.inr j))
  invFun
    | ((t, i), Sum.inl (Sum.inl (Sum.inl (Sum.inl c)))) => .x t i c
    | ((t, i), Sum.inl (Sum.inl (Sum.inl (Sum.inr ())))) => .θ t i
    | ((t, i), Sum.inl (Sum.inl (Sum.inr (Sum.inl (r, c))))) => .R t i r c
    | ((t, i), Sum.inl (Sum.inl (Sum.inr (Sum.inr (k, c))))) => .v t i k c
    | ((t, i), Sum.inl (Sum.inr (Sum.inl c))) => .rGround t i c
    | ((t, i), Sum.inl (Sum.inr (Sum.inr c))) => .fGround t i c
    | ((t, i), Sum.inr (Sum.inl (tag, j, c))) => match tag with
        | ⟨0, _⟩ => .sepNormal t i j c | ⟨1, _⟩ => .rOut t i j c | ⟨2, _⟩ => .fOut t i j c
        | ⟨3, _⟩ => .rIn t i j c | ⟨4, _⟩ => .fIn t i j c
    | ((t, i), Sum.inr (Sum.inr j)) => .sepOffset t i j
  left_inv idx := by cases idx <;> rfl
  right_inv p := by
    rcases p with ⟨⟨t, i⟩, ((((c | ⟨⟩) | (⟨r, c⟩ | ⟨k, c⟩)) | (c | c)) | (⟨tag, j, c⟩ | j))⟩ <;>
      first | rfl | (fin_cases tag <;> rfl)

instance instFintypeShelfContIdx (N T : ℕ) : Fintype (ShelfContIdx N T) :=
  Fintype.ofEquiv _ (shelfContIdxEquiv N T).symm

/-- Index type enumerating all binary decision variables of `ShelfTrajectoryPlan N T`. -/
inductive ShelfBinIdx (N T : ℕ) where
  | zPair (t : Fin T) (i j : Fin N)
  | zGround (t : Fin T) (i : Fin N)
  deriving DecidableEq

/-- Equivalence between `ShelfBinIdx N T` and `(Fin T × Fin N) × (Fin N ⊕ Unit)`. -/
def shelfBinIdxEquiv (N T : ℕ) : ShelfBinIdx N T ≃ (Fin T × Fin N) × (Fin N ⊕ Unit) where
  toFun | .zPair t i j => ((t, i), Sum.inl j) | .zGround t i => ((t, i), Sum.inr ())
  invFun | ((t, i), Sum.inl j) => .zPair t i j | ((t, i), Sum.inr ()) => .zGround t i
  left_inv idx := by cases idx <;> rfl
  right_inv p := by rcases p with ⟨⟨t, i⟩, j | ⟨⟩⟩ <;> rfl

instance instFintypeShelfBinIdx (N T : ℕ) : Fintype (ShelfBinIdx N T) :=
  Fintype.ofEquiv _ (shelfBinIdxEquiv N T).symm

/-- Total number of scalar continuous variables `T * N * (19 + 11 * N)` in `ShelfTrajectoryPlan`. -/
def shelfContDim (N T : ℕ) : ℕ := T * N * (19 + 11 * N)
theorem shelfContDim_def (N T : ℕ) : shelfContDim N T = T * N * (19 + 11 * N) := rfl

/-- Exact cardinality match between `ShelfContIdx N T` and `shelfContDim N T`. -/
theorem card_shelfContIdx (N T : ℕ) : Fintype.card (ShelfContIdx N T) = shelfContDim N T := by
  rw [shelfContDim_def, Fintype.card_congr (shelfContIdxEquiv N T)]
  simp only [ShelfContLocal, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit]; ring

/-- Canonical index bijection `ShelfContIdx N T ≃ Fin (shelfContDim N T)`. -/
noncomputable def shelfContFinEquiv (N T : ℕ) : ShelfContIdx N T ≃ Fin (shelfContDim N T) :=
  Fintype.equivOfCardEq ((card_shelfContIdx N T).trans (Fintype.card_fin _).symm)

/-- Total number of binary decision variables `T * N * (N + 1)` in `ShelfTrajectoryPlan`. -/
def shelfBinDim (N T : ℕ) : ℕ := T * N * (N + 1)
theorem shelfBinDim_def (N T : ℕ) : shelfBinDim N T = T * N * (N + 1) := rfl

/-- Exact cardinality match between `ShelfBinIdx N T` and `shelfBinDim N T`. -/
theorem card_shelfBinIdx (N T : ℕ) : Fintype.card (ShelfBinIdx N T) = shelfBinDim N T := by
  rw [shelfBinDim_def, Fintype.card_congr (shelfBinIdxEquiv N T)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]

/-- Canonical index bijection `ShelfBinIdx N T ≃ Fin (shelfBinDim N T)`. -/
noncomputable def shelfBinFinEquiv (N T : ℕ) : ShelfBinIdx N T ≃ Fin (shelfBinDim N T) :=
  Fintype.equivOfCardEq ((card_shelfBinIdx N T).trans (Fintype.card_fin _).symm)

theorem shelfBinDim_pos {N T : ℕ} (hN : 0 < N) (hT : 0 < T) : 0 < shelfBinDim N T := by
  rw [shelfBinDim_def]; exact Nat.mul_pos (Nat.mul_pos hT hN) (Nat.succ_pos N)

/-- Extracts the scalar continuous coordinate of `plan` at index `idx : ShelfContIdx N T`. -/
def shelfContCoord {N T : ℕ} (plan : ShelfTrajectoryPlan N T) : ShelfContIdx N T → ℝ
  | .x t i c => plan.x t i c | .θ t i => plan.θ t i | .R t i r c => plan.R t i r c
  | .v t i k c => plan.v t i k c | .sepNormal t i j c => plan.sepNormal t i j c
  | .sepOffset t i j => plan.sepOffset t i j | .rOut t i j c => plan.rOut t i j c
  | .fOut t i j c => plan.fOut t i j c | .rIn t i j c => plan.rIn t i j c
  | .fIn t i j c => plan.fIn t i j c | .rGround t i c => plan.rGround t i c
  | .fGround t i c => plan.fGround t i c

/-- Extracts the binary coordinate of `plan` at index `idx : ShelfBinIdx N T`. -/
def shelfBinCoord {N T : ℕ} (plan : ShelfTrajectoryPlan N T) : ShelfBinIdx N T → ℝ
  | .zPair t i j => plan.zPair t i j | .zGround t i => plan.zGround t i

/-- Flattens `ShelfTrajectoryPlan N T` into `PrimalVec (shelfContDim N T) (shelfBinDim N T)`. -/
noncomputable def encodeShelfPlan {N T : ℕ} (plan : ShelfTrajectoryPlan N T) :
    PrimalVec (shelfContDim N T) (shelfBinDim N T) :=
  mkPrimal (WithLp.toLp 2 fun m ↦ shelfContCoord plan ((shelfContFinEquiv N T).symm m))
    (WithLp.toLp 2 fun k ↦ shelfBinCoord plan ((shelfBinFinEquiv N T).symm k))

theorem encodeShelfPlan_def {N T : ℕ} (plan : ShelfTrajectoryPlan N T) :
    encodeShelfPlan plan =
      mkPrimal (WithLp.toLp 2 fun m ↦ shelfContCoord plan ((shelfContFinEquiv N T).symm m))
        (WithLp.toLp 2 fun k ↦ shelfBinCoord plan ((shelfBinFinEquiv N T).symm k)) := rfl

/-- Reconstructs `ShelfTrajectoryPlan N T` from a joint primal vector `y`. -/
noncomputable def decodeShelfPlan {N T : ℕ}
    (y : PrimalVec (shelfContDim N T) (shelfBinDim N T)) : ShelfTrajectoryPlan N T :=
  let eC := shelfContFinEquiv N T; let eB := shelfBinFinEquiv N T
  { x := fun t i ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.x t i c))
    θ := fun t i ↦ contPart y (eC (.θ t i))
    R := fun t i ↦ Matrix.of fun r c ↦ contPart y (eC (.R t i r c))
    v := fun t i k ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.v t i k c))
    sepNormal := fun t i j ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.sepNormal t i j c))
    sepOffset := fun t i j ↦ contPart y (eC (.sepOffset t i j))
    rOut := fun t i j ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.rOut t i j c))
    fOut := fun t i j ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.fOut t i j c))
    rIn := fun t i j ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.rIn t i j c))
    fIn := fun t i j ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.fIn t i j c))
    rGround := fun t i ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.rGround t i c))
    fGround := fun t i ↦ WithLp.toLp 2 fun c ↦ contPart y (eC (.fGround t i c))
    zPair := fun t i j ↦ binPart y (eB (.zPair t i j))
    zGround := fun t i ↦ binPart y (eB (.zGround t i)) }

@[simp, grind =]
theorem decodeShelfPlan_encodeShelfPlan {N T : ℕ} (plan : ShelfTrajectoryPlan N T) :
    decodeShelfPlan (encodeShelfPlan plan) = plan := by
  ext <;> simp [decodeShelfPlan, encodeShelfPlan, shelfContCoord, shelfBinCoord]

@[simp, grind =]
theorem encodeShelfPlan_decodeShelfPlan {N T : ℕ}
    (y : PrimalVec (shelfContDim N T) (shelfBinDim N T)) :
    encodeShelfPlan (decodeShelfPlan y) = y := by
  have hc : ∀ idx,
      shelfContCoord (decodeShelfPlan y) idx = contPart y (shelfContFinEquiv N T idx) :=
    fun idx ↦ by cases idx <;> rfl
  have hb : ∀ idx, shelfBinCoord (decodeShelfPlan y) idx = binPart y (shelfBinFinEquiv N T idx) :=
    fun idx ↦ by cases idx <;> rfl
  rw [encodeShelfPlan_def]
  have h1 : (WithLp.toLp 2 fun m ↦
      shelfContCoord (decodeShelfPlan y) ((shelfContFinEquiv N T).symm m)) = contPart y := by
    ext m; simp [hc]
  have h2 : (WithLp.toLp 2 fun k ↦
      shelfBinCoord (decodeShelfPlan y) ((shelfBinFinEquiv N T).symm k)) = binPart y := by
    ext k; simp [hb]
  rw [h1, h2, mkPrimal_contPart_binPart]

/-- Canonical equivalence between `ShelfTrajectoryPlan N T` and flattened `PrimalVec`. -/
noncomputable def shelfPlanEquiv (N T : ℕ) :
    ShelfTrajectoryPlan N T ≃ PrimalVec (shelfContDim N T) (shelfBinDim N T) :=
  ⟨encodeShelfPlan, decodeShelfPlan, decodeShelfPlan_encodeShelfPlan,
    encodeShelfPlan_decodeShelfPlan⟩

@[simp, grind =] theorem shelfPlanEquiv_apply {N T : ℕ} (plan : ShelfTrajectoryPlan N T) :
    shelfPlanEquiv N T plan = encodeShelfPlan plan := rfl

@[simp, grind =] theorem shelfPlanEquiv_symm_apply {N T : ℕ}
    (y : PrimalVec (shelfContDim N T) (shelfBinDim N T)) :
    (shelfPlanEquiv N T).symm y = decodeShelfPlan y := rfl

private theorem decode_comb_x {N T : ℕ} (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T))
    (a b : ℝ) : (decodeShelfPlan (a • y₁ + b • y₂)).x =
      a • (decodeShelfPlan y₁).x + b • (decodeShelfPlan y₂).x := by ext; rfl
private theorem decode_comb_θ {N T : ℕ} (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T))
    (a b : ℝ) : (decodeShelfPlan (a • y₁ + b • y₂)).θ =
      a • (decodeShelfPlan y₁).θ + b • (decodeShelfPlan y₂).θ := by ext; rfl
private theorem decode_comb_R {N T : ℕ} (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T))
    (a b : ℝ) : (decodeShelfPlan (a • y₁ + b • y₂)).R =
      a • (decodeShelfPlan y₁).R + b • (decodeShelfPlan y₂).R := by ext; rfl
private theorem decode_comb_v {N T : ℕ} (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T))
    (a b : ℝ) : (decodeShelfPlan (a • y₁ + b • y₂)).v =
      a • (decodeShelfPlan y₁).v + b • (decodeShelfPlan y₂).v := by ext; rfl
private theorem decode_comb_fOut {N T : ℕ} (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T))
    (a b : ℝ) : (decodeShelfPlan (a • y₁ + b • y₂)).fOut =
      a • (decodeShelfPlan y₁).fOut + b • (decodeShelfPlan y₂).fOut := by ext; rfl
private theorem decode_comb_fIn {N T : ℕ} (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T))
    (a b : ℝ) : (decodeShelfPlan (a • y₁ + b • y₂)).fIn =
      a • (decodeShelfPlan y₁).fIn + b • (decodeShelfPlan y₂).fIn := by ext; rfl
private theorem decode_comb_fGround {N T : ℕ}
    (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T)) (a b : ℝ) :
    (decodeShelfPlan (a • y₁ + b • y₂)).fGround =
      a • (decodeShelfPlan y₁).fGround + b • (decodeShelfPlan y₂).fGround := by ext; rfl
private theorem decode_comb_zPair {N T : ℕ} (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T))
    (a b : ℝ) : (decodeShelfPlan (a • y₁ + b • y₂)).zPair =
      a • (decodeShelfPlan y₁).zPair + b • (decodeShelfPlan y₂).zPair := by ext; rfl
private theorem decode_comb_zGround {N T : ℕ}
    (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T)) (a b : ℝ) :
    (decodeShelfPlan (a • y₁ + b • y₂)).zGround =
      a • (decodeShelfPlan y₁).zGround + b • (decodeShelfPlan y₂).zGround := by ext; rfl

/-- Index type for the affine/convex constraints `fConv ≤ 0` of the bookshelf MINLP. -/
inductive ShelfConvConstraintIdx (N T : ℕ) where
  | vertexEq (t : Fin T) (i : Fin N) (k : Fin 4) (c : Fin 2) (neg : Bool)
  | shelfBound (t : Fin T) (i : Fin N) (k : Fin 4) (side : Fin 4)
  | rightSideUp (t : Fin T) (i : Fin N)
  | angleBound (t : Fin T) (i : Fin N) (upper : Bool)
  | forceEq (t : Fin T) (i : Fin N) (c : Fin 2) (neg : Bool)
  | robustBound (t : Fin T) (i : Fin N) (upper : Bool)
  deriving DecidableEq

/-- Per-step per-item fiber equivalent to `ShelfConvConstraintIdx N T`. -/
abbrev ShelfConvLocal : Type :=
  ((Fin 4 × Fin 2 × Bool) ⊕ (Fin 4 × Fin 4)) ⊕ ((Unit ⊕ Bool) ⊕ ((Fin 2 × Bool) ⊕ Bool))

/-- Equivalence between `ShelfConvConstraintIdx N T` and `(Fin T × Fin N) × ShelfConvLocal`. -/
def shelfConvIdxEquiv (N T : ℕ) :
    ShelfConvConstraintIdx N T ≃ (Fin T × Fin N) × ShelfConvLocal where
  toFun
    | .vertexEq t i k c neg => ((t, i), Sum.inl (Sum.inl (k, c, neg)))
    | .shelfBound t i k side => ((t, i), Sum.inl (Sum.inr (k, side)))
    | .rightSideUp t i => ((t, i), Sum.inr (Sum.inl (Sum.inl ())))
    | .angleBound t i upper => ((t, i), Sum.inr (Sum.inl (Sum.inr upper)))
    | .forceEq t i c neg => ((t, i), Sum.inr (Sum.inr (Sum.inl (c, neg))))
    | .robustBound t i upper => ((t, i), Sum.inr (Sum.inr (Sum.inr upper)))
  invFun
    | ((t, i), Sum.inl (Sum.inl (k, c, neg))) => .vertexEq t i k c neg
    | ((t, i), Sum.inl (Sum.inr (k, side))) => .shelfBound t i k side
    | ((t, i), Sum.inr (Sum.inl (Sum.inl ()))) => .rightSideUp t i
    | ((t, i), Sum.inr (Sum.inl (Sum.inr upper))) => .angleBound t i upper
    | ((t, i), Sum.inr (Sum.inr (Sum.inl (c, neg)))) => .forceEq t i c neg
    | ((t, i), Sum.inr (Sum.inr (Sum.inr upper))) => .robustBound t i upper
  left_inv idx := by cases idx <;> rfl
  right_inv p := by
    rcases p with ⟨⟨t, i⟩, (⟨k, c, neg⟩ | ⟨k, side⟩) | ((⟨⟩ | upper) | (⟨c, neg⟩ | upper))⟩ <;> rfl

instance instFintypeShelfConvConstraintIdx (N T : ℕ) : Fintype (ShelfConvConstraintIdx N T) :=
  Fintype.ofEquiv _ (shelfConvIdxEquiv N T).symm

/-- Number of mixed-integer convex inequality rows `T * N * 41` in `shelfMinlpProblem`. -/
def shelfConvCount (N T : ℕ) : ℕ := T * N * 41
theorem shelfConvCount_def (N T : ℕ) : shelfConvCount N T = T * N * 41 := rfl

theorem card_shelfConvConstraintIdx (N T : ℕ) :
    Fintype.card (ShelfConvConstraintIdx N T) = shelfConvCount N T := by
  rw [shelfConvCount_def, Fintype.card_congr (shelfConvIdxEquiv N T)]
  simp only [ShelfConvLocal, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_unit]

/-- Canonical index bijection `ShelfConvConstraintIdx N T ≃ Fin (shelfConvCount N T)`. -/
noncomputable def shelfConvFinEquiv (N T : ℕ) :
    ShelfConvConstraintIdx N T ≃ Fin (shelfConvCount N T) :=
  Fintype.equivOfCardEq ((card_shelfConvConstraintIdx N T).trans (Fintype.card_fin _).symm)

/-- Index type for the nonlinear/bilinear constraints `bNonlin ≤ 0` of the bookshelf MINLP. -/
inductive ShelfNonlinConstraintIdx (N T : ℕ) where
  | rotOrth (t : Fin T) (i : Fin N) (r c : Fin 2) (neg : Bool)
  | rotDet (t : Fin T) (i : Fin N) (neg : Bool)
  | rotParam (t : Fin T) (i : Fin N) (r c : Fin 2) (neg : Bool)
  | sepUnit (t : Fin T) (i j : Fin N) (neg : Bool)
  | sepLeft (t : Fin T) (i j : Fin N) (k : Fin 4)
  | sepRight (t : Fin T) (i j : Fin N) (k : Fin 4)
  | momentEq (t : Fin T) (i : Fin N) (neg : Bool)
  deriving DecidableEq

/-- Per-step per-item fiber of nonlinear constraints. -/
abbrev ShelfNonlinLocal (N : ℕ) : Type :=
  (((Fin 2 × Fin 2 × Bool) ⊕ Bool) ⊕ ((Fin 2 × Fin 2 × Bool) ⊕ Bool)) ⊕
    (Fin N × (Bool ⊕ (Fin 4 ⊕ Fin 4)))

/-- Equivalence between `ShelfNonlinConstraintIdx N T` and `(Fin T × Fin N) × ShelfNonlinLocal N`.
-/
def shelfNonlinIdxEquiv (N T : ℕ) :
    ShelfNonlinConstraintIdx N T ≃ (Fin T × Fin N) × ShelfNonlinLocal N where
  toFun
    | .rotOrth t i r c neg => ((t, i), Sum.inl (Sum.inl (Sum.inl (r, c, neg))))
    | .rotDet t i neg => ((t, i), Sum.inl (Sum.inl (Sum.inr neg)))
    | .rotParam t i r c neg => ((t, i), Sum.inl (Sum.inr (Sum.inl (r, c, neg))))
    | .momentEq t i neg => ((t, i), Sum.inl (Sum.inr (Sum.inr neg)))
    | .sepUnit t i j neg => ((t, i), Sum.inr (j, Sum.inl neg))
    | .sepLeft t i j k => ((t, i), Sum.inr (j, Sum.inr (Sum.inl k)))
    | .sepRight t i j k => ((t, i), Sum.inr (j, Sum.inr (Sum.inr k)))
  invFun
    | ((t, i), Sum.inl (Sum.inl (Sum.inl (r, c, neg)))) => .rotOrth t i r c neg
    | ((t, i), Sum.inl (Sum.inl (Sum.inr neg))) => .rotDet t i neg
    | ((t, i), Sum.inl (Sum.inr (Sum.inl (r, c, neg)))) => .rotParam t i r c neg
    | ((t, i), Sum.inl (Sum.inr (Sum.inr neg))) => .momentEq t i neg
    | ((t, i), Sum.inr (j, Sum.inl neg)) => .sepUnit t i j neg
    | ((t, i), Sum.inr (j, Sum.inr (Sum.inl k))) => .sepLeft t i j k
    | ((t, i), Sum.inr (j, Sum.inr (Sum.inr k))) => .sepRight t i j k
  left_inv idx := by cases idx <;> rfl
  right_inv s := by
    rcases s with ⟨⟨t, i⟩, ((⟨r, c, neg⟩ | neg) | (⟨r, c, neg⟩ | neg)) | ⟨j, neg | (k | k)⟩⟩ <;> rfl

instance instFintypeShelfNonlinConstraintIdx (N T : ℕ) : Fintype (ShelfNonlinConstraintIdx N T) :=
  Fintype.ofEquiv _ (shelfNonlinIdxEquiv N T).symm

/-- Number of mixed-integer nonlinear inequality rows `T * N * (20 + 10 * N)` in
`shelfMinlpProblem`. -/
def shelfNonlinCount (N T : ℕ) : ℕ := T * N * (20 + 10 * N)
theorem shelfNonlinCount_def (N T : ℕ) : shelfNonlinCount N T = T * N * (20 + 10 * N) := rfl

theorem card_shelfNonlinConstraintIdx (N T : ℕ) :
    Fintype.card (ShelfNonlinConstraintIdx N T) = shelfNonlinCount N T := by
  rw [shelfNonlinCount_def, Fintype.card_congr (shelfNonlinIdxEquiv N T)]
  simp only [ShelfNonlinLocal, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool]; ring

/-- Canonical index bijection `ShelfNonlinConstraintIdx N T ≃ Fin (shelfNonlinCount N T)`. -/
noncomputable def shelfNonlinFinEquiv (N T : ℕ) :
    ShelfNonlinConstraintIdx N T ≃ Fin (shelfNonlinCount N T) :=
  Fintype.equivOfCardEq ((card_shelfNonlinConstraintIdx N T).trans (Fintype.card_fin _).symm)

/-- Signed equality residual `±u` encoding scalar equality `u = 0` via two inequalities `≤ 0`. -/
def shelfSignedResidual (neg : Bool) (u : ℝ) : ℝ := if neg then -u else u

private theorem shelfSignedResidual_nonpos_iff {u : ℝ} :
    (∀ neg : Bool, shelfSignedResidual neg u ≤ 0) ↔ u = 0 := by
  rw [Bool.forall_bool]; simp only [shelfSignedResidual, Bool.false_eq_true, ↓reduceIte]
  exact ⟨fun ⟨hpos, hneg⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Evaluates a convex-block constraint row on `plan : ShelfTrajectoryPlan N T`. -/
noncomputable def shelfConvEval {N T : ℕ} (S : ShelfTaskSpec N) (plan : ShelfTrajectoryPlan N T) :
    ShelfConvConstraintIdx N T → ℝ
  | .vertexEq t i k c neg =>
      shelfSignedResidual neg
        (plan.v t i k c - rectVertex (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i) k c)
  | .shelfBound t i k side =>
      match side with
      | ⟨0, _⟩ => -plan.v t i k 0 | ⟨1, _⟩ => plan.v t i k 0 - S.W
      | ⟨2, _⟩ => -plan.v t i k 1 | ⟨3, _⟩ => plan.v t i k 1 - S.H
  | .rightSideUp t i => -plan.R t i 0 0
  | .angleBound t i upper =>
      if upper then plan.θ t i - Real.pi / 2 else -(Real.pi / 2) - plan.θ t i
  | .forceEq t i c neg =>
      shelfSignedResidual neg
        (((∑ j : Fin N, (plan.fOut t i j + plan.fIn t i j)) + plan.fGround t i) c - S.grav i c)
  | .robustBound t i upper =>
      if upper then
        plan.θ t i - (Real.pi / 2) * contactActivitySum (plan.zPair t) (plan.zGround t) i
      else -((Real.pi / 2) * contactActivitySum (plan.zPair t) (plan.zGround t) i) - plan.θ t i

/-- Evaluates a nonlinear-block constraint row on `plan : ShelfTrajectoryPlan N T`. -/
noncomputable def shelfNonlinEval {N T : ℕ} (S : ShelfTaskSpec N) (plan : ShelfTrajectoryPlan N T) :
    ShelfNonlinConstraintIdx N T → ℝ
  | .rotOrth t i r c neg => shelfSignedResidual neg (((plan.R t i)ᵀ * plan.R t i - 1) r c)
  | .rotDet t i neg => shelfSignedResidual neg ((plan.R t i).det - 1)
  | .rotParam t i r c neg => shelfSignedResidual neg ((plan.R t i - rotMat (plan.θ t i)) r c)
  | .sepUnit t i j neg =>
      if i = j then 0
      else shelfSignedResidual neg (⟪plan.sepNormal t i j, plan.sepNormal t i j⟫_ℝ - 1)
  | .sepLeft t i j k =>
      if i = j then 0
      else ⟪plan.sepNormal t i j,
          rectVertex (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i) k⟫_ℝ -
        plan.sepOffset t i j + (1 - plan.zPair t i j) * S.δ
  | .sepRight t i j k =>
      if i = j then 0
      else plan.sepOffset t i j + (1 - plan.zPair t i j) * S.δ -
        ⟪plan.sepNormal t i j,
          rectVertex (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j) k⟫_ℝ
  | .momentEq t i neg =>
      shelfSignedResidual neg
        ((∑ j : Fin N, planarCross (plan.rOut t i j) (plan.fOut t i j)) +
          (∑ j : Fin N, planarCross (plan.rIn t i j) (plan.fIn t i j)) +
          planarCross (plan.rGround t i) (plan.fGround t i))

/-- Canonical `MinlpProblem` embedding of the `N`-item `T`-step bookshelf task-planning problem. -/
noncomputable def shelfMinlpProblem {N T : ℕ} (S : ShelfTaskSpec N) :
    MinlpProblem (shelfContDim N T) (shelfBinDim N T)
      (shelfConvCount N T) (shelfNonlinCount N T) where
  fObj y := shelfPlanObjective S (decodeShelfPlan y)
  fConv m y := shelfConvEval S (decodeShelfPlan y) ((shelfConvFinEquiv N T).symm m)
  bNonlin r y := shelfNonlinEval S (decodeShelfPlan y) ((shelfNonlinFinEquiv N T).symm r)

theorem shelfMinlpProblem_def {N T : ℕ} (S : ShelfTaskSpec N) :
    shelfMinlpProblem (T := T) S =
      { fObj := fun y ↦ shelfPlanObjective S (decodeShelfPlan y)
        fConv := fun m y ↦ shelfConvEval S (decodeShelfPlan y) ((shelfConvFinEquiv N T).symm m)
        bNonlin := fun r y ↦
          shelfNonlinEval S (decodeShelfPlan y) ((shelfNonlinFinEquiv N T).symm r) } := rfl

@[simp, grind =] theorem shelfMinlpProblem_fObj_apply {N T : ℕ} (S : ShelfTaskSpec N)
    (y : PrimalVec (shelfContDim N T) (shelfBinDim N T)) :
    (shelfMinlpProblem S).fObj y = shelfPlanObjective S (decodeShelfPlan y) := rfl

/-- Evaluating `(shelfMinlpProblem S).fObj` on `encodeShelfPlan plan` recovers
`shelfPlanObjective S plan`. -/
@[grind =] theorem shelfMinlpProblem_fObj_encodeShelfPlan {N T : ℕ} (S : ShelfTaskSpec N)
    (plan : ShelfTrajectoryPlan N T) :
    (shelfMinlpProblem S).fObj (encodeShelfPlan plan) = shelfPlanObjective S plan := by simp

private theorem shelf_isBinaryVec_iff {N T : ℕ}
    {y : PrimalVec (shelfContDim N T) (shelfBinDim N T)} :
    Optimization.IsBinaryVec (WithLp.ofLp (binPart y)) ↔
      ∀ t : Fin T,
        (∀ i j : Fin N, Optimization.IsBinary ((decodeShelfPlan y).zPair t i j)) ∧
          ∀ i : Fin N, Optimization.IsBinary ((decodeShelfPlan y).zGround t i) := by
  let eB := shelfBinFinEquiv N T; rw [Optimization.isBinaryVec_iff]
  refine ⟨fun hall t ↦ ⟨fun i j ↦ hall (eB (.zPair t i j)), fun i ↦ hall (eB (.zGround t i))⟩, ?_⟩
  intro hall k; obtain ⟨idx, rfl⟩ := eB.surjective k
  rcases idx with ⟨t, i, j⟩ | ⟨t, i⟩
  · exact (hall t).1 i j
  · exact (hall t).2 i

private theorem shelf_fConv_nonpos_iff {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} :
    (∀ idx : ShelfConvConstraintIdx N T, shelfConvEval S plan idx ≤ 0) ↔
      ∀ t : Fin T,
        (∀ (i : Fin N) (k : Fin 4),
          plan.v t i k =
            rectVertex (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i) k) ∧
        (∀ i : Fin N, VerticesInShelf S.W S.H (plan.v t i)) ∧
        (∀ i : Fin N, IsRightSideUp (plan.R t i)) ∧
        (∀ i : Fin N, plan.θ t i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
        (∀ i : Fin N, (∑ j : Fin N, (plan.fOut t i j + plan.fIn t i j)) + plan.fGround t i =
          S.grav i) ∧
        IsUprightRobustLinear (plan.zPair t) (plan.zGround t) (plan.θ t) := by
  constructor
  · intro hall t
    refine ⟨fun i k ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext c; exact sub_eq_zero.mp (shelfSignedResidual_nonpos_iff.mp
        (fun neg ↦ hall (.vertexEq t i k c neg)))
    · rw [verticesInShelf_iff]; intro k; rw [mem_bookShelf_iff, Set.mem_Icc, Set.mem_Icc]
      have h0 := hall (.shelfBound t i k 0); have h1 := hall (.shelfBound t i k 1)
      have h2 := hall (.shelfBound t i k 2); have h3 := hall (.shelfBound t i k 3)
      simp only [shelfConvEval] at h0 h1 h2 h3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rw [isRightSideUp_iff]; have h := hall (.rightSideUp t i)
      simp only [shelfConvEval] at h; linarith
    · rw [Set.mem_Icc]
      have hlo := hall (.angleBound t i false); have hhi := hall (.angleBound t i true)
      simp only [shelfConvEval, Bool.false_eq_true, ↓reduceIte] at hlo hhi
      exact ⟨by linarith, by linarith⟩
    · ext c; exact sub_eq_zero.mp (shelfSignedResidual_nonpos_iff.mp
        (fun neg ↦ hall (.forceEq t i c neg)))
    · have hlo := hall (.robustBound t i false); have hhi := hall (.robustBound t i true)
      simp only [shelfConvEval, Bool.false_eq_true, ↓reduceIte] at hlo hhi
      exact ⟨by linarith, by linarith⟩
  · intro hall idx
    rcases idx with ⟨t, i, k, c, neg⟩ | ⟨t, i, k, side⟩ | ⟨t, i⟩ | ⟨t, i, upper⟩ |
      ⟨t, i, c, neg⟩ | ⟨t, i, upper⟩
    · obtain ⟨hv, -, -, -, -, -⟩ := hall t
      exact (shelfSignedResidual_nonpos_iff.mpr (by rw [hv i k, sub_self])) neg
    · obtain ⟨-, hsh, -, -, -, -⟩ := hall t
      have hk := (verticesInShelf_iff.mp (hsh i)) k
      rw [mem_bookShelf_iff, Set.mem_Icc, Set.mem_Icc] at hk
      fin_cases side <;> simp only [shelfConvEval] <;> linarith [hk.1.1, hk.1.2, hk.2.1, hk.2.2]
    · obtain ⟨-, -, hup, -, -, -⟩ := hall t
      have h := isRightSideUp_iff.mp (hup i); simp only [shelfConvEval]; linarith
    · obtain ⟨-, -, -, hθ, -, -⟩ := hall t
      obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp (hθ i)
      cases upper <;> simp only [shelfConvEval, Bool.false_eq_true, ↓reduceIte] <;> linarith
    · obtain ⟨-, -, -, -, hf, -⟩ := hall t
      exact (shelfSignedResidual_nonpos_iff.mpr (by rw [hf i, sub_self])) neg
    · obtain ⟨-, -, -, -, -, hrob⟩ := hall t
      obtain ⟨hlo, hhi⟩ := (isUprightRobustLinear_iff.mp hrob) i
      cases upper <;> simp only [shelfConvEval, Bool.false_eq_true, ↓reduceIte] <;> linarith

private theorem shelf_bNonlin_nonpos_iff {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} :
    (∀ idx : ShelfNonlinConstraintIdx N T, shelfNonlinEval S plan idx ≤ 0) ↔
      ∀ t : Fin T,
        (∀ i : Fin N, IsProperRotation (plan.R t i)) ∧
        (∀ i : Fin N, plan.R t i = rotMat (plan.θ t i)) ∧
        (∀ i j : Fin N, i ≠ j → AreRectsSeparated
            (plan.x t i) (plan.R t i) (S.itemWidth i) (S.itemHeight i)
            (plan.x t j) (plan.R t j) (S.itemWidth j) (S.itemHeight j)
            (plan.sepNormal t i j) (plan.sepOffset t i j) S.δ (plan.zPair t i j)) ∧
        ∀ i : Fin N,
          (∑ j : Fin N, planarCross (plan.rOut t i j) (plan.fOut t i j)) +
            (∑ j : Fin N, planarCross (plan.rIn t i j) (plan.fIn t i j)) +
            planarCross (plan.rGround t i) (plan.fGround t i) = 0 := by
  constructor
  · intro hall t
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [isProperRotation_iff]
      refine ⟨?_, sub_eq_zero.mp (shelfSignedResidual_nonpos_iff.mp
        (fun neg ↦ hall (.rotDet t i neg)))⟩
      ext r c; exact sub_eq_zero.mp (shelfSignedResidual_nonpos_iff.mp
        (fun neg ↦ hall (.rotOrth t i r c neg)))
    · ext r c; exact sub_eq_zero.mp (shelfSignedResidual_nonpos_iff.mp
        (fun neg ↦ hall (.rotParam t i r c neg)))
    · rw [areRectsSeparated_iff]
      refine ⟨isUnitNormal_iff.mpr (sub_eq_zero.mp
          (shelfSignedResidual_nonpos_iff.mp fun neg ↦ ?_)), fun k ↦ ?_, fun k ↦ ?_⟩
      · simpa only [shelfNonlinEval, ite_eq_right_iff.mpr fun h ↦ absurd h hij] using
          hall (.sepUnit t i j neg)
      · have hl := hall (.sepLeft t i j k)
        simp only [shelfNonlinEval, ite_eq_right_iff.mpr fun h ↦ absurd h hij] at hl; linarith
      · have hr := hall (.sepRight t i j k)
        simp only [shelfNonlinEval, ite_eq_right_iff.mpr fun h ↦ absurd h hij] at hr; linarith
    · exact shelfSignedResidual_nonpos_iff.mp (fun neg ↦ hall (.momentEq t i neg))
  · intro hall idx
    rcases idx with ⟨t, i, r, c, neg⟩ | ⟨t, i, neg⟩ | ⟨t, i, r, c, neg⟩ | ⟨t, i, j, neg⟩ |
      ⟨t, i, j, k⟩ | ⟨t, i, j, k⟩ | ⟨t, i, neg⟩
    · obtain ⟨hprop, -, -, -⟩ := hall t
      have horth := (isProperRotation_iff.mp (hprop i)).1
      exact (shelfSignedResidual_nonpos_iff.mpr (by rw [horth, sub_self]; rfl)) neg
    · obtain ⟨hprop, -, -, -⟩ := hall t
      have hdet := (isProperRotation_iff.mp (hprop i)).2
      exact (shelfSignedResidual_nonpos_iff.mpr (by rw [hdet, sub_self])) neg
    · obtain ⟨-, hparam, -, -⟩ := hall t
      exact (shelfSignedResidual_nonpos_iff.mpr (by rw [hparam i, sub_self]; rfl)) neg
    · simp only [shelfNonlinEval]; split_ifs with hij
      · exact le_rfl
      · obtain ⟨-, -, hsep, -⟩ := hall t
        have hunit := isUnitNormal_iff.mp (areRectsSeparated_iff.mp (hsep i j hij)).1
        exact (shelfSignedResidual_nonpos_iff.mpr (by rw [hunit, sub_self])) neg
    · simp only [shelfNonlinEval]; split_ifs with hij
      · exact le_rfl
      · obtain ⟨-, -, hsep, -⟩ := hall t
        linarith [(areRectsSeparated_iff.mp (hsep i j hij)).2.1 k]
    · simp only [shelfNonlinEval]; split_ifs with hij
      · exact le_rfl
      · obtain ⟨-, -, hsep, -⟩ := hall t
        linarith [(areRectsSeparated_iff.mp (hsep i j hij)).2.2 k]
    · obtain ⟨-, -, -, hmom⟩ := hall t
      exact (shelfSignedResidual_nonpos_iff.mpr (hmom i)) neg

/-- **Exact MINLP embedding equivalence**: `y` is MINLP-feasible for `shelfMinlpProblem S` if and
only if `decodeShelfPlan y` satisfies `IsShelfPlanFeasible S`. -/
theorem isMinlpFeasible_shelfMinlpProblem_iff {N T : ℕ} {S : ShelfTaskSpec N}
    {y : PrimalVec (shelfContDim N T) (shelfBinDim N T)} :
    IsMinlpFeasible (shelfMinlpProblem S) y ↔ IsShelfPlanFeasible S (decodeShelfPlan y) := by
  have hConv : (∀ m, (shelfMinlpProblem S).fConv m y ≤ 0) ↔
      ∀ idx, shelfConvEval S (decodeShelfPlan y) idx ≤ 0 :=
    ⟨fun h idx ↦ by simpa [shelfMinlpProblem] using h (shelfConvFinEquiv N T idx),
      fun h m ↦ h ((shelfConvFinEquiv N T).symm m)⟩
  have hNonlin : (∀ r, (shelfMinlpProblem S).bNonlin r y ≤ 0) ↔
      ∀ idx, shelfNonlinEval S (decodeShelfPlan y) idx ≤ 0 :=
    ⟨fun h idx ↦ by simpa [shelfMinlpProblem] using h (shelfNonlinFinEquiv N T idx),
      fun h r ↦ h ((shelfNonlinFinEquiv N T).symm r)⟩
  rw [isMinlpFeasible_iff, hConv, hNonlin, shelf_isBinaryVec_iff, shelf_fConv_nonpos_iff,
    shelf_bNonlin_nonpos_iff]
  constructor
  · rintro ⟨hbin, hconv, hnonlin⟩ t
    obtain ⟨hzP, hzG⟩ := hbin t; obtain ⟨hv, hsh, hup, hθ, hF, hrobLin⟩ := hconv t
    obtain ⟨hprop, hparam, hsep, hM⟩ := hnonlin t
    exact ⟨⟨hzP, hzG⟩, hv, hsh, ⟨hprop, hup, hθ, hparam⟩, hsep,
      isSingleEnvEquilibrium_iff.mpr fun i ↦ ⟨hF i, hM i⟩, hrobLin.isUprightRobust⟩
  · intro hfeas; refine ⟨fun t ↦ (hfeas t).1, fun t ↦ ?_, fun t ↦ ?_⟩
    · have ht := hfeas t
      exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1.2.1, ht.2.2.2.1.2.2.1,
        fun i ↦ ((isSingleEnvEquilibrium_iff.mp ht.2.2.2.2.2.1) i).1, hfeas.isUprightRobustLinear t⟩
    · have ht := hfeas t
      exact ⟨ht.2.2.2.1.1, ht.2.2.2.1.2.2.2, ht.2.2.2.2.1,
        fun i ↦ ((isSingleEnvEquilibrium_iff.mp ht.2.2.2.2.2.1) i).2⟩

/-- Encoding-side MINLP feasibility equivalence for `plan : ShelfTrajectoryPlan N T`. -/
@[grind =] theorem isMinlpFeasible_encodeShelfPlan_iff {N T : ℕ} {S : ShelfTaskSpec N}
    {plan : ShelfTrajectoryPlan N T} :
    IsMinlpFeasible (shelfMinlpProblem S) (encodeShelfPlan plan) ↔ IsShelfPlanFeasible S plan := by
  rw [isMinlpFeasible_shelfMinlpProblem_iff, decodeShelfPlan_encodeShelfPlan]

/-- MPCC complementarity reformulation feasibility equivalence for `shelfMinlpProblem S`. -/
theorem isMpccFeasible_shelfMinlpProblem_iff {N T : ℕ} {S : ShelfTaskSpec N}
    {y : PrimalVec (shelfContDim N T) (shelfBinDim N T)} :
    IsMpccFeasible (shelfMinlpProblem S) y ↔ IsShelfPlanFeasible S (decodeShelfPlan y) := by
  rw [isMpccFeasible_iff_isMinlpFeasible, isMinlpFeasible_shelfMinlpProblem_iff]

/-- For every nonempty bookshelf horizon (`0 < N`, `0 < T`), the MPCC complementarity constraints
of `shelfMinlpProblem S` have empty strict Slater interior. -/
theorem shelf_mpcc_strict_slater_empty {N T : ℕ} (hN : 0 < N) (hT : 0 < T) :
    {z : Fin (shelfBinDim N T) → ℝ | (∀ k, 0 < z k ∧ z k < 1) ∧ ∀ k, z k * (1 - z k) < 0} = ∅ :=
  mpcc_strict_slater_empty (shelfBinDim_pos hN hT)

private theorem shelfSignedResidual_affine (neg : Bool) {a b u₁ u₂ : ℝ} :
    shelfSignedResidual neg (a * u₁ + b * u₂) =
      a * shelfSignedResidual neg u₁ + b * shelfSignedResidual neg u₂ := by
  cases neg <;> simp only [shelfSignedResidual, Bool.false_eq_true, ↓reduceIte]; ring

private theorem forceSum_comb {N : ℕ} (fOut₁ fIn₁ fOut₂ fIn₂ : Fin N → EuclideanSpace ℝ (Fin 2))
    (fg₁ fg₂ : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    (∑ j : Fin N, ((a • fOut₁ j + b • fOut₂ j) + (a • fIn₁ j + b • fIn₂ j))) + (a • fg₁ + b • fg₂) =
      a • ((∑ j : Fin N, (fOut₁ j + fIn₁ j)) + fg₁) +
        b • ((∑ j : Fin N, (fOut₂ j + fIn₂ j)) + fg₂) := by
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add]; abel

private theorem shelfConvEval_affine {N T : ℕ} (S : ShelfTaskSpec N)
    (idx : ShelfConvConstraintIdx N T)
    (y₁ y₂ : PrimalVec (shelfContDim N T) (shelfBinDim N T)) {a b : ℝ} (hab : a + b = 1) :
    shelfConvEval S (decodeShelfPlan (a • y₁ + b • y₂)) idx =
      a * shelfConvEval S (decodeShelfPlan y₁) idx +
        b * shelfConvEval S (decodeShelfPlan y₂) idx := by
  let p₁ := decodeShelfPlan y₁; let p₂ := decodeShelfPlan y₂
  rcases idx with ⟨t, i, k, c, neg⟩ | ⟨t, i, k, side⟩ | ⟨t, i⟩ | ⟨t, i, upper⟩ |
    ⟨t, i, c, neg⟩ | ⟨t, i, upper⟩
  · simp only [shelfConvEval, decode_comb_v, decode_comb_x, decode_comb_R, Pi.add_apply,
      Pi.smul_apply]
    let w := S.itemWidth i; let h := S.itemHeight i
    have hrv : rectVertex (a • p₁.x t i + b • p₂.x t i) (a • p₁.R t i + b • p₂.R t i) w h k =
        a • rectVertex (p₁.x t i) (p₁.R t i) w h k +
          b • rectVertex (p₂.x t i) (p₂.R t i) w h k := by
      simp only [rectVertex_def]
      have hlin := (itemVertexLinearMap (rectOffset w h k)).map_add
        (a • (p₁.x t i, p₁.R t i)) (b • (p₂.x t i, p₂.R t i))
      rw [map_smul, map_smul] at hlin; simpa using hlin
    rw [hrv]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show a * p₁.v t i k c + b * p₂.v t i k c -
          (a * rectVertex (p₁.x t i) (p₁.R t i) w h k c +
            b * rectVertex (p₂.x t i) (p₂.R t i) w h k c) =
        a * (p₁.v t i k c - rectVertex (p₁.x t i) (p₁.R t i) w h k c) +
          b * (p₂.v t i k c - rectVertex (p₂.x t i) (p₂.R t i) w h k c) by ring]
    exact shelfSignedResidual_affine neg
  · fin_cases side <;> simp only [shelfConvEval, decode_comb_v, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · ring
    · (conv_lhs => rw [← one_mul S.W, ← hab]); ring
    · ring
    · (conv_lhs => rw [← one_mul S.H, ← hab]); ring
  · simp only [shelfConvEval, decode_comb_R, Pi.add_apply, Pi.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · cases upper <;> simp only [shelfConvEval, decode_comb_θ, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;>
      (conv_lhs => rw [← one_mul (Real.pi / 2), ← hab]) <;> ring
  · simp only [shelfConvEval, decode_comb_fOut, decode_comb_fIn, decode_comb_fGround,
      Pi.add_apply, Pi.smul_apply]; rw [forceSum_comb]
    set U₁ : EuclideanSpace ℝ (Fin 2) := (∑ j, (p₁.fOut t i j + p₁.fIn t i j)) + p₁.fGround t i
    set U₂ : EuclideanSpace ℝ (Fin 2) := (∑ j, (p₂.fOut t i j + p₂.fIn t i j)) + p₂.fGround t i
    have hcoord : (a • U₁ + b • U₂) c - S.grav i c =
        a * (U₁ c - S.grav i c) + b * (U₂ c - S.grav i c) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      (conv_lhs => rw [← one_mul (S.grav i c), ← hab]); ring
    rw [hcoord]; exact shelfSignedResidual_affine neg
  · have hact : contactActivitySum
        (a • p₁.zPair t + b • p₂.zPair t) (a • p₁.zGround t + b • p₂.zGround t) i =
        a * contactActivitySum (p₁.zPair t) (p₁.zGround t) i +
          b * contactActivitySum (p₂.zPair t) (p₂.zGround t) i := by
      have hlin := (contactActivitySumLinearMap N i).map_add
        (a • (p₁.zPair t, p₁.zGround t)) (b • (p₂.zPair t, p₂.zGround t))
      rw [map_smul, map_smul] at hlin; simpa using hlin
    cases upper <;> simp only [shelfConvEval, decode_comb_θ, decode_comb_zPair, decode_comb_zGround,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;>
      rw [hact] <;> ring

/-- Every row of `(shelfMinlpProblem S).fConv` is globally convex on `PrimalVec`. -/
theorem convexOn_shelfMinlpProblem_fConv {N T : ℕ} (S : ShelfTaskSpec N)
    (m : Fin (shelfConvCount N T)) :
    ConvexOn ℝ Set.univ ((shelfMinlpProblem (T := T) S).fConv m) :=
  ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ le_of_eq (by
    simp only [shelfMinlpProblem_def, smul_eq_mul]; exact shelfConvEval_affine S _ y₁ y₂ hab)⟩

/-- **MICP convexity property of `shelfMinlpProblem`**: relaxing binary variables to `[0, 1]` yields
a genuinely convex constraint family `fConv`. -/
theorem isMicpProperty_shelfMinlpProblem {N T : ℕ} (S : ShelfTaskSpec N) :
    IsMicpProperty (shelfMinlpProblem (T := T) S) :=
  isMicpProperty_iff.mpr fun m ↦
    (convexOn_shelfMinlpProblem_fConv S m).subset (Set.subset_univ _)
      (convex_unitIntervalBinSet _ _)

/-- Convexity of the continuous MICP relaxation feasible set of `shelfMinlpProblem S`. -/
theorem convex_shelfMicpRelaxSet {N T : ℕ} (S : ShelfTaskSpec N) :
    Convex ℝ {y | IsMicpRelaxFeasible (shelfMinlpProblem (T := T) S) y} :=
  convex_micpRelaxFeasibleSet (isMicpProperty_shelfMinlpProblem S)

/-- Global convexity of `(shelfMinlpProblem S).fObj` under positive semidefinite weights `Wx, Wθ`.
-/
theorem convexOn_shelfMinlpProblem_fObj {N T : ℕ} {S : ShelfTaskSpec N}
    (hWx : S.Wx.PosSemidef) (hWθ : S.Wθ.PosSemidef) :
    ConvexOn ℝ Set.univ (shelfMinlpProblem (T := T) S).fObj := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  simp only [shelfMinlpProblem_fObj_apply, shelfPlanObjective_def, decode_comb_x, decode_comb_R,
    smul_eq_mul]
  exact (convexOn_totalInsertionCost hWx hWθ S.x₀ S.R₀).2
    (x := ((decodeShelfPlan y₁).x, (decodeShelfPlan y₁).R))
    (y := ((decodeShelfPlan y₂).x, (decodeShelfPlan y₂).R)) trivial trivial ha hb hab

end Papers.arxiv_2312_13472
