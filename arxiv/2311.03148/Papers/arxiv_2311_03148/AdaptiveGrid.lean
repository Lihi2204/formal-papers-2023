module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rebecca Richter, Alberto De Marchi, Matthias Gerdts, "Collision Avoidance using Iterative Dynamic
and Nonlinear Programming with Adaptive Grid Refinements", arXiv:2311.03148,
https://arxiv.org/abs/2311.03148 (DOI: 10.23919/ECC64448.2024.10591064). Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical problem formulations, operators, and structural properties translated
and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2311_03148/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Positivity

/-!
# Adaptive State-Space Grids and Cube-Grid Refinements (`arXiv:2311.03148`)

Formalization of the adaptive state-space grid cell selection, grid refinement operator, and
`d`-dimensional axis-aligned cube-grid instantiation (`CubeCell`) from Section 4
(`Text/splitting.tex`, Equation (6)) and Section 5 (`Text/numerical_tests.tex`,
Table I) of Richter, De Marchi, and Gerdts, *Collision Avoidance using Iterative
Dynamic and Nonlinear Programming with Adaptive Grid Refinements* (`arXiv:2311.03148`).

## Main declarations

* **Abstract cell selection & adaptive grid refinement**:
  - `Papers.arxiv_2311_03148.splittingCellSet`, `Papers.arxiv_2311_03148.splittingCellSet_def`,
    `Papers.arxiv_2311_03148.mem_splittingCellSet_iff`,
    `Papers.arxiv_2311_03148.splittingCellSet_interior_iff`.
  - `Papers.arxiv_2311_03148.splittingCellFinset`,
    `Papers.arxiv_2311_03148.mem_splittingCellFinset_iff`,
    `Papers.arxiv_2311_03148.coe_splittingCellFinset`.
  - `Papers.arxiv_2311_03148.refineGrid`, `Papers.arxiv_2311_03148.literalRefineGrid`,
    `Papers.arxiv_2311_03148.subset_refineGrid`,
    `Papers.arxiv_2311_03148.split_subset_refineGrid_of_mem`,
    `Papers.arxiv_2311_03148.mem_splittingCellSet_of_mem_waypoints`,
    `Papers.arxiv_2311_03148.split_subset_refineGrid_of_waypoint`,
    `Papers.arxiv_2311_03148.erratum_literal_grid_update_empty`.
* **Concrete `d`-dimensional cube-grid structure**:
  - `Papers.arxiv_2311_03148.CubeCell`, `Papers.arxiv_2311_03148.CubeCell.toSet`,
    `Papers.arxiv_2311_03148.CubeCell.midpoint`, `Papers.arxiv_2311_03148.CubeCell.child`,
    `Papers.arxiv_2311_03148.CubeCell.splitPoints`, and structural theorems `child_lower_lt`,
    `midpoint_mem`, `child_subset`, `mem_child_exists`, `child_width_eq_half`,
    `child_midpoint_injective`, `child_midpoint_ne_midpoint`.
* **Uniform dyadic cell locator & Section 5 3D witness**:
  - `Papers.arxiv_2311_03148.dyadicCellIdx`, `Papers.arxiv_2311_03148.dyadicCell`,
    `Papers.arxiv_2311_03148.dyadicCell_width_eq`, `Papers.arxiv_2311_03148.dyadicCell_subset`,
    `Papers.arxiv_2311_03148.mem_dyadicCell_dyadicCellIdx_of_mem_box`.
  - `Papers.arxiv_2311_03148.section5StateBox`,
    `Papers.arxiv_2311_03148.exists_cubeGrid_3d_refinement_witness`.

## Source correspondence

* Section 4 (`Text/splitting.tex`, lines 7–34, Equation (6)):
  `Papers.arxiv_2311_03148.splittingCellSet`, `Papers.arxiv_2311_03148.splittingCellFinset`,
  `Papers.arxiv_2311_03148.refineGrid`, `Papers.arxiv_2311_03148.literalRefineGrid`,
  `Papers.arxiv_2311_03148.erratum_literal_grid_update_empty`.
* Section 4 (`Text/splitting.tex`, line 10) and Section 5 (`Text/numerical_tests.tex`, line 90,
  Table I): `Papers.arxiv_2311_03148.CubeCell`,
  `Papers.arxiv_2311_03148.dyadicCellIdx`,
  `Papers.arxiv_2311_03148.dyadicCell`, `Papers.arxiv_2311_03148.section5StateBox`,
  `Papers.arxiv_2311_03148.exists_cubeGrid_3d_refinement_witness`.

## Formalization notes

* **Empty splitting set in the formal grid update** (`Text/splitting.tex`, line 31): the displayed
  update writes $\mathbb{G}_w^j \gets \bigcup_{c \in \mathbb{K}_w^j} \mathcal{S}_w^j(c)$, whereas
  line 9 describes $\mathcal{S}_w^j$ as returning the grid extended by the points from splitting
  cell $c$. If $\mathcal{S}_w^j(c)$ returns only the newly added splitting points and
  $\mathbb{K}_w^j = \emptyset$, the literal union (`literalRefineGrid`) collapses the grid to
  $\emptyset$, whereas `refineGrid G K split` preserves `G`
  (`Papers.arxiv_2311_03148.erratum_literal_grid_update_empty`).
* **Boundary time indices in Equation (6)** (`Text/splitting.tex`, line 27): the
  formula uses $\tau_{j-1}$ and $\tau_{j+1}$ for $j = 0, \dots, M$; in `splittingCellSet`, these
  are clamped to `0` at $j = 0$ and `M` at $j = M$, agreeing with the literal endpoints on all
  interior steps `0 < j.1 ∧ j.1 < M` (`Papers.arxiv_2311_03148.splittingCellSet_interior_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2311_03148

/-! ### 1. Abstract State-Grid Cell Selection and Refinement -/

/-- The set of state-grid cells selected for adaptive refinement at discrete time index `j`
relative to time grid `τ` and infeasible waypoint set `waypoints : Set (ℝ × W)`. A cell `c` is
selected whenever some `(t, w) ∈ waypoints` maps to `c = cellOf w` with `t` in the clamped
time window `[τ_{j-1}, τ_{j+1}]`. -/
def splittingCellSet {M : ℕ} {W C : Type*} (cellOf : W → C) (τ : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) (waypoints : Set (ℝ × W)) : Set C :=
  {c | ∃ p ∈ waypoints, c = cellOf p.2 ∧
    p.1 ∈ Set.Icc (τ ⟨j.1 - 1, by have := j.isLt; omega⟩)
      (τ ⟨min (j.1 + 1) M, by omega⟩)}

/-- Definitional expansion of `splittingCellSet`. -/
theorem splittingCellSet_def {M : ℕ} {W C : Type*} (cellOf : W → C) (τ : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) (waypoints : Set (ℝ × W)) :
    splittingCellSet cellOf τ j waypoints =
      {c | ∃ p ∈ waypoints, c = cellOf p.2 ∧
        p.1 ∈ Set.Icc (τ ⟨j.1 - 1, by have := j.isLt; omega⟩)
          (τ ⟨min (j.1 + 1) M, by omega⟩)} :=
  rfl

@[simp, grind =]
theorem mem_splittingCellSet_iff {M : ℕ} {W C : Type*} (cellOf : W → C) (τ : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) (waypoints : Set (ℝ × W)) (c : C) :
    c ∈ splittingCellSet cellOf τ j waypoints ↔
      ∃ p ∈ waypoints, c = cellOf p.2 ∧
        p.1 ∈ Set.Icc (τ ⟨j.1 - 1, by have := j.isLt; omega⟩)
          (τ ⟨min (j.1 + 1) M, by omega⟩) :=
  Iff.rfl

/-- For an interior time index `0 < j.1` and `j.1 < M`, membership in `splittingCellSet` uses the
exact un-clamped endpoints `τ_{j-1}` and `τ_{j+1}`. -/
theorem splittingCellSet_interior_iff {M : ℕ} {W C : Type*} (cellOf : W → C)
    (τ : Fin (M + 1) → ℝ) (j : Fin (M + 1)) (waypoints : Set (ℝ × W))
    (hj : 0 < j.1 ∧ j.1 < M) (c : C) :
    c ∈ splittingCellSet cellOf τ j waypoints ↔
      ∃ p ∈ waypoints, c = cellOf p.2 ∧
        p.1 ∈ Set.Icc (τ ⟨j.1 - 1, by omega⟩) (τ ⟨j.1 + 1, by omega⟩) := by
  have hmin : (⟨min (j.1 + 1) M, by omega⟩ : Fin (M + 1)) = ⟨j.1 + 1, by omega⟩ :=
    Fin.ext (Nat.min_eq_left (by omega))
  simp [mem_splittingCellSet_iff, hmin]

/-- Finite-set version of `splittingCellSet` for a finite waypoint collection
`waypoints : Finset (ℝ × W)`. -/
noncomputable def splittingCellFinset {M : ℕ} {W C : Type*} [DecidableEq C]
    (cellOf : W → C) (τ : Fin (M + 1) → ℝ) (j : Fin (M + 1))
    (waypoints : Finset (ℝ × W)) : Finset C := by
  classical
  exact (waypoints.filter fun p ↦
    p.1 ∈ Set.Icc (τ ⟨j.1 - 1, by have := j.isLt; omega⟩)
      (τ ⟨min (j.1 + 1) M, by omega⟩)).image (fun p ↦ cellOf p.2)

@[simp, grind =]
theorem mem_splittingCellFinset_iff {M : ℕ} {W C : Type*} [DecidableEq C]
    (cellOf : W → C) (τ : Fin (M + 1) → ℝ) (j : Fin (M + 1))
    (waypoints : Finset (ℝ × W)) (c : C) :
    c ∈ splittingCellFinset cellOf τ j waypoints ↔
      c ∈ splittingCellSet cellOf τ j (waypoints : Set (ℝ × W)) := by
  classical
  unfold splittingCellFinset
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_coe, mem_splittingCellSet_iff]
  constructor
  · rintro ⟨p, ⟨hp, ht⟩, rfl⟩
    exact ⟨p, hp, rfl, ht⟩
  · rintro ⟨p, hp, rfl, ht⟩
    exact ⟨p, ⟨hp, ht⟩, rfl⟩

/-- Coercion of `splittingCellFinset` to `Set C` agrees with `splittingCellSet`. -/
@[simp, norm_cast, grind =]
theorem coe_splittingCellFinset {M : ℕ} {W C : Type*} [DecidableEq C]
    (cellOf : W → C) (τ : Fin (M + 1) → ℝ) (j : Fin (M + 1))
    (waypoints : Finset (ℝ × W)) :
    (splittingCellFinset cellOf τ j waypoints : Set C) =
      splittingCellSet cellOf τ j (waypoints : Set (ℝ × W)) := by
  ext c
  simp

/-- Monotone grid refinement extending the existing state grid `G` with all splitting points
generated by the selected cells `K`. -/
def refineGrid {W C : Type*} (G : Set W) (K : Set C) (split : C → Set W) : Set W :=
  G ∪ ⋃ c ∈ K, split c

/-- Definitional expansion of `refineGrid`. -/
theorem refineGrid_def {W C : Type*} (G : Set W) (K : Set C) (split : C → Set W) :
    refineGrid G K split = G ∪ ⋃ c ∈ K, split c :=
  rfl

@[simp, grind =]
theorem mem_refineGrid_iff {W C : Type*} (G : Set W) (K : Set C) (split : C → Set W) (w : W) :
    w ∈ refineGrid G K split ↔ w ∈ G ∨ ∃ c ∈ K, w ∈ split c := by
  simp [refineGrid]

/-- Literal union `⋃ c ∈ K, split c` without preserving the prior grid `G`. -/
def literalRefineGrid {W C : Type*} (K : Set C) (split : C → Set W) : Set W :=
  ⋃ c ∈ K, split c

/-- Definitional expansion of `literalRefineGrid`. -/
theorem literalRefineGrid_def {W C : Type*} (K : Set C) (split : C → Set W) :
    literalRefineGrid K split = ⋃ c ∈ K, split c :=
  rfl

@[simp, grind =]
theorem mem_literalRefineGrid_iff {W C : Type*} (K : Set C) (split : C → Set W) (w : W) :
    w ∈ literalRefineGrid K split ↔ ∃ c ∈ K, w ∈ split c := by
  simp [literalRefineGrid]

/-- Grid refinement never drops existing grid points. -/
theorem subset_refineGrid {W C : Type*} (G : Set W) (K : Set C) (split : C → Set W) :
    G ⊆ refineGrid G K split := by
  intro w hw
  exact (mem_refineGrid_iff G K split w).mpr (Or.inl hw)

/-- Every selected cell `c ∈ K` contributes all of `split c` to `refineGrid G K split`. -/
theorem split_subset_refineGrid_of_mem {W C : Type*} (G : Set W) (K : Set C)
    (split : C → Set W) {c : C} (hc : c ∈ K) :
    split c ⊆ refineGrid G K split := by
  intro w hw
  exact (mem_refineGrid_iff G K split w).mpr (Or.inr ⟨c, hc, hw⟩)

/-- Any waypoint `(t, w) ∈ waypoints` whose timestamp lies in the clamped window
`[τ_{j-1}, τ_{j+1}]` places its enclosing cell `cellOf w` in `splittingCellSet`. -/
theorem mem_splittingCellSet_of_mem_waypoints {M : ℕ} {W C : Type*}
    (cellOf : W → C) (τ : Fin (M + 1) → ℝ) (j : Fin (M + 1))
    (waypoints : Set (ℝ × W)) {t : ℝ} {w : W}
    (hp : (t, w) ∈ waypoints)
    (ht : t ∈ Set.Icc (τ ⟨j.1 - 1, by have := j.isLt; omega⟩)
      (τ ⟨min (j.1 + 1) M, by omega⟩)) :
    cellOf w ∈ splittingCellSet cellOf τ j waypoints :=
  ⟨(t, w), hp, rfl, ht⟩

/-- Any waypoint `(t, w) ∈ waypoints` whose timestamp lies in the clamped window
`[τ_{j-1}, τ_{j+1}]` causes all splitting points of `cellOf w` to be added to the refined grid. -/
theorem split_subset_refineGrid_of_waypoint {M : ℕ} {W C : Type*}
    (G : Set W) (cellOf : W → C) (split : C → Set W) (τ : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) (waypoints : Set (ℝ × W)) {t : ℝ} {w : W}
    (hp : (t, w) ∈ waypoints)
    (ht : t ∈ Set.Icc (τ ⟨j.1 - 1, by have := j.isLt; omega⟩)
      (τ ⟨min (j.1 + 1) M, by omega⟩)) :
    split (cellOf w) ⊆ refineGrid G (splittingCellSet cellOf τ j waypoints) split :=
  split_subset_refineGrid_of_mem G _ split (mem_splittingCellSet_of_mem_waypoints cellOf τ j
    waypoints hp ht)

/-- Counterexample showing that the literal union `⋃ c ∈ ∅, split c` (`literalRefineGrid`)
collapses a nonempty grid `G = {0}` in `EuclideanSpace ℝ (Fin 1)` to `∅` when no cells are
selected (`K = ∅`), whereas `refineGrid G ∅ split` preserves `G`. -/
theorem erratum_literal_grid_update_empty
    (split : Unit → Set (EuclideanSpace ℝ (Fin 1))) :
    ({0} : Set (EuclideanSpace ℝ (Fin 1))).Nonempty ∧
      literalRefineGrid (∅ : Set Unit) split = ∅ ∧
      refineGrid ({0} : Set (EuclideanSpace ℝ (Fin 1))) (∅ : Set Unit) split = {0} := by
  refine ⟨Set.singleton_nonempty 0, ?_, ?_⟩
  · ext w
    simp
  · ext w
    simp

/-! ### 2. Concrete `d`-Dimensional Cube-Grid Structure -/

/-- Axis-aligned `d`-dimensional cube cell `[lower, upper]` in `EuclideanSpace ℝ (Fin d)` with
strictly positive width `lower i < upper i` in every coordinate. -/
@[ext]
structure CubeCell (d : ℕ) where
  /-- Coordinatewise lower corner of the cube cell. -/
  lower : EuclideanSpace ℝ (Fin d)
  /-- Coordinatewise upper corner of the cube cell. -/
  upper : EuclideanSpace ℝ (Fin d)
  /-- Positivity of cell width along every coordinate axis. -/
  lower_lt : ∀ i, lower i < upper i

namespace CubeCell

/-- Closed hypercube subset of `EuclideanSpace ℝ (Fin d)` spanned by `c`. -/
def toSet {d : ℕ} (c : CubeCell d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∀ i, c.lower i ≤ w i ∧ w i ≤ c.upper i}

/-- Definitional expansion of `CubeCell.toSet`. -/
theorem toSet_def {d : ℕ} (c : CubeCell d) :
    c.toSet = {w | ∀ i, c.lower i ≤ w i ∧ w i ≤ c.upper i} :=
  rfl

@[simp, grind =]
theorem mem_toSet_iff {d : ℕ} (c : CubeCell d) (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ c.toSet ↔ ∀ i, c.lower i ≤ w i ∧ w i ≤ c.upper i :=
  Iff.rfl

/-- Geometric center `(c.lower + c.upper) / 2` of the cube cell `c`. -/
noncomputable def midpoint {d : ℕ} (c : CubeCell d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (c.lower i + c.upper i) / 2

/-- Definitional expansion of `CubeCell.midpoint`. -/
theorem midpoint_def {d : ℕ} (c : CubeCell d) :
    c.midpoint = WithLp.toLp 2 fun i ↦ (c.lower i + c.upper i) / 2 :=
  rfl

@[simp, grind =]
theorem midpoint_apply {d : ℕ} (c : CubeCell d) (i : Fin d) :
    c.midpoint i = (c.lower i + c.upper i) / 2 :=
  rfl

/-- Every coordinate of `c.midpoint` lies strictly above `c.lower i`. -/
theorem lower_lt_midpoint {d : ℕ} (c : CubeCell d) (i : Fin d) :
    c.lower i < c.midpoint i := by
  have h := c.lower_lt i
  rw [midpoint_apply]
  linarith

/-- Every coordinate of `c.midpoint` lies strictly below `c.upper i`. -/
theorem midpoint_lt_upper {d : ℕ} (c : CubeCell d) (i : Fin d) :
    c.midpoint i < c.upper i := by
  have h := c.lower_lt i
  rw [midpoint_apply]
  linarith

/-- The midpoint of `c` belongs to `c.toSet`. -/
theorem midpoint_mem {d : ℕ} (c : CubeCell d) : c.midpoint ∈ c.toSet := fun i ↦
  ⟨le_of_lt (c.lower_lt_midpoint i), le_of_lt (c.midpoint_lt_upper i)⟩

/-- Child subcell obtained by bisecting every coordinate `i : Fin d` at `c.midpoint i`, choosing
the lower half `[c.lower i, c.midpoint i]` when `dir i = false` and the upper half
`[c.midpoint i, c.upper i]` when `dir i = true`. -/
noncomputable def child {d : ℕ} (c : CubeCell d) (dir : Fin d → Bool) : CubeCell d where
  lower := WithLp.toLp 2 fun i ↦ if dir i then c.midpoint i else c.lower i
  upper := WithLp.toLp 2 fun i ↦ if dir i then c.upper i else c.midpoint i
  lower_lt i := by
    cases hdir : dir i
    · simpa [hdir] using c.lower_lt_midpoint i
    · simpa [hdir] using c.midpoint_lt_upper i

@[simp, grind =]
theorem child_lower_apply {d : ℕ} (c : CubeCell d) (dir : Fin d → Bool) (i : Fin d) :
    (c.child dir).lower i = if dir i then c.midpoint i else c.lower i :=
  rfl

@[simp, grind =]
theorem child_upper_apply {d : ℕ} (c : CubeCell d) (dir : Fin d → Bool) (i : Fin d) :
    (c.child dir).upper i = if dir i then c.upper i else c.midpoint i :=
  rfl

/-- Bisection preserves strict positivity of coordinate widths in every child cell. -/
theorem child_lower_lt {d : ℕ} (c : CubeCell d) (dir : Fin d → Bool) (i : Fin d) :
    (c.child dir).lower i < (c.child dir).upper i :=
  (c.child dir).lower_lt i

/-- Every child cell is contained in its parent cell. -/
theorem child_subset {d : ℕ} (c : CubeCell d) (dir : Fin d → Bool) :
    (c.child dir).toSet ⊆ c.toSet := by
  intro w hw i
  obtain ⟨hlo, hhi⟩ := hw i
  cases hdir : dir i
  · simp only [child_lower_apply, hdir, Bool.false_eq_true, ↓reduceIte] at hlo
    simp only [child_upper_apply, hdir, Bool.false_eq_true, ↓reduceIte] at hhi
    exact ⟨hlo, le_trans hhi (le_of_lt (c.midpoint_lt_upper i))⟩
  · simp only [child_lower_apply, hdir, ↓reduceIte] at hlo
    simp only [child_upper_apply, hdir, ↓reduceIte] at hhi
    exact ⟨le_trans (le_of_lt (c.lower_lt_midpoint i)) hlo, hhi⟩

/-- The `2^d` bisected child cells cover the parent cell `c.toSet`. -/
theorem mem_child_exists {d : ℕ} (c : CubeCell d) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ c.toSet) : ∃ dir : Fin d → Bool, w ∈ (c.child dir).toSet := by
  classical
  refine ⟨fun i ↦ decide (c.midpoint i ≤ w i), fun i ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hw i
  simp only [child_lower_apply, child_upper_apply]
  split_ifs with h
  · rw [decide_eq_true_eq] at h
    exact ⟨h, hhi⟩
  · rw [decide_eq_true_eq] at h
    exact ⟨hlo, le_of_lt (lt_of_not_ge h)⟩

/-- Bisecting a cube cell halves the width along every coordinate axis. -/
theorem child_width_eq_half {d : ℕ} (c : CubeCell d) (dir : Fin d → Bool) (i : Fin d) :
    (c.child dir).upper i - (c.child dir).lower i = (c.upper i - c.lower i) / 2 := by
  cases hdir : dir i <;> simp [hdir, midpoint_apply] <;> ring

/-- Set of grid points produced by splitting `c`: the cell center `c.midpoint` together with
all `2^d` child cell centers `(c.child dir).midpoint`. -/
noncomputable def splitPoints {d : ℕ} (c : CubeCell d) : Set (EuclideanSpace ℝ (Fin d)) :=
  {c.midpoint} ∪ {(c.child dir).midpoint | dir : Fin d → Bool}

/-- Definitional expansion of `CubeCell.splitPoints`. -/
theorem splitPoints_def {d : ℕ} (c : CubeCell d) :
    c.splitPoints = {c.midpoint} ∪ {(c.child dir).midpoint | dir : Fin d → Bool} :=
  rfl

@[simp, grind =]
theorem mem_splitPoints_iff {d : ℕ} (c : CubeCell d) (w : EuclideanSpace ℝ (Fin d)) :
    w ∈ c.splitPoints ↔ w = c.midpoint ∨ ∃ dir : Fin d → Bool, (c.child dir).midpoint = w := by
  simp [splitPoints]

/-- The parent midpoint lies in `c.splitPoints`. -/
theorem midpoint_mem_splitPoints {d : ℕ} (c : CubeCell d) : c.midpoint ∈ c.splitPoints :=
  (mem_splitPoints_iff c c.midpoint).mpr (Or.inl rfl)

/-- Every child cell midpoint lies in `c.splitPoints`. -/
theorem child_midpoint_mem_splitPoints {d : ℕ} (c : CubeCell d) (dir : Fin d → Bool) :
    (c.child dir).midpoint ∈ c.splitPoints :=
  (mem_splitPoints_iff c _).mpr (Or.inr ⟨dir, rfl⟩)

/-- Every point of `c.splitPoints` stays within `c.toSet`. -/
theorem splitPoints_subset {d : ℕ} (c : CubeCell d) : c.splitPoints ⊆ c.toSet := by
  intro w hw
  rcases (mem_splitPoints_iff c w).mp hw with rfl | ⟨dir, rfl⟩
  · exact c.midpoint_mem
  · exact c.child_subset dir (c.child dir).midpoint_mem

/-- Distinct child direction vectors produce distinct child midpoints. -/
theorem child_midpoint_injective {d : ℕ} (c : CubeCell d) :
    Function.Injective fun dir : Fin d → Bool ↦ (c.child dir).midpoint := by
  intro dir₁ dir₂ h
  funext i
  have hcoord : (c.child dir₁).midpoint i = (c.child dir₂).midpoint i :=
    congrArg (fun v ↦ v i) h
  have hlt := c.lower_lt i
  cases h₁ : dir₁ i <;> cases h₂ : dir₂ i
  · rfl
  · simp only [midpoint_apply, child_lower_apply, child_upper_apply, h₁, h₂,
      Bool.false_eq_true, ↓reduceIte] at hcoord
    linarith
  · simp only [midpoint_apply, child_lower_apply, child_upper_apply, h₁, h₂,
      Bool.false_eq_true, ↓reduceIte] at hcoord
    linarith
  · rfl

/-- When `0 < d`, every child midpoint is strictly distinct from the parent cell midpoint. -/
theorem child_midpoint_ne_midpoint {d : ℕ} (c : CubeCell d) (hd : 0 < d) (dir : Fin d → Bool) :
    (c.child dir).midpoint ≠ c.midpoint := by
  intro heq
  let i0 : Fin d := ⟨0, hd⟩
  have hcoord : (c.child dir).midpoint i0 = c.midpoint i0 := congrArg (fun v ↦ v i0) heq
  have hlt := c.lower_lt i0
  cases hdir : dir i0
  · simp only [midpoint_apply, child_lower_apply, child_upper_apply, hdir,
      Bool.false_eq_true, ↓reduceIte] at hcoord
    linarith
  · simp only [midpoint_apply, child_lower_apply, child_upper_apply, hdir, ↓reduceIte] at hcoord
    linarith

end CubeCell

/-! ### 3. Uniform Dyadic Cell Locator on a Bounded Box -/

/-- Uniform dyadic cell index along coordinate `i : Fin d` at bisection depth `depth` inside
bounding box `B`. Computes `⌊(w i - B.lower i) / (B.upper i - B.lower i) * 2^depth⌋`, clamped to
`2^depth - 1` at the upper boundary `w i = B.upper i`. -/
noncomputable def dyadicCellIdx {d : ℕ} (B : CubeCell d) (depth : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) : Fin (2 ^ depth) :=
  ⟨min (Nat.floor ((w i - B.lower i) / (B.upper i - B.lower i) * (2 : ℝ) ^ depth))
      (2 ^ depth - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
      (Nat.sub_lt (Nat.two_pow_pos depth) Nat.one_pos)⟩

/-- Definitional expansion of `(dyadicCellIdx B depth w i).1`. -/
theorem dyadicCellIdx_val_def {d : ℕ} (B : CubeCell d) (depth : ℕ)
    (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (dyadicCellIdx B depth w i).1 =
      min (Nat.floor ((w i - B.lower i) / (B.upper i - B.lower i) * (2 : ℝ) ^ depth))
        (2 ^ depth - 1) :=
  rfl

/-- Uniform dyadic subcell of bounding box `B` at bisection depth `depth` with multi-index
`idx : Fin d → Fin (2 ^ depth)`. -/
noncomputable def dyadicCell {d : ℕ} (B : CubeCell d) (depth : ℕ)
    (idx : Fin d → Fin (2 ^ depth)) : CubeCell d where
  lower := WithLp.toLp 2 fun i ↦
    B.lower i + ((idx i : ℕ) : ℝ) / (2 : ℝ) ^ depth * (B.upper i - B.lower i)
  upper := WithLp.toLp 2 fun i ↦
    B.lower i + (((idx i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ depth * (B.upper i - B.lower i)
  lower_lt i := by
    have hwidth : 0 < B.upper i - B.lower i := sub_pos.mpr (B.lower_lt i)
    have hpow : (0 : ℝ) < (2 : ℝ) ^ depth := by positivity
    simp only [Nat.cast_add, Nat.cast_one]
    have hdiv : ((idx i : ℕ) : ℝ) / (2 : ℝ) ^ depth <
        (((idx i : ℕ) : ℝ) + 1) / (2 : ℝ) ^ depth :=
      div_lt_div_of_pos_right (lt_add_one _) hpow
    nlinarith

@[simp, grind =]
theorem dyadicCell_lower_apply {d : ℕ} (B : CubeCell d) (depth : ℕ)
    (idx : Fin d → Fin (2 ^ depth)) (i : Fin d) :
    (dyadicCell B depth idx).lower i =
      B.lower i + ((idx i : ℕ) : ℝ) / (2 : ℝ) ^ depth * (B.upper i - B.lower i) :=
  rfl

@[simp, grind =]
theorem dyadicCell_upper_apply {d : ℕ} (B : CubeCell d) (depth : ℕ)
    (idx : Fin d → Fin (2 ^ depth)) (i : Fin d) :
    (dyadicCell B depth idx).upper i =
      B.lower i + (((idx i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ depth * (B.upper i - B.lower i) :=
  rfl

/-- Every uniform dyadic subcell at depth `depth` has coordinate width
`(B.upper i - B.lower i) / 2^depth`. -/
theorem dyadicCell_width_eq {d : ℕ} (B : CubeCell d) (depth : ℕ)
    (idx : Fin d → Fin (2 ^ depth)) (i : Fin d) :
    (dyadicCell B depth idx).upper i - (dyadicCell B depth idx).lower i =
      (B.upper i - B.lower i) / (2 : ℝ) ^ depth := by
  simp only [dyadicCell_upper_apply, dyadicCell_lower_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- Every uniform dyadic subcell at depth `depth` is contained in the bounding box `B`. -/
theorem dyadicCell_subset {d : ℕ} (B : CubeCell d) (depth : ℕ)
    (idx : Fin d → Fin (2 ^ depth)) :
    (dyadicCell B depth idx).toSet ⊆ B.toSet := by
  intro w hw i
  obtain ⟨hlo, hhi⟩ := hw i
  have hwidth : 0 < B.upper i - B.lower i := sub_pos.mpr (B.lower_lt i)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ depth := by positivity
  have hidx_nonneg : (0 : ℝ) ≤ ((idx i : ℕ) : ℝ) / (2 : ℝ) ^ depth := by positivity
  have hidx_le_one : (((idx i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ depth ≤ 1 := by
    rw [div_le_one hpow]
    have hlt : (idx i).1 + 1 ≤ 2 ^ depth := (idx i).isLt
    exact_mod_cast hlt
  simp only [dyadicCell_lower_apply, dyadicCell_upper_apply] at hlo hhi
  constructor <;> nlinarith

/-- Every point `w` inside the bounding box `B.toSet` belongs to the uniform dyadic subcell
located by `dyadicCellIdx B depth w`. -/
theorem mem_dyadicCell_dyadicCellIdx_of_mem_box {d : ℕ} (B : CubeCell d) (depth : ℕ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ B.toSet) :
    w ∈ (dyadicCell B depth (dyadicCellIdx B depth w)).toSet := by
  intro i
  obtain ⟨hlo, hhi⟩ := hw i
  have hwidth : 0 < B.upper i - B.lower i := sub_pos.mpr (B.lower_lt i)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ depth := by positivity
  set t : ℝ := (w i - B.lower i) / (B.upper i - B.lower i) * (2 : ℝ) ^ depth
  have ht_nonneg : 0 ≤ t := by
    dsimp only [t]
    have : 0 ≤ w i - B.lower i := sub_nonneg.mpr hlo
    positivity
  have ht_le_pow : t ≤ (2 : ℝ) ^ depth := by
    dsimp only [t]
    have hratio : (w i - B.lower i) / (B.upper i - B.lower i) ≤ 1 := by
      rw [div_le_one hwidth]
      linarith
    nlinarith
  have hk_bounds : ((dyadicCellIdx B depth w i : ℕ) : ℝ) ≤ t ∧
      t ≤ (((dyadicCellIdx B depth w i : ℕ) + 1 : ℕ) : ℝ) := by
    have ht_def : (w i - B.lower i) / (B.upper i - B.lower i) * (2 : ℝ) ^ depth = t := rfl
    rw [dyadicCellIdx_val_def, ht_def]
    by_cases hlt : t < (2 : ℝ) ^ depth
    · have hfl_lt : Nat.floor t < 2 ^ depth := by
        rw [Nat.floor_lt ht_nonneg]
        exact_mod_cast hlt
      have hmin : min (Nat.floor t) (2 ^ depth - 1) = Nat.floor t :=
        Nat.min_eq_left (Nat.le_sub_one_of_lt hfl_lt)
      rw [hmin]
      have hfl_add : t ≤ ((Nat.floor t + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using le_of_lt (Nat.lt_floor_add_one t)
      exact ⟨Nat.floor_le ht_nonneg, hfl_add⟩
    · have ht_eq : t = (2 : ℝ) ^ depth := le_antisymm ht_le_pow (le_of_not_gt hlt)
      have hfl_eq : Nat.floor t = 2 ^ depth := by
        rw [ht_eq]
        exact_mod_cast Nat.floor_natCast (2 ^ depth)
      have hmin : min (Nat.floor t) (2 ^ depth - 1) = 2 ^ depth - 1 := by
        rw [hfl_eq]
        exact Nat.min_eq_right (Nat.sub_le _ _)
      rw [hmin]
      have hpow_ge : 1 ≤ 2 ^ depth := Nat.one_le_two_pow
      have hsub_cast : ((2 ^ depth - 1 : ℕ) : ℝ) = (2 : ℝ) ^ depth - 1 := by
        rw [Nat.cast_sub hpow_ge]
        norm_num
      have hadd_cast : ((2 ^ depth - 1 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ depth := by
        rw [Nat.sub_add_cancel hpow_ge]
        norm_num
      rw [hsub_cast, hadd_cast, ht_eq]
      constructor <;> linarith
  have hw_eq : w i = B.lower i + t / (2 : ℝ) ^ depth * (B.upper i - B.lower i) := by
    dsimp only [t]
    field_simp [ne_of_gt hwidth, ne_of_gt hpow]
    ring
  simp only [dyadicCell_lower_apply, dyadicCell_upper_apply]
  rw [hw_eq]
  obtain ⟨hk_lo, hk_hi⟩ := hk_bounds
  have hdiv_lo : ((dyadicCellIdx B depth w i : ℕ) : ℝ) / (2 : ℝ) ^ depth ≤ t / (2 : ℝ) ^ depth :=
    div_le_div_of_nonneg_right hk_lo (le_of_lt hpow)
  have hdiv_hi : t / (2 : ℝ) ^ depth ≤
      (((dyadicCellIdx B depth w i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ depth :=
    div_le_div_of_nonneg_right hk_hi (le_of_lt hpow)
  constructor <;> nlinarith

/-! ### 4. Section 5 Three-Dimensional Cube-Grid Refinement Witness -/

/-- The 3D DP state-space bounding box `[-1, 15] × [-5, 5] × [-1, 15]` from Section 5
(Table I) of the paper. -/
def section5StateBox : CubeCell 3 where
  lower := !₂[-1, -5, -1]
  upper := !₂[15, 5, 15]
  lower_lt i := by fin_cases i <;> norm_num

/-- Non-trivial 3D refinement witness on `section5StateBox` (`[-1, 15] × [-5, 5] × [-1, 15]`):
starting from a nonempty depth-1 grid `G` of box/midpoint coordinates, a colliding waypoint `wCol`
inside `section5StateBox` at time `τ j` triggers refinement of its enclosing dyadic cell
`dyadicCell section5StateBox depth (dyadicCellIdx section5StateBox depth wCol)`, strictly
expanding `G` with a new child midpoint lying strictly inside the child cell. -/
theorem exists_cubeGrid_3d_refinement_witness :
    ∃ (M : ℕ) (τ : Fin (M + 1) → ℝ) (j : Fin (M + 1))
      (waypoints : Set (ℝ × EuclideanSpace ℝ (Fin 3)))
      (G : Set (EuclideanSpace ℝ (Fin 3))) (depth : ℕ)
      (wCol : EuclideanSpace ℝ (Fin 3)) (dir : Fin 3 → Bool),
      G.Nonempty ∧
      wCol ∈ section5StateBox.toSet ∧
      (∃ t, (t, wCol) ∈ waypoints ∧
        t ∈ Set.Icc (τ ⟨j.1 - 1, by have := j.isLt; omega⟩)
          (τ ⟨min (j.1 + 1) M, by omega⟩)) ∧
      G ⊂ refineGrid G
        (splittingCellSet
          (fun w ↦ dyadicCell section5StateBox depth
            (dyadicCellIdx section5StateBox depth w))
          τ j waypoints)
        CubeCell.splitPoints ∧
      ((dyadicCell section5StateBox depth
        (dyadicCellIdx section5StateBox depth wCol)).child dir).midpoint ∈
        refineGrid G
          (splittingCellSet
            (fun w ↦ dyadicCell section5StateBox depth
              (dyadicCellIdx section5StateBox depth w))
            τ j waypoints)
          CubeCell.splitPoints ∧
      ((dyadicCell section5StateBox depth
        (dyadicCellIdx section5StateBox depth wCol)).child dir).midpoint ∉ G ∧
      (∀ i : Fin 3,
        ((dyadicCell section5StateBox depth
          (dyadicCellIdx section5StateBox depth wCol)).child dir).lower i <
        ((dyadicCell section5StateBox depth
          (dyadicCellIdx section5StateBox depth wCol)).child dir).midpoint i ∧
        ((dyadicCell section5StateBox depth
          (dyadicCellIdx section5StateBox depth wCol)).child dir).midpoint i <
        ((dyadicCell section5StateBox depth
          (dyadicCellIdx section5StateBox depth wCol)).child dir).upper i) := by
  let M : ℕ := 20
  let τ : Fin (M + 1) → ℝ := fun k ↦ (k : ℝ)
  let j : Fin (M + 1) := ⟨6, by omega⟩
  let wCol : EuclideanSpace ℝ (Fin 3) := !₂[2, 2, 2]
  let waypoints : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {(τ j, wCol)}
  let G : Set (EuclideanSpace ℝ (Fin 3)) :=
    {w | ∀ i : Fin 3,
      w i = section5StateBox.lower i ∨ w i = section5StateBox.midpoint i ∨
        w i = section5StateBox.upper i}
  let depth : ℕ := 1
  let dir : Fin 3 → Bool := fun _ ↦ false
  let cellOf : EuclideanSpace ℝ (Fin 3) → CubeCell 3 :=
    fun w ↦ dyadicCell section5StateBox depth (dyadicCellIdx section5StateBox depth w)
  let K := splittingCellSet cellOf τ j waypoints
  let G' := refineGrid G K CubeCell.splitPoints
  let c := cellOf wCol
  let childCell := c.child dir
  have hG_nonempty : G.Nonempty := ⟨section5StateBox.lower, fun _ ↦ Or.inl rfl⟩
  have hwCol_mem : wCol ∈ section5StateBox.toSet := by
    intro i
    fin_cases i <;> simp [wCol, section5StateBox] <;> norm_num
  have hτ_mem : τ j ∈ Set.Icc (τ ⟨j.1 - 1, by have := j.isLt; omega⟩)
      (τ ⟨min (j.1 + 1) M, by omega⟩) := by
    simp only [τ, j, Set.mem_Icc]
    constructor <;> norm_num
  have hc_mem_K : c ∈ K :=
    mem_splittingCellSet_of_mem_waypoints cellOf τ j waypoints (Set.mem_singleton (τ j, wCol))
      hτ_mem
  have hmid_mem_G' : childCell.midpoint ∈ G' :=
    split_subset_refineGrid_of_mem G K CubeCell.splitPoints hc_mem_K
      (CubeCell.child_midpoint_mem_splitPoints c dir)
  have hidx0 : (dyadicCellIdx section5StateBox depth wCol 0).1 = 0 := by
    rw [dyadicCellIdx_val_def]
    have hfl : Nat.floor ((wCol 0 - section5StateBox.lower 0) /
        (section5StateBox.upper 0 - section5StateBox.lower 0) * (2 : ℝ) ^ depth) = 0 := by
      have hnonneg : 0 ≤ (wCol 0 - section5StateBox.lower 0) /
          (section5StateBox.upper 0 - section5StateBox.lower 0) * (2 : ℝ) ^ depth := by
        simp only [wCol, section5StateBox, depth, PiLp.toLp_apply, Matrix.cons_val_zero]
        norm_num
      rw [Nat.floor_eq_iff hnonneg]
      simp only [wCol, section5StateBox, depth, PiLp.toLp_apply, Matrix.cons_val_zero]
      norm_num
    rw [hfl]
    norm_num
  have hchild_coord0 : childCell.midpoint 0 = 1 := by
    simp only [childCell, c, cellOf, CubeCell.midpoint_apply, CubeCell.child_lower_apply,
      CubeCell.child_upper_apply, dir, Bool.false_eq_true, ↓reduceIte,
      dyadicCell_lower_apply, dyadicCell_upper_apply, hidx0]
    simp only [section5StateBox, depth, PiLp.toLp_apply, Matrix.cons_val_zero]
    norm_num
  have hmid_not_G : childCell.midpoint ∉ G := by
    intro hmem
    have h0 := hmem 0
    rw [hchild_coord0] at h0
    simp only [section5StateBox, CubeCell.midpoint_apply, PiLp.toLp_apply, Matrix.cons_val_zero]
      at h0
    norm_num at h0
  have hstrict : G ⊂ G' := by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨subset_refineGrid G K CubeCell.splitPoints, ?_⟩
    intro heq
    apply hmid_not_G
    rw [heq]
    exact hmid_mem_G'
  have hinterior : ∀ i : Fin 3,
      childCell.lower i < childCell.midpoint i ∧ childCell.midpoint i < childCell.upper i :=
    fun i ↦ ⟨childCell.lower_lt_midpoint i, childCell.midpoint_lt_upper i⟩
  exact ⟨M, τ, j, waypoints, G, depth, wCol, dir, hG_nonempty, hwCol_mem,
    ⟨τ j, Set.mem_singleton (τ j, wCol), hτ_mem⟩, hstrict, hmid_mem_G', hmid_not_G, hinterior⟩

end Papers.arxiv_2311_03148
