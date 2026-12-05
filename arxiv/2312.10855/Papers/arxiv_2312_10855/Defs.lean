module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Barrese, "Weighted File Placements
   on Singleton Boards", arXiv:2312.10855, https://arxiv.org/abs/2312.10855. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RookPolynomial
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundational Boards, Rook Polynomials, Singleton Boards, and Weighted File Placements

Foundational definitions, algebraic basis identities, structural characterizations, and concrete
benchmark witnesses for Kenneth Barrese, *Weighted File Placements on Singleton Boards*
(`arXiv:2312.10855v1`), formalized under standard Lean axioms.

## Main declarations

- **Grids, classical rook placements, and rook equivalence**: `squareGrid`, `levelGrid`,
  `IsRookPlacement`, `rookPlacements`, `rookNumber`, `RookEquiv`, together with the $4 \times 4$
  witnesses `rookNumber_squareGrid_four` and `exPlacementFig1`.
- **Ferrers boards**: `FerrersBoard`, `FerrersBoard.cells`, `FerrersBoard.empty`,
  `FerrersBoard.snoc`, `FerrersBoard.init`, `FerrersBoard.cells_snoc`, together with the four-column
  witnesses `exFerrersFig2Left` and `exNonFerrersFig2Right`.
- **Falling factorials, $m$-falling factorials, and classical rook polynomials**:
  `fallingFactorialPoly`, `mFallingFactorial`, `mFallingFactorialPoly`,
  `X_add_sub_mul_mFallingFactorialPoly`, `eq_of_sum_mFallingFactorialPoly_eq`, and `rookPolyGJW`.
- **$m$-level rook placements, singleton boards, zones, and level numbers**: `cellLevel`,
  `IsMLevelRookPlacement`, `mLevelRookPlacements`, `mLevelRookNumber`, `mLevelRookPoly`,
  `MLevelRookEquiv`, `mFloor`, `FerrersBoard.colRemainder`, `FerrersBoard.IsSingletonBoard`,
  `FerrersBoard.isSingletonBoard_iff_unique_partial_col`,
  `FerrersBoard.mem_cells_level_of_lt_col_of_isSingletonBoard`, `FerrersBoard.IsZone`,
  `FerrersBoard.IsZoneEnd`, `FerrersBoard.zoneRemainderAt`, `FerrersBoard.levelNumber`, and
  `exBoardFig3`.
- **Weighted file placements**: `IsFilePlacement`, `filePlacements`, `kFilePlacements`, `rowCount`,
  `levelCount`, `mWeight`, `mWeight_eq_prod_range`, `exBoardFig4`, `exFileFig4`,
  `weightedFileNumber`, `weightedFilePoly`, `nonMLevelFilePlacements`,
  `nonMLevelKFilePlacements`, and `weightedFileNumber_eq_mLevelRookNumber_add_nonMLevel`.

## Source correspondence

Source file: `main.tex`:

- Section 2.1 (`\label{sec:rp}`, `\label{exPlacement}`, `\label{exFerrers}`): `squareGrid`,
  `IsRookPlacement`, `rookPlacements`, `rookNumber`, `rookNumber_squareGrid_four`,
  `exPlacementFig1`, `FerrersBoard`, `exFerrersFig2Left`, `exNonFerrersFig2Right`,
  `fallingFactorialPoly`, `rookPolyGJW`, `RookEquiv`.
- Section 2.2 (`\label{nonsing}`): `levelGrid`, `cellLevel`, `IsMLevelRookPlacement`,
  `mLevelRookPlacements`, `mLevelRookNumber`, `mFallingFactorial`, `mFallingFactorialPoly`,
  `mLevelRookPoly`, `MLevelRookEquiv`, `mFloor`, `FerrersBoard.IsSingletonBoard`, `exBoardFig3`,
  `FerrersBoard.IsZone`, `FerrersBoard.IsZoneEnd`, `FerrersBoard.colRemainder`,
  `FerrersBoard.zoneRemainderAt`, `FerrersBoard.levelNumber`.
- Section 3.1 & Section 3.2 (`\label{sec:wfp}`, `\label{exFile}`): `IsFilePlacement`,
  `filePlacements`, `kFilePlacements`, `rowCount`, `levelCount`, `mWeight`, `exBoardFig4`,
  `exFileFig4`, `weightedFileNumber`, `weightedFilePoly`, `nonMLevelFilePlacements`,
  `nonMLevelKFilePlacements`, `weightedFileNumber_eq_mLevelRookNumber_add_nonMLevel`.
-/

@[expose] public section

open scoped Nat Polynomial

namespace Papers.arxiv_2312_10855

/-! ### Section 1: Grids, Classical Rook Placements, and Rook Equivalence -/

/-- The $n \times n$ square array of 0-indexed cells $(r, c)$ with $r < n$ and $c < n$. -/
def squareGrid (n : ℕ) : Finset (ℕ × ℕ) := Combinatorics.fullSquareBoard n
/-- Definitional unfolding of `squareGrid`. -/
theorem squareGrid_def (n : ℕ) : squareGrid n = Combinatorics.fullSquareBoard n := rfl
@[simp, grind =]
theorem mem_squareGrid {n : ℕ} {c : ℕ × ℕ} : c ∈ squareGrid n ↔ c.1 < n ∧ c.2 < n :=
  Combinatorics.mem_fullSquareBoard

/-- Cardinality of the $n \times n$ square grid. -/
theorem card_squareGrid (n : ℕ) : (squareGrid n).card = n * n :=
  Combinatorics.card_fullSquareBoard n

/-- The $mn \times n$ rectangular grid of 0-indexed cells $(r, c)$ with $r < m \cdot n$ and
$c < n$, partitioned into $n$ horizontal levels of $m$ rows each. -/
def levelGrid (n m : ℕ) : Finset (ℕ × ℕ) := Combinatorics.fullRectBoard (m * n) n
/-- Definitional unfolding of `levelGrid`. -/
theorem levelGrid_def (n m : ℕ) : levelGrid n m = Combinatorics.fullRectBoard (m * n) n := rfl
@[simp, grind =]
theorem mem_levelGrid {n m : ℕ} {c : ℕ × ℕ} : c ∈ levelGrid n m ↔ c.1 < m * n ∧ c.2 < n :=
  Combinatorics.mem_fullRectBoard
@[simp] theorem levelGrid_one (n : ℕ) : levelGrid n 1 = squareGrid n := by
  ext c; simp [mem_levelGrid, mem_squareGrid]

/-- A subset $F \subseteq B$ is an ordinary non-attacking rook placement on $B$ if no two distinct
cells of $F$ lie in the same row or column. -/
def IsRookPlacement (B F : Finset (ℕ × ℕ)) : Prop :=
  PaperLib.Combinatorics.IsNonAttackingRookPlacement B F
/-- Definitional unfolding of `IsRookPlacement`. -/
theorem isRookPlacement_def (B F : Finset (ℕ × ℕ)) :
    IsRookPlacement B F = PaperLib.Combinatorics.IsNonAttackingRookPlacement B F := rfl
@[simp, grind =] theorem isRookPlacement_iff {B F : Finset (ℕ × ℕ)} :
    IsRookPlacement B F ↔ F ⊆ B ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 :=
  PaperLib.Combinatorics.isNonAttackingRookPlacement_iff

/-- Decidability of `IsRookPlacement`. -/
instance instDecidableIsRookPlacement (B F : Finset (ℕ × ℕ)) : Decidable (IsRookPlacement B F) :=
  inferInstanceAs (Decidable (PaperLib.Combinatorics.IsNonAttackingRookPlacement B F))
/-- The empty set is an ordinary rook placement on any board $B$. -/
theorem isRookPlacement_empty (B : Finset (ℕ × ℕ)) : IsRookPlacement B ∅ :=
  isRookPlacement_iff.mpr (by simp)

/-- Any subset of an ordinary rook placement on $B$ is an ordinary rook placement on $B$. -/
theorem IsRookPlacement.subset {B F G : Finset (ℕ × ℕ)} (h : IsRookPlacement B F) (hGF : G ⊆ F) :
    IsRookPlacement B G := by
  rw [isRookPlacement_iff] at h ⊢
  exact ⟨hGF.trans h.1, fun c₁ hc₁ c₂ hc₂ hne ↦ h.2 c₁ (hGF hc₁) c₂ (hGF hc₂) hne⟩

/-- Monotonicity of `IsRookPlacement` in the ambient board. -/
theorem IsRookPlacement.mono_board {B₁ B₂ F : Finset (ℕ × ℕ)} (h : IsRookPlacement B₁ F)
    (hB : B₁ ⊆ B₂) : IsRookPlacement B₂ F := by
  rw [isRookPlacement_iff] at h ⊢
  exact ⟨h.1.trans hB, h.2⟩

/-- The finite set of all non-attacking rook placements on a finite board $B$. -/
def rookPlacements (B : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) := Combinatorics.rookPlacements B
/-- Definitional unfolding of `rookPlacements`. -/
theorem rookPlacements_def (B : Finset (ℕ × ℕ)) :
    rookPlacements B = Combinatorics.rookPlacements B := rfl
@[simp, grind =]
theorem mem_rookPlacements {B F : Finset (ℕ × ℕ)} : F ∈ rookPlacements B ↔ IsRookPlacement B F :=
  Combinatorics.mem_rookPlacements
@[simp] theorem rookPlacements_empty : rookPlacements ∅ = {∅} := Combinatorics.rookPlacements_empty

/-- The $k$-th rook number $r_k(B)$: the number of non-attacking rook placements of $k$ rooks on
$B$. -/
def rookNumber (B : Finset (ℕ × ℕ)) (k : ℕ) : ℕ := Combinatorics.rookNumber B k
/-- Definitional unfolding of `rookNumber`. -/
theorem rookNumber_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    rookNumber B k = ((rookPlacements B).filter fun F ↦ F.card = k).card := rfl
@[simp] theorem rookNumber_zero (B : Finset (ℕ × ℕ)) : rookNumber B 0 = 1 :=
  Combinatorics.rookNumber_zero B

/-- Vanishing of $r_k(B)$ when $k$ exceeds the cardinality of $B$. -/
theorem rookNumber_eq_zero_of_card_lt {B : Finset (ℕ × ℕ)} {k : ℕ} (hk : B.card < k) :
    rookNumber B k = 0 := Combinatorics.rookNumber_eq_zero_of_card_lt hk

/-- There are $24 = 4!$ non-attacking placements of $4$ rooks on the $4 \times 4$ square grid. -/
theorem rookNumber_squareGrid_four : rookNumber (squareGrid 4) 4 = 24 := by
  rw [rookNumber, squareGrid_def, Combinatorics.rookNumber_fullSquareBoard]
  norm_num [Nat.factorial]

/-- Concrete 0-indexed four-rook placement $\{(3, 0), (1, 1), (0, 2), (2, 3)\}$ on the $4 \times 4$
square grid. -/
def exPlacementFig1 : Finset (ℕ × ℕ) := {(3, 0), (1, 1), (0, 2), (2, 3)}

/-- The placement `exPlacementFig1` is a valid non-attacking rook placement on `squareGrid 4` of
cardinality $4$. -/
theorem exPlacementFig1_mem_rookPlacements :
    exPlacementFig1 ∈ rookPlacements (squareGrid 4) ∧ exPlacementFig1.card = 4 := by
  rw [mem_rookPlacements, isRookPlacement_iff]; decide

/-- Two finite boards $B_1$ and $B_2$ are rook equivalent if $r_k(B_1) = r_k(B_2)$ for all
$k \ge 0$. -/
def RookEquiv (B₁ B₂ : Finset (ℕ × ℕ)) : Prop := ∀ k : ℕ, rookNumber B₁ k = rookNumber B₂ k
/-- Definitional unfolding of `RookEquiv`. -/
theorem rookEquiv_def (B₁ B₂ : Finset (ℕ × ℕ)) :
    RookEquiv B₁ B₂ = ∀ k : ℕ, rookNumber B₁ k = rookNumber B₂ k := rfl
@[simp, grind =] theorem rookEquiv_iff {B₁ B₂ : Finset (ℕ × ℕ)} :
    RookEquiv B₁ B₂ ↔ ∀ k : ℕ, rookNumber B₁ k = rookNumber B₂ k := Iff.rfl
@[refl] theorem RookEquiv.refl (B : Finset (ℕ × ℕ)) : RookEquiv B B := fun _ ↦ rfl
@[symm] theorem RookEquiv.symm {B₁ B₂ : Finset (ℕ × ℕ)} (h : RookEquiv B₁ B₂) : RookEquiv B₂ B₁ :=
  fun k ↦ (h k).symm
@[trans] theorem RookEquiv.trans {B₁ B₂ B₃ : Finset (ℕ × ℕ)} (h₁₂ : RookEquiv B₁ B₂)
    (h₂₃ : RookEquiv B₂ B₃) : RookEquiv B₁ B₃ := fun k ↦ (h₁₂ k).trans (h₂₃ k)

/-! ### Section 2: Ferrers Boards -/

/-- A Ferrers board $B = (b_1, \dots, b_n)$ with $n$ columns, specified by 0-indexed non-decreasing
column heights $0 \le b_0 \le b_1 \le \dots \le b_{n - 1}$. -/
@[ext]
structure FerrersBoard (n : ℕ) where
  /-- Column height $b_i$ of the $i$-th column from the left. -/
  colHeight : Fin n → ℕ
  /-- Weak monotonicity $b_i \le b_j$ for $i \le j$. -/
  mono : Monotone colHeight
  deriving DecidableEq

namespace FerrersBoard

/-- The finite set of 0-indexed cells $(r, c)$ of a Ferrers board $B$, consisting of the bottom
$b_i$ cells $0 \le r < b_i$ in each column $i < n$. -/
def cells {n : ℕ} (B : FerrersBoard n) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin n)).biUnion fun i ↦
    (Finset.range (B.colHeight i)).image fun r ↦ (r, i.1)
/-- Definitional unfolding of `FerrersBoard.cells`. -/
theorem cells_def {n : ℕ} (B : FerrersBoard n) :
    B.cells = (Finset.univ : Finset (Fin n)).biUnion fun i ↦
      (Finset.range (B.colHeight i)).image fun r ↦ (r, i.1) := rfl
@[simp, grind =] theorem mem_cells {n : ℕ} (B : FerrersBoard n) {c : ℕ × ℕ} :
    c ∈ B.cells ↔ ∃ h : c.2 < n, c.1 < B.colHeight ⟨c.2, h⟩ := by
  rcases c with ⟨r, j⟩
  simp only [cells_def, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, r', hr', rfl, rfl⟩; exact ⟨i.isLt, hr'⟩
  · rintro ⟨hj, hr⟩; exact ⟨⟨j, hj⟩, r, hr, rfl, rfl⟩
/-- Membership of $(r, i)$ in `B.cells` for a column index `i : Fin n`. -/
theorem mem_cells_mk {n : ℕ} (B : FerrersBoard n) (r : ℕ) (i : Fin n) :
    (r, i.1) ∈ B.cells ↔ r < B.colHeight i := by simp [mem_cells, i.isLt]

/-- Downward row closure of `FerrersBoard.cells` within each column. -/
theorem mem_cells_of_lt_row {n : ℕ} {B : FerrersBoard n} {r₁ r₂ col : ℕ}
    (hr : r₁ ≤ r₂) (hmem : (r₂, col) ∈ B.cells) : (r₁, col) ∈ B.cells := by
  obtain ⟨hcol, hr₂⟩ := (B.mem_cells).mp hmem
  exact (B.mem_cells).mpr ⟨hcol, lt_of_le_of_lt hr hr₂⟩

/-- Rightward column closure of `FerrersBoard.cells` at a fixed row index. -/
theorem mem_cells_of_le_col {n : ℕ} {B : FerrersBoard n} {r c₁ c₂ : ℕ}
    (hc : c₁ ≤ c₂) (hc₂ : c₂ < n) (hmem : (r, c₁) ∈ B.cells) : (r, c₂) ∈ B.cells := by
  obtain ⟨hc₁, hr⟩ := (B.mem_cells).mp hmem
  exact (B.mem_cells).mpr ⟨hc₂, lt_of_lt_of_le hr (B.mono (hc : (⟨c₁, hc₁⟩ : Fin n) ≤ ⟨c₂, hc₂⟩))⟩

/-- Total cell count of a Ferrers board equals the sum of its column heights. -/
theorem card_cells {n : ℕ} (B : FerrersBoard n) : B.cells.card = ∑ i : Fin n, B.colHeight i := by
  rw [cells_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_range]
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun c hci hcj ↦ by
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hci
      obtain ⟨r₂, _, heq⟩ := Finset.mem_image.mp hcj
      exact hij (Fin.ext (Prod.mk.inj heq).2.symm)

/-- When every column height is at most $mn$, the Ferrers board lies inside `levelGrid n m`. -/
theorem cells_subset_levelGrid {n m : ℕ} (B : FerrersBoard n)
    (hB : ∀ i : Fin n, B.colHeight i ≤ m * n) : B.cells ⊆ levelGrid n m := by
  intro c hc
  obtain ⟨hc2, hc1⟩ := (B.mem_cells).mp hc
  exact mem_levelGrid.mpr ⟨lt_of_lt_of_le hc1 (hB ⟨c.2, hc2⟩), hc2⟩

/-- When every column height is at most $n$, the Ferrers board lies inside `squareGrid n`. -/
theorem cells_subset_squareGrid {n : ℕ} (B : FerrersBoard n)
    (hB : ∀ i : Fin n, B.colHeight i ≤ n) : B.cells ⊆ squareGrid n := by
  simpa using B.cells_subset_levelGrid (m := 1) (by simpa using hB)

/-- The unique Ferrers board with $0$ columns. -/
def empty : FerrersBoard 0 := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
@[simp] theorem cells_empty : empty.cells = ∅ := by ext c; simp [mem_cells]

/-- Every $0$-column Ferrers board equals `FerrersBoard.empty`. -/
theorem eq_empty (B : FerrersBoard 0) : B = empty := by ext i; exact Fin.elim0 i

/-- Append a rightmost column of height $b$ dominating all existing column heights of $B$. -/
def snoc {n : ℕ} (B : FerrersBoard n) (b : ℕ) (hb : ∀ i : Fin n, B.colHeight i ≤ b) :
    FerrersBoard (n + 1) where
  colHeight := Fin.snoc B.colHeight b
  mono := by
    refine Fin.lastCases ?_ (fun i' ↦ ?_)
    · intro j hij; obtain rfl : j = Fin.last n := le_antisymm (Fin.le_last j) hij; exact le_rfl
    · refine Fin.lastCases (fun _ ↦ by simpa using hb i') (fun j' hij ↦ ?_)
      simpa using B.mono (Fin.castSucc_le_castSucc_iff.mp hij)

/-- Restrict an $(n + 1)$-column Ferrers board to its first $n$ columns. -/
def init {n : ℕ} (B : FerrersBoard (n + 1)) : FerrersBoard n where
  colHeight i := B.colHeight i.castSucc
  mono _ _ hij := B.mono (Fin.castSucc_le_castSucc_iff.mpr hij)
@[simp] theorem colHeight_init {n : ℕ} (B : FerrersBoard (n + 1)) (i : Fin n) :
    B.init.colHeight i = B.colHeight i.castSucc := rfl
@[simp] theorem colHeight_snoc_castSucc {n : ℕ} (B : FerrersBoard n) (b : ℕ)
    (hb : ∀ i : Fin n, B.colHeight i ≤ b) (i : Fin n) :
    (B.snoc b hb).colHeight i.castSucc = B.colHeight i := by simp [snoc]
@[simp] theorem colHeight_snoc_last {n : ℕ} (B : FerrersBoard n) (b : ℕ)
    (hb : ∀ i : Fin n, B.colHeight i ≤ b) :
    (B.snoc b hb).colHeight (Fin.last n) = b := by simp [snoc]
@[simp]
theorem init_snoc {n : ℕ} (B : FerrersBoard n) (b : ℕ) (hb : ∀ i : Fin n, B.colHeight i ≤ b) :
    (B.snoc b hb).init = B := by ext i; simp
@[simp] theorem snoc_init_last {n : ℕ} (B : FerrersBoard (n + 1)) :
    B.init.snoc (B.colHeight (Fin.last n)) (fun i ↦ B.mono (Fin.le_last i.castSucc)) = B := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact colHeight_snoc_last B.init _ _
  · exact colHeight_snoc_castSucc B.init _ _ j

/-- Decomposition of the cells of `B.snoc b hb` into `B.cells` and the last column
$\{(r, n) : r < b\}$. -/
theorem cells_snoc {n : ℕ} (B : FerrersBoard n) (b : ℕ) (hb : ∀ i : Fin n, B.colHeight i ≤ b) :
    (B.snoc b hb).cells = B.cells ∪ (Finset.range b).image (fun r ↦ (r, n)) := by
  ext ⟨r, col⟩
  simp only [mem_cells, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨hc, hr⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hc) with hcol | hlt
    · right
      have hlast : (⟨col, hc⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hcol
      rw [hlast, colHeight_snoc_last] at hr
      exact ⟨r, hr, rfl, hcol.symm⟩
    · left
      have hcast : (⟨col, hc⟩ : Fin (n + 1)) = (⟨col, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hcast, colHeight_snoc_castSucc] at hr
      exact ⟨hlt, hr⟩
  · rintro (⟨hlt, hr⟩ | ⟨r', hr', rfl, rfl⟩)
    · refine ⟨Nat.lt_succ_of_lt hlt, ?_⟩
      have hcast : (⟨col, Nat.lt_succ_of_lt hlt⟩ : Fin (n + 1)) = (⟨col, hlt⟩ : Fin n).castSucc :=
        Fin.ext rfl
      rw [hcast, colHeight_snoc_castSucc]
      exact hr
    · refine ⟨Nat.lt_succ_self n, ?_⟩
      have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [hlast, colHeight_snoc_last]
      exact hr'

/-- Disjointness of `B.cells` and the appended $n$-th column $\{(r, n) : r < b\}$. -/
theorem disjoint_cells_lastCol {n : ℕ} (B : FerrersBoard n) (b : ℕ) :
    Disjoint B.cells ((Finset.range b).image fun r ↦ (r, n)) := by
  rw [Finset.disjoint_left]
  intro c hcB hcn
  obtain ⟨hc2, _⟩ := (B.mem_cells).mp hcB
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hcn
  exact (Nat.lt_irrefl n) hc2

/-- Cell decomposition of an $(n + 1)$-column Ferrers board into `B.init.cells` and its last
column. -/
theorem cells_eq_init_union_lastCol {n : ℕ} (B : FerrersBoard (n + 1)) :
    B.cells = B.init.cells ∪ (Finset.range (B.colHeight (Fin.last n))).image (fun r ↦ (r, n)) := by
  conv_lhs => rw [← B.snoc_init_last]
  exact cells_snoc B.init (B.colHeight (Fin.last n)) _

/-- Injective map into `Fin n` on any subset of `B.cells` having pairwise distinct columns. -/
theorem card_le_cols_of_col_inj {n : ℕ} (B : FerrersBoard n) {F : Finset (ℕ × ℕ)}
    (hFB : F ⊆ B.cells) (hcol : ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → c₁.2 ≠ c₂.2) : F.card ≤ n := by
  have hsub : F.image Prod.snd ⊆ Finset.range n := fun j hj ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr ((B.mem_cells).mp (hFB hc)).1
  have hinj : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := fun c₁ hc₁ c₂ hc₂ heq ↦
    by_contra fun hne ↦ hcol c₁ hc₁ c₂ hc₂ hne heq
  calc
    F.card = (F.image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

end FerrersBoard

/-- The four-column Ferrers board $B_1 = (1, 1, 2, 4)$. -/
def exFerrersFig2Left : FerrersBoard 4 := ⟨![1, 1, 2, 4], by decide⟩

/-- The non-Ferrers board $B_2$ obtained from $B_1 = (1, 1, 2, 4)$ by adding cell $(1, 0)$ so that
column heights $(2, 1, 2, 4)$ fail to be weakly increasing. -/
def exNonFerrersFig2Right : Finset (ℕ × ℕ) := exFerrersFig2Left.cells ∪ {(1, 0)}

/-- `exNonFerrersFig2Right` is not the cell set of any four-column Ferrers board. -/
theorem not_exists_ferrersBoard_exNonFerrersFig2Right :
    ¬ ∃ B : FerrersBoard 4, B.cells = exNonFerrersFig2Right := by
  rintro ⟨B, hB⟩
  have h10 : (1, 0) ∈ B.cells := by
    rw [hB, exNonFerrersFig2Right]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have h11 : (1, 1) ∉ B.cells := by rw [hB]; decide
  have hle : B.colHeight 0 ≤ B.colHeight 1 := B.mono (by decide : (0 : Fin 4) ≤ 1)
  have hb0 : 1 < B.colHeight 0 := (B.mem_cells_mk 1 0).mp h10
  have hb1 : ¬ 1 < B.colHeight 1 := fun h ↦ h11 ((B.mem_cells_mk 1 1).mpr h)
  omega

/-! ### Section 3: Falling Factorials, $m$-Falling Factorials, and Classical Rook Polynomial -/

/-- The $k$-th falling factorial polynomial $X\downarrow_k = \prod_{i = 0}^{k - 1} (X - i)$ over a
commutative ring $R$. -/
noncomputable def fallingFactorialPoly (R : Type*) [CommRing R] (k : ℕ) : R[X] := descPochhammer R k
/-- Definitional unfolding of `fallingFactorialPoly`. -/
theorem fallingFactorialPoly_def (R : Type*) [CommRing R] (k : ℕ) :
    fallingFactorialPoly R k = descPochhammer R k := rfl
@[simp] theorem fallingFactorialPoly_zero (R : Type*) [CommRing R] : fallingFactorialPoly R 0 = 1 :=
  descPochhammer_zero R
@[simp] theorem fallingFactorialPoly_one (R : Type*) [CommRing R] :
    fallingFactorialPoly R 1 = Polynomial.X := descPochhammer_one R

/-- Recurrence $X\downarrow_{k + 1} = X\downarrow_k \cdot (X - k)$ for `fallingFactorialPoly`. -/
theorem fallingFactorialPoly_succ (R : Type*) [CommRing R] (k : ℕ) :
    fallingFactorialPoly R (k + 1) =
      fallingFactorialPoly R k * (Polynomial.X - Polynomial.C (k : R)) := by
  rw [fallingFactorialPoly_def, fallingFactorialPoly_def, descPochhammer_succ_right,
    Polynomial.C_eq_natCast]
@[simp] theorem eval_fallingFactorialPoly {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (fallingFactorialPoly R k).eval x = ∏ i ∈ Finset.range k, (x - (i : R)) :=
  descPochhammer_eval_eq_prod_range k x
@[simp]
theorem map_fallingFactorialPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    (fallingFactorialPoly R k).map f = fallingFactorialPoly S k := descPochhammer_map f k

/-- The $m$-falling factorial $x\downarrow_{k, m} = \prod_{i = 0}^{k - 1} (x - mi)$ of an element
$x$ in a commutative ring $R$. -/
def mFallingFactorial {R : Type*} [CommRing R] (x : R) (k m : ℕ) : R :=
  ∏ i ∈ Finset.range k, (x - ((m * i : ℕ) : R))
/-- Definitional unfolding of `mFallingFactorial`. -/
theorem mFallingFactorial_def {R : Type*} [CommRing R] (x : R) (k m : ℕ) :
    mFallingFactorial x k m = ∏ i ∈ Finset.range k, (x - ((m * i : ℕ) : R)) := rfl
@[simp] theorem mFallingFactorial_zero {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    mFallingFactorial x 0 m = 1 := Finset.prod_range_zero _
@[simp] theorem mFallingFactorial_one {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    mFallingFactorial x 1 m = x := by simp [mFallingFactorial_def]

/-- Step identity $x\downarrow_{k + 1, m} = x\downarrow_{k, m} \cdot (x - mk)$. -/
theorem mFallingFactorial_succ {R : Type*} [CommRing R] (x : R) (k m : ℕ) :
    mFallingFactorial x (k + 1) m = mFallingFactorial x k m * (x - ((m * k : ℕ) : R)) :=
  Finset.prod_range_succ _ k
/-- Single-factor formula $1\downarrow_{1, m} = 1$. -/
theorem mFallingFactorial_one_one {R : Type*} [CommRing R] (m : ℕ) :
    mFallingFactorial (1 : R) 1 m = 1 := mFallingFactorial_one (1 : R) m

/-- Two-factor formula $1\downarrow_{2, m} = 1 - m$. -/
theorem mFallingFactorial_one_two {R : Type*} [CommRing R] (m : ℕ) :
    mFallingFactorial (1 : R) 2 m = 1 - (m : R) := by
  rw [mFallingFactorial_succ, mFallingFactorial_one]; simp

/-- The $m$-falling factorial polynomial
$X\downarrow_{k, m} = \prod_{i = 0}^{k - 1} (X - mi) \in R[X]$ over a commutative ring $R$. -/
noncomputable def mFallingFactorialPoly (R : Type*) [CommRing R] (k m : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C ((m * i : ℕ) : R))
/-- Definitional unfolding of `mFallingFactorialPoly`. -/
theorem mFallingFactorialPoly_def (R : Type*) [CommRing R] (k m : ℕ) :
    mFallingFactorialPoly R k m =
      ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C ((m * i : ℕ) : R)) := rfl
@[simp] theorem mFallingFactorialPoly_zero (R : Type*) [CommRing R] (m : ℕ) :
    mFallingFactorialPoly R 0 m = 1 := Finset.prod_range_zero _
@[simp] theorem mFallingFactorialPoly_one (R : Type*) [CommRing R] (m : ℕ) :
    mFallingFactorialPoly R 1 m = Polynomial.X := by simp [mFallingFactorialPoly_def]

/-- Step identity $X\downarrow_{k + 1, m} = X\downarrow_{k, m} \cdot (X - mk)$ in $R[X]$. -/
theorem mFallingFactorialPoly_succ (R : Type*) [CommRing R] (k m : ℕ) :
    mFallingFactorialPoly R (k + 1) m =
      mFallingFactorialPoly R k m * (Polynomial.X - Polynomial.C ((m * k : ℕ) : R)) :=
  Finset.prod_range_succ _ k
@[simp] theorem eval_mFallingFactorialPoly {R : Type*} [CommRing R] (k m : ℕ) (x : R) :
    (mFallingFactorialPoly R k m).eval x = mFallingFactorial x k m := by
  induction k with
  | zero => simp
  | succ k ih => simp [mFallingFactorialPoly_succ, mFallingFactorial_succ, ih]
@[simp] theorem map_mFallingFactorialPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k m : ℕ) : (mFallingFactorialPoly R k m).map f = mFallingFactorialPoly S k m := by
  induction k with
  | zero => simp
  | succ k ih => simp [mFallingFactorialPoly_succ, ih]

/-- At $m = 1$, `mFallingFactorialPoly R k 1` agrees with `fallingFactorialPoly R k`. -/
@[simp] theorem mFallingFactorialPoly_one_eq_fallingFactorialPoly (R : Type*) [CommRing R] (k : ℕ) :
    mFallingFactorialPoly R k 1 = fallingFactorialPoly R k := by
  induction k with
  | zero => simp
  | succ k ih => simp [mFallingFactorialPoly_succ, fallingFactorialPoly_succ, ih]

/-- Every $m$-falling factorial polynomial is monic over any commutative ring $R$. -/
theorem monic_mFallingFactorialPoly (R : Type*) [CommRing R] (k m : ℕ) :
    (mFallingFactorialPoly R k m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- Every classical falling factorial polynomial is monic over any commutative ring $R$. -/
theorem monic_fallingFactorialPoly (R : Type*) [CommRing R] (k : ℕ) :
    (fallingFactorialPoly R k).Monic := by
  rw [← mFallingFactorialPoly_one_eq_fallingFactorialPoly]
  exact monic_mFallingFactorialPoly R k 1
@[simp] theorem natDegree_mFallingFactorialPoly (R : Type*) [CommRing R] [Nontrivial R] (k m : ℕ) :
    (mFallingFactorialPoly R k m).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mFallingFactorialPoly_succ,
      (monic_mFallingFactorialPoly R k m).natDegree_mul (Polynomial.monic_X_sub_C _), ih,
      Polynomial.natDegree_X_sub_C]
@[simp] theorem natDegree_fallingFactorialPoly (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    (fallingFactorialPoly R k).natDegree = k := by
  rw [← mFallingFactorialPoly_one_eq_fallingFactorialPoly]
  exact natDegree_mFallingFactorialPoly R k 1

/-- Telescopic step-shift identity for elements: for $k \le n$,
$(x + b - mn) \cdot x\downarrow_{n - k, m} = x\downarrow_{n - k + 1, m} + (b - mk) \cdot
x\downarrow_{n - k, m}$. -/
theorem add_sub_mul_mFallingFactorial {R : Type*} [CommRing R] (x b : R) {n k : ℕ} (m : ℕ)
    (hk : k ≤ n) :
    (x + b - ((m * n : ℕ) : R)) * mFallingFactorial x (n - k) m =
      mFallingFactorial x (n - k + 1) m +
        (b - ((m * k : ℕ) : R)) * mFallingFactorial x (n - k) m := by
  rw [mFallingFactorial_succ]
  have hmn : m * n = m * (n - k) + m * k := by rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have hmnc : ((m * n : ℕ) : R) = ((m * (n - k) : ℕ) : R) + ((m * k : ℕ) : R) := by
    rw [hmn, Nat.cast_add]
  rw [hmnc]; ring

/-- Telescopic step-shift identity in $R[X]$: for $k \le n$,
$(X + b - mn) \cdot X\downarrow_{n - k, m} = X\downarrow_{n - k + 1, m} + (b - mk) \cdot
X\downarrow_{n - k, m}$. -/
theorem X_add_sub_mul_mFallingFactorialPoly (R : Type*) [CommRing R] (b : R) {n k : ℕ} (m : ℕ)
    (hk : k ≤ n) :
    (Polynomial.X + Polynomial.C b - Polynomial.C ((m * n : ℕ) : R)) *
        mFallingFactorialPoly R (n - k) m =
      mFallingFactorialPoly R (n - k + 1) m +
        Polynomial.C (b - ((m * k : ℕ) : R)) * mFallingFactorialPoly R (n - k) m := by
  rw [mFallingFactorialPoly_succ]
  have hmn : m * n = m * (n - k) + m * k := by rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have hmnc : Polynomial.C ((m * n : ℕ) : R) =
      Polynomial.C ((m * (n - k) : ℕ) : R) + Polynomial.C ((m * k : ℕ) : R) := by
    rw [hmn, Nat.cast_add, map_add]
  rw [hmnc, map_sub]; ring

private theorem eq_of_sum_monic_deg_eq {R : Type*} [CommRing R] (n : ℕ) (P : ℕ → R[X])
    (hmon : ∀ d, (P d).Monic) (hdeg : ∀ d, [Nontrivial R] → (P d).natDegree = d) :
    ∀ a b : ℕ → R,
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * P (n - k) =
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * P (n - k) →
      ∀ k ≤ n, a k = b k := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · intro _ _ _ _ _; exact Subsingleton.elim _ _
  · induction n with
    | zero =>
      intro a b hsum k hk
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [Finset.sum_range_one, Finset.sum_range_one, Nat.sub_zero] at hsum
      have hP0 : (P 0).coeff 0 = 1 := by
        have hm : (P 0).coeff (P 0).natDegree = 1 := hmon 0
        rwa [hdeg 0] at hm
      simpa [Polynomial.coeff_C_mul, hP0] using congrArg (fun p : R[X] ↦ p.coeff 0) hsum
    | succ n ih =>
      intro a b hsum
      have htop : ∀ f : ℕ → R,
          (∑ k ∈ Finset.range (n + 1 + 1), Polynomial.C (f k) * P (n + 1 - k)).coeff (n + 1) =
            f 0 := fun f ↦ by
        rw [Finset.sum_range_succ', Polynomial.coeff_add, Nat.sub_zero]
        have hPn : (P (n + 1)).coeff (n + 1) = 1 := by
          have hm : (P (n + 1)).coeff (P (n + 1)).natDegree = 1 := hmon (n + 1)
          rwa [hdeg (n + 1)] at hm
        have hrest :
            (∑ x ∈ Finset.range (n + 1),
              Polynomial.C (f (x + 1)) * P (n - x)).coeff (n + 1) = 0 := by
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hlt : (P (n - x)).natDegree < n + 1 := by
            rw [hdeg]; have := Finset.mem_range.mp hx; omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
        simp only [Nat.succ_sub_succ_eq_sub]
        rw [hrest, Polynomial.coeff_C_mul, hPn, mul_one, zero_add]
      have ha0 : a 0 = b 0 := by
        have hc := congrArg (fun p : R[X] ↦ p.coeff (n + 1)) hsum
        rwa [htop a, htop b] at hc
      have htail :
          ∑ x ∈ Finset.range (n + 1), Polynomial.C (a (x + 1)) * P (n - x) =
            ∑ x ∈ Finset.range (n + 1), Polynomial.C (b (x + 1)) * P (n - x) := by
        have hsum' := hsum
        rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' _ (n + 1), ha0] at hsum'
        simpa [Nat.succ_sub_succ_eq_sub] using add_right_cancel hsum'
      rintro (_ | k') hk
      · exact ha0
      · exact ih (fun x ↦ a (x + 1)) (fun x ↦ b (x + 1)) htail k' (by omega)

/-- Linear independence of the $m$-falling factorial polynomials
$\{X\downarrow_{n - k, m}\}_{0 \le k \le n}$ over any commutative ring $R$ and any
$m \in \mathbb{N}$: matching expansions have equal coefficients at every $k \le n$. -/
theorem eq_of_sum_mFallingFactorialPoly_eq {R : Type*} [CommRing R] {n m : ℕ} {a b : ℕ → R}
    (h : ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * mFallingFactorialPoly R (n - k) m =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * mFallingFactorialPoly R (n - k) m) :
    ∀ k ≤ n, a k = b k :=
  eq_of_sum_monic_deg_eq n (fun d ↦ mFallingFactorialPoly R d m)
    (fun d ↦ monic_mFallingFactorialPoly R d m)
    (fun d _ ↦ natDegree_mFallingFactorialPoly R d m) a b h

/-- Linear independence of the classical falling factorial polynomials
$\{X\downarrow_{n - k}\}_{0 \le k \le n}$ over any commutative ring $R$. -/
theorem eq_of_sum_fallingFactorialPoly_eq {R : Type*} [CommRing R] {n : ℕ} {a b : ℕ → R}
    (h : ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * fallingFactorialPoly R (n - k) =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (b k) * fallingFactorialPoly R (n - k)) :
    ∀ k ≤ n, a k = b k := by
  simp only [← mFallingFactorialPoly_one_eq_fallingFactorialPoly] at h
  exact eq_of_sum_mFallingFactorialPoly_eq h

/-- The Goldman--Joichi--White rook polynomial
$p(B, X) = \sum_{k = 0}^n r_k(B) X\downarrow_{n - k}$ of an $n$-column Ferrers board $B$ over a
commutative ring $R$. -/
noncomputable def rookPolyGJW (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (rookNumber B.cells k : R) * fallingFactorialPoly R (n - k)
/-- Definitional unfolding of `rookPolyGJW`. -/
theorem rookPolyGJW_def (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) :
    rookPolyGJW R B = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (rookNumber B.cells k : R) * fallingFactorialPoly R (n - k) := rfl
@[simp] theorem map_rookPolyGJW {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (B : FerrersBoard n) : (rookPolyGJW R B).map f = rookPolyGJW S B := by
  simp [rookPolyGJW_def, Polynomial.map_sum]
@[simp]
theorem rookPolyGJW_empty (R : Type*) [CommRing R] : rookPolyGJW R FerrersBoard.empty = 1 := by
  simp [rookPolyGJW_def]

/-- Vanishing of $r_k(B)$ for an $n$-column Ferrers board when $k > n$. -/
theorem rookNumber_eq_zero_of_gt_cols {n : ℕ} (B : FerrersBoard n) {k : ℕ} (hk : n < k) :
    rookNumber B.cells k = 0 := by
  rw [rookNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF hcard
  have hF' := isRookPlacement_iff.mp (mem_rookPlacements.mp hF)
  have hle := B.card_le_cols_of_col_inj hF'.1 (fun c₁ hc₁ c₂ hc₂ hne ↦ (hF'.2 c₁ hc₁ c₂ hc₂ hne).2)
  omega

/-- Two $n$-column Ferrers boards are rook equivalent if and only if they have the same
Goldman--Joichi--White rook polynomial over $\mathbb{Z}$. -/
theorem rookEquiv_iff_rookPolyGJW_eq {n : ℕ} (B₁ B₂ : FerrersBoard n) :
    RookEquiv B₁.cells B₂.cells ↔ rookPolyGJW ℤ B₁ = rookPolyGJW ℤ B₂ := by
  refine ⟨fun h ↦ Finset.sum_congr rfl fun k _ ↦ by rw [h k], fun h k ↦ ?_⟩
  rcases le_or_gt k n with hkn | hkn
  · rw [rookPolyGJW_def, rookPolyGJW_def] at h
    exact Int.ofNat.inj (eq_of_sum_fallingFactorialPoly_eq h k hkn)
  · rw [rookNumber_eq_zero_of_gt_cols B₁ hkn, rookNumber_eq_zero_of_gt_cols B₂ hkn]

/-! ### Section 4: $m$-Level Rook Placements, Singleton Boards, Zones, and Level Numbers -/

/-- The 0-indexed $m$-level of a cell $c = (r, col)$, given by $\lfloor r / m \rfloor$: for
$m \ge 1$, level $0$ contains the bottom $m$ rows $0, \dots, m - 1$ and level $l$ contains rows
$lm, \dots, (l + 1)m - 1$. -/
def cellLevel (m : ℕ) (c : ℕ × ℕ) : ℕ := c.1 / m
/-- Definitional unfolding of `cellLevel`. -/
theorem cellLevel_def (m : ℕ) (c : ℕ × ℕ) : cellLevel m c = c.1 / m := rfl
@[simp] theorem cellLevel_one (c : ℕ × ℕ) : cellLevel 1 c = c.1 := Nat.div_one c.1

/-- Range characterization of `cellLevel m c = l` when $m \ge 1$. -/
theorem cellLevel_eq_iff {m : ℕ} (hm : 1 ≤ m) {c : ℕ × ℕ} {l : ℕ} :
    cellLevel m c = l ↔ l * m ≤ c.1 ∧ c.1 < (l + 1) * m := by
  have hm0 : 0 < m := by omega
  rw [cellLevel_def]
  constructor
  · rintro rfl
    have hmod := Nat.div_add_mod c.1 m
    have hlt := Nat.mod_lt c.1 hm0
    have hcomm : m * (c.1 / m) = c.1 / m * m := Nat.mul_comm _ _
    have hsucc : (c.1 / m + 1) * m = c.1 / m * m + m := Nat.succ_mul _ _
    omega
  · rintro ⟨hlo, hhi⟩
    have h1 : l ≤ c.1 / m := (Nat.le_div_iff_mul_le hm0).mpr hlo
    have h2 : c.1 / m < l + 1 := (Nat.div_lt_iff_lt_mul hm0).mpr hhi
    omega

/-- A subset $F \subseteq B$ is an $m$-level rook placement on $B$ if no two distinct cells of $F$
occupy the same $m$-level or the same column. -/
def IsMLevelRookPlacement (m : ℕ) (B F : Finset (ℕ × ℕ)) : Prop :=
  F ⊆ B ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → cellLevel m c₁ ≠ cellLevel m c₂ ∧ c₁.2 ≠ c₂.2
/-- Definitional unfolding of `IsMLevelRookPlacement`. -/
theorem isMLevelRookPlacement_def (m : ℕ) (B F : Finset (ℕ × ℕ)) :
    IsMLevelRookPlacement m B F =
      (F ⊆ B ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → cellLevel m c₁ ≠ cellLevel m c₂ ∧ c₁.2 ≠ c₂.2) := rfl
@[simp, grind =] theorem isMLevelRookPlacement_iff {m : ℕ} {B F : Finset (ℕ × ℕ)} :
    IsMLevelRookPlacement m B F ↔
      F ⊆ B ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → cellLevel m c₁ ≠ cellLevel m c₂ ∧ c₁.2 ≠ c₂.2 :=
  Iff.rfl

/-- Decidability of `IsMLevelRookPlacement`. -/
instance instDecidableIsMLevelRookPlacement (m : ℕ) (B F : Finset (ℕ × ℕ)) :
    Decidable (IsMLevelRookPlacement m B F) := by
  unfold IsMLevelRookPlacement; infer_instance
/-- The empty set is an $m$-level rook placement on any board $B$. -/
theorem isMLevelRookPlacement_empty (m : ℕ) (B : Finset (ℕ × ℕ)) : IsMLevelRookPlacement m B ∅ := by
  simp [IsMLevelRookPlacement]

/-- Every $m$-level rook placement on $B$ is also an ordinary rook placement on $B$. -/
theorem IsMLevelRookPlacement.isRookPlacement {m : ℕ} {B F : Finset (ℕ × ℕ)}
    (h : IsMLevelRookPlacement m B F) : IsRookPlacement B F :=
  isRookPlacement_iff.mpr ⟨h.1, fun c₁ hc₁ c₂ hc₂ hne ↦
    ⟨fun hrow ↦ (h.2 c₁ hc₁ c₂ hc₂ hne).1 (by simp [cellLevel_def, hrow]),
      (h.2 c₁ hc₁ c₂ hc₂ hne).2⟩⟩

/-- At $m = 1$, $1$-level rook placements coincide with ordinary rook placements. -/
theorem isMLevelRookPlacement_one_iff {B F : Finset (ℕ × ℕ)} :
    IsMLevelRookPlacement 1 B F ↔ IsRookPlacement B F := by
  simp [isMLevelRookPlacement_iff, isRookPlacement_iff]

/-- The finite set of all $m$-level rook placements on $B$. -/
def mLevelRookPlacements (B : Finset (ℕ × ℕ)) (m : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  B.powerset.filter (IsMLevelRookPlacement m B)
/-- Definitional unfolding of `mLevelRookPlacements`. -/
theorem mLevelRookPlacements_def (B : Finset (ℕ × ℕ)) (m : ℕ) :
    mLevelRookPlacements B m = B.powerset.filter (IsMLevelRookPlacement m B) := rfl
@[simp, grind =] theorem mem_mLevelRookPlacements {B F : Finset (ℕ × ℕ)} {m : ℕ} :
    F ∈ mLevelRookPlacements B m ↔ IsMLevelRookPlacement m B F := by
  rw [mLevelRookPlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
@[simp] theorem mLevelRookPlacements_one (B : Finset (ℕ × ℕ)) :
    mLevelRookPlacements B 1 = rookPlacements B := by ext F; simp
@[simp] theorem mLevelRookPlacements_empty (m : ℕ) : mLevelRookPlacements ∅ m = {∅} := by
  ext F
  simp only [mem_mLevelRookPlacements, isMLevelRookPlacement_iff, Finset.subset_empty,
    Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- The $k$-th $m$-level rook number $r_{k, m}(B)$: the number of $m$-level rook placements of $k$
rooks on $B$. -/
def mLevelRookNumber (B : Finset (ℕ × ℕ)) (m k : ℕ) : ℕ :=
  ((mLevelRookPlacements B m).filter fun F ↦ F.card = k).card
/-- Definitional unfolding of `mLevelRookNumber`. -/
theorem mLevelRookNumber_def (B : Finset (ℕ × ℕ)) (m k : ℕ) :
    mLevelRookNumber B m k = ((mLevelRookPlacements B m).filter fun F ↦ F.card = k).card := rfl
@[simp] theorem mLevelRookNumber_one_eq_rookNumber (B : Finset (ℕ × ℕ)) (k : ℕ) :
    mLevelRookNumber B 1 k = rookNumber B k := by simp [mLevelRookNumber_def, rookNumber_def]
@[simp]
theorem mLevelRookNumber_zero (B : Finset (ℕ × ℕ)) (m : ℕ) : mLevelRookNumber B m 0 = 1 := by
  rw [mLevelRookNumber_def]
  have h : (mLevelRookPlacements B m).filter (fun F ↦ F.card = 0) = {∅} := by
    ext F
    simp only [Finset.mem_filter, mem_mLevelRookPlacements, Finset.card_eq_zero,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isMLevelRookPlacement_empty m B, h⟩⟩
  rw [h, Finset.card_singleton]

/-- For an $n$-column Ferrers board $B$, $r_{k, m}(B) = 0$ whenever $k > n$. -/
theorem mLevelRookNumber_eq_zero_of_gt_cols {n : ℕ} (B : FerrersBoard n) (m : ℕ) {k : ℕ}
    (hk : n < k) : mLevelRookNumber B.cells m k = 0 := by
  rw [mLevelRookNumber_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro F hF hcard
  have hml := mem_mLevelRookPlacements.mp hF
  have hle := B.card_le_cols_of_col_inj hml.1 (fun c₁ hc₁ c₂ hc₂ hne ↦ (hml.2 c₁ hc₁ c₂ hc₂ hne).2)
  omega

/-- The $m$-level rook polynomial
$p_m(B, X) = \sum_{k = 0}^n r_{k, m}(B) X\downarrow_{n - k, m} \in R[X]$ of an $n$-column Ferrers
board $B$. -/
noncomputable def mLevelRookPoly (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (mLevelRookNumber B.cells m k : R) * mFallingFactorialPoly R (n - k) m
/-- Definitional unfolding of `mLevelRookPoly`. -/
theorem mLevelRookPoly_def (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    mLevelRookPoly R B m = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (mLevelRookNumber B.cells m k : R) * mFallingFactorialPoly R (n - k) m := rfl
@[simp]
theorem mLevelRookPoly_one_eq_rookPolyGJW (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) :
    mLevelRookPoly R B 1 = rookPolyGJW R B := by simp [mLevelRookPoly_def, rookPolyGJW_def]
@[simp] theorem map_mLevelRookPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (B : FerrersBoard n) (m : ℕ) : (mLevelRookPoly R B m).map f = mLevelRookPoly S B m := by
  simp [mLevelRookPoly_def, Polynomial.map_sum]
@[simp] theorem mLevelRookPoly_empty (R : Type*) [CommRing R] (m : ℕ) :
    mLevelRookPoly R FerrersBoard.empty m = 1 := by simp [mLevelRookPoly_def]

/-- Two $n$-column Ferrers boards are $m$-level rook equivalent if they have the same $m$-level rook
polynomial over $\mathbb{Z}$. -/
def MLevelRookEquiv {n : ℕ} (m : ℕ) (B₁ B₂ : FerrersBoard n) : Prop :=
  mLevelRookPoly ℤ B₁ m = mLevelRookPoly ℤ B₂ m
/-- Definitional unfolding of `MLevelRookEquiv`. -/
theorem mLevelRookEquiv_def {n : ℕ} (m : ℕ) (B₁ B₂ : FerrersBoard n) :
    MLevelRookEquiv m B₁ B₂ = (mLevelRookPoly ℤ B₁ m = mLevelRookPoly ℤ B₂ m) := rfl

/-- Two $n$-column Ferrers boards are $m$-level rook equivalent if and only if they have the same
$m$-level rook numbers $r_{k, m}$ for all $k \in \mathbb{N}$. -/
theorem mLevelRookEquiv_iff_forall_mLevelRookNumber {n : ℕ} (m : ℕ) (B₁ B₂ : FerrersBoard n) :
    MLevelRookEquiv m B₁ B₂ ↔
      ∀ k : ℕ, mLevelRookNumber B₁.cells m k = mLevelRookNumber B₂.cells m k := by
  rw [MLevelRookEquiv]
  refine ⟨fun h k ↦ ?_, fun h ↦ Finset.sum_congr rfl fun k _ ↦ by rw [h k]⟩
  rcases le_or_gt k n with hkn | hkn
  · rw [mLevelRookPoly_def, mLevelRookPoly_def] at h
    exact Int.ofNat.inj (eq_of_sum_mFallingFactorialPoly_eq h k hkn)
  · rw [mLevelRookNumber_eq_zero_of_gt_cols B₁ m hkn,
      mLevelRookNumber_eq_zero_of_gt_cols B₂ m hkn]

/-- The $m$-floor $\lfloor b \rfloor_m = (b / m) \cdot m$: for $m \ge 1$, the greatest multiple of
$m$ less than or equal to $b$. -/
def mFloor (b m : ℕ) : ℕ := (b / m) * m
/-- Definitional unfolding of `mFloor`. -/
theorem mFloor_def (b m : ℕ) : mFloor b m = (b / m) * m := rfl
@[simp] theorem mFloor_one (b : ℕ) : mFloor b 1 = b := by simp [mFloor_def]
@[simp] theorem mFloor_zero_left (m : ℕ) : mFloor 0 m = 0 := by simp [mFloor_def]

/-- `mFloor b m` never exceeds `b`. -/
theorem mFloor_le (b m : ℕ) : mFloor b m ≤ b := Nat.div_mul_le_self b m

/-- `m` divides `mFloor b m`. -/
theorem mFloor_dvd (b m : ℕ) : m ∣ mFloor b m := ⟨b / m, by rw [mFloor_def, mul_comm]⟩

/-- Monotonicity of `mFloor · m` in its first argument. -/
theorem mFloor_mono (m : ℕ) : Monotone (fun b ↦ mFloor b m) :=
  fun _ _ hab ↦ Nat.mul_le_mul_right m (Nat.div_le_div_right hab)

/-- Upper bound `b < mFloor b m + m` when $m \ge 1$. -/
theorem lt_mFloor_add_of_pos (b : ℕ) {m : ℕ} (hm : 1 ≤ m) : b < mFloor b m + m := by
  rw [mFloor_def, mul_comm]; exact Nat.lt_mul_div_succ b (by omega : 0 < m)

/-- Characterization of `mFloor b m` for $m \ge 1$ as the greatest multiple of $m$ less than or
equal to $b$. -/
theorem mFloor_eq_greatest_multiple (b : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    m ∣ mFloor b m ∧ mFloor b m ≤ b ∧ ∀ d : ℕ, m ∣ d → d ≤ b → d ≤ mFloor b m := by
  refine ⟨mFloor_dvd b m, mFloor_le b m, ?_⟩
  rintro d ⟨q, rfl⟩ hdb
  rw [mFloor_def]
  have hle : q ≤ b / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rwa [mul_comm])
  simpa [mul_comm] using Nat.mul_le_mul_left m hle

namespace FerrersBoard

/-- The column remainder $\rho_i = b_i - \lfloor b_i \rfloor_m$ of column $i$ of $B$. -/
def colRemainder {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) : ℕ :=
  B.colHeight i - mFloor (B.colHeight i) m
/-- Definitional unfolding of `FerrersBoard.colRemainder`. -/
theorem colRemainder_def {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) :
    B.colRemainder m i = B.colHeight i - mFloor (B.colHeight i) m := rfl

/-- `colRemainder` agrees with `b_i % m`. -/
theorem colRemainder_eq_mod {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) :
    B.colRemainder m i = B.colHeight i % m := by
  rw [colRemainder_def, mFloor_def, mul_comm, Nat.mod_def]

/-- Exact division decomposition $b_i = \lfloor b_i \rfloor_m + \rho_i$. -/
theorem mFloor_add_colRemainder {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) :
    mFloor (B.colHeight i) m + B.colRemainder m i = B.colHeight i :=
  Nat.add_sub_of_le (mFloor_le _ _)

/-- Strict bound $\rho_i < m$ when $m \ge 1$. -/
theorem colRemainder_lt {n : ℕ} (B : FerrersBoard n) {m : ℕ} (hm : 1 ≤ m) (i : Fin n) :
    B.colRemainder m i < m := by
  rw [colRemainder_eq_mod]; exact Nat.mod_lt _ (by omega : 0 < m)

/-- Monotonicity of $\lfloor b_i \rfloor_m$ across the columns of a Ferrers board $B$. -/
theorem mono_mFloor {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    Monotone (fun i : Fin n ↦ mFloor (B.colHeight i) m) := (mFloor_mono m).comp B.mono

/-- Number of cells of column $i$ of $B$ lying in level $l$: for $m \ge 1$, this equals
$\min(m, b_i - lm)$. -/
theorem card_cells_level_col {n : ℕ} (B : FerrersBoard n) {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (i : Fin n) :
    (B.cells.filter fun c ↦ cellLevel m c = l ∧ c.2 = i.1).card =
      min m (B.colHeight i - l * m) := by
  have hlm : (l + 1) * m = l * m + m := Nat.succ_mul l m
  have heq : B.cells.filter (fun c ↦ cellLevel m c = l ∧ c.2 = i.1) =
      (Finset.range (min m (B.colHeight i - l * m))).image (fun r ↦ (l * m + r, i.1)) := by
    ext ⟨row, col⟩
    simp only [Finset.mem_filter, mem_cells, cellLevel_eq_iff hm, hlm, Finset.mem_image,
      Finset.mem_range, Prod.mk.injEq, lt_min_iff]
    constructor
    · rintro ⟨⟨hcol, hrow⟩, ⟨hl1, hl2⟩, rfl⟩
      have hi : (⟨i.1, hcol⟩ : Fin n) = i := Fin.ext rfl
      rw [hi] at hrow
      exact ⟨row - l * m, ⟨by omega, by omega⟩, by omega, rfl⟩
    · rintro ⟨r, ⟨hrm, hrb⟩, rfl, rfl⟩
      refine ⟨⟨i.isLt, ?_⟩, ⟨by omega, by omega⟩, rfl⟩
      change l * m + r < B.colHeight i
      omega
  have hinj : Function.Injective (fun r : ℕ ↦ (l * m + r, i.1)) := fun a b h ↦
    Nat.add_left_cancel (Prod.mk.inj h).1
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Column $i$ partially fills level $l$ (with between $1$ and $m - 1$ cells) if and only if
$\lfloor b_i \rfloor_m = lm$ and $b_i - \lfloor b_i \rfloor_m \ne 0$. -/
theorem partial_level_col_iff {n : ℕ} (B : FerrersBoard n) {m : ℕ} (hm : 1 ≤ m) (l : ℕ)
    (i : Fin n) :
    (0 < (B.cells.filter fun c ↦ cellLevel m c = l ∧ c.2 = i.1).card ∧
        (B.cells.filter fun c ↦ cellLevel m c = l ∧ c.2 = i.1).card < m) ↔
      mFloor (B.colHeight i) m = l * m ∧ B.colHeight i - mFloor (B.colHeight i) m ≠ 0 := by
  rw [B.card_cells_level_col hm l i]
  have hdiv : (B.colHeight i / m) * m + B.colHeight i % m = B.colHeight i := by
    rw [mul_comm]; exact Nat.div_add_mod _ _
  have hmod : B.colHeight i % m < m := Nat.mod_lt _ (by omega : 0 < m)
  rw [mFloor_def]
  constructor
  · rintro ⟨hpos, hlt⟩
    have hsub : 0 < B.colHeight i - l * m ∧ B.colHeight i - l * m < m := by
      rcases min_cases m (B.colHeight i - l * m) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hlo : l * m < B.colHeight i := by omega
    have hhi : B.colHeight i < (l + 1) * m := by rw [Nat.succ_mul]; omega
    have hq1 : l ≤ B.colHeight i / m :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (Nat.le_of_lt hlo)
    have hq2 : B.colHeight i / m < l + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hhi
    have hql : B.colHeight i / m = l := by omega
    rw [hql]
    exact ⟨rfl, by omega⟩
  · rintro ⟨hfl, hne⟩
    rw [hfl] at hdiv hne
    rw [min_eq_right (by omega : B.colHeight i - l * m ≤ m)]
    omega

/-- A Ferrers board $B = (b_0, \dots, b_{n - 1})$ is a singleton board with respect to $m$ if
$b_i - \lfloor b_i \rfloor_m \ne 0$ implies $\lfloor b_i \rfloor_m < \lfloor b_{i + 1} \rfloor_m$
for every $i$ with $i + 1 < n$. -/
def IsSingletonBoard {n : ℕ} (B : FerrersBoard n) (m : ℕ) : Prop :=
  ∀ (i : Fin n) (hi : i.1 + 1 < n),
    B.colHeight i - mFloor (B.colHeight i) m ≠ 0 →
      mFloor (B.colHeight i) m < mFloor (B.colHeight ⟨i.1 + 1, hi⟩) m
/-- Definitional unfolding of `FerrersBoard.IsSingletonBoard`. -/
theorem isSingletonBoard_def {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    B.IsSingletonBoard m = ∀ (i : Fin n) (hi : i.1 + 1 < n),
      B.colHeight i - mFloor (B.colHeight i) m ≠ 0 →
        mFloor (B.colHeight i) m < mFloor (B.colHeight ⟨i.1 + 1, hi⟩) m := rfl

/-- Decidability of `FerrersBoard.IsSingletonBoard`. -/
instance instDecidableIsSingletonBoard {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    Decidable (B.IsSingletonBoard m) := by unfold IsSingletonBoard; infer_instance

/-- When $m = 1$, every Ferrers board is a singleton board. -/
@[simp] theorem isSingletonBoard_one {n : ℕ} (B : FerrersBoard n) : B.IsSingletonBoard 1 :=
  fun _ _ hne ↦ by simp at hne

/-- If `B` is a singleton board for `m`, then `B.init` is also a singleton board for `m`. -/
theorem IsSingletonBoard.init {n : ℕ} {B : FerrersBoard (n + 1)} {m : ℕ}
    (hB : B.IsSingletonBoard m) : B.init.IsSingletonBoard m :=
  fun i hi hne ↦ hB i.castSucc (Nat.lt_succ_of_lt hi) hne

/-- Geometric characterization of singleton boards for $m \ge 1$: $B$ is a singleton board if and
only if in each level $l$ at most one column of $B$ intersects level $l$ in at least one and fewer
than $m$ cells. -/
theorem isSingletonBoard_iff_unique_partial_col {n : ℕ} (B : FerrersBoard n) {m : ℕ}
    (hm : 1 ≤ m) :
    B.IsSingletonBoard m ↔
      ∀ l : ℕ, ∀ i j : Fin n,
        0 < (B.cells.filter fun c ↦ cellLevel m c = l ∧ c.2 = i.1).card →
        (B.cells.filter fun c ↦ cellLevel m c = l ∧ c.2 = i.1).card < m →
        0 < (B.cells.filter fun c ↦ cellLevel m c = l ∧ c.2 = j.1).card →
        (B.cells.filter fun c ↦ cellLevel m c = l ∧ c.2 = j.1).card < m → i = j := by
  constructor
  · intro hsing l i j hi_pos hi_lt hj_pos hj_lt
    obtain ⟨hfi, hri⟩ := (B.partial_level_col_iff hm l i).mp ⟨hi_pos, hi_lt⟩
    obtain ⟨hfj, hrj⟩ := (B.partial_level_col_iff hm l j).mp ⟨hj_pos, hj_lt⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi1 : i.1 + 1 ≤ j.1 := hij
      have hi1_lt : i.1 + 1 < n := lt_of_le_of_lt hi1 j.isLt
      have hstep := hsing i hi1_lt hri
      have hmono : mFloor (B.colHeight ⟨i.1 + 1, hi1_lt⟩) m ≤ mFloor (B.colHeight j) m :=
        B.mono_mFloor m (Fin.le_iff_val_le_val.mpr hi1)
      omega
    · rfl
    · have hj1 : j.1 + 1 ≤ i.1 := hji
      have hj1_lt : j.1 + 1 < n := lt_of_le_of_lt hj1 i.isLt
      have hstep := hsing j hj1_lt hrj
      have hmono : mFloor (B.colHeight ⟨j.1 + 1, hj1_lt⟩) m ≤ mFloor (B.colHeight i) m :=
        B.mono_mFloor m (Fin.le_iff_val_le_val.mpr hj1)
      omega
  · intro huniq i hi hri
    have hle_next : i ≤ ⟨i.1 + 1, hi⟩ := Fin.le_iff_val_le_val.mpr (Nat.le_succ i.1)
    have hm_le : mFloor (B.colHeight i) m ≤ mFloor (B.colHeight ⟨i.1 + 1, hi⟩) m :=
      B.mono_mFloor m hle_next
    rcases lt_or_eq_of_le hm_le with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨q, hq⟩ := mFloor_dvd (B.colHeight i) m
      have hl : mFloor (B.colHeight i) m = q * m := by rw [hq, mul_comm]
      have hbi_le : B.colHeight i ≤ B.colHeight ⟨i.1 + 1, hi⟩ := B.mono hle_next
      have hr_next : B.colHeight ⟨i.1 + 1, hi⟩ - mFloor (B.colHeight ⟨i.1 + 1, hi⟩) m ≠ 0 := by
        omega
      have hi_p := (B.partial_level_col_iff hm q i).mpr ⟨hl, hri⟩
      have hj_p := (B.partial_level_col_iff hm q ⟨i.1 + 1, hi⟩).mpr ⟨heq.symm.trans hl, hr_next⟩
      have hval := congrArg Fin.val (huniq q i ⟨i.1 + 1, hi⟩ hi_p.1 hi_p.2 hj_p.1 hj_p.2)
      change i.1 = i.1 + 1 at hval
      omega

/-- On a singleton board $B$ with $m \ge 1$, if column $c_1.2$ intersects level $l$ and
$c_1.2 < j < n$, then column $j$ contains all $m$ cells of level $l$ ($(l + 1)m \le b_j$). -/
theorem colHeight_ge_succ_mul_of_lt_col_of_isSingletonBoard {n : ℕ} {B : FerrersBoard n} {m : ℕ}
    (hB : B.IsSingletonBoard m) (hm : 1 ≤ m) {c₁ : ℕ × ℕ} {j : Fin n} {l : ℕ}
    (hc₁ : c₁ ∈ B.cells) (hl : cellLevel m c₁ = l) (hcol : c₁.2 < j.1) :
    (l + 1) * m ≤ B.colHeight j := by
  obtain ⟨hc₁_col, hc₁_row⟩ := (B.mem_cells).mp hc₁
  obtain ⟨hl_lo, _⟩ := (cellLevel_eq_iff hm).mp hl
  let i : Fin n := ⟨c₁.2, hc₁_col⟩
  have hbi : c₁.1 < B.colHeight i := hc₁_row
  rcases le_or_gt ((l + 1) * m) (B.colHeight i) with hfull | hpart
  · exact le_trans hfull (B.mono (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt hcol)))
  · have hq1 : l ≤ B.colHeight i / m :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (le_trans hl_lo (Nat.le_of_lt hbi))
    have hq2 : B.colHeight i / m < l + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hpart
    have hql : B.colHeight i / m = l := by omega
    have hfl : mFloor (B.colHeight i) m = l * m := by rw [mFloor_def, hql]
    have hrem : B.colHeight i - mFloor (B.colHeight i) m ≠ 0 := by omega
    have hi1 : i.1 + 1 < n := lt_of_le_of_lt hcol j.isLt
    have hstep : l * m < mFloor (B.colHeight ⟨i.1 + 1, hi1⟩) m := hfl ▸ hB i hi1 hrem
    obtain ⟨q', hq'⟩ := mFloor_dvd (B.colHeight ⟨i.1 + 1, hi1⟩) m
    have hq'm : mFloor (B.colHeight ⟨i.1 + 1, hi1⟩) m = q' * m := by rw [hq', mul_comm]
    have hle_q' : l + 1 ≤ q' := Nat.lt_of_mul_lt_mul_right (hq'm ▸ hstep)
    have hle_j : (⟨i.1 + 1, hi1⟩ : Fin n) ≤ j := Fin.le_iff_val_le_val.mpr hcol
    calc
      (l + 1) * m ≤ q' * m := Nat.mul_le_mul_right m hle_q'
      _ = mFloor (B.colHeight ⟨i.1 + 1, hi1⟩) m := hq'm.symm
      _ ≤ mFloor (B.colHeight j) m := B.mono_mFloor m hle_j
      _ ≤ B.colHeight j := mFloor_le _ _

/-- On a singleton board $B$ with $m \ge 1$, if $c_1 \in B$ lies in level $l$ and $c_1.2 < c_2 < n$,
then every cell $(lm + r, c_2)$ with $r < m$ belongs to $B$. -/
theorem mem_cells_level_of_lt_col_of_isSingletonBoard {n : ℕ} {B : FerrersBoard n} {m : ℕ}
    (hB : B.IsSingletonBoard m) (hm : 1 ≤ m) {c₁ : ℕ × ℕ} {c₂ l r : ℕ}
    (hc₁ : c₁ ∈ B.cells) (hl : cellLevel m c₁ = l) (hcol : c₁.2 < c₂) (hc₂ : c₂ < n)
    (hr : r < m) : (l * m + r, c₂) ∈ B.cells := by
  have hge := colHeight_ge_succ_mul_of_lt_col_of_isSingletonBoard hB hm hc₁ hl
    (j := ⟨c₂, hc₂⟩) hcol
  rw [Nat.succ_mul] at hge
  refine (B.mem_cells).mpr ⟨hc₂, ?_⟩
  change l * m + r < B.colHeight ⟨c₂, hc₂⟩
  omega

end FerrersBoard

/-- The four-column Ferrers board $B = (1, 2, 2, 3)$, which is a singleton board for $m = 2$ but not
for $m = 3$. -/
def exBoardFig3 : FerrersBoard 4 := ⟨![1, 2, 2, 3], by decide⟩

/-- `exBoardFig3` is a singleton board when $m = 2$ and is not a singleton board when $m = 3$. -/
theorem isSingletonBoard_exBoardFig3 :
    exBoardFig3.IsSingletonBoard 2 ∧ ¬ exBoardFig3.IsSingletonBoard 3 := by decide

namespace FerrersBoard

/-- A range $[s, t]$ of 0-indexed column indices is a zone of $B$ with respect to $m$ if it is a
maximal contiguous interval on which $\lfloor b_k \rfloor_m$ is constant. -/
def IsZone {n : ℕ} (B : FerrersBoard n) (m s t : ℕ) : Prop :=
  ∃ hs_lt : s < n, ∃ ht_lt : t < n,
    s ≤ t ∧
    (∀ k (hk : k < n), s ≤ k → k ≤ t →
      mFloor (B.colHeight ⟨k, hk⟩) m = mFloor (B.colHeight ⟨s, hs_lt⟩) m) ∧
    (∀ hs : 0 < s,
      mFloor (B.colHeight ⟨s - 1, Nat.lt_trans (Nat.sub_lt hs Nat.one_pos) hs_lt⟩) m ≠
        mFloor (B.colHeight ⟨s, hs_lt⟩) m) ∧
    (∀ ht : t + 1 < n,
      mFloor (B.colHeight ⟨t + 1, ht⟩) m ≠ mFloor (B.colHeight ⟨t, ht_lt⟩) m)

/-- Column $i$ is the last column index in its zone if either $i$ is the last column of $B$ or the
next column has strictly larger $m$-floor. -/
def IsZoneEnd {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) : Prop :=
  ∀ hi : i.1 + 1 < n, mFloor (B.colHeight i) m ≠ mFloor (B.colHeight ⟨i.1 + 1, hi⟩) m

/-- Decidability of `FerrersBoard.IsZoneEnd`. -/
instance instDecidableIsZoneEnd {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) :
    Decidable (B.IsZoneEnd m i) := by unfold IsZoneEnd; infer_instance

/-- Zone remainder $\rho_z = \sum_{k \in z} \rho_k$ of the zone $z$ containing column $i$. -/
def zoneRemainderAt {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
    mFloor (B.colHeight k) m = mFloor (B.colHeight i) m), B.colRemainder m k
/-- Definitional unfolding of `FerrersBoard.zoneRemainderAt`. -/
theorem zoneRemainderAt_def {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) :
    B.zoneRemainderAt m i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦
        mFloor (B.colHeight k) m = mFloor (B.colHeight i) m), B.colRemainder m k := rfl

/-- By monotonicity of $\lfloor b_k \rfloor_m$, a column $k$ shares the $m$-floor of a zone $[s, t]$
if and only if $s \le k \le t$. -/
theorem mFloor_eq_iff_mem_zone {n : ℕ} {B : FerrersBoard n} {m s t : ℕ}
    (hz : B.IsZone m s t) (k : Fin n) :
    mFloor (B.colHeight k) m = mFloor (B.colHeight ⟨s, hz.1⟩) m ↔ s ≤ k.1 ∧ k.1 ≤ t := by
  obtain ⟨hs_lt, ht_lt, hst, hconst, hleft, hright⟩ := hz
  refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hsk, hkt⟩ ↦ hconst k.1 k.isLt hsk hkt⟩
  · by_contra hlt
    push Not at hlt
    have hs_pos : 0 < s := by omega
    have hm1 : mFloor (B.colHeight k) m ≤
        mFloor (B.colHeight ⟨s - 1, Nat.lt_trans (Nat.sub_lt hs_pos Nat.one_pos) hs_lt⟩) m :=
      B.mono_mFloor m (Fin.le_iff_val_le_val.mpr (by change k.1 ≤ s - 1; omega))
    have hm2 : mFloor (B.colHeight ⟨s - 1, Nat.lt_trans (Nat.sub_lt hs_pos Nat.one_pos) hs_lt⟩) m ≤
        mFloor (B.colHeight ⟨s, hs_lt⟩) m :=
      B.mono_mFloor m (Fin.le_iff_val_le_val.mpr (Nat.sub_le s 1))
    exact hleft hs_pos (le_antisymm hm2 (heq ▸ hm1))
  · by_contra hgt
    push Not at hgt
    have ht1 : t + 1 < n := lt_of_le_of_lt hgt k.isLt
    have hm1 : mFloor (B.colHeight ⟨t, ht_lt⟩) m ≤ mFloor (B.colHeight ⟨t + 1, ht1⟩) m :=
      B.mono_mFloor m (Fin.le_iff_val_le_val.mpr (Nat.le_succ t))
    have hm2 : mFloor (B.colHeight ⟨t + 1, ht1⟩) m ≤ mFloor (B.colHeight k) m :=
      B.mono_mFloor m (Fin.le_iff_val_le_val.mpr hgt)
    have hts := hconst t ht_lt hst le_rfl
    exact hright ht1 (le_antisymm (by omega) hm1)

/-- Every column $i$ of $B$ belongs to a unique zone $[s, t]$ of $B$. -/
theorem existsUnique_zone_containing {n : ℕ} (B : FerrersBoard n) (m : ℕ) (i : Fin n) :
    ∃ s t : ℕ, B.IsZone m s t ∧ s ≤ i.1 ∧ i.1 ≤ t ∧
      ∀ s' t' : ℕ, B.IsZone m s' t' → s' ≤ i.1 → i.1 ≤ t' → s' = s ∧ t' = t := by
  let S : Finset (Fin n) :=
    Finset.univ.filter fun k : Fin n ↦ mFloor (B.colHeight k) m = mFloor (B.colHeight i) m
  have hiS : i ∈ S := by simp [S]
  let sFin : Fin n := S.min' ⟨i, hiS⟩
  let tFin : Fin n := S.max' ⟨i, hiS⟩
  have hs_eq : mFloor (B.colHeight sFin) m = mFloor (B.colHeight i) m :=
    (Finset.mem_filter.mp (Finset.min'_mem S ⟨i, hiS⟩)).2
  have ht_eq : mFloor (B.colHeight tFin) m = mFloor (B.colHeight i) m :=
    (Finset.mem_filter.mp (Finset.max'_mem S ⟨i, hiS⟩)).2
  have hsi : sFin.1 ≤ i.1 := Fin.le_iff_val_le_val.mp (Finset.min'_le S i hiS)
  have hit : i.1 ≤ tFin.1 := Fin.le_iff_val_le_val.mp (Finset.le_max' S i hiS)
  have hz : B.IsZone m sFin.1 tFin.1 := by
    refine ⟨sFin.isLt, tFin.isLt, le_trans hsi hit, ?_, ?_, ?_⟩
    · intro k hk hsk hkt
      have h1 : mFloor (B.colHeight sFin) m ≤ mFloor (B.colHeight ⟨k, hk⟩) m :=
        B.mono_mFloor m (Fin.le_iff_val_le_val.mpr hsk)
      have h2 : mFloor (B.colHeight ⟨k, hk⟩) m ≤ mFloor (B.colHeight tFin) m :=
        B.mono_mFloor m (Fin.le_iff_val_le_val.mpr hkt)
      change mFloor (B.colHeight ⟨k, hk⟩) m = mFloor (B.colHeight sFin) m; omega
    · intro hs_pos heq
      let prev : Fin n := ⟨sFin.1 - 1, Nat.lt_trans (Nat.sub_lt hs_pos Nat.one_pos) sFin.isLt⟩
      have hle := Fin.le_iff_val_le_val.mp
        (Finset.min'_le S prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hs_eq⟩))
      change sFin.1 ≤ sFin.1 - 1 at hle; omega
    · intro ht1 heq
      let next : Fin n := ⟨tFin.1 + 1, ht1⟩
      have hle := Fin.le_iff_val_le_val.mp
        (Finset.le_max' S next (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans ht_eq⟩))
      change tFin.1 + 1 ≤ tFin.1 at hle; omega
  refine ⟨sFin.1, tFin.1, hz, hsi, hit, fun s' t' hz' hs'i hit' ↦ ?_⟩
  have hi_eq' := (B.mFloor_eq_iff_mem_zone hz' i).mpr ⟨hs'i, hit'⟩
  have hiff : ∀ k : Fin n, (s' ≤ k.1 ∧ k.1 ≤ t') ↔ (sFin.1 ≤ k.1 ∧ k.1 ≤ tFin.1) := fun k ↦ by
    rw [← B.mFloor_eq_iff_mem_zone hz' k, ← B.mFloor_eq_iff_mem_zone hz k]
    change mFloor (B.colHeight k) m = mFloor (B.colHeight ⟨s', hz'.1⟩) m ↔
      mFloor (B.colHeight k) m = mFloor (B.colHeight sFin) m
    rw [← hi_eq', hs_eq]
  have hs_m : s' ≤ sFin.1 ∧ sFin.1 ≤ t' := (hiff sFin).mpr ⟨le_rfl, le_trans hsi hit⟩
  have hs'_m : sFin.1 ≤ s' ∧ s' ≤ tFin.1 := (hiff ⟨s', hz'.1⟩).mp ⟨le_rfl, hz'.2.2.1⟩
  have ht_m : s' ≤ tFin.1 ∧ tFin.1 ≤ t' := (hiff tFin).mpr ⟨le_trans hsi hit, le_rfl⟩
  have ht'_m : sFin.1 ≤ t' ∧ t' ≤ tFin.1 := (hiff ⟨t', hz'.2.1⟩).mp ⟨hz'.2.2.1, le_rfl⟩
  exact ⟨by omega, by omega⟩

/-- For a zone $[s, t]$ containing column $i$, column $i$ is the zone end `t` if and only if
`B.IsZoneEnd m i` holds, and `zoneRemainderAt` equals $\sum_{k = s}^t \rho_k$. -/
theorem isZoneEnd_iff_and_zoneRemainderAt_eq {n : ℕ} {B : FerrersBoard n} {m s t : ℕ}
    (hz : B.IsZone m s t) {i : Fin n} (hsi : s ≤ i.1) (hit : i.1 ≤ t) :
    (B.IsZoneEnd m i ↔ i.1 = t) ∧
      B.zoneRemainderAt m i =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ s ≤ k.1 ∧ k.1 ≤ t), B.colRemainder m k := by
  have hi_eq := (B.mFloor_eq_iff_mem_zone hz i).mpr ⟨hsi, hit⟩
  refine ⟨⟨fun hend ↦ ?_, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le hit with heq | hlt
    · exact heq
    · exfalso
      have hi1 : i.1 + 1 < n := lt_of_le_of_lt hlt hz.2.1
      have hnext := (B.mFloor_eq_iff_mem_zone hz ⟨i.1 + 1, hi1⟩).mpr ⟨Nat.le_succ_of_le hsi, hlt⟩
      exact hend hi1 (hi_eq.trans hnext.symm)
  · intro hit_eq hi1 heq
    have hi1' : t + 1 < n := hit_eq ▸ hi1
    have h1 : mFloor (B.colHeight i) m = mFloor (B.colHeight ⟨t, hz.2.1⟩) m :=
      congrArg (fun x : Fin n ↦ mFloor (B.colHeight x) m) (Fin.ext hit_eq)
    have h2 : mFloor (B.colHeight ⟨i.1 + 1, hi1⟩) m = mFloor (B.colHeight ⟨t + 1, hi1'⟩) m :=
      congrArg (fun x : Fin n ↦ mFloor (B.colHeight x) m) (Fin.ext (by simp [hit_eq]))
    exact hz.2.2.2.2.2 hi1' (h2.symm.trans (heq.symm.trans h1))
  · rw [zoneRemainderAt_def]; congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi_eq]
    exact B.mFloor_eq_iff_mem_zone hz k

/-- On a singleton board, every column $i$ with $\rho_i \ne 0$ is the end of its zone. -/
theorem isZoneEnd_of_colRemainder_ne_zero {n : ℕ} {B : FerrersBoard n} {m : ℕ}
    (hB : B.IsSingletonBoard m) {i : Fin n} (hrem : B.colRemainder m i ≠ 0) :
    B.IsZoneEnd m i := fun hi1 ↦ ne_of_lt (hB i hi1 hrem)

/-- The $(j + 1)$-th level number $l_{j + 1}$ of an $n$-column Ferrers board $B$ (`j : Fin n`): the
number of cells of $B$ in the $(j + 1)$-th level from the top among levels $0, \dots, n - 1$,
namely 0-indexed level $n - 1 - j$. -/
def levelNumber {n : ℕ} (B : FerrersBoard n) (m : ℕ) (j : Fin n) : ℕ :=
  (B.cells.filter fun c ↦ cellLevel m c = n - 1 - j.1).card
/-- Definitional unfolding of `FerrersBoard.levelNumber`. -/
theorem levelNumber_def {n : ℕ} (B : FerrersBoard n) (m : ℕ) (j : Fin n) :
    B.levelNumber m j = (B.cells.filter fun c ↦ cellLevel m c = n - 1 - j.1).card := rfl

/-- Column-by-column sum formula for `FerrersBoard.levelNumber` when $m \ge 1$. -/
theorem levelNumber_eq_sum_cols {n : ℕ} (B : FerrersBoard n) {m : ℕ} (hm : 1 ≤ m) (j : Fin n) :
    B.levelNumber m j = ∑ i : Fin n, min m (B.colHeight i - (n - 1 - j.1) * m) := by
  rw [levelNumber_def]
  have hpart : (B.cells.filter fun c ↦ cellLevel m c = n - 1 - j.1).card =
      ∑ i : Fin n, (B.cells.filter fun c ↦ cellLevel m c = n - 1 - j.1 ∧ c.2 = i.1).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hc, hl⟩ ↦ ⟨⟨c.2, ((B.mem_cells).mp hc).1⟩, hc, hl, rfl⟩,
        fun ⟨_, hc, hl, _⟩ ↦ ⟨hc, hl⟩⟩
    · intro i _ i' _ hii'
      exact Finset.disjoint_left.mpr fun c hci hci' ↦
        hii' (Fin.ext ((Finset.mem_filter.mp hci).2.2.symm.trans (Finset.mem_filter.mp hci').2.2))
  rw [hpart]
  exact Finset.sum_congr rfl fun i _ ↦ B.card_cells_level_col hm (n - 1 - j.1) i

end FerrersBoard

/-! ### Section 5: Weighted File Placements -/

/-- A subset $F \subseteq B$ is a file placement on $B$ if no two distinct cells of $F$ lie in the
same column. -/
def IsFilePlacement (B F : Finset (ℕ × ℕ)) : Prop :=
  F ⊆ B ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → c₁.2 ≠ c₂.2
/-- Definitional unfolding of `IsFilePlacement`. -/
theorem isFilePlacement_def (B F : Finset (ℕ × ℕ)) :
    IsFilePlacement B F = (F ⊆ B ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → c₁.2 ≠ c₂.2) := rfl
@[simp, grind =] theorem isFilePlacement_iff {B F : Finset (ℕ × ℕ)} :
    IsFilePlacement B F ↔ F ⊆ B ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → c₁.2 ≠ c₂.2 := Iff.rfl

/-- Decidability of `IsFilePlacement`. -/
instance instDecidableIsFilePlacement (B F : Finset (ℕ × ℕ)) : Decidable (IsFilePlacement B F) :=
  inferInstanceAs (Decidable (F ⊆ B ∧ ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ ≠ c₂ → c₁.2 ≠ c₂.2))
/-- The empty set is a file placement on any board $B$. -/
theorem isFilePlacement_empty (B : Finset (ℕ × ℕ)) : IsFilePlacement B ∅ := by
  simp [IsFilePlacement]

/-- Any subset of a file placement on $B$ is a file placement on $B$. -/
theorem IsFilePlacement.subset {B F G : Finset (ℕ × ℕ)} (h : IsFilePlacement B F) (hGF : G ⊆ F) :
    IsFilePlacement B G :=
  ⟨hGF.trans h.1, fun c₁ hc₁ c₂ hc₂ hne ↦ h.2 c₁ (hGF hc₁) c₂ (hGF hc₂) hne⟩

/-- Every ordinary rook placement on $B$ is a file placement on $B$. -/
theorem IsRookPlacement.isFilePlacement {B F : Finset (ℕ × ℕ)} (h : IsRookPlacement B F) :
    IsFilePlacement B F := by
  rw [isRookPlacement_iff] at h
  exact ⟨h.1, fun c₁ hc₁ c₂ hc₂ hne ↦ (h.2 c₁ hc₁ c₂ hc₂ hne).2⟩

/-- Every $m$-level rook placement on $B$ is a file placement on $B$. -/
theorem IsMLevelRookPlacement.isFilePlacement {m : ℕ} {B F : Finset (ℕ × ℕ)}
    (h : IsMLevelRookPlacement m B F) : IsFilePlacement B F :=
  ⟨h.1, fun c₁ hc₁ c₂ hc₂ hne ↦ (h.2 c₁ hc₁ c₂ hc₂ hne).2⟩

/-- The finite set $\mathcal{F}$ of all file placements on $B$. -/
def filePlacements (B : Finset (ℕ × ℕ)) : Finset (Finset (ℕ × ℕ)) :=
  B.powerset.filter (IsFilePlacement B)
/-- Definitional unfolding of `filePlacements`. -/
theorem filePlacements_def (B : Finset (ℕ × ℕ)) :
    filePlacements B = B.powerset.filter (IsFilePlacement B) := rfl
@[simp, grind =]
theorem mem_filePlacements {B F : Finset (ℕ × ℕ)} : F ∈ filePlacements B ↔ IsFilePlacement B F := by
  rw [filePlacements_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
@[simp] theorem filePlacements_empty : filePlacements ∅ = {∅} := by
  ext F
  simp only [mem_filePlacements, isFilePlacement_iff, Finset.subset_empty, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- Every $m$-level rook placement belongs to `filePlacements B`. -/
theorem mLevelRookPlacements_subset_filePlacements (B : Finset (ℕ × ℕ)) (m : ℕ) :
    mLevelRookPlacements B m ⊆ filePlacements B :=
  fun _ hF ↦ mem_filePlacements.mpr (mem_mLevelRookPlacements.mp hF).isFilePlacement

/-- The finite set $\mathcal{F}_k$ of file placements of $k$ rooks on $B$. -/
def kFilePlacements (B : Finset (ℕ × ℕ)) (k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (filePlacements B).filter fun F ↦ F.card = k
/-- Definitional unfolding of `kFilePlacements`. -/
theorem kFilePlacements_def (B : Finset (ℕ × ℕ)) (k : ℕ) :
    kFilePlacements B k = (filePlacements B).filter fun F ↦ F.card = k := rfl
@[simp, grind =] theorem mem_kFilePlacements {B F : Finset (ℕ × ℕ)} {k : ℕ} :
    F ∈ kFilePlacements B k ↔ IsFilePlacement B F ∧ F.card = k := by
  rw [kFilePlacements_def, Finset.mem_filter, mem_filePlacements]
@[simp] theorem kFilePlacements_zero (B : Finset (ℕ × ℕ)) : kFilePlacements B 0 = {∅} := by
  ext F
  simp only [mem_kFilePlacements, Finset.card_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ isFilePlacement_empty B, h⟩⟩

/-- On an $n$-column Ferrers board $B$, there are no file placements of $k > n$ rooks. -/
theorem kFilePlacements_eq_empty_of_gt_cols {n : ℕ} (B : FerrersBoard n) {k : ℕ} (hk : n < k) :
    kFilePlacements B.cells k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro F hF
  obtain ⟨hfile, hcard⟩ := mem_kFilePlacements.mp hF
  have hle := B.card_le_cols_of_col_inj hfile.1 hfile.2
  omega

/-- The row multiplicity $f_r(F)$: the number of cells of $F$ lying in 0-indexed row $r$. -/
def rowCount (F : Finset (ℕ × ℕ)) (r : ℕ) : ℕ := (F.filter fun c ↦ c.1 = r).card
/-- Definitional unfolding of `rowCount`. -/
theorem rowCount_def (F : Finset (ℕ × ℕ)) (r : ℕ) :
    rowCount F r = (F.filter fun c ↦ c.1 = r).card := rfl
@[simp] theorem rowCount_empty (r : ℕ) : rowCount ∅ r = 0 := by simp [rowCount_def]

/-- Row count vanishes if and only if no cell of $F$ lies in row $r$. -/
theorem rowCount_eq_zero_iff {F : Finset (ℕ × ℕ)} {r : ℕ} :
    rowCount F r = 0 ↔ r ∉ F.image Prod.fst := by
  rw [rowCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_image]
  exact ⟨fun h ⟨c, hc, hcr⟩ ↦ h hc hcr, fun h c hc hcr ↦ h ⟨c, hc, hcr⟩⟩

/-- Inserting a fresh cell $c \notin F$ increments `rowCount` at row $c.1$ and preserves all other
rows. -/
theorem rowCount_insert_of_notMem {F : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∉ F) (r : ℕ) :
    rowCount (insert c F) r = if c.1 = r then rowCount F r + 1 else rowCount F r := by
  rw [rowCount_def, Finset.filter_insert]
  split_ifs with hcr
  · have hc_not : c ∉ F.filter (fun x ↦ x.1 = r) := fun h ↦ hc (Finset.mem_of_mem_filter c h)
    rw [Finset.card_insert_of_notMem hc_not, rowCount_def]
  · rfl

/-- The level multiplicity: the number of cells of $F$ lying in 0-indexed $m$-level $l$. -/
def levelCount (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) : ℕ := (F.filter fun c ↦ cellLevel m c = l).card
/-- Definitional unfolding of `levelCount`. -/
theorem levelCount_def (m : ℕ) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    levelCount m F l = (F.filter fun c ↦ cellLevel m c = l).card := rfl
@[simp] theorem levelCount_empty (m l : ℕ) : levelCount m ∅ l = 0 := by simp [levelCount_def]

/-- For $m \ge 1$, the number of cells of $F$ in level $l$ equals the sum of the row counts across
the $m$ rows $lm, \dots, lm + (m - 1)$ of level $l$. -/
theorem levelCount_eq_sum_rowCount {m : ℕ} (hm : 1 ≤ m) (F : Finset (ℕ × ℕ)) (l : ℕ) :
    levelCount m F l = ∑ r ∈ Finset.range m, rowCount F (l * m + r) := by
  rw [levelCount_def]
  have hlm : (l + 1) * m = l * m + m := Nat.succ_mul l m
  have hpart : F.filter (fun c ↦ cellLevel m c = l) =
      (Finset.range m).biUnion (fun r ↦ F.filter fun c ↦ c.1 = l * m + r) := by
    ext c
    simp only [Finset.mem_filter, cellLevel_eq_iff hm, hlm, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun ⟨hc, _, _⟩ ↦ ⟨c.1 - l * m, by omega, hc, by omega⟩,
      fun ⟨_, _, hc, _⟩ ↦ ⟨hc, by omega, by omega⟩⟩
  rw [hpart, Finset.card_biUnion]
  · rfl
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ by
      have h1 := (Finset.mem_filter.mp hc₁).2
      have h2 := (Finset.mem_filter.mp hc₂).2
      omega

/-- The $m$-weight $\mathrm{wt}_m(F) = \prod_r 1\downarrow_{f_r(F), m} \in \mathbb{Z}$ of a finite
cell placement $F$, taken over all occupied rows of $F$ (since $1\downarrow_{0, m} = 1$ on empty
rows). -/
def mWeight (m : ℕ) (F : Finset (ℕ × ℕ)) : ℤ :=
  ∏ r ∈ F.image Prod.fst, mFallingFactorial (1 : ℤ) (rowCount F r) m
/-- Definitional unfolding of `mWeight`. -/
theorem mWeight_def (m : ℕ) (F : Finset (ℕ × ℕ)) :
    mWeight m F = ∏ r ∈ F.image Prod.fst, mFallingFactorial (1 : ℤ) (rowCount F r) m := rfl
@[simp] theorem mWeight_empty (m : ℕ) : mWeight m ∅ = 1 := by simp [mWeight_def]

/-- For any finite row set $S$ containing all occupied rows of $F$, `mWeight m F` equals
$\prod_{r \in S} 1\downarrow_{f_r(F), m}$. -/
theorem mWeight_eq_prod_of_subset (m : ℕ) (F : Finset (ℕ × ℕ)) {S : Finset ℕ}
    (hS : F.image Prod.fst ⊆ S) :
    mWeight m F = ∏ r ∈ S, mFallingFactorial (1 : ℤ) (rowCount F r) m :=
  Finset.prod_subset hS fun _ _ hrnot ↦ by
    rw [rowCount_eq_zero_iff.mpr hrnot, mFallingFactorial_zero]

/-- For any row bound $N$ with $c.1 < N$ for all $c \in F$, `mWeight m F` equals
$\prod_{r = 0}^{N - 1} 1\downarrow_{f_r(F), m}$. -/
theorem mWeight_eq_prod_range (m : ℕ) (F : Finset (ℕ × ℕ)) (N : ℕ) (hN : ∀ c ∈ F, c.1 < N) :
    mWeight m F = ∏ r ∈ Finset.range N, mFallingFactorial (1 : ℤ) (rowCount F r) m :=
  mWeight_eq_prod_of_subset m F fun r hr ↦ by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (hN c hc)

/-- Multiplicative step identity for `mWeight`: inserting a cell $c \notin F$ multiplies `mWeight`
by $(1 - m \cdot f_{c.1}(F))$. -/
theorem mWeight_insert_of_notMem (m : ℕ) {F : Finset (ℕ × ℕ)} {c : ℕ × ℕ} (hc : c ∉ F) :
    mWeight m (insert c F) = mWeight m F * (1 - (m : ℤ) * (rowCount F c.1 : ℤ)) := by
  let S : Finset ℕ := insert c.1 (F.image Prod.fst)
  have hsub₁ : (insert c F).image Prod.fst ⊆ S := by rw [Finset.image_insert]
  have hsub₂ : F.image Prod.fst ⊆ S := Finset.subset_insert c.1 _
  rw [mWeight_eq_prod_of_subset m (insert c F) hsub₁, mWeight_eq_prod_of_subset m F hsub₂]
  have hcS : c.1 ∈ S := Finset.mem_insert_self c.1 _
  rw [← Finset.mul_prod_erase S _ hcS, ← Finset.mul_prod_erase S _ hcS]
  have herase : ∏ r ∈ S.erase c.1, mFallingFactorial (1 : ℤ) (rowCount (insert c F) r) m =
      ∏ r ∈ S.erase c.1, mFallingFactorial (1 : ℤ) (rowCount F r) m :=
    Finset.prod_congr rfl fun r hr ↦ by
      have hne : c.1 ≠ r := (Finset.mem_erase.mp hr).1.symm
      rw [rowCount_insert_of_notMem hc r]; simp [hne]
  rw [herase, rowCount_insert_of_notMem hc c.1]
  simp only [↓reduceIte, mFallingFactorial_succ]
  push_cast; ring

/-- Every ordinary rook placement has $m$-weight equal to $1$, since each row contains at most one
rook. -/
theorem mWeight_eq_one_of_isRookPlacement (m : ℕ) {B F : Finset (ℕ × ℕ)}
    (h : IsRookPlacement B F) : mWeight m F = 1 := by
  rw [mWeight_def]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  have hle : rowCount F r ≤ 1 := Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ by_contra fun hne ↦
    ((isRookPlacement_iff.mp h).2 c₁ (Finset.mem_of_mem_filter c₁ hc₁)
      c₂ (Finset.mem_of_mem_filter c₂ hc₂) hne).1
      ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm)
  interval_cases rowCount F r <;> simp

/-- Every $m$-level rook placement has $m$-weight equal to $1$. -/
theorem mWeight_eq_one_of_isMLevelRookPlacement {m : ℕ} {B F : Finset (ℕ × ℕ)}
    (h : IsMLevelRookPlacement m B F) : mWeight m F = 1 :=
  mWeight_eq_one_of_isRookPlacement m h.isRookPlacement

/-- Six-column Ferrers board $B = (2, 2, 4, 4, 4, 4)$ for the weighted file placement benchmark. -/
def exBoardFig4 : FerrersBoard 6 := ⟨![2, 2, 4, 4, 4, 4], by decide⟩

/-- Five-rook file placement $\{(1, 0), (3, 2), (1, 3), (3, 4), (3, 5)\}$ on
$B = (2, 2, 4, 4, 4, 4)$. -/
def exFileFig4 : Finset (ℕ × ℕ) := {(1, 0), (3, 2), (1, 3), (3, 4), (3, 5)}

/-- Verification that `exFileFig4` is a file placement on `exBoardFig4` with row counts
$(0, 2, 0, 3)$ and $3$-weight $-20$. -/
theorem mWeight_exFileFig4 :
    exFileFig4 ∈ filePlacements exBoardFig4.cells ∧
      rowCount exFileFig4 0 = 0 ∧ rowCount exFileFig4 1 = 2 ∧
      rowCount exFileFig4 2 = 0 ∧ rowCount exFileFig4 3 = 3 ∧
      mWeight 3 exFileFig4 = -20 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  rw [mem_filePlacements, isFilePlacement_iff]
  decide

/-- The $k$-th $m$-weighted file placement number
$f_{k, m}(B) = \sum_{F \in \mathcal{F}_k(B)} \mathrm{wt}_m(F) \in \mathbb{Z}$. -/
def weightedFileNumber (B : Finset (ℕ × ℕ)) (m k : ℕ) : ℤ := ∑ F ∈ kFilePlacements B k, mWeight m F
/-- Definitional unfolding of `weightedFileNumber`. -/
theorem weightedFileNumber_def (B : Finset (ℕ × ℕ)) (m k : ℕ) :
    weightedFileNumber B m k = ∑ F ∈ kFilePlacements B k, mWeight m F := rfl
@[simp]
theorem weightedFileNumber_zero (B : Finset (ℕ × ℕ)) (m : ℕ) : weightedFileNumber B m 0 = 1 := by
  simp [weightedFileNumber_def]

/-- Vanishing of $f_{k, m}(B)$ on an $n$-column Ferrers board when $k > n$. -/
theorem weightedFileNumber_eq_zero_of_gt_cols {n : ℕ} (B : FerrersBoard n) (m : ℕ) {k : ℕ}
    (hk : n < k) : weightedFileNumber B.cells m k = 0 := by
  rw [weightedFileNumber_def, kFilePlacements_eq_empty_of_gt_cols B hk, Finset.sum_empty]

/-- The $m$-weighted file placement polynomial
$\sum_{k = 0}^n f_{k, m}(B) X\downarrow_{n - k, m} \in R[X]$ of an $n$-column Ferrers board $B$. -/
noncomputable def weightedFilePoly (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (weightedFileNumber B.cells m k : R) * mFallingFactorialPoly R (n - k) m
/-- Definitional unfolding of `weightedFilePoly`. -/
theorem weightedFilePoly_def (R : Type*) [CommRing R] {n : ℕ} (B : FerrersBoard n) (m : ℕ) :
    weightedFilePoly R B m = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (weightedFileNumber B.cells m k : R) * mFallingFactorialPoly R (n - k) m := rfl
@[simp] theorem map_weightedFilePoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (B : FerrersBoard n) (m : ℕ) : (weightedFilePoly R B m).map f = weightedFilePoly S B m := by
  simp [weightedFilePoly_def, Polynomial.map_sum]
@[simp] theorem weightedFilePoly_empty (R : Type*) [CommRing R] (m : ℕ) :
    weightedFilePoly R FerrersBoard.empty m = 1 := by simp [weightedFilePoly_def]

/-- The set $\mathcal{F}'(B, m)$ of all file placements on $B$ that are not $m$-level rook
placements. -/
def nonMLevelFilePlacements (B : Finset (ℕ × ℕ)) (m : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (filePlacements B).filter fun F ↦ ¬ IsMLevelRookPlacement m B F
/-- Definitional unfolding of `nonMLevelFilePlacements`. -/
theorem nonMLevelFilePlacements_def (B : Finset (ℕ × ℕ)) (m : ℕ) :
    nonMLevelFilePlacements B m =
      (filePlacements B).filter fun F ↦ ¬ IsMLevelRookPlacement m B F := rfl
@[simp, grind =] theorem mem_nonMLevelFilePlacements {B F : Finset (ℕ × ℕ)} {m : ℕ} :
    F ∈ nonMLevelFilePlacements B m ↔ IsFilePlacement B F ∧ ¬ IsMLevelRookPlacement m B F := by
  rw [nonMLevelFilePlacements_def, Finset.mem_filter, mem_filePlacements]

/-- The set $\mathcal{F}'_k(B, m)$ of file placements of $k$ rooks on $B$ that are not $m$-level
rook placements. -/
def nonMLevelKFilePlacements (B : Finset (ℕ × ℕ)) (m k : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (kFilePlacements B k).filter fun F ↦ ¬ IsMLevelRookPlacement m B F
/-- Definitional unfolding of `nonMLevelKFilePlacements`. -/
theorem nonMLevelKFilePlacements_def (B : Finset (ℕ × ℕ)) (m k : ℕ) :
    nonMLevelKFilePlacements B m k =
      (kFilePlacements B k).filter fun F ↦ ¬ IsMLevelRookPlacement m B F := rfl
@[simp, grind =] theorem mem_nonMLevelKFilePlacements {B F : Finset (ℕ × ℕ)} {m k : ℕ} :
    F ∈ nonMLevelKFilePlacements B m k ↔
      IsFilePlacement B F ∧ F.card = k ∧ ¬ IsMLevelRookPlacement m B F := by
  rw [nonMLevelKFilePlacements_def, Finset.mem_filter, mem_kFilePlacements]; tauto

/-- Equivalence between `nonMLevelKFilePlacements B m k` and the $k$-rook filter of
`nonMLevelFilePlacements B m`. -/
theorem nonMLevelKFilePlacements_eq_filter_card (B : Finset (ℕ × ℕ)) (m k : ℕ) :
    nonMLevelKFilePlacements B m k = (nonMLevelFilePlacements B m).filter fun F ↦ F.card = k := by
  ext F
  simp only [mem_nonMLevelKFilePlacements, Finset.mem_filter, mem_nonMLevelFilePlacements]
  tauto

/-- Decomposition of $f_{k, m}(B)$ into the $m$-level rook number $r_{k, m}(B)$ (each contributing
weight $1$) plus the sum of $m$-weights over $\mathcal{F}'_k(B, m)$. -/
theorem weightedFileNumber_eq_mLevelRookNumber_add_nonMLevel (B : Finset (ℕ × ℕ)) (m k : ℕ) :
    weightedFileNumber B m k =
      (mLevelRookNumber B m k : ℤ) + ∑ F ∈ nonMLevelKFilePlacements B m k, mWeight m F := by
  rw [weightedFileNumber_def,
    ← Finset.sum_filter_add_sum_filter_not (kFilePlacements B k) (IsMLevelRookPlacement m B)]
  congr 1
  have hfilter : (kFilePlacements B k).filter (IsMLevelRookPlacement m B) =
      (mLevelRookPlacements B m).filter (fun F ↦ F.card = k) := by
    ext F
    simp only [Finset.mem_filter, mem_kFilePlacements, mem_mLevelRookPlacements]
    exact ⟨fun ⟨⟨_, hcard⟩, hml⟩ ↦ ⟨hml, hcard⟩,
      fun ⟨hml, hcard⟩ ↦ ⟨⟨hml.isFilePlacement, hcard⟩, hml⟩⟩
  rw [hfilter, mLevelRookNumber_def]
  calc
    ∑ F ∈ (mLevelRookPlacements B m).filter (fun F ↦ F.card = k), mWeight m F
      = ∑ _F ∈ (mLevelRookPlacements B m).filter (fun F ↦ F.card = k), (1 : ℤ) :=
        Finset.sum_congr rfl fun F hF ↦ mWeight_eq_one_of_isMLevelRookPlacement
          (mem_mLevelRookPlacements.mp (Finset.mem_filter.mp hF).1)
    _ = (((mLevelRookPlacements B m).filter fun F ↦ F.card = k).card : ℤ) := by simp

end Papers.arxiv_2312_10855
