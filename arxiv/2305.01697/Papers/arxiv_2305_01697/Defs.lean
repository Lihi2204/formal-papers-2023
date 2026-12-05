module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennesaret Tjusila, Mathieu Besançon, Mark
   Turner, Thorsten Koch, "How Many Clues To Give? A Bilevel Formulation For The Minimum Sudoku
   Clue Problem", arXiv:2305.01697, https://arxiv.org/abs/2305.01697v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPermMatrix
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Core Definitions for the Minimum Sudoku Clue Problem (MSCP)

Foundational definitions and structural equivalences for Sections 1, 3, and 4 of
Tjusila, Besançon, Turner, and Koch (`arXiv:2305.01697`):

* Sudoku grids on an $s^2 \times s^2$ board via `Matrix.IsSudokuMatrixFinSq`
  (`PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration`);
* Sudoku puzzles `SudokuPuzzle s` with entries in `Option (Fin (s ^ 2))` (`none` representing
  empty cell $0$), valid puzzles with a unique solution (`IsValidPuzzle`, `IsValidPuzzleFor`),
  clue sets/counts, binary clue masks, and the minimum clue number `mscpMinClues`;
* The standard Sudoku integer linear program constraints `(G0)–(G3)` (`IsSudokuILPFeasible`)
  and their exact equivalence with `Matrix.IsSudokuMatrixFinSq` via Dahl's S-permutation matrix
  decomposition (`Matrix.sudokuFinSqDecompEquiv`).
-/

@[expose] public section

namespace Papers.arxiv_2305_01697

open scoped BigOperators

/-! ### 1. Sudoku Puzzles, Solutions, Clues, and Minimum Clue Count -/

/-- An $s^2 \times s^2$ Sudoku puzzle with entries in `Fin (s ^ 2) ∪ {0}` represented via
`Option (Fin (s ^ 2))` (`none` denotes an empty cell). -/
abbrev SudokuPuzzle (s : ℕ) :=
  Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Option (Fin (s ^ 2)))

/-- A flat $s^2 \times s^2$ grid `G` is a solution of puzzle `P` if `G` is a Sudoku grid and agrees
with every non-empty clue of `P`. -/
def IsSolutionOf {s : ℕ} (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (P : SudokuPuzzle s) : Prop :=
  G.IsSudokuMatrixFinSq ∧ ∀ i j c, P i j = some c → G i j = c

theorem isSolutionOf_def {s : ℕ} (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (P : SudokuPuzzle s) :
    IsSolutionOf G P = (G.IsSudokuMatrixFinSq ∧ ∀ i j c, P i j = some c → G i j = c) :=
  rfl

@[simp] theorem isSolutionOf_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} {P : SudokuPuzzle s} :
    IsSolutionOf G P ↔ G.IsSudokuMatrixFinSq ∧ ∀ i j c, P i j = some c → G i j = c :=
  Iff.rfl

/-- A Sudoku puzzle is *valid* if it admits a unique Sudoku grid solution. -/
def IsValidPuzzle {s : ℕ} (P : SudokuPuzzle s) : Prop :=
  ∃! G, IsSolutionOf G P

theorem isValidPuzzle_def {s : ℕ} (P : SudokuPuzzle s) :
    IsValidPuzzle P = (∃! G, IsSolutionOf G P) :=
  rfl

theorem isValidPuzzle_iff {s : ℕ} {P : SudokuPuzzle s} :
    IsValidPuzzle P ↔ ∃! G, IsSolutionOf G P :=
  Iff.rfl

/-- `P` is a valid puzzle whose unique solution is the given grid `G`. -/
def IsValidPuzzleFor {s : ℕ} (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (P : SudokuPuzzle s) : Prop :=
  IsSolutionOf G P ∧ ∀ G', IsSolutionOf G' P → G' = G

theorem isValidPuzzleFor_def {s : ℕ} (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (P : SudokuPuzzle s) :
    IsValidPuzzleFor G P = (IsSolutionOf G P ∧ ∀ G', IsSolutionOf G' P → G' = G) :=
  rfl

@[simp] theorem isValidPuzzleFor_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} {P : SudokuPuzzle s} :
    IsValidPuzzleFor G P ↔ IsSolutionOf G P ∧ ∀ G', IsSolutionOf G' P → G' = G :=
  Iff.rfl

/-- A puzzle is valid iff it is a valid puzzle for some Sudoku grid `G`. -/
theorem isValidPuzzle_iff_exists_isValidPuzzleFor {s : ℕ} {P : SudokuPuzzle s} :
    IsValidPuzzle P ↔ ∃ G, IsValidPuzzleFor G P :=
  Iff.rfl

/-- The finite set of cells containing clues in puzzle `P`. -/
def clueCells {s : ℕ} (P : SudokuPuzzle s) : Finset (Fin (s ^ 2) × Fin (s ^ 2)) :=
  Finset.univ.filter fun p ↦ (P p.1 p.2).isSome

theorem clueCells_def {s : ℕ} (P : SudokuPuzzle s) :
    clueCells P = Finset.univ.filter fun p ↦ (P p.1 p.2).isSome :=
  rfl

@[simp] theorem mem_clueCells_iff {s : ℕ} {P : SudokuPuzzle s}
    {p : Fin (s ^ 2) × Fin (s ^ 2)} :
    p ∈ clueCells P ↔ (P p.1 p.2).isSome := by
  simp [clueCells]

/-- The number of given clues in puzzle `P`. -/
def clueCount {s : ℕ} (P : SudokuPuzzle s) : ℕ :=
  (clueCells P).card

theorem clueCount_def {s : ℕ} (P : SudokuPuzzle s) :
    clueCount P = (clueCells P).card :=
  rfl

/-- The complete puzzle revealing every cell of `G`. -/
def fullPuzzleOfGrid {s : ℕ} (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    SudokuPuzzle s :=
  Matrix.of fun i j ↦ some (G i j)

@[simp] theorem fullPuzzleOfGrid_apply {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) (i j : Fin (s ^ 2)) :
    fullPuzzleOfGrid G i j = some (G i j) :=
  rfl

/-- Revealing every cell of a Sudoku grid `G` yields a valid puzzle for `G`. -/
theorem isValidPuzzleFor_fullPuzzleOfGrid {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} (hG : G.IsSudokuMatrixFinSq) :
    IsValidPuzzleFor G (fullPuzzleOfGrid G) := by
  refine ⟨⟨hG, fun i j c hc ↦ ?_⟩, fun G' ⟨_, hG'⟩ ↦ ?_⟩
  · simp only [fullPuzzleOfGrid_apply, Option.some.injEq] at hc
    exact hc
  · funext i j
    exact hG' i j (G i j) rfl

/-- The full puzzle of an $s^2 \times s^2$ grid has $s^4$ clues. -/
theorem clueCount_fullPuzzleOfGrid {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    clueCount (fullPuzzleOfGrid G) = s ^ 4 := by
  have hcells : clueCells (fullPuzzleOfGrid G) = Finset.univ := by
    ext p
    simp
  rw [clueCount_def, hcells, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The Minimum Sudoku Clue Problem (MSCP) optimal value for grid `G`: the minimum number of clues
among all valid puzzles whose unique solution is `G`. -/
noncomputable def mscpMinClues {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) : ℕ :=
  sInf {k : ℕ | ∃ P : SudokuPuzzle s, IsValidPuzzleFor G P ∧ clueCount P = k}

theorem mscpMinClues_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    mscpMinClues G =
      sInf {k : ℕ | ∃ P : SudokuPuzzle s, IsValidPuzzleFor G P ∧ clueCount P = k} :=
  rfl

/-- Any valid puzzle for `G` upper-bounds `mscpMinClues G`. -/
theorem mscpMinClues_le_of_isValidPuzzleFor {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} {P : SudokuPuzzle s}
    (hP : IsValidPuzzleFor G P) :
    mscpMinClues G ≤ clueCount P :=
  Nat.sInf_le ⟨P, hP, rfl⟩

/-- Every Sudoku grid `G` admits a valid puzzle attaining `mscpMinClues G`, with at most $s^4$
clues. -/
theorem exists_isValidPuzzleFor_clueCount_eq_mscpMinClues {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} (hG : G.IsSudokuMatrixFinSq) :
    ∃ P : SudokuPuzzle s, IsValidPuzzleFor G P ∧ clueCount P = mscpMinClues G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ P : SudokuPuzzle s, IsValidPuzzleFor G P ∧ clueCount P = k})
    ⟨clueCount (fullPuzzleOfGrid G), fullPuzzleOfGrid G,
      isValidPuzzleFor_fullPuzzleOfGrid hG, rfl⟩

theorem mscpMinClues_le_pow_four {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} (hG : G.IsSudokuMatrixFinSq) :
    mscpMinClues G ≤ s ^ 4 := by
  calc
    mscpMinClues G ≤ clueCount (fullPuzzleOfGrid G) :=
      mscpMinClues_le_of_isValidPuzzleFor (isValidPuzzleFor_fullPuzzleOfGrid hG)
    _ = s ^ 4 := clueCount_fullPuzzleOfGrid G

/-! ### 2. Binary Clue Masks and Puzzle Reconstruction -/

/-- A real-valued matrix is binary if every entry is `0` or `1` (`Matrix.IsZeroOneValued`). -/
abbrev IsBinaryGridMask {s : ℕ} (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) : Prop :=
  y.IsZeroOneValued

theorem isBinaryGridMask_def {s : ℕ} (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) :
    IsBinaryGridMask y = (∀ i j, y i j = 0 ∨ y i j = 1) :=
  rfl

theorem isBinaryGridMask_iff {s : ℕ} {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} :
    IsBinaryGridMask y ↔ ∀ i j, y i j = 0 ∨ y i j = 1 :=
  Iff.rfl

/-- Construct a Sudoku puzzle from grid `G` by revealing cell `(i, j)` iff `y i j = 1`. -/
noncomputable def puzzleOfGridMask {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) : SudokuPuzzle s :=
  Matrix.of fun i j ↦ if y i j = 1 then some (G i j) else none

@[simp] theorem puzzleOfGridMask_apply {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) (i j : Fin (s ^ 2)) :
    puzzleOfGridMask G y i j = if y i j = 1 then some (G i j) else none :=
  rfl

/-- Extract the `{0, 1}` clue indicator mask of puzzle `P`. -/
def maskOfPuzzle {s : ℕ} (P : SudokuPuzzle s) : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ :=
  Matrix.of fun i j ↦ if (P i j).isSome then 1 else 0

@[simp] theorem maskOfPuzzle_apply {s : ℕ} (P : SudokuPuzzle s) (i j : Fin (s ^ 2)) :
    maskOfPuzzle P i j = if (P i j).isSome then 1 else 0 :=
  rfl

/-- The clue indicator mask of any puzzle is `{0, 1}`-valued. -/
theorem isBinaryGridMask_maskOfPuzzle {s : ℕ} (P : SudokuPuzzle s) :
    IsBinaryGridMask (maskOfPuzzle P) := by
  intro i j
  rw [maskOfPuzzle_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- If `G` solves `P`, reconstructing the puzzle from `G` and `maskOfPuzzle P` recovers `P`. -/
theorem puzzleOfGridMask_maskOfPuzzle_of_isSolutionOf {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} {P : SudokuPuzzle s}
    (hGP : IsSolutionOf G P) :
    puzzleOfGridMask G (maskOfPuzzle P) = P := by
  ext i j
  rw [puzzleOfGridMask_apply, maskOfPuzzle_apply]
  cases hPij : P i j with
  | none => simp
  | some c =>
    have hc : G i j = c := hGP.2 i j c hPij
    simp [hc]

/-- Reconstructing a mask from `puzzleOfGridMask G y` recovers `y` when `y` is binary. -/
theorem maskOfPuzzle_puzzleOfGridMask {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y) :
    maskOfPuzzle (puzzleOfGridMask G y) = y := by
  ext i j
  rw [maskOfPuzzle_apply, puzzleOfGridMask_apply]
  rcases hy i j with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a Sudoku grid `G`, `G` is always a solution of `puzzleOfGridMask G y`. -/
theorem isSolutionOf_puzzleOfGridMask {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} (hG : G.IsSudokuMatrixFinSq)
    (y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ) :
    IsSolutionOf G (puzzleOfGridMask G y) := by
  refine ⟨hG, fun i j c hc ↦ ?_⟩
  rw [puzzleOfGridMask_apply] at hc
  split_ifs at hc with hy
  exact Option.some.inj hc

/-- The sum of entries of `maskOfPuzzle P` equals `clueCount P` cast to `ℝ`. -/
theorem sum_maskOfPuzzle_eq_clueCount {s : ℕ} (P : SudokuPuzzle s) :
    (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), maskOfPuzzle P i j) = (clueCount P : ℝ) := by
  rw [← Fintype.sum_prod_type
    (f := fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ maskOfPuzzle P p.1 p.2)]
  simp only [maskOfPuzzle_apply, Finset.sum_boole, clueCount_def, clueCells_def]

/-- For a binary mask `y`, the sum of entries of `y` equals `clueCount (puzzleOfGridMask G y)`. -/
theorem sum_binaryGridMask_eq_clueCount {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ} (hy : IsBinaryGridMask y) :
    (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), y i j) =
      (clueCount (puzzleOfGridMask G y) : ℝ) := by
  conv_lhs => rw [← maskOfPuzzle_puzzleOfGridMask G hy]
  exact sum_maskOfPuzzle_eq_clueCount (puzzleOfGridMask G y)

/-! ### 3. Standard Sudoku ILP Constraints `(G0)–(G3)` -/

/-- Binary Sudoku integer linear programming feasibility constraints `(G0)–(G3)` from Section 3
of `arXiv:2305.01697` on an $s^2 \times s^2$ board. -/
def IsSudokuILPFeasible {s : ℕ}
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) : Prop :=
  (∀ i j k, x i j k = 0 ∨ x i j k = 1) ∧
  (∀ i j, ∑ k : Fin (s ^ 2), x i j k = 1) ∧
  (∀ i k, ∑ j : Fin (s ^ 2), x i j k = 1) ∧
  (∀ j k, ∑ i : Fin (s ^ 2), x i j k = 1) ∧
  (∀ (p q : Fin s) (k : Fin (s ^ 2)),
    ∑ a : Fin s, ∑ b : Fin s,
      x (Matrix.sudokuBlockEquiv s (p, a)) (Matrix.sudokuBlockEquiv s (q, b)) k = 1)

theorem isSudokuILPFeasible_def {s : ℕ}
    (x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ) :
    IsSudokuILPFeasible x =
      ((∀ i j k, x i j k = 0 ∨ x i j k = 1) ∧
        (∀ i j, ∑ k : Fin (s ^ 2), x i j k = 1) ∧
        (∀ i k, ∑ j : Fin (s ^ 2), x i j k = 1) ∧
        (∀ j k, ∑ i : Fin (s ^ 2), x i j k = 1) ∧
        (∀ (p q : Fin s) (k : Fin (s ^ 2)),
          ∑ a : Fin s, ∑ b : Fin s,
            x (Matrix.sudokuBlockEquiv s (p, a)) (Matrix.sudokuBlockEquiv s (q, b)) k = 1)) :=
  rfl

/-- The binary 3D indicator array `x_{ijk}` associated with a grid `G` via
`Matrix.sudokuIndicatorFinSq`. -/
def gridIndicatorVar {s : ℕ} (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ :=
  fun i j k ↦ G.sudokuIndicatorFinSq (R := ℝ) k i j

@[simp] theorem gridIndicatorVar_apply {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) (i j k : Fin (s ^ 2)) :
    gridIndicatorVar G i j k = if G i j = k then 1 else 0 :=
  rfl

/-- The mapping `G ↦ gridIndicatorVar G` is injective. -/
theorem gridIndicatorVar_injective {s : ℕ} :
    Function.Injective (gridIndicatorVar (s := s)) := by
  intro G₁ G₂ h
  refine Matrix.ext fun i j ↦ ?_
  have h1 : gridIndicatorVar G₁ i j (G₁ i j) = gridIndicatorVar G₂ i j (G₁ i j) :=
    congrFun (congrFun (congrFun h i) j) (G₁ i j)
  simp only [gridIndicatorVar_apply, ↓reduceIte] at h1
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Helper: in a `{0, 1}`-valued family indexed by a finite type, sum equals `1` iff there exists
a unique index with value `1`. -/
private theorem sum_eq_one_iff_existsUnique_of_zero_one {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hf : ∀ a, f a = 0 ∨ f a = 1) :
    (∑ a : ι, f a = 1) ↔ ∃! a : ι, f a = 1 := by
  have hrewrite : ∀ a, f a = if f a = 1 then 1 else 0 := fun a ↦ by
    rcases hf a with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; simp
  have hsum : (∑ a : ι, f a) = ∑ a : ι, if f a = 1 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ hrewrite a
  rw [hsum, Finset.sum_boole, Nat.cast_eq_one, Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_, fun b hb ↦ ?_⟩
    · have : a ∈ Finset.univ.filter fun x ↦ f x = 1 := by simp [ha]
      exact (Finset.mem_filter.mp this).2
    · have : b ∈ Finset.univ.filter fun x ↦ f x = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      rw [ha, Finset.mem_singleton] at this
      exact this
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ?_⟩
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hb ↦ huniq b hb, fun hba ↦ hba ▸ ha⟩

/-- Every Sudoku grid `G` satisfies the Sudoku ILP constraints `(G0)–(G3)`. -/
theorem isSudokuILPFeasible_gridIndicatorVar {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))} (hG : G.IsSudokuMatrixFinSq) :
    IsSudokuILPFeasible (gridIndicatorVar G) := by
  have h01 : ∀ i j k, gridIndicatorVar G i j k = 0 ∨ gridIndicatorVar G i j k = 1 := by
    intro i j k
    rw [gridIndicatorVar_apply]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hsp : ∀ k : Fin (s ^ 2), (G.sudokuIndicatorFinSq (R := ℝ) k).IsSPermMatrixFinSq := by
    intro k
    simpa using ((Matrix.sudokuFinSqDecompEquiv s ℝ ⟨G, hG⟩).2.1 k)
  refine ⟨h01, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [sum_eq_one_iff_existsUnique_of_zero_one (h01 i j)]
    refine ⟨G i j, by simp, fun k hk ↦ ?_⟩
    dsimp only at hk
    rw [gridIndicatorVar_apply] at hk
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hk
    exact zero_ne_one hk
  · intro i k
    rw [sum_eq_one_iff_existsUnique_of_zero_one (fun j ↦ h01 i j k)]
    exact (Matrix.isSPermMatrixFinSq_iff_subblockFinSq.mp (hsp k)).2.1 i
  · intro j k
    rw [sum_eq_one_iff_existsUnique_of_zero_one (fun i ↦ h01 i j k)]
    exact (Matrix.isSPermMatrixFinSq_iff_subblockFinSq.mp (hsp k)).2.2.1 j
  · intro p q k
    rw [← Fintype.sum_prod_type
      (f := fun ab : Fin s × Fin s ↦
        gridIndicatorVar G (Matrix.sudokuBlockEquiv s (p, ab.1))
          (Matrix.sudokuBlockEquiv s (q, ab.2)) k)]
    rw [sum_eq_one_iff_existsUnique_of_zero_one (fun ab : Fin s × Fin s ↦ h01 _ _ k)]
    exact (Matrix.isSPermMatrixFinSq_iff_subblockFinSq.mp (hsp k)).2.2.2 p q

/-- A binary array `x` satisfies `(G0)–(G3)` if and only if `x = gridIndicatorVar G` for a unique
Sudoku grid `G` (`G.IsSudokuMatrixFinSq`). -/
theorem isSudokuILPFeasible_iff_exists_grid {s : ℕ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} :
    IsSudokuILPFeasible x ↔
      ∃ G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
        G.IsSudokuMatrixFinSq ∧ x = gridIndicatorVar G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h01, hG0, hG1, hG2, hG3⟩
    let A : Fin (s ^ 2) → Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ :=
      fun k ↦ Matrix.of fun i j ↦ x i j k
    have hsp : ∀ k, (A k).IsSPermMatrixFinSq := by
      intro k
      rw [Matrix.isSPermMatrixFinSq_iff_subblockFinSq]
      refine ⟨fun i j ↦ h01 i j k, ?_, ?_, ?_⟩
      · intro i
        exact (sum_eq_one_iff_existsUnique_of_zero_one (fun j ↦ h01 i j k)).mp (hG1 i k)
      · intro j
        exact (sum_eq_one_iff_existsUnique_of_zero_one (fun i ↦ h01 i j k)).mp (hG2 j k)
      · intro p q
        have hsum : ∑ ab : Fin s × Fin s, (A k).subblockFinSq p q ab.1 ab.2 = 1 := by
          rw [Fintype.sum_prod_type
            (f := fun ab : Fin s × Fin s ↦ (A k).subblockFinSq p q ab.1 ab.2)]
          exact hG3 p q k
        exact (sum_eq_one_iff_existsUnique_of_zero_one
          (fun ab : Fin s × Fin s ↦ h01 _ _ k)).mp hsum
    have hdisj : Pairwise fun k₁ k₂ ↦ Matrix.AreDisjointBinary (A k₁) (A k₂) := by
      intro k₁ k₂ hne i j ⟨hk₁, hk₂⟩
      have huniq := (sum_eq_one_iff_existsUnique_of_zero_one (h01 i j)).mp (hG0 i j)
      exact hne (huniq.unique hk₁ hk₂)
    let Msub := (Matrix.sudokuFinSqDecompEquiv s ℝ).symm ⟨A, hsp, hdisj⟩
    refine ⟨Msub.1, Msub.2, ?_⟩
    ext i j k
    have hright := congrFun (congrArg Subtype.val
      ((Matrix.sudokuFinSqDecompEquiv s ℝ).right_inv ⟨A, hsp, hdisj⟩)) k
    rw [Equiv.toFun_as_coe, Equiv.invFun_as_coe,
      Matrix.sudokuFinSqDecompEquiv_apply_coe] at hright
    exact (congrFun (congrFun hright i) j).symm
  · rintro ⟨G, hG, rfl⟩
    exact isSudokuILPFeasible_gridIndicatorVar hG

/-- The diagonal agreement sum `∑ i j, gridIndicatorVar G' i j (G i j)` counts the cells where
`G'` and `G` have identical entries. -/
theorem sum_gridIndicatorVar_diag_eq_card_eq {s : ℕ}
    (G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    (∑ i : Fin (s ^ 2), ∑ j : Fin (s ^ 2), gridIndicatorVar G' i j (G i j)) =
      ((Finset.univ.filter
        fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 = G p.1 p.2).card : ℝ) := by
  rw [← Fintype.sum_prod_type']
  simp only [gridIndicatorVar_apply, Finset.sum_boole]

end Papers.arxiv_2305_01697
