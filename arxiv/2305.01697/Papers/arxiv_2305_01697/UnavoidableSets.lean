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

public import Papers.arxiv_2305_01697.Defs
public import Papers.arxiv_2305_01697.BilevelFormulation
public import PaperLib.Combinatorics.Additive.HypergraphBlocker
public import Mathlib.Order.Minimal

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unavoidable Sets, Hitting Sets, Valid Inequalities, and the $s^4 - 3$ Bound for MSCP

Formalization of Sections 4.1–4.3 (*Strengthening The Bilevel Formulation Through Valid
Inequalities*) and the Section 1 $s^4 - 3$ ($78$-clue for $9 \times 9$) unique-solution bound from
Tjusila, Besançon, Turner, and Koch (`arXiv:2305.01697`), verified under standard Lean axioms:

* Unavoidable sets (`IsUnavoidableSet`), their cell-removal puzzle characterization
  (`removeCellsPuzzle`, `isUnavoidableSet_iff_not_isValidPuzzle_removeCellsPuzzle`), and minimally
  unavoidable sets (`IsMinimalUnavoidableSet`, `exists_isMinimalUnavoidableSet_subset`);
* **Proposition 1** (`proposition_unavoidableSet`): a puzzle `P` solved by `G` is valid iff it
  contains at least one clue in every minimal unavoidable set of `G`, equivalently iff `clueCells P`
  is a hitting set (`Set.IsHittingSet`) of the minimal unavoidable sets
  (`isValidPuzzle_iff_isHittingSet_minimalUnavoidableSets`), together with the clue-selection puzzle
  `keepCellsPuzzle`, the hypergraph blocker characterization
  (`mem_blocker_minimalUnavoidableSets_iff`), and the minimum hitting-set identity for
  `mscpMinClues` (`mscpMinClues_eq_sInf_hittingSet_card`);
* **Corollary 2** (`corollary_unavoidableSet_valid_inequality` and
  `corollary_unavoidableSet_valid_inequality_mixedInt`): every minimal unavoidable set $U$ induces
  the globally valid inequality $\sum_{(i,j) \in U} y_{ij} \geq 1$ (`(U)`) for the leader of the
  MSCP bilevel formulation;
* Minimum cardinality bound (`four_le_card_of_isUnavoidableSet`): every unavoidable set has size
  at least $4$, whence every puzzle with at least $s^4 - 3$ clues ($78$ clues for $9 \times 9$)
  has a unique solution (`unique_solution_of_sub_three_le_clueCount`,
  `unique_solution_of_seventyEight_le_clueCount`).
-/

public section

namespace Papers.arxiv_2305_01697

open scoped BigOperators

/-! ### 1. Unavoidable Sets and Minimal Unavoidable Sets -/

/-- A set of cells `U` is *unavoidable* for a Sudoku grid `G` if there exists another Sudoku grid
`G' ≠ G` that agrees with `G` on all cells outside `U`. -/
def IsUnavoidableSet {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) : Prop :=
  ∃ G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
    G'.IsSudokuMatrixFinSq ∧ G' ≠ G ∧
      ∀ p : Fin (s ^ 2) × Fin (s ^ 2), p ∉ U → G' p.1 p.2 = G p.1 p.2

theorem isUnavoidableSet_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) :
    IsUnavoidableSet G U =
      (∃ G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
        G'.IsSudokuMatrixFinSq ∧ G' ≠ G ∧
          ∀ p : Fin (s ^ 2) × Fin (s ^ 2), p ∉ U → G' p.1 p.2 = G p.1 p.2) := by
  rfl

@[simp] theorem isUnavoidableSet_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U : Set (Fin (s ^ 2) × Fin (s ^ 2))} :
    IsUnavoidableSet G U ↔
      ∃ G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)),
        G'.IsSudokuMatrixFinSq ∧ G' ≠ G ∧
          ∀ p : Fin (s ^ 2) × Fin (s ^ 2), p ∉ U → G' p.1 p.2 = G p.1 p.2 := by
  rfl

/-- Any superset of an unavoidable set is unavoidable. -/
theorem IsUnavoidableSet.mono {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U V : Set (Fin (s ^ 2) × Fin (s ^ 2))}
    (hU : IsUnavoidableSet G U) (hUV : U ⊆ V) :
    IsUnavoidableSet G V := by
  rcases isUnavoidableSet_iff.mp hU with ⟨G', hG', hne, hagree⟩
  exact isUnavoidableSet_iff.mpr ⟨G', hG', hne, fun p hpV ↦ hagree p fun hpU ↦ hpV (hUV hpU)⟩

/-- Every unavoidable set is nonempty. -/
theorem IsUnavoidableSet.nonempty {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U : Set (Fin (s ^ 2) × Fin (s ^ 2))}
    (hU : IsUnavoidableSet G U) :
    U.Nonempty := by
  rcases isUnavoidableSet_iff.mp hU with ⟨G', _, hne, hagree⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  apply hne
  refine Matrix.ext fun i j ↦ ?_
  exact hagree (i, j) (by simp [hempty])

/-- The empty set of cells is never unavoidable. -/
theorem not_isUnavoidableSet_empty {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))) :
    ¬ IsUnavoidableSet G ∅ := fun h ↦ by
  simpa using h.nonempty

/-- The set of cells where a distinct Sudoku grid `G' ≠ G` differs from `G` is unavoidable. -/
theorem isUnavoidableSet_diffCells {s : ℕ}
    {G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG' : G'.IsSudokuMatrixFinSq) (hne : G' ≠ G) :
    IsUnavoidableSet G {p : Fin (s ^ 2) × Fin (s ^ 2) | G' p.1 p.2 ≠ G p.1 p.2} :=
  isUnavoidableSet_iff.mpr ⟨G', hG', hne, fun _ hp ↦ not_not.mp hp⟩

/-- The Sudoku puzzle obtained from grid `G` by erasing the entries in cell set `U` and keeping all
other cells as clues. -/
def removeCellsPuzzle {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (U : Finset (Fin (s ^ 2) × Fin (s ^ 2))) : SudokuPuzzle s :=
  Matrix.of fun i j ↦ if (i, j) ∈ U then none else some (G i j)

theorem removeCellsPuzzle_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (U : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    removeCellsPuzzle G U =
      Matrix.of fun i j ↦ if (i, j) ∈ U then none else some (G i j) := by
  rfl

@[simp] theorem removeCellsPuzzle_apply {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (U : Finset (Fin (s ^ 2) × Fin (s ^ 2))) (i j : Fin (s ^ 2)) :
    removeCellsPuzzle G U i j = if (i, j) ∈ U then none else some (G i j) := by
  rfl

/-- Any Sudoku grid `G` is a solution of `removeCellsPuzzle G U`. -/
theorem isSolutionOf_removeCellsPuzzle {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (U : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    IsSolutionOf G (removeCellsPuzzle G U) := by
  refine isSolutionOf_iff.mpr ⟨hG, fun i j c hc ↦ ?_⟩
  rw [removeCellsPuzzle_apply] at hc
  split_ifs at hc with h
  exact Option.some.inj hc

/-- A finite cell set `U` is unavoidable for a Sudoku grid `G` if and only if removing the contents
of `U` from `G` yields an invalid Sudoku puzzle. -/
theorem isUnavoidableSet_iff_not_isValidPuzzle_removeCellsPuzzle {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (U : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    IsUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) ↔
      ¬ IsValidPuzzle (removeCellsPuzzle G U) := by
  have hGP : IsSolutionOf G (removeCellsPuzzle G U) := isSolutionOf_removeCellsPuzzle hG U
  rw [isUnavoidableSet_iff, isValidPuzzle_iff]
  constructor
  · rintro ⟨G', hG', hne, hagree⟩ hval
    have hG'P : IsSolutionOf G' (removeCellsPuzzle G U) := by
      refine isSolutionOf_iff.mpr ⟨hG', fun i j c hc ↦ ?_⟩
      rw [removeCellsPuzzle_apply] at hc
      split_ifs at hc with hmem
      have hnot : (i, j) ∉ (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) := by
        simpa [Finset.mem_coe] using hmem
      exact (hagree (i, j) hnot).trans (Option.some.inj hc)
    exact hne (hval.unique hG'P hGP)
  · intro hnotval
    have hex : ∃ G', IsSolutionOf G' (removeCellsPuzzle G U) ∧ G' ≠ G := by
      by_contra hall
      push Not at hall
      exact hnotval ⟨G, hGP, hall⟩
    rcases hex with ⟨G', hG'P, hne⟩
    refine ⟨G', (isSolutionOf_iff.mp hG'P).1, hne, fun p hp ↦ ?_⟩
    have hp' : (p.1, p.2) ∉ U := by simpa [Finset.mem_coe] using hp
    have hclue : removeCellsPuzzle G U p.1 p.2 = some (G p.1 p.2) := by
      simp [removeCellsPuzzle_apply, hp']
    exact (isSolutionOf_iff.mp hG'P).2 p.1 p.2 (G p.1 p.2) hclue

/-- An unavoidable set `U` for `G` is *minimally unavoidable* if it contains no proper unavoidable
subset. -/
def IsMinimalUnavoidableSet {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) : Prop :=
  Minimal (IsUnavoidableSet G) U

theorem isMinimalUnavoidableSet_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) :
    IsMinimalUnavoidableSet G U = Minimal (IsUnavoidableSet G) U := by
  rfl

@[simp] theorem isMinimalUnavoidableSet_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U : Set (Fin (s ^ 2) × Fin (s ^ 2))} :
    IsMinimalUnavoidableSet G U ↔ Minimal (IsUnavoidableSet G) U := by
  rfl

/-- Equivalent characterization of minimality in terms of proper subsets. -/
theorem isMinimalUnavoidableSet_iff_ssubset {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U : Set (Fin (s ^ 2) × Fin (s ^ 2))} :
    IsMinimalUnavoidableSet G U ↔
      IsUnavoidableSet G U ∧ ∀ V, V ⊂ U → ¬ IsUnavoidableSet G V := by
  rw [isMinimalUnavoidableSet_iff, minimal_iff_forall_lt]

/-- Every minimal unavoidable set is unavoidable. -/
theorem IsMinimalUnavoidableSet.isUnavoidableSet {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U : Set (Fin (s ^ 2) × Fin (s ^ 2))}
    (hU : IsMinimalUnavoidableSet G U) :
    IsUnavoidableSet G U :=
  (isMinimalUnavoidableSet_iff.mp hU).prop

/-- Every minimal unavoidable set is nonempty. -/
theorem IsMinimalUnavoidableSet.nonempty {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U : Set (Fin (s ^ 2) × Fin (s ^ 2))}
    (hU : IsMinimalUnavoidableSet G U) :
    U.Nonempty :=
  hU.isUnavoidableSet.nonempty

/-- Because the $s^2 \times s^2$ Sudoku board is finite, every unavoidable set `U` contains a
minimal unavoidable subset `U₀ ⊆ U`. -/
theorem exists_isMinimalUnavoidableSet_subset {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U : Set (Fin (s ^ 2) × Fin (s ^ 2))}
    (hU : IsUnavoidableSet G U) :
    ∃ U₀, U₀ ⊆ U ∧ IsMinimalUnavoidableSet G U₀ := by
  classical
  suffices h : ∀ (n : ℕ) (W : Set (Fin (s ^ 2) × Fin (s ^ 2))),
      W.toFinset.card = n → IsUnavoidableSet G W →
        ∃ U₀, U₀ ⊆ W ∧ IsMinimalUnavoidableSet G U₀ from
    h U.toFinset.card U rfl hU
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hcard hW
    by_cases hmin : ∀ V, V ⊂ W → ¬ IsUnavoidableSet G V
    · exact ⟨W, Set.Subset.rfl, isMinimalUnavoidableSet_iff_ssubset.mpr ⟨hW, hmin⟩⟩
    · push Not at hmin
      rcases hmin with ⟨V, hVW, hV⟩
      have hVcard : V.toFinset.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Set.toFinset_ssubset_toFinset.mpr hVW)
      rcases ih V.toFinset.card hVcard V rfl hV with ⟨U₀, hU₀V, hU₀⟩
      exact ⟨U₀, hU₀V.trans hVW.subset, hU₀⟩

/-! ### 2. Proposition 1, Hitting Sets, and Hypergraph Blocker -/

/-- **Proposition 1**: let `G` be a Sudoku grid solving puzzle `P`.
Then `P` is a valid puzzle if and only if every minimal unavoidable set `U` of `G` contains at
least one clue of `P`. -/
theorem proposition_unavoidableSet {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {P : SudokuPuzzle s} (hG : G.IsSudokuMatrixFinSq) (hGP : IsSolutionOf G P) :
    IsValidPuzzle P ↔
      ∀ U : Set (Fin (s ^ 2) × Fin (s ^ 2)),
        IsMinimalUnavoidableSet G U → ∃ p ∈ U, P p.1 p.2 ≠ none := by
  have hGP' : IsSolutionOf G P := isSolutionOf_iff.mpr ⟨hG, (isSolutionOf_iff.mp hGP).2⟩
  rw [isValidPuzzle_iff]
  refine ⟨?_, ?_⟩
  · intro hval U hU
    by_contra hnone
    push Not at hnone
    rcases isUnavoidableSet_iff.mp hU.isUnavoidableSet with ⟨G', hG', hne, hagree⟩
    have hG'P : IsSolutionOf G' P := by
      refine isSolutionOf_iff.mpr ⟨hG', fun i j c hc ↦ ?_⟩
      have hpU : (i, j) ∉ U := fun hpU ↦ by
        have := hnone (i, j) hpU
        simp [hc] at this
      rw [hagree (i, j) hpU]
      exact (isSolutionOf_iff.mp hGP').2 i j c hc
    exact hne (hval.unique hG'P hGP')
  · intro hhit
    refine ⟨G, hGP', fun G' hG'P ↦ ?_⟩
    by_contra hne
    let U : Set (Fin (s ^ 2) × Fin (s ^ 2)) :=
      {p : Fin (s ^ 2) × Fin (s ^ 2) | G' p.1 p.2 ≠ G p.1 p.2}
    have hU : IsUnavoidableSet G U := isUnavoidableSet_diffCells (isSolutionOf_iff.mp hG'P).1 hne
    rcases exists_isMinimalUnavoidableSet_subset hU with ⟨U₀, hU₀U, hU₀⟩
    rcases hhit U₀ hU₀ with ⟨p, hpU₀, hp_some⟩
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hp_some
    have hpU : p ∈ U := hU₀U hpU₀
    exact hpU
      (((isSolutionOf_iff.mp hG'P).2 p.1 p.2 c hc).trans
        ((isSolutionOf_iff.mp hGP').2 p.1 p.2 c hc).symm)

/-- Reformulation of Proposition 1 in terms of hypergraph hitting sets (`Set.IsHittingSet`):
when `G` solves `P`, `P` is valid iff `clueCells P` is a hitting set for the family of all
minimal unavoidable sets of `G`. -/
theorem isValidPuzzle_iff_isHittingSet_minimalUnavoidableSets {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {P : SudokuPuzzle s} (hG : G.IsSudokuMatrixFinSq) (hGP : IsSolutionOf G P) :
    IsValidPuzzle P ↔
      Set.IsHittingSet {U | IsMinimalUnavoidableSet G U}
        (clueCells P : Set (Fin (s ^ 2) × Fin (s ^ 2))) := by
  rw [proposition_unavoidableSet hG hGP, Set.isHittingSet_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases h U hU with ⟨p, hpU, hp⟩
    refine ⟨p, hpU, ?_⟩
    rw [Finset.mem_coe, mem_clueCells_iff]
    exact Option.isSome_iff_ne_none.mpr hp
  · rcases h U hU with ⟨p, hpU, hp⟩
    rw [Finset.mem_coe, mem_clueCells_iff, Option.isSome_iff_ne_none] at hp
    exact ⟨p, hpU, hp⟩

/-- Version of Proposition 1 for `IsValidPuzzleFor G P`. -/
theorem isValidPuzzleFor_iff_forall_minimalUnavoidableSet {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {P : SudokuPuzzle s} (hG : G.IsSudokuMatrixFinSq) (hGP : IsSolutionOf G P) :
    IsValidPuzzleFor G P ↔
      ∀ U : Set (Fin (s ^ 2) × Fin (s ^ 2)),
        IsMinimalUnavoidableSet G U → ∃ p ∈ U, P p.1 p.2 ≠ none := by
  rw [← proposition_unavoidableSet hG hGP, isValidPuzzle_iff, isValidPuzzleFor_iff]
  exact ⟨fun h ↦ ⟨G, h.1, h.2⟩, fun ⟨_, _, huniq⟩ ↦
    ⟨hGP, fun G' hG' ↦ (huniq G' hG').trans (huniq G hGP).symm⟩⟩

/-- The Sudoku puzzle obtained from grid `G` by revealing exactly the cells in `H` as clues. -/
def keepCellsPuzzle {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (H : Finset (Fin (s ^ 2) × Fin (s ^ 2))) : SudokuPuzzle s :=
  Matrix.of fun i j ↦ if (i, j) ∈ H then some (G i j) else none

theorem keepCellsPuzzle_def {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (H : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    keepCellsPuzzle G H =
      Matrix.of fun i j ↦ if (i, j) ∈ H then some (G i j) else none := by
  rfl

@[simp] theorem keepCellsPuzzle_apply {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (H : Finset (Fin (s ^ 2) × Fin (s ^ 2))) (i j : Fin (s ^ 2)) :
    keepCellsPuzzle G H i j = if (i, j) ∈ H then some (G i j) else none := by
  rfl

/-- The clue cell set of `keepCellsPuzzle G H` is `H`. -/
@[simp] theorem clueCells_keepCellsPuzzle {s : ℕ}
    (G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2)))
    (H : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    clueCells (keepCellsPuzzle G H) = H := by
  ext p
  simp [mem_clueCells_iff, keepCellsPuzzle_apply]

/-- Any Sudoku grid `G` is a solution of `keepCellsPuzzle G H`. -/
theorem isSolutionOf_keepCellsPuzzle {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (H : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    IsSolutionOf G (keepCellsPuzzle G H) := by
  refine isSolutionOf_iff.mpr ⟨hG, fun i j c hc ↦ ?_⟩
  rw [keepCellsPuzzle_apply] at hc
  split_ifs at hc with h
  exact Option.some.inj hc

/-- Revealing the cell set `H` of a Sudoku grid `G` produces a valid puzzle for `G` if and only if
`H` is a hitting set of the minimal unavoidable sets of `G`. -/
theorem isValidPuzzleFor_keepCellsPuzzle_iff_isHittingSet {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (H : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    IsValidPuzzleFor G (keepCellsPuzzle G H) ↔
      Set.IsHittingSet {U | IsMinimalUnavoidableSet G U}
        (H : Set (Fin (s ^ 2) × Fin (s ^ 2))) := by
  have hGP : IsSolutionOf G (keepCellsPuzzle G H) := isSolutionOf_keepCellsPuzzle hG H
  have hhit := isValidPuzzle_iff_isHittingSet_minimalUnavoidableSets hG hGP
  rw [clueCells_keepCellsPuzzle] at hhit
  rw [← hhit, isValidPuzzle_iff, isValidPuzzleFor_iff]
  exact ⟨fun h ↦ ⟨G, h.1, h.2⟩, fun ⟨_, _, huniq⟩ ↦
    ⟨hGP, fun G' hG' ↦ (huniq G' hG').trans (huniq G hGP).symm⟩⟩

/-- A finite cell set `H` belongs to the hypergraph blocker of the minimal unavoidable sets of `G`
if and only if `H` is an inclusion-minimal clue set whose revealed puzzle `keepCellsPuzzle G H` is
valid for `G`. -/
theorem mem_blocker_minimalUnavoidableSets_iff {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (H : Finset (Fin (s ^ 2) × Fin (s ^ 2))) :
    (H : Set (Fin (s ^ 2) × Fin (s ^ 2))) ∈ Set.blocker {U | IsMinimalUnavoidableSet G U} ↔
      Minimal (fun S : Finset (Fin (s ^ 2) × Fin (s ^ 2)) ↦
        IsValidPuzzleFor G (keepCellsPuzzle G S)) H := by
  rw [Set.mem_blocker_iff]
  refine ⟨fun ⟨hhit, hmin⟩ ↦ ⟨(isValidPuzzleFor_keepCellsPuzzle_iff_isHittingSet hG H).mpr hhit,
      fun S hS hSH ↦ ?_⟩,
    fun ⟨hval, hmin⟩ ↦ ⟨(isValidPuzzleFor_keepCellsPuzzle_iff_isHittingSet hG H).mp hval,
      fun T hThit hTH ↦ ?_⟩⟩
  · exact Finset.coe_subset.mp
      (hmin ((isValidPuzzleFor_keepCellsPuzzle_iff_isHittingSet hG S).mp hS)
        (Finset.coe_subset.mpr hSH))
  · classical
    have hScoe : (T.toFinset : Set (Fin (s ^ 2) × Fin (s ^ 2))) = T := Set.coe_toFinset T
    have hHS := hmin ((isValidPuzzleFor_keepCellsPuzzle_iff_isHittingSet hG T.toFinset).mpr
      (by rwa [hScoe])) (Finset.coe_subset.mp (by rwa [hScoe]))
    simpa [hScoe] using Finset.coe_subset.mpr hHS

/-- The minimum clue count `mscpMinClues G` equals the minimum cardinality of a hitting set for
the family of minimal unavoidable sets of `G`. -/
theorem mscpMinClues_eq_sInf_hittingSet_card {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) :
    mscpMinClues G =
      sInf {k : ℕ | ∃ H : Finset (Fin (s ^ 2) × Fin (s ^ 2)),
        Set.IsHittingSet {U | IsMinimalUnavoidableSet G U}
          (H : Set (Fin (s ^ 2) × Fin (s ^ 2))) ∧ H.card = k} := by
  rw [mscpMinClues_def]
  congr 1
  ext k
  constructor
  · rintro ⟨P, hval, hcnt⟩
    have hval' := isValidPuzzleFor_iff.mp hval
    have hPvalid : IsValidPuzzle P := isValidPuzzle_iff.mpr ⟨G, hval'.1, hval'.2⟩
    refine ⟨clueCells P,
      (isValidPuzzle_iff_isHittingSet_minimalUnavoidableSets hG hval'.1).mp hPvalid, ?_⟩
    rw [← clueCount_def, hcnt]
  · rintro ⟨H, hhit, hcard⟩
    refine ⟨keepCellsPuzzle G H,
      (isValidPuzzleFor_keepCellsPuzzle_iff_isHittingSet hG H).mpr hhit, ?_⟩
    rw [clueCount_def, clueCells_keepCellsPuzzle, hcard]

/-! ### 3. Corollary 2: Unavoidable Set Valid Inequality `(U)` -/

/-- Whenever `y` is a binary clue mask whose induced puzzle `puzzleOfGridMask G y` is valid,
every minimal unavoidable set `U` of `G` satisfies $\sum_{(i,j) \in U} y_{ij} \geq 1$. -/
theorem valid_inequality_of_isValidPuzzle {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {U : Finset (Fin (s ^ 2) × Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (hy : IsBinaryGridMask y)
    (hval : IsValidPuzzle (puzzleOfGridMask G y))
    (hU : IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2)))) :
    (1 : ℝ) ≤ ∑ p ∈ U, y p.1 p.2 := by
  have hGP : IsSolutionOf G (puzzleOfGridMask G y) := isSolutionOf_puzzleOfGridMask hG y
  rcases (proposition_unavoidableSet hG hGP).mp hval (U : Set _) hU with ⟨p, hpU, hp_some⟩
  have hy_one : y p.1 p.2 = 1 := by
    rw [puzzleOfGridMask_apply] at hp_some
    split_ifs at hp_some with hy1
    · exact hy1
    · exact False.elim (hp_some rfl)
  have hy_nonneg : ∀ q ∈ U, (0 : ℝ) ≤ y q.1 q.2 := fun q _ ↦ by
    rcases (isBinaryGridMask_iff.mp hy) q.1 q.2 with h0 | h1
    · exact le_of_eq h0.symm
    · linarith
  calc
    (1 : ℝ) = y p.1 p.2 := hy_one.symm
    _ ≤ ∑ q ∈ U, y q.1 q.2 :=
      Finset.single_le_sum hy_nonneg (Finset.mem_coe.mp hpU)

/-- **Corollary 2** (Unavoidable Set Valid Inequality `(U)`): for any Sudoku grid `G` and any
minimal unavoidable set `U` of `G`, the inequality $\sum_{(i,j) \in U} y_{ij} \geq 1$ is globally
valid for every bilevel-feasible leader solution `y` of the MSCP bilevel formulation. -/
theorem corollary_unavoidableSet_valid_inequality {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} {z : ℝ}
    {U : Finset (Fin (s ^ 2) × Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq)
    (hU : IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))))
    (hbil : IsBilevelFeasibleMSCP G y x z) :
    (1 : ℝ) ≤ ∑ p ∈ U, y p.1 p.2 := by
  rcases (exists_isBilevelFeasibleMSCP_iff_isValidPuzzleFor hG y).mp ⟨x, z, hbil⟩ with
    ⟨hy, hvalFor⟩
  have hval : IsValidPuzzle (puzzleOfGridMask G y) :=
    isValidPuzzle_iff.mpr ⟨G, (isValidPuzzleFor_iff.mp hvalFor).1,
      (isValidPuzzleFor_iff.mp hvalFor).2⟩
  exact valid_inequality_of_isValidPuzzle hG hy hval hU

/-- **Corollary 2** (`MixedIntBilevelProgram` form): for any Sudoku grid `G` and any minimal
unavoidable set `U` of `G`, the unavoidable set inequality $\sum_{(i,j) \in U} y_{ij} \geq 1$
holds for every point in the mixed-integer inducible region of `mscpMixedIntBilevelProgram G`. -/
theorem corollary_unavoidableSet_valid_inequality_mixedInt {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {y : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) ℝ}
    {x : Fin (s ^ 2) → Fin (s ^ 2) → Fin (s ^ 2) → ℝ} {z : ℝ}
    {U : Finset (Fin (s ^ 2) × Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq)
    (hU : IsMinimalUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))))
    (hmem : (packMSCPUpper y, packMSCPLower x z) ∈
      Optimization.Bilevel.mixedIntInducibleRegion (mscpMixedIntBilevelProgram G)) :
    (1 : ℝ) ≤ ∑ p ∈ U, y p.1 p.2 :=
  corollary_unavoidableSet_valid_inequality hG hU
    ((mem_mixedIntInducibleRegion_mscpMixedIntBilevelProgram_iff G y x z).mp hmem)

/-! ### 4. Minimum Size of Unavoidable Sets and the $s^4 - 3$ ($78$-Clue) Bound -/

/-- Helper: if two Sudoku grids differ in cell `(i, j₁)`, they must also differ in some other cell
`(i, j₂)` (`j₂ ≠ j₁`) in the same row `i`. -/
private theorem exists_col_ne_diff_of_diff {s : ℕ}
    {G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (hG' : G'.IsSudokuMatrixFinSq)
    {i j₁ : Fin (s ^ 2)} (hdiff : G' i j₁ ≠ G i j₁) :
    ∃ j₂ : Fin (s ^ 2), j₂ ≠ j₁ ∧ G' i j₂ ≠ G i j₂ := by
  have hsurj : Function.Surjective (G' i) := Finite.surjective_of_injective (hG'.row_injective i)
  rcases hsurj (G i j₁) with ⟨j₂, hj₂⟩
  refine ⟨j₂, fun heq ↦ hdiff (heq ▸ hj₂), fun heq ↦ ?_⟩
  have hcol : j₁ = j₂ := hG.row_injective i (hj₂.symm.trans heq)
  exact hdiff (hcol ▸ hj₂)

/-- Helper: if two Sudoku grids differ in cell `(i₁, j)`, they must also differ in some other cell
`(i₂, j)` (`i₂ ≠ i₁`) in the same column `j`. -/
private theorem exists_row_ne_diff_of_diff {s : ℕ}
    {G G' : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (hG' : G'.IsSudokuMatrixFinSq)
    {i₁ j : Fin (s ^ 2)} (hdiff : G' i₁ j ≠ G i₁ j) :
    ∃ i₂ : Fin (s ^ 2), i₂ ≠ i₁ ∧ G' i₂ j ≠ G i₂ j := by
  have hsurj : Function.Surjective (fun r ↦ G' r j) :=
    Finite.surjective_of_injective (hG'.col_injective j)
  rcases hsurj (G i₁ j) with ⟨i₂, hi₂⟩
  refine ⟨i₂, fun heq ↦ hdiff (heq ▸ hi₂), fun heq ↦ ?_⟩
  have hrow : i₁ = i₂ := hG.col_injective j (hi₂.symm.trans heq)
  exact hdiff (hrow ▸ hi₂)

/-- Two distinct Sudoku grids must disagree in at least $4$ cells; hence every unavoidable set of
a Sudoku grid `G` contains at least $4$ cells. -/
theorem four_le_card_of_isUnavoidableSet {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {U : Finset (Fin (s ^ 2) × Fin (s ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) (hU : IsUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2)))) :
    4 ≤ U.card := by
  rcases isUnavoidableSet_iff.mp hU with ⟨G', hG', hne, hagree⟩
  have hex : ∃ p : Fin (s ^ 2) × Fin (s ^ 2), G' p.1 p.2 ≠ G p.1 p.2 := by
    by_contra hall
    push Not at hall
    apply hne
    refine Matrix.ext fun i j ↦ ?_
    exact hall (i, j)
  rcases hex with ⟨⟨i₁, j₁⟩, h11⟩
  dsimp only at h11
  rcases exists_col_ne_diff_of_diff hG hG' h11 with ⟨j₂, hj₂, h12⟩
  rcases exists_row_ne_diff_of_diff hG hG' h11 with ⟨i₂, hi₂, h21⟩
  rcases exists_row_ne_diff_of_diff hG hG' h12 with ⟨i₃, hi₃, h32⟩
  let S : Finset (Fin (s ^ 2) × Fin (s ^ 2)) := {(i₁, j₁), (i₁, j₂), (i₂, j₁), (i₃, j₂)}
  have hSU : S ⊆ U := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    by_contra hpU
    have heq := hagree p hpU
    rcases hp with rfl | rfl | rfl | rfl
    · exact h11 heq
    · exact h12 heq
    · exact h21 heq
    · exact h32 heq
  have hScard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hj₂.symm]
    · simp [hi₂.symm, hi₃.symm]
    · simp [hj₂.symm, hi₂.symm, hi₃.symm]
  calc
    4 = S.card := hScard.symm
    _ ≤ U.card := Finset.card_le_card hSU

/-- **Section 1 Unique-Solution Clue Bound**: on any $s^2 \times s^2$ Sudoku board with $s \geq 2$,
every puzzle `P` solved by a Sudoku grid `G` that has at least $s^4 - 3$ clues admits `G` as its
unique solution (`IsValidPuzzleFor G P`). -/
theorem unique_solution_of_sub_three_le_clueCount {s : ℕ}
    {G : Matrix (Fin (s ^ 2)) (Fin (s ^ 2)) (Fin (s ^ 2))}
    {P : SudokuPuzzle s} (hs : 2 ≤ s) (hG : G.IsSudokuMatrixFinSq) (hGP : IsSolutionOf G P)
    (hclues : s ^ 4 - 3 ≤ clueCount P) :
    IsValidPuzzleFor G P := by
  refine isValidPuzzleFor_iff.mpr ⟨hGP, fun G' hG'P ↦ ?_⟩
  by_contra hne
  let U : Finset (Fin (s ^ 2) × Fin (s ^ 2)) :=
    Finset.univ.filter fun p : Fin (s ^ 2) × Fin (s ^ 2) ↦ G' p.1 p.2 ≠ G p.1 p.2
  have hUunav : IsUnavoidableSet G (U : Set (Fin (s ^ 2) × Fin (s ^ 2))) :=
    isUnavoidableSet_iff.mpr ⟨G', (isSolutionOf_iff.mp hG'P).1, hne, fun p hp ↦ by
      simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
      exact hp⟩
  have h4 : 4 ≤ U.card := four_le_card_of_isUnavoidableSet hG hUunav
  have hdisj : Disjoint U (clueCells P) := by
    rw [Finset.disjoint_left]
    intro p hpU hpC
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hpU
    rw [mem_clueCells_iff] at hpC
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hpC
    exact hpU
      (((isSolutionOf_iff.mp hG'P).2 p.1 p.2 c hc).trans
        ((isSolutionOf_iff.mp hGP).2 p.1 p.2 c hc).symm)
  have hsum_le : U.card + clueCount P ≤ s ^ 4 := by
    rw [clueCount_def, ← Finset.card_union_of_disjoint hdisj]
    calc
      (U ∪ clueCells P).card ≤ (Finset.univ : Finset (Fin (s ^ 2) × Fin (s ^ 2))).card :=
        Finset.card_le_univ _
      _ = s ^ 4 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring
  have h16 : 16 ≤ s ^ 4 := by
    calc
      16 = 2 ^ 4 := by norm_num
      _ ≤ s ^ 4 := Nat.pow_le_pow_left hs 4
  omega

/-- Specialization to standard $9 \times 9$ Sudoku ($s = 3$): any $9 \times 9$ puzzle with at
least $78 = 3^4 - 3$ clues has a unique solution. -/
theorem unique_solution_of_seventyEight_le_clueCount
    {G : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))}
    {P : SudokuPuzzle 3} (hG : G.IsSudokuMatrixFinSq) (hGP : IsSolutionOf G P)
    (hclues : 78 ≤ clueCount P) :
    IsValidPuzzleFor G P :=
  unique_solution_of_sub_three_le_clueCount (by decide) hG hGP (by norm_num; exact hclues)

end Papers.arxiv_2305_01697
