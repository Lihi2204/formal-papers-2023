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
public import Papers.arxiv_2305_01697.UnavoidableSets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Sample $9 \times 9$ Sudoku Grid, Unavoidable Sets, and Uniqueness Boundary

Formalization under standard Lean axioms of the illustrative $9 \times 9$ Sudoku grid, sample
puzzle, colored unavoidable sets, and $77$-clue / $78$-clue uniqueness boundary from Figure 1
(`F:SudokuSample`, `F:SudokuPuzzle`, `F:UnavoidableSets`) and Sections 1 and 4 of Tjusila,
Besançon, Turner, and Koch (`arXiv:2305.01697`):

* The concrete $9 \times 9$ Sudoku solution grid `sampleGrid9` and its $17$-clue sample puzzle
  `samplePuzzle9`, together with a verified uniqueness proof establishing
  `IsValidPuzzleFor sampleGrid9 samplePuzzle9`;
* The three colored unavoidable sets of `sampleGrid9` from Figure 1 — green (`greenCells9`, $4$
  cells), cyan (`cyanCells9`, $6$ cells), and red (`redCells9`, $8$ cells) — together with
  witness swap grids (`sampleGrid9GreenSwap`, `sampleGrid9CyanSwap`, `sampleGrid9RedSwap`) and
  minimality proofs (`IsMinimalUnavoidableSet`) for all three sets;
* The $77$-clue non-unique puzzle `puzzle77Clues` obtained by removing `greenCells9`, contrasted
  with the $78$-clue valid puzzle `puzzle78Clues` certified via
  `unique_solution_of_seventyEight_le_clueCount`;
* Joint intended-domain non-vacuity witnesses (`exists_isBilevelFeasibleMSCP_sampleGrid9`,
  `mem_mixedIntInducibleRegion_mscpMixedIntBilevelProgram_sampleGrid9`,
  `isHittingSet_clueCells_samplePuzzle9`) instantiating the MSCP binary bilevel formulation and
  unavoidable-set hitting-set characterization on `sampleGrid9`.
-/

public section

namespace Papers.arxiv_2305_01697

open scoped BigOperators

/-! ### 1. Concrete $9 \times 9$ Grid and Sample Puzzle (`F:SudokuSample`, `F:SudokuPuzzle`) -/

/- Encodes the $9 \times 9$ Sudoku solution grid from `unavoidablesets.tex` (rows top-to-bottom
   `y = 8.5` down to `0.5`, columns left-to-right `x = 0.5` to `8.5`, 1-indexed digits `1..9`
   mapped to `0..8 : Fin (3 ^ 2)`). -/

/-- The concrete $9 \times 9$ Sudoku solution grid (`0`-indexed entries in `Fin 9`). -/
@[expose] def sampleGrid9 : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2)) :=
  let rows : List (List (Fin (3 ^ 2))) :=
    [ [6, 8, 2, 5, 3, 4, 1, 7, 0],
      [0, 4, 7, 6, 8, 1, 3, 2, 5],
      [5, 3, 1, 0, 7, 2, 6, 8, 4],
      [4, 2, 6, 3, 0, 7, 5, 1, 8],
      [8, 5, 0, 2, 1, 6, 4, 3, 7],
      [1, 7, 3, 8, 4, 5, 0, 6, 2],
      [2, 6, 4, 7, 5, 3, 8, 0, 1],
      [3, 0, 5, 1, 2, 8, 7, 4, 6],
      [7, 1, 8, 4, 6, 0, 2, 5, 3] ]
  Matrix.of fun i j ↦ (rows.getD i.val []).getD j.val 0

theorem sampleGrid9_def :
    sampleGrid9 =
      let rows : List (List (Fin (3 ^ 2))) :=
        [ [6, 8, 2, 5, 3, 4, 1, 7, 0],
          [0, 4, 7, 6, 8, 1, 3, 2, 5],
          [5, 3, 1, 0, 7, 2, 6, 8, 4],
          [4, 2, 6, 3, 0, 7, 5, 1, 8],
          [8, 5, 0, 2, 1, 6, 4, 3, 7],
          [1, 7, 3, 8, 4, 5, 0, 6, 2],
          [2, 6, 4, 7, 5, 3, 8, 0, 1],
          [3, 0, 5, 1, 2, 8, 7, 4, 6],
          [7, 1, 8, 4, 6, 0, 2, 5, 3] ]
      Matrix.of fun i j ↦ (rows.getD i.val []).getD j.val 0 :=
  rfl

/-- `sampleGrid9` satisfies the $9 \times 9$ Sudoku row, column, and $3 \times 3$ subgrid
conditions. -/
theorem isSudokuMatrixFinSq_sampleGrid9 : sampleGrid9.IsSudokuMatrixFinSq := by
  decide

/- Encodes the $9 \times 9$ Sudoku puzzle from `sudokusample.tex`. -/

/-- The concrete $9 \times 9$ sample Sudoku puzzle (`0`-indexed entries in `Fin 9`). -/
@[expose] def samplePuzzle9 : SudokuPuzzle 3 :=
  let rows : List (List (Option (Fin (3 ^ 2)))) :=
    [ [none,   none,   none,   some 5, some 3, none,   some 1, none,   none],
      [some 0, none,   some 7, none,   none,   none,   none,   some 2, none],
      [none,   none,   none,   none,   none,   none,   none,   none,   none],
      [none,   none,   some 6, none,   some 0, some 7, none,   none,   none],
      [none,   some 5, none,   none,   none,   none,   some 4, none,   none],
      [none,   none,   none,   none,   none,   none,   none,   none,   none],
      [some 2, none,   none,   none,   none,   none,   none,   some 0, none],
      [some 3, none,   none,   some 1, none,   none,   none,   none,   none],
      [none,   some 1, none,   some 4, none,   none,   none,   none,   none] ]
  Matrix.of fun i j ↦ (rows.getD i.val []).getD j.val none

theorem samplePuzzle9_def :
    samplePuzzle9 =
      let rows : List (List (Option (Fin (3 ^ 2)))) :=
        [ [none,   none,   none,   some 5, some 3, none,   some 1, none,   none],
          [some 0, none,   some 7, none,   none,   none,   none,   some 2, none],
          [none,   none,   none,   none,   none,   none,   none,   none,   none],
          [none,   none,   some 6, none,   some 0, some 7, none,   none,   none],
          [none,   some 5, none,   none,   none,   none,   some 4, none,   none],
          [none,   none,   none,   none,   none,   none,   none,   none,   none],
          [some 2, none,   none,   none,   none,   none,   none,   some 0, none],
          [some 3, none,   none,   some 1, none,   none,   none,   none,   none],
          [none,   some 1, none,   some 4, none,   none,   none,   none,   none] ]
      Matrix.of fun i j ↦ (rows.getD i.val []).getD j.val none :=
  rfl

/-- `samplePuzzle9` has $17$ given clues. -/
theorem clueCount_samplePuzzle9 : clueCount samplePuzzle9 = 17 := by
  decide

/-- `sampleGrid9` is a valid Sudoku grid solution of `samplePuzzle9`. -/
theorem isSolutionOf_sampleGrid9_samplePuzzle9 :
    IsSolutionOf sampleGrid9 samplePuzzle9 := by
  refine isSolutionOf_iff.mpr ⟨isSudokuMatrixFinSq_sampleGrid9, ?_⟩
  decide

/-! #### Constraint-Propagation Uniqueness Certificate for `samplePuzzle9` -/

private def initList9 : List (Option (Fin (3 ^ 2))) :=
  (List.finRange (3 ^ 2)).flatMap fun r ↦
    (List.finRange (3 ^ 2)).map fun c ↦ samplePuzzle9 r c

private lemma initList9_length : initList9.length = 81 := by
  decide

private lemma getD_flatMap_finRange9 {α : Type*} (f : Fin (3 ^ 2) → Fin (3 ^ 2) → α)
    (d₀ : α) (r c : Fin (3 ^ 2)) :
    ((List.finRange (3 ^ 2)).flatMap fun r' ↦
      (List.finRange (3 ^ 2)).map fun c' ↦ f r' c').getD
      (9 * r.val + c.val) d₀ = f r c := by
  fin_cases r <;> fin_cases c <;> rfl

private def agreeList9 (G : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2)))
    (xs : List (Option (Fin (3 ^ 2)))) : Prop :=
  ∀ (r c : Fin (3 ^ 2)) (d : Fin (3 ^ 2)),
    xs.getD (9 * r.val + c.val) none = some d → G r c = d

private lemma agreeList9_init {G : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))}
    (hGP : IsSolutionOf G samplePuzzle9) :
    agreeList9 G initList9 := by
  intro r c d hd
  rw [initList9, getD_flatMap_finRange9 (fun r c ↦ samplePuzzle9 r c)] at hd
  exact (isSolutionOf_iff.mp hGP).2 r c d hd

private def blockedAtList9 (xs : List (Option (Fin (3 ^ 2))))
    (r c d : Fin (3 ^ 2)) : Bool :=
  (List.finRange (3 ^ 2)).any (fun c' ↦ xs.getD (9 * r.val + c'.val) none == some d) ||
  (List.finRange (3 ^ 2)).any (fun r' ↦ xs.getD (9 * r'.val + c.val) none == some d) ||
  (List.finRange 3).any (fun a ↦ (List.finRange 3).any fun b ↦
    xs.getD (9 * (3 * (r.val / 3) + a.val) + (3 * (c.val / 3) + b.val)) none == some d)

private lemma not_blockedAtList9_of_agreeList9
    {G : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) {xs : List (Option (Fin (3 ^ 2)))}
    (hagree : agreeList9 G xs) {r c : Fin (3 ^ 2)}
    (hnone : xs.getD (9 * r.val + c.val) none = none) :
    blockedAtList9 xs r c (G r c) = false := by
  by_contra h
  simp only [Bool.not_eq_false, blockedAtList9, Bool.or_eq_true, List.any_eq_true,
    List.mem_finRange, true_and, beq_iff_eq] at h
  rcases h with (⟨c', hc'⟩ | ⟨r', hr'⟩) | ⟨a, b, hab⟩
  · have heq : G r c' = G r c := hagree r c' (G r c) hc'
    have hcc : c' = c := hG.row_injective r heq
    rw [hcc, hnone] at hc'
    cases hc'
  · have heq : G r' c = G r c := hagree r' c (G r c) hr'
    have hrr : r' = r := hG.col_injective c heq
    rw [hrr, hnone] at hr'
    cases hr'
  · let k : Fin 3 := ⟨r.val / 3, by omega⟩
    let l : Fin 3 := ⟨c.val / 3, by omega⟩
    let r' : Fin (3 ^ 2) := Matrix.sudokuBlockEquiv 3 (k, a)
    let c' : Fin (3 ^ 2) := Matrix.sudokuBlockEquiv 3 (l, b)
    have hr'_val : r'.val = 3 * (r.val / 3) + a.val := by
      simp only [r', Matrix.sudokuBlockEquiv_apply_val, k]
      omega
    have hc'_val : c'.val = 3 * (c.val / 3) + b.val := by
      simp only [c', Matrix.sudokuBlockEquiv_apply_val, l]
      omega
    rw [← hr'_val, ← hc'_val] at hab
    have heq : G r' c' = G r c := hagree r' c' (G r c) hab
    let a₀ : Fin 3 := ⟨r.val % 3, by omega⟩
    let b₀ : Fin 3 := ⟨c.val % 3, by omega⟩
    have hr_eq : Matrix.sudokuBlockEquiv 3 (k, a₀) = r := by
      ext
      simp only [Matrix.sudokuBlockEquiv_apply_val, k, a₀]
      omega
    have hc_eq : Matrix.sudokuBlockEquiv 3 (l, b₀) = c := by
      ext
      simp only [Matrix.sudokuBlockEquiv_apply_val, l, b₀]
      omega
    have heq' :
        G (Matrix.sudokuBlockEquiv 3 (k, a)) (Matrix.sudokuBlockEquiv 3 (l, b)) =
          G (Matrix.sudokuBlockEquiv 3 (k, a₀)) (Matrix.sudokuBlockEquiv 3 (l, b₀)) := by
      rw [hr_eq, hc_eq]
      exact heq
    have hab_eq := hG.subblock_injective k l (a₁ := (a, b)) (a₂ := (a₀, b₀)) heq'
    have hr'r : r' = r := by
      rw [← hr_eq]
      exact congrArg (fun x ↦ Matrix.sudokuBlockEquiv 3 (k, x)) (congrArg Prod.fst hab_eq)
    have hc'c : c' = c := by
      rw [← hc_eq]
      exact congrArg (fun y ↦ Matrix.sudokuBlockEquiv 3 (l, y)) (congrArg Prod.snd hab_eq)
    rw [hr'r, hc'c, hnone] at hab
    cases hab

private def canBeAtList9 (xs : List (Option (Fin (3 ^ 2))))
    (r c d : Fin (3 ^ 2)) : Bool :=
  match xs.getD (9 * r.val + c.val) none with
  | some d' => d' == d
  | none => !blockedAtList9 xs r c d

private lemma canBeAtList9_self
    {G : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) {xs : List (Option (Fin (3 ^ 2)))}
    (hagree : agreeList9 G xs) (r c : Fin (3 ^ 2)) :
    canBeAtList9 xs r c (G r c) = true := by
  dsimp only [canBeAtList9]
  cases h : xs.getD (9 * r.val + c.val) none with
  | none =>
    simp [not_blockedAtList9_of_agreeList9 hG hagree h]
  | some d' =>
    simp [(hagree r c d' h).symm]

private def validStep9 (xs : List (Option (Fin (3 ^ 2))))
    (r c d : Fin (3 ^ 2)) : Bool :=
  (List.finRange (3 ^ 2)).all (fun d' ↦ d' == d || !canBeAtList9 xs r c d') ||
  (List.finRange (3 ^ 2)).all (fun c' ↦ c' == c || !canBeAtList9 xs r c' d) ||
  (List.finRange (3 ^ 2)).all (fun r' ↦ r' == r || !canBeAtList9 xs r' c d) ||
  (List.finRange 3).all (fun a ↦ (List.finRange 3).all fun b ↦
    let r' : Fin (3 ^ 2) := ⟨3 * (r.val / 3) + a.val, by omega⟩
    let c' : Fin (3 ^ 2) := ⟨3 * (c.val / 3) + b.val, by omega⟩
    (r' == r && c' == c) || !canBeAtList9 xs r' c' d)

private lemma eq_of_validStep9
    {G : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) {xs : List (Option (Fin (3 ^ 2)))}
    (hagree : agreeList9 G xs) {r c d : Fin (3 ^ 2)}
    (hstep : validStep9 xs r c d = true) :
    G r c = d := by
  simp only [validStep9, Bool.or_eq_true, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hstep
  rcases hstep with ((h1 | h2) | h3) | h4
  · rcases h1 (G r c) (List.mem_finRange _) with heq | hfalse
    · exact heq
    · exact absurd (canBeAtList9_self hG hagree r c) (by simp [hfalse])
  · obtain ⟨c', hc'⟩ := Finite.surjective_of_injective (hG.row_injective r) d
    rcases h2 c' (List.mem_finRange _) with rfl | hfalse
    · exact hc'
    · have hself := canBeAtList9_self hG hagree r c'
      rw [hc', hfalse] at hself
      cases hself
  · obtain ⟨r', hr'⟩ := Finite.surjective_of_injective (hG.col_injective c) d
    dsimp only at hr'
    rcases h3 r' (List.mem_finRange _) with rfl | hfalse
    · exact hr'
    · have hself := canBeAtList9_self hG hagree r' c
      rw [hr', hfalse] at hself
      cases hself
  · let k : Fin 3 := ⟨r.val / 3, by omega⟩
    let l : Fin 3 := ⟨c.val / 3, by omega⟩
    let g : Fin (3 ^ 2) → Fin (3 ^ 2) := fun x ↦
      let p := (Matrix.sudokuBlockEquiv 3).symm x
      G (Matrix.sudokuBlockEquiv 3 (k, p.1)) (Matrix.sudokuBlockEquiv 3 (l, p.2))
    have hg_inj : Function.Injective g :=
      (hG.subblock_injective k l).comp (Matrix.sudokuBlockEquiv 3).symm.injective
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hg_inj d
    let a : Fin 3 := ((Matrix.sudokuBlockEquiv 3).symm x).1
    let b : Fin 3 := ((Matrix.sudokuBlockEquiv 3).symm x).2
    have hab : G (Matrix.sudokuBlockEquiv 3 (k, a)) (Matrix.sudokuBlockEquiv 3 (l, b)) = d := hx
    let r' : Fin (3 ^ 2) := Matrix.sudokuBlockEquiv 3 (k, a)
    let c' : Fin (3 ^ 2) := Matrix.sudokuBlockEquiv 3 (l, b)
    have hr'_eq : (⟨3 * (r.val / 3) + a.val, by omega⟩ : Fin (3 ^ 2)) = r' := by
      ext
      simp only [r', Matrix.sudokuBlockEquiv_apply_val, k]
      omega
    have hc'_eq : (⟨3 * (c.val / 3) + b.val, by omega⟩ : Fin (3 ^ 2)) = c' := by
      ext
      simp only [c', Matrix.sudokuBlockEquiv_apply_val, l]
      omega
    rcases h4 a (List.mem_finRange _) b (List.mem_finRange _) with ⟨hr_id, hc_id⟩ | hfalse
    · rw [hr'_eq] at hr_id
      rw [hc'_eq] at hc_id
      rw [← hr_id, ← hc_id]
      exact hab
    · rw [hr'_eq, hc'_eq] at hfalse
      have hself := canBeAtList9_self hG hagree r' c'
      rw [hab, hfalse] at hself
      cases hself

private lemma agreeList9_set
    {G : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))}
    {xs : List (Option (Fin (3 ^ 2)))} (hlen : xs.length = 81)
    (hagree : agreeList9 G xs) {r c d : Fin (3 ^ 2)} (hval : G r c = d) :
    agreeList9 G (xs.set (9 * r.val + c.val) (some d)) := by
  intro r' c' d' hd'
  rw [List.getD_eq_getElem?_getD, List.getElem?_set] at hd'
  split_ifs at hd' with heq hlt
  · have hr_eq : r = r' := Fin.ext (by omega)
    have hc_eq : c = c' := Fin.ext (by omega)
    rw [← hr_eq, ← hc_eq, hval]
    exact Option.some.inj hd'
  · omega
  · rw [← List.getD_eq_getElem?_getD] at hd'
    exact hagree r' c' d' hd'

private def checkSteps9 :
    List (Option (Fin (3 ^ 2))) →
      List (Fin (3 ^ 2) × Fin (3 ^ 2) × Fin (3 ^ 2)) → Bool
  | xs, [] =>
    (List.finRange (3 ^ 2)).all fun r ↦
      (List.finRange (3 ^ 2)).all fun c ↦
        xs.getD (9 * r.val + c.val) none == some (sampleGrid9 r c)
  | xs, (r, c, d) :: rest =>
    validStep9 xs r c d && checkSteps9 (xs.set (9 * r.val + c.val) (some d)) rest

private lemma eq_sampleGrid9_of_checkSteps9
    {G : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))}
    (hG : G.IsSudokuMatrixFinSq) :
    ∀ (steps : List (Fin (3 ^ 2) × Fin (3 ^ 2) × Fin (3 ^ 2)))
      (xs : List (Option (Fin (3 ^ 2)))),
      xs.length = 81 → agreeList9 G xs → checkSteps9 xs steps = true → G = sampleGrid9
  | [], xs, _, hagree, hchk => by
    simp only [checkSteps9, List.all_eq_true, beq_iff_eq] at hchk
    refine Matrix.ext fun r c ↦ ?_
    exact hagree r c (sampleGrid9 r c) (hchk r (List.mem_finRange _) c (List.mem_finRange _))
  | (r, c, d) :: rest, xs, hlen, hagree, hchk => by
    simp only [checkSteps9, Bool.and_eq_true] at hchk
    have hval : G r c = d := eq_of_validStep9 hG hagree hchk.1
    have hlen' : (xs.set (9 * r.val + c.val) (some d)).length = 81 := by
      rw [List.length_set]
      exact hlen
    exact eq_sampleGrid9_of_checkSteps9 hG rest _ hlen'
      (agreeList9_set hlen hagree hval) hchk.2

private def deductionSteps9 : List (Fin (3 ^ 2) × Fin (3 ^ 2) × Fin (3 ^ 2)) :=
  [ (6, 8, 1), (2, 3, 0), (6, 3, 7), (2, 4, 7), (5, 6, 0), (0, 8, 0), (0, 7, 7), (4, 2, 0),
    (7, 1, 0), (8, 0, 7), (8, 5, 0), (6, 5, 3), (4, 8, 7), (5, 1, 7), (7, 6, 7), (2, 0, 5),
    (0, 0, 6), (6, 1, 6), (2, 2, 1), (6, 2, 4), (5, 2, 3), (3, 1, 2), (5, 8, 2), (8, 6, 2),
    (2, 5, 2), (3, 0, 4), (7, 4, 2), (0, 2, 2), (4, 3, 2), (3, 3, 3), (4, 7, 3), (5, 7, 6),
    (8, 8, 3), (7, 8, 6), (5, 3, 8), (2, 6, 6), (3, 7, 1), (4, 0, 8), (7, 7, 4), (8, 4, 6),
    (5, 0, 1), (1, 3, 6), (4, 5, 6), (1, 6, 3), (8, 7, 5), (2, 7, 8), (3, 8, 8), (2, 1, 3),
    (1, 8, 5), (4, 4, 1), (3, 6, 5), (7, 2, 5), (8, 2, 8), (6, 4, 5), (7, 5, 8), (6, 6, 8),
    (0, 5, 4), (1, 4, 8), (1, 5, 1), (2, 8, 4), (5, 4, 4), (5, 5, 5), (0, 1, 8), (1, 1, 4) ]

private theorem checkSteps9_initList9 :
    checkSteps9 initList9 deductionSteps9 = true := by
  decide

/-- `samplePuzzle9` is a valid puzzle whose unique Sudoku grid solution is `sampleGrid9`. -/
theorem isValidPuzzleFor_sampleGrid9_samplePuzzle9 :
    IsValidPuzzleFor sampleGrid9 samplePuzzle9 := by
  refine isValidPuzzleFor_iff.mpr ⟨isSolutionOf_sampleGrid9_samplePuzzle9, fun G' hG'P ↦ ?_⟩
  exact eq_sampleGrid9_of_checkSteps9 (isSolutionOf_iff.mp hG'P).1 deductionSteps9 initList9
    initList9_length (agreeList9_init hG'P) checkSteps9_initList9

/-! ### 2. The Three Colored Unavoidable Sets (`F:UnavoidableSets`) and Their Minimality -/

private lemma two_cell_swap_of_agree {ι : Type*} [Finite ι]
    {f g : ι → ι} (hf : Function.Injective f) (hg : Function.Injective g)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (hagree : ∀ i, i ≠ i₁ → i ≠ i₂ → f i = g i) :
    (f i₁ = g i₁ ∧ f i₂ = g i₂) ∨ (f i₁ = g i₂ ∧ f i₂ = g i₁) := by
  classical
  have hsurj : Function.Surjective g := Finite.surjective_of_injective hg
  obtain ⟨k₁, hk₁⟩ := hsurj (f i₁)
  obtain ⟨k₂, hk₂⟩ := hsurj (f i₂)
  have hk₁_cases : k₁ = i₁ ∨ k₁ = i₂ := by
    by_contra h
    push Not at h
    exact h.1 (hf ((hagree k₁ h.1 h.2).trans hk₁))
  have hk₂_cases : k₂ = i₁ ∨ k₂ = i₂ := by
    by_contra h
    push Not at h
    exact h.2 (hf ((hagree k₂ h.1 h.2).trans hk₂))
  rcases hk₁_cases with rfl | rfl <;> rcases hk₂_cases with rfl | rfl
  · exact absurd (hf (hk₁.symm.trans hk₂)) hne
  · exact Or.inl ⟨hk₁.symm, hk₂.symm⟩
  · exact Or.inr ⟨hk₁.symm, hk₂.symm⟩
  · exact absurd (hf (hk₁.symm.trans hk₂)) hne

/-- The $4$-cell green unavoidable set of `sampleGrid9` (swapping digits $3$ and $8$ in
0-indexed rows `{0, 1}` and columns `{2, 7}`). -/
@[expose] def greenCells9 : Finset (Fin (3 ^ 2) × Fin (3 ^ 2)) :=
  {(0, 2), (0, 7), (1, 2), (1, 7)}

theorem greenCells9_def :
    greenCells9 = ({(0, 2), (0, 7), (1, 2), (1, 7)} : Finset (Fin (3 ^ 2) × Fin (3 ^ 2))) :=
  rfl

/-- `greenCells9` contains $4$ cells. -/
theorem card_greenCells9 : greenCells9.card = 4 := by
  decide

/-- The Sudoku grid obtained from `sampleGrid9` by swapping digits $3$ and $8$ (`2` and `7` in
`Fin 9`) on `greenCells9`. -/
@[expose] def sampleGrid9GreenSwap : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2)) :=
  Matrix.of fun i j ↦
    if (i, j) ∈ greenCells9 then
      if sampleGrid9 i j = 2 then 7 else 2
    else sampleGrid9 i j

theorem sampleGrid9GreenSwap_def :
    sampleGrid9GreenSwap =
      Matrix.of fun i j ↦
        if (i, j) ∈ greenCells9 then
          if sampleGrid9 i j = 2 then 7 else 2
        else sampleGrid9 i j :=
  rfl

@[simp] theorem sampleGrid9GreenSwap_apply (i j : Fin (3 ^ 2)) :
    sampleGrid9GreenSwap i j =
      if (i, j) ∈ greenCells9 then
        if sampleGrid9 i j = 2 then 7 else 2
      else sampleGrid9 i j :=
  rfl

/-- `sampleGrid9GreenSwap` is a valid $9 \times 9$ Sudoku grid. -/
theorem isSudokuMatrixFinSq_sampleGrid9GreenSwap :
    sampleGrid9GreenSwap.IsSudokuMatrixFinSq := by
  decide

/-- `sampleGrid9GreenSwap` is distinct from `sampleGrid9`. -/
theorem sampleGrid9GreenSwap_ne_sampleGrid9 :
    sampleGrid9GreenSwap ≠ sampleGrid9 := by
  decide

/-- `greenCells9` is an unavoidable set for `sampleGrid9`. -/
theorem isUnavoidableSet_sampleGrid9_greenCells9 :
    IsUnavoidableSet sampleGrid9 (greenCells9 : Set (Fin (3 ^ 2) × Fin (3 ^ 2))) := by
  refine isUnavoidableSet_iff.mpr ⟨sampleGrid9GreenSwap,
    isSudokuMatrixFinSq_sampleGrid9GreenSwap, sampleGrid9GreenSwap_ne_sampleGrid9,
    fun p hp ↦ ?_⟩
  rw [Finset.mem_coe] at hp
  simp [hp]

/-- `greenCells9` is a minimally unavoidable set for `sampleGrid9`. -/
theorem isMinimalUnavoidableSet_sampleGrid9_greenCells9 :
    IsMinimalUnavoidableSet sampleGrid9 (greenCells9 : Set (Fin (3 ^ 2) × Fin (3 ^ 2))) := by
  rw [isMinimalUnavoidableSet_iff_ssubset]
  refine ⟨isUnavoidableSet_sampleGrid9_greenCells9, ?_⟩
  rintro V ⟨hsub, hnsub⟩ hV
  rcases isUnavoidableSet_iff.mp hV with ⟨G', hG', hG'ne, hagree⟩
  have hagreeU : ∀ p : Fin (3 ^ 2) × Fin (3 ^ 2), p ∉ greenCells9 →
      G' p.1 p.2 = sampleGrid9 p.1 p.2 :=
    fun p hp ↦ hagree p fun hpV ↦ hp (Finset.mem_coe.mp (hsub hpV))
  have hr0 := two_cell_swap_of_agree (hG'.row_injective 0)
    (isSudokuMatrixFinSq_sampleGrid9.row_injective 0) (by decide : (2 : Fin (3 ^ 2)) ≠ 7)
    fun c hc2 hc7 ↦ hagreeU (0, c) (by simp [greenCells9, hc2, hc7])
  have hr1 := two_cell_swap_of_agree (hG'.row_injective 1)
    (isSudokuMatrixFinSq_sampleGrid9.row_injective 1) (by decide : (2 : Fin (3 ^ 2)) ≠ 7)
    fun c hc2 hc7 ↦ hagreeU (1, c) (by simp [greenCells9, hc2, hc7])
  have h02 : sampleGrid9 0 2 = 2 := rfl
  have h07 : sampleGrid9 0 7 = 7 := rfl
  have h12 : sampleGrid9 1 2 = 7 := rfl
  have h17 : sampleGrid9 1 7 = 2 := rfl
  rw [h02, h07] at hr0
  rw [h12, h17] at hr1
  rcases hr0 with ⟨h0_2, h0_7⟩ | ⟨h0_2, h0_7⟩ <;>
    rcases hr1 with ⟨h1_2, h1_7⟩ | ⟨h1_2, h1_7⟩
  · apply hG'ne
    refine Matrix.ext fun r c ↦ ?_
    by_cases hmem : (r, c) ∈ greenCells9
    · simp only [greenCells9, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · exact hagreeU (r, c) hmem
  · exact absurd (hG'.col_injective 2 (h0_2.trans h1_2.symm)) (by decide)
  · exact absurd (hG'.col_injective 2 (h0_2.trans h1_2.symm)) (by decide)
  · apply hnsub
    intro p hp
    have hp' : p ∈ greenCells9 := Finset.mem_coe.mp hp
    simp only [greenCells9, Finset.mem_insert, Finset.mem_singleton] at hp'
    by_contra hpV
    have heq := hagree p hpV
    rcases hp' with rfl | rfl | rfl | rfl
    · rw [h0_2, h02] at heq; exact absurd heq (by decide)
    · rw [h0_7, h07] at heq; exact absurd heq (by decide)
    · rw [h1_2, h12] at heq; exact absurd heq (by decide)
    · rw [h1_7, h17] at heq; exact absurd heq (by decide)

/-- The $6$-cell cyan unavoidable set of `sampleGrid9` (swapping rows $3$ and $6$ in columns
`{0, 1, 2}`). -/
@[expose] def cyanCells9 : Finset (Fin (3 ^ 2) × Fin (3 ^ 2)) :=
  {(3, 0), (3, 1), (3, 2), (6, 0), (6, 1), (6, 2)}

theorem cyanCells9_def :
    cyanCells9 =
      ({(3, 0), (3, 1), (3, 2), (6, 0), (6, 1), (6, 2)} : Finset (Fin (3 ^ 2) × Fin (3 ^ 2))) :=
  rfl

/-- `cyanCells9` contains $6$ cells. -/
theorem card_cyanCells9 : cyanCells9.card = 6 := by
  decide

/-- The Sudoku grid obtained from `sampleGrid9` by swapping rows $3$ and $6$ on `cyanCells9`. -/
@[expose] def sampleGrid9CyanSwap : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2)) :=
  Matrix.of fun i j ↦
    if (i, j) ∈ cyanCells9 then
      sampleGrid9 (if i = 3 then 6 else 3) j
    else sampleGrid9 i j

theorem sampleGrid9CyanSwap_def :
    sampleGrid9CyanSwap =
      Matrix.of fun i j ↦
        if (i, j) ∈ cyanCells9 then
          sampleGrid9 (if i = 3 then 6 else 3) j
        else sampleGrid9 i j :=
  rfl

@[simp] theorem sampleGrid9CyanSwap_apply (i j : Fin (3 ^ 2)) :
    sampleGrid9CyanSwap i j =
      if (i, j) ∈ cyanCells9 then
        sampleGrid9 (if i = 3 then 6 else 3) j
      else sampleGrid9 i j :=
  rfl

/-- `sampleGrid9CyanSwap` is a valid $9 \times 9$ Sudoku grid. -/
theorem isSudokuMatrixFinSq_sampleGrid9CyanSwap :
    sampleGrid9CyanSwap.IsSudokuMatrixFinSq := by
  decide

/-- `sampleGrid9CyanSwap` is distinct from `sampleGrid9`. -/
theorem sampleGrid9CyanSwap_ne_sampleGrid9 :
    sampleGrid9CyanSwap ≠ sampleGrid9 := by
  decide

/-- `cyanCells9` is an unavoidable set for `sampleGrid9`. -/
theorem isUnavoidableSet_sampleGrid9_cyanCells9 :
    IsUnavoidableSet sampleGrid9 (cyanCells9 : Set (Fin (3 ^ 2) × Fin (3 ^ 2))) := by
  refine isUnavoidableSet_iff.mpr ⟨sampleGrid9CyanSwap,
    isSudokuMatrixFinSq_sampleGrid9CyanSwap, sampleGrid9CyanSwap_ne_sampleGrid9,
    fun p hp ↦ ?_⟩
  rw [Finset.mem_coe] at hp
  simp [hp]

/-- `cyanCells9` is a minimally unavoidable set for `sampleGrid9`. -/
theorem isMinimalUnavoidableSet_sampleGrid9_cyanCells9 :
    IsMinimalUnavoidableSet sampleGrid9 (cyanCells9 : Set (Fin (3 ^ 2) × Fin (3 ^ 2))) := by
  rw [isMinimalUnavoidableSet_iff_ssubset]
  refine ⟨isUnavoidableSet_sampleGrid9_cyanCells9, ?_⟩
  rintro V ⟨hsub, hnsub⟩ hV
  rcases isUnavoidableSet_iff.mp hV with ⟨G', hG', hG'ne, hagree⟩
  have hagreeU : ∀ p : Fin (3 ^ 2) × Fin (3 ^ 2), p ∉ cyanCells9 →
      G' p.1 p.2 = sampleGrid9 p.1 p.2 :=
    fun p hp ↦ hagree p fun hpV ↦ hp (Finset.mem_coe.mp (hsub hpV))
  have hc0 := two_cell_swap_of_agree (hG'.col_injective 0)
    (isSudokuMatrixFinSq_sampleGrid9.col_injective 0) (by decide : (3 : Fin (3 ^ 2)) ≠ 6)
    fun r hr3 hr6 ↦ hagreeU (r, 0) (by simp [cyanCells9, hr3, hr6])
  have hc1 := two_cell_swap_of_agree (hG'.col_injective 1)
    (isSudokuMatrixFinSq_sampleGrid9.col_injective 1) (by decide : (3 : Fin (3 ^ 2)) ≠ 6)
    fun r hr3 hr6 ↦ hagreeU (r, 1) (by simp [cyanCells9, hr3, hr6])
  have hc2 := two_cell_swap_of_agree (hG'.col_injective 2)
    (isSudokuMatrixFinSq_sampleGrid9.col_injective 2) (by decide : (3 : Fin (3 ^ 2)) ≠ 6)
    fun r hr3 hr6 ↦ hagreeU (r, 2) (by simp [cyanCells9, hr3, hr6])
  have h30 : sampleGrid9 3 0 = 4 := rfl
  have h60 : sampleGrid9 6 0 = 2 := rfl
  have h31 : sampleGrid9 3 1 = 2 := rfl
  have h61 : sampleGrid9 6 1 = 6 := rfl
  have h32 : sampleGrid9 3 2 = 6 := rfl
  have h62 : sampleGrid9 6 2 = 4 := rfl
  rw [h30, h60] at hc0
  rw [h31, h61] at hc1
  rw [h32, h62] at hc2
  rcases hc0 with ⟨h3_0, h6_0⟩ | ⟨h3_0, h6_0⟩ <;>
    rcases hc1 with ⟨h3_1, h6_1⟩ | ⟨h3_1, h6_1⟩ <;>
    rcases hc2 with ⟨h3_2, h6_2⟩ | ⟨h3_2, h6_2⟩
  · apply hG'ne
    refine Matrix.ext fun r c ↦ ?_
    by_cases hmem : (r, c) ∈ cyanCells9
    · simp only [cyanCells9, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · exact hagreeU (r, c) hmem
  · exact absurd (hG'.row_injective 3 (h3_0.trans h3_2.symm)) (by decide)
  · exact absurd (hG'.row_injective 3 (h3_1.trans h3_2.symm)) (by decide)
  · exact absurd (hG'.row_injective 3 (h3_0.trans h3_2.symm)) (by decide)
  · exact absurd (hG'.row_injective 3 (h3_0.trans h3_1.symm)) (by decide)
  · exact absurd (hG'.row_injective 3 (h3_0.trans h3_1.symm)) (by decide)
  · exact absurd (hG'.row_injective 3 (h3_1.trans h3_2.symm)) (by decide)
  · apply hnsub
    intro p hp
    have hp' : p ∈ cyanCells9 := Finset.mem_coe.mp hp
    simp only [cyanCells9, Finset.mem_insert, Finset.mem_singleton] at hp'
    by_contra hpV
    have heq := hagree p hpV
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h3_0, h30] at heq; exact absurd heq (by decide)
    · rw [h3_1, h31] at heq; exact absurd heq (by decide)
    · rw [h3_2, h32] at heq; exact absurd heq (by decide)
    · rw [h6_0, h60] at heq; exact absurd heq (by decide)
    · rw [h6_1, h61] at heq; exact absurd heq (by decide)
    · rw [h6_2, h62] at heq; exact absurd heq (by decide)

/-- The $8$-cell red unavoidable set of `sampleGrid9` (swapping columns $3$ and $4$ in rows
`{0, 2, 3, 6}`). -/
@[expose] def redCells9 : Finset (Fin (3 ^ 2) × Fin (3 ^ 2)) :=
  {(0, 3), (0, 4), (2, 3), (2, 4), (3, 3), (3, 4), (6, 3), (6, 4)}

theorem redCells9_def :
    redCells9 =
      ({(0, 3), (0, 4), (2, 3), (2, 4), (3, 3), (3, 4), (6, 3), (6, 4)} :
        Finset (Fin (3 ^ 2) × Fin (3 ^ 2))) :=
  rfl

/-- `redCells9` contains $8$ cells. -/
theorem card_redCells9 : redCells9.card = 8 := by
  decide

/-- The Sudoku grid obtained from `sampleGrid9` by swapping columns $3$ and $4$ on `redCells9`. -/
@[expose] def sampleGrid9RedSwap : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2)) :=
  Matrix.of fun i j ↦
    if (i, j) ∈ redCells9 then
      sampleGrid9 i (if j = 3 then 4 else 3)
    else sampleGrid9 i j

theorem sampleGrid9RedSwap_def :
    sampleGrid9RedSwap =
      Matrix.of fun i j ↦
        if (i, j) ∈ redCells9 then
          sampleGrid9 i (if j = 3 then 4 else 3)
        else sampleGrid9 i j :=
  rfl

@[simp] theorem sampleGrid9RedSwap_apply (i j : Fin (3 ^ 2)) :
    sampleGrid9RedSwap i j =
      if (i, j) ∈ redCells9 then
        sampleGrid9 i (if j = 3 then 4 else 3)
      else sampleGrid9 i j :=
  rfl

/-- `sampleGrid9RedSwap` is a valid $9 \times 9$ Sudoku grid. -/
theorem isSudokuMatrixFinSq_sampleGrid9RedSwap :
    sampleGrid9RedSwap.IsSudokuMatrixFinSq := by
  decide

/-- `sampleGrid9RedSwap` is distinct from `sampleGrid9`. -/
theorem sampleGrid9RedSwap_ne_sampleGrid9 :
    sampleGrid9RedSwap ≠ sampleGrid9 := by
  decide

/-- `redCells9` is an unavoidable set for `sampleGrid9`. -/
theorem isUnavoidableSet_sampleGrid9_redCells9 :
    IsUnavoidableSet sampleGrid9 (redCells9 : Set (Fin (3 ^ 2) × Fin (3 ^ 2))) := by
  refine isUnavoidableSet_iff.mpr ⟨sampleGrid9RedSwap,
    isSudokuMatrixFinSq_sampleGrid9RedSwap, sampleGrid9RedSwap_ne_sampleGrid9,
    fun p hp ↦ ?_⟩
  rw [Finset.mem_coe] at hp
  simp [hp]

/-- `redCells9` is a minimally unavoidable set for `sampleGrid9`. -/
theorem isMinimalUnavoidableSet_sampleGrid9_redCells9 :
    IsMinimalUnavoidableSet sampleGrid9 (redCells9 : Set (Fin (3 ^ 2) × Fin (3 ^ 2))) := by
  rw [isMinimalUnavoidableSet_iff_ssubset]
  refine ⟨isUnavoidableSet_sampleGrid9_redCells9, ?_⟩
  rintro V ⟨hsub, hnsub⟩ hV
  rcases isUnavoidableSet_iff.mp hV with ⟨G', hG', hG'ne, hagree⟩
  have hagreeU : ∀ p : Fin (3 ^ 2) × Fin (3 ^ 2), p ∉ redCells9 →
      G' p.1 p.2 = sampleGrid9 p.1 p.2 :=
    fun p hp ↦ hagree p fun hpV ↦ hp (Finset.mem_coe.mp (hsub hpV))
  have hr0 := two_cell_swap_of_agree (hG'.row_injective 0)
    (isSudokuMatrixFinSq_sampleGrid9.row_injective 0) (by decide : (3 : Fin (3 ^ 2)) ≠ 4)
    fun c hc3 hc4 ↦ hagreeU (0, c) (by simp [redCells9, hc3, hc4])
  have hr2 := two_cell_swap_of_agree (hG'.row_injective 2)
    (isSudokuMatrixFinSq_sampleGrid9.row_injective 2) (by decide : (3 : Fin (3 ^ 2)) ≠ 4)
    fun c hc3 hc4 ↦ hagreeU (2, c) (by simp [redCells9, hc3, hc4])
  have hr3 := two_cell_swap_of_agree (hG'.row_injective 3)
    (isSudokuMatrixFinSq_sampleGrid9.row_injective 3) (by decide : (3 : Fin (3 ^ 2)) ≠ 4)
    fun c hc3 hc4 ↦ hagreeU (3, c) (by simp [redCells9, hc3, hc4])
  have hr6 := two_cell_swap_of_agree (hG'.row_injective 6)
    (isSudokuMatrixFinSq_sampleGrid9.row_injective 6) (by decide : (3 : Fin (3 ^ 2)) ≠ 4)
    fun c hc3 hc4 ↦ hagreeU (6, c) (by simp [redCells9, hc3, hc4])
  have h03 : sampleGrid9 0 3 = 5 := rfl
  have h04 : sampleGrid9 0 4 = 3 := rfl
  have h23 : sampleGrid9 2 3 = 0 := rfl
  have h24 : sampleGrid9 2 4 = 7 := rfl
  have h33 : sampleGrid9 3 3 = 3 := rfl
  have h34 : sampleGrid9 3 4 = 0 := rfl
  have h63 : sampleGrid9 6 3 = 7 := rfl
  have h64 : sampleGrid9 6 4 = 5 := rfl
  rw [h03, h04] at hr0
  rw [h23, h24] at hr2
  rw [h33, h34] at hr3
  rw [h63, h64] at hr6
  rcases hr0 with ⟨h0_3, h0_4⟩ | ⟨h0_3, h0_4⟩ <;>
    rcases hr2 with ⟨h2_3, h2_4⟩ | ⟨h2_3, h2_4⟩ <;>
    rcases hr3 with ⟨h3_3, h3_4⟩ | ⟨h3_3, h3_4⟩ <;>
    rcases hr6 with ⟨h6_3, h6_4⟩ | ⟨h6_3, h6_4⟩
  · apply hG'ne
    refine Matrix.ext fun r c ↦ ?_
    by_cases hmem : (r, c) ∈ redCells9
    · simp only [redCells9, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · exact hagreeU (r, c) hmem
  · exact absurd (hG'.col_injective 3 (h0_3.trans h6_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h2_3.trans h3_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h2_3.trans h3_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h2_3.trans h6_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h0_3.trans h6_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h2_3.trans h6_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h0_3.trans h6_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h0_3.trans h3_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h0_3.trans h3_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h2_3.trans h3_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h2_3.trans h3_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h0_3.trans h3_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h0_3.trans h3_3.symm)) (by decide)
  · exact absurd (hG'.col_injective 3 (h2_3.trans h6_3.symm)) (by decide)
  · apply hnsub
    intro p hp
    have hp' : p ∈ redCells9 := Finset.mem_coe.mp hp
    simp only [redCells9, Finset.mem_insert, Finset.mem_singleton] at hp'
    by_contra hpV
    have heq := hagree p hpV
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [h0_3, h03] at heq; exact absurd heq (by decide)
    · rw [h0_4, h04] at heq; exact absurd heq (by decide)
    · rw [h2_3, h23] at heq; exact absurd heq (by decide)
    · rw [h2_4, h24] at heq; exact absurd heq (by decide)
    · rw [h3_3, h33] at heq; exact absurd heq (by decide)
    · rw [h3_4, h34] at heq; exact absurd heq (by decide)
    · rw [h6_3, h63] at heq; exact absurd heq (by decide)
    · rw [h6_4, h64] at heq; exact absurd heq (by decide)

/-! ### 3. $77$-Clue Non-Unique Puzzle vs. $78$-Clue Uniqueness Boundary -/

/-- The $77$-clue puzzle obtained by removing the $4$ cells of `greenCells9` from `sampleGrid9`. -/
@[expose] def puzzle77Clues : SudokuPuzzle 3 :=
  Matrix.of fun i j ↦ if (i, j) ∈ greenCells9 then none else some (sampleGrid9 i j)

theorem puzzle77Clues_def :
    puzzle77Clues =
      Matrix.of fun i j ↦ if (i, j) ∈ greenCells9 then none else some (sampleGrid9 i j) :=
  rfl

@[simp] theorem puzzle77Clues_apply (i j : Fin (3 ^ 2)) :
    puzzle77Clues i j = if (i, j) ∈ greenCells9 then none else some (sampleGrid9 i j) :=
  rfl

/-- `puzzle77Clues` has $77$ clues. -/
theorem clueCount_puzzle77Clues : clueCount puzzle77Clues = 77 := by
  decide

/-- Both `sampleGrid9` and `sampleGrid9GreenSwap` solve `puzzle77Clues`, so `puzzle77Clues` is not
a valid puzzle. -/
theorem not_isValidPuzzle_puzzle77Clues : ¬ IsValidPuzzle puzzle77Clues := by
  have hsol1 : IsSolutionOf sampleGrid9 puzzle77Clues := by
    refine isSolutionOf_iff.mpr ⟨isSudokuMatrixFinSq_sampleGrid9, fun i j c hc ↦ ?_⟩
    rw [puzzle77Clues_apply] at hc
    split_ifs at hc
    exact Option.some.inj hc
  have hsol2 : IsSolutionOf sampleGrid9GreenSwap puzzle77Clues := by
    refine isSolutionOf_iff.mpr ⟨isSudokuMatrixFinSq_sampleGrid9GreenSwap, fun i j c hc ↦ ?_⟩
    rw [puzzle77Clues_apply] at hc
    split_ifs at hc with hmem
    rw [sampleGrid9GreenSwap_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
    exact Option.some.inj hc
  rw [isValidPuzzle_iff]
  rintro ⟨G, _, huniq⟩
  have h1 : sampleGrid9 = G := huniq sampleGrid9 hsol1
  have h2 : sampleGrid9GreenSwap = G := huniq sampleGrid9GreenSwap hsol2
  exact sampleGrid9GreenSwap_ne_sampleGrid9 (h2.trans h1.symm)

/-- The $78$-clue puzzle obtained by removing $3$ of the $4$ cells of `greenCells9` from
`sampleGrid9` (retaining `(1, 7)` as a clue). -/
@[expose] def puzzle78Clues : SudokuPuzzle 3 :=
  Matrix.of fun i j ↦
    if (i, j) ∈ ({(0, 2), (0, 7), (1, 2)} : Finset (Fin (3 ^ 2) × Fin (3 ^ 2))) then
      none
    else some (sampleGrid9 i j)

theorem puzzle78Clues_def :
    puzzle78Clues =
      Matrix.of fun i j ↦
        if (i, j) ∈ ({(0, 2), (0, 7), (1, 2)} : Finset (Fin (3 ^ 2) × Fin (3 ^ 2))) then
          none
        else some (sampleGrid9 i j) :=
  rfl

@[simp] theorem puzzle78Clues_apply (i j : Fin (3 ^ 2)) :
    puzzle78Clues i j =
      if (i, j) ∈ ({(0, 2), (0, 7), (1, 2)} : Finset (Fin (3 ^ 2) × Fin (3 ^ 2))) then
        none
      else some (sampleGrid9 i j) :=
  rfl

/-- `puzzle78Clues` has $78$ clues. -/
theorem clueCount_puzzle78Clues : clueCount puzzle78Clues = 78 := by
  decide

/-- `sampleGrid9` is a Sudoku grid solution of `puzzle78Clues`. -/
theorem isSolutionOf_sampleGrid9_puzzle78Clues :
    IsSolutionOf sampleGrid9 puzzle78Clues := by
  refine isSolutionOf_iff.mpr ⟨isSudokuMatrixFinSq_sampleGrid9, fun i j c hc ↦ ?_⟩
  rw [puzzle78Clues_apply] at hc
  split_ifs at hc
  exact Option.some.inj hc

/-- Because `puzzle78Clues` has $78$ clues, `unique_solution_of_seventyEight_le_clueCount`
certifies that `sampleGrid9` is its unique solution. -/
theorem isValidPuzzleFor_puzzle78Clues :
    IsValidPuzzleFor sampleGrid9 puzzle78Clues :=
  unique_solution_of_seventyEight_le_clueCount isSudokuMatrixFinSq_sampleGrid9
    isSolutionOf_sampleGrid9_puzzle78Clues (by rw [clueCount_puzzle78Clues])

/-- `puzzle78Clues` is a valid puzzle. -/
theorem isValidPuzzle_puzzle78Clues : IsValidPuzzle puzzle78Clues :=
  isValidPuzzle_iff.mpr
    ⟨sampleGrid9, isValidPuzzleFor_puzzle78Clues.1, isValidPuzzleFor_puzzle78Clues.2⟩

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses on `sampleGrid9` -/

/-- Joint intended-domain non-vacuity witness for the MSCP binary bilevel formulation on
`sampleGrid9`: the clue mask `maskOfPuzzle samplePuzzle9` extends to a bilevel-feasible triple
`(y, x, 1)` with leader objective equal to `clueCount samplePuzzle9` ($17$). -/
theorem exists_isBilevelFeasibleMSCP_sampleGrid9 :
    ∃ y x, IsBilevelFeasibleMSCP sampleGrid9 y x 1 ∧
      (∑ i : Fin (3 ^ 2), ∑ j : Fin (3 ^ 2), y i j) = (clueCount samplePuzzle9 : ℝ) := by
  let y : Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) ℝ := maskOfPuzzle samplePuzzle9
  have hy : IsBinaryGridMask y := isBinaryGridMask_maskOfPuzzle samplePuzzle9
  have hval : IsValidPuzzleFor sampleGrid9 (puzzleOfGridMask sampleGrid9 y) := by
    rw [puzzleOfGridMask_maskOfPuzzle_of_isSolutionOf isSolutionOf_sampleGrid9_samplePuzzle9]
    exact isValidPuzzleFor_sampleGrid9_samplePuzzle9
  rcases (exists_one_mem_followerOptSetMSCP_iff_isValidPuzzleFor
    isSudokuMatrixFinSq_sampleGrid9 hy).mpr hval with ⟨x, hopt⟩
  refine ⟨y, x, isBilevelFeasibleMSCP_iff.mpr ⟨hy, rfl, hopt⟩, ?_⟩
  exact sum_maskOfPuzzle_eq_clueCount samplePuzzle9

/-- Joint non-vacuity witness for the canonical `MixedIntBilevelProgram` encoding
`mscpMixedIntBilevelProgram sampleGrid9` at `17` clues. -/
theorem mem_mixedIntInducibleRegion_mscpMixedIntBilevelProgram_sampleGrid9 :
    ∃ y x,
      (packMSCPUpper y, packMSCPLower x 1) ∈
        Optimization.Bilevel.mixedIntInducibleRegion (mscpMixedIntBilevelProgram sampleGrid9) ∧
      (∑ i : Fin (3 ^ 2), ∑ j : Fin (3 ^ 2), y i j) = (clueCount samplePuzzle9 : ℝ) := by
  rcases exists_isBilevelFeasibleMSCP_sampleGrid9 with ⟨y, x, hbil, hsum⟩
  exact ⟨y, x,
    (mem_mixedIntInducibleRegion_mscpMixedIntBilevelProgram_iff sampleGrid9 y x 1).mpr hbil,
    hsum⟩

/-- The minimum number of clues `mscpMinClues sampleGrid9` is at most $17$. -/
theorem mscpMinClues_sampleGrid9_le_seventeen :
    mscpMinClues sampleGrid9 ≤ 17 := by
  calc
    mscpMinClues sampleGrid9 ≤ clueCount samplePuzzle9 :=
      mscpMinClues_le_of_isValidPuzzleFor isValidPuzzleFor_sampleGrid9_samplePuzzle9
    _ = 17 := clueCount_samplePuzzle9

/-- The clue set of `samplePuzzle9` is a hitting set for all minimal unavoidable sets of
`sampleGrid9` (in particular hitting `greenCells9`, `cyanCells9`, and `redCells9`). -/
theorem isHittingSet_clueCells_samplePuzzle9 :
    Set.IsHittingSet {U | IsMinimalUnavoidableSet sampleGrid9 U}
      (clueCells samplePuzzle9 : Set (Fin (3 ^ 2) × Fin (3 ^ 2))) := by
  have hval : IsValidPuzzle samplePuzzle9 :=
    isValidPuzzle_iff.mpr
      ⟨sampleGrid9, isValidPuzzleFor_sampleGrid9_samplePuzzle9.1,
        isValidPuzzleFor_sampleGrid9_samplePuzzle9.2⟩
  exact (isValidPuzzle_iff_isHittingSet_minimalUnavoidableSets
    isSudokuMatrixFinSq_sampleGrid9 isSolutionOf_sampleGrid9_samplePuzzle9).mp hval

end Papers.arxiv_2305_01697
