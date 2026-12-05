module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mella, "A solution to the
   7-prince's tour problem", arXiv:2307.16868 (v1), https://arxiv.org/abs/2307.16868v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16868.TourDefs

/-!
# Small Chessboard Tours and Low-Order Classifications

Explicit closed knight and $k$-prince tours on $4 \times 4$, $6 \times 6$, and $8 \times 8$
square boards, verification that the $4 \times 4$, $6 \times 6$, and $8 \times 8$ prince tours
match Mella's visitation-order tables, the $4 \times 4$ closed knight's tour impossibility proof,
and the complete classification of closed and open $k$-prince tours on $8 \times 8$ and $2n \times
2n$ boards for $1 \le n \le 4$. Proved under standard Lean axioms.

## Main declarations

- **Tour witnesses & tables**: `knightTourEightList`, `fivePrinceTourEightList`,
  `mellaSevenPrinceTourEightList`, `mellaThreePrinceTourFourList`, `knightTourSixList`,
  `mellaFivePrinceTourSixList`, `TourMatchesTable`, and exact table-matching theorems.
- **$8 \times 8$ tours & classification**: `existsClosedTourSeq_knight_eight`,
  `isHamiltonian_knightGraph_eight`, `existsClosedTourSeq_onePrince_eight`,
  `existsClosedTourSeq_threePrince_eight`, `existsClosedTourSeq_fivePrince_eight`,
  `existsClosedTourSeq_sevenPrince_eight`, `existsOpenTourSeq_princeGraph_eight_iff`,
  `existsClosedTourSeq_princeGraph_eight_iff`, `isHamiltonian_princeGraph_eight_iff`.
- **Small boards ($2n \times 2n$, $1 \le n \le 4$)**: `not_existsClosedTourSeq_knightGraph_four`,
  `not_isHamiltonian_knightGraph_four`, `existsClosedTourSeq_princeGraph_small_two_mul`,
  `isHamiltonian_princeGraph_small_two_mul`.

## Source correspondence (`main.tex`, `arXiv:2307.16868v1`)

- `KN` (`main.tex:49-51`), `PN` and $8 \times 8$ $7$P table (`main.tex:65-80`),
  `\label{prop:all8}` (`main.tex:82-84`), $4 \times 4$ knight remark (`main.tex:91`), and
  `\label{prop:all2468}` with $4 \times 4$ and $6 \times 6$ tables (`main.tex:87-112`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_16868

open Combinatorics.Chessboard

/-! ### Explicit closed tour lists -/

section ExplicitLists

/-- Explicit closed knight's tour on `squareBoard 8` in 1-indexed `(row, col)` coordinates. -/
def knightTourEightList : List (ℤ × ℤ) :=
  [(1, 1), (3, 2), (1, 3), (2, 1), (4, 2), (6, 1), (8, 2), (7, 4), (8, 6), (7, 8), (5, 7), (3, 8),
   (1, 7), (2, 5), (3, 7), (1, 8), (2, 6), (1, 4), (2, 2), (4, 1), (5, 3), (7, 2), (5, 1), (6, 3),
   (7, 1), (8, 3), (6, 2), (8, 1), (7, 3), (8, 5), (7, 7), (5, 8), (6, 6), (8, 7), (6, 8), (4, 7),
   (2, 8), (1, 6), (2, 4), (1, 2), (3, 1), (4, 3), (5, 5), (3, 4), (1, 5), (3, 6), (4, 8), (2, 7),
   (4, 6), (6, 7), (8, 8), (7, 6), (8, 4), (6, 5), (4, 4), (5, 2), (6, 4), (4, 5), (3, 3), (5, 4),
   (7, 5), (5, 6), (3, 5), (2, 3)]

/-- Explicit closed $5$-prince tour on `squareBoard 8` in 1-indexed `(row, col)` coordinates. -/
def fivePrinceTourEightList : List (ℤ × ℤ) :=
  [(1, 1), (1, 6), (2, 2), (6, 1), (8, 4), (7, 8), (2, 8), (1, 4), (3, 1), (8, 1), (4, 2), (2, 5),
   (4, 8), (8, 7), (3, 7), (2, 3), (6, 4), (3, 6), (7, 5), (3, 4), (1, 7), (5, 8), (8, 6), (4, 7),
   (5, 3), (1, 2), (5, 1), (4, 5), (7, 3), (6, 7), (6, 2), (5, 6), (8, 8), (8, 3), (3, 3), (7, 2),
   (5, 5), (2, 7), (6, 6), (3, 8), (7, 7), (5, 4), (1, 3), (4, 1), (8, 2), (3, 2), (1, 5), (4, 3),
   (2, 6), (6, 5), (7, 1), (2, 1), (4, 4), (7, 6), (3, 5), (8, 5), (6, 8), (1, 8), (2, 4), (6, 3),
   (4, 6), (7, 4), (5, 7), (5, 2)]

/-- Mella's closed $7$-prince tour on `squareBoard 8` in 1-indexed `(row, col)` coordinates. -/
def mellaSevenPrinceTourEightList : List (ℤ × ℤ) :=
  [(1, 6), (7, 5), (3, 2), (8, 4), (3, 6), (5, 1), (2, 5), (6, 2), (8, 7), (3, 5), (7, 8), (4, 4),
   (1, 8), (7, 7), (3, 4), (8, 6), (6, 1), (4, 6), (7, 2), (8, 8), (4, 5), (8, 2), (5, 6), (7, 1),
   (2, 3), (5, 7), (1, 4), (6, 6), (4, 1), (2, 6), (5, 2), (6, 8), (8, 3), (2, 4), (6, 7), (1, 5),
   (6, 3), (4, 8), (7, 4), (3, 7), (1, 2), (6, 4), (2, 1), (5, 5), (8, 1), (2, 2), (6, 5), (1, 3),
   (3, 8), (5, 3), (2, 7), (1, 1), (5, 4), (1, 7), (4, 3), (2, 8), (7, 6), (4, 2), (8, 5), (3, 3),
   (5, 8), (7, 3), (4, 7), (3, 1)]

/-- Mella's closed $3$-prince tour on `squareBoard 4` in 1-indexed `(row, col)` coordinates. -/
def mellaThreePrinceTourFourList : List (ℤ × ℤ) :=
  [(4, 4), (3, 2), (1, 1), (2, 3), (3, 1), (1, 2), (2, 4), (4, 3),
   (1, 3), (3, 4), (4, 2), (2, 1), (3, 3), (1, 4), (2, 2), (4, 1)]

/-- Explicit closed knight's tour on `squareBoard 6` in 1-indexed `(row, col)` coordinates. -/
def knightTourSixList : List (ℤ × ℤ) :=
  [(1, 1), (2, 3), (1, 5), (3, 6), (5, 5), (6, 3), (5, 1), (4, 3), (3, 1), (1, 2), (2, 4), (1, 6),
   (3, 5), (5, 6), (6, 4), (5, 2), (4, 4), (6, 5), (4, 6), (2, 5), (1, 3), (2, 1), (3, 3), (1, 4),
   (2, 2), (4, 1), (6, 2), (5, 4), (6, 6), (4, 5), (2, 6), (3, 4), (4, 2), (6, 1), (5, 3), (3, 2)]

/-- Mella's closed $5$-prince tour on `squareBoard 6` in 1-indexed `(row, col)` coordinates. -/
def mellaFivePrinceTourSixList : List (ℤ × ℤ) :=
  [(3, 3), (5, 6), (5, 1), (4, 5), (1, 3), (6, 3), (3, 5), (5, 2), (1, 1), (3, 4), (6, 2), (1, 2),
   (5, 3), (3, 6), (3, 1), (5, 4), (2, 2), (1, 6), (4, 4), (2, 1), (2, 6), (3, 2), (6, 4), (1, 4),
   (4, 2), (2, 5), (6, 6), (4, 3), (1, 5), (6, 5), (2, 4), (4, 1), (4, 6), (2, 3), (5, 5), (6, 1)]

/-- Mella's $8 \times 8$ visitation-order table for the closed $7$-prince tour on
`squareBoard 8`. -/
def mellaSevenPrinceTableEight : List (List ℕ) :=
  [[52, 41, 48, 27, 36,  1, 54, 13],
   [43, 46, 25, 34,  7, 30, 51, 56],
   [64,  3, 60, 15, 10,  5, 40, 49],
   [29, 58, 55, 12, 21, 18, 63, 38],
   [ 6, 31, 50, 53, 44, 23, 26, 61],
   [17,  8, 37, 42, 47, 28, 35, 32],
   [24, 19, 62, 39,  2, 57, 14, 11],
   [45, 22, 33,  4, 59, 16,  9, 20]]

/-- Mella's $4 \times 4$ visitation-order table for the closed $3$-prince tour on
`squareBoard 4`. -/
def mellaThreePrinceTableFour : List (List ℕ) :=
  [[ 3,  6,  9, 14],
   [12, 15,  4,  7],
   [ 5,  2, 13, 10],
   [16, 11,  8,  1]]

/-- Mella's $6 \times 6$ visitation-order table for the closed $5$-prince tour on
`squareBoard 6`. -/
def mellaFivePrinceTableSix : List (List ℕ) :=
  [[ 9, 12,  5, 24, 29, 18],
   [20, 17, 34, 31, 26, 21],
   [15, 22,  1, 10,  7, 14],
   [32, 25, 28, 19,  4, 33],
   [ 3,  8, 13, 16, 35,  2],
   [36, 11,  6, 23, 30, 27]]

end ExplicitLists

/-! ### Table-consistency predicate and computational verification -/

section TableChecks

/-- A coordinate list `L` matches an `n × n` visitation-order array `table` if `table` has `n`
rows of length `n`, `L` has length `n * n`, and every `0`-indexed entry `L[i]` lies in
`squareBoard n` at table position recording `i + 1`. -/
def TourMatchesTable (n : ℕ) (L : List (ℤ × ℤ)) (table : List (List ℕ)) : Prop :=
  table.length = n ∧ (∀ row ∈ table, row.length = n) ∧ L.length = n * n ∧
    ∀ (i : ℕ) (hi : i < L.length),
      L[i] ∈ squareBoard n ∧
        (table[(L[i].1 - 1).toNat]?.bind fun row ↦ row[(L[i].2 - 1).toNat]?) = some (i + 1)

/-- Definitional unfolding of `TourMatchesTable`. -/
theorem tourMatchesTable_def (n : ℕ) (L : List (ℤ × ℤ)) (table : List (List ℕ)) :
    TourMatchesTable n L table =
      (table.length = n ∧ (∀ row ∈ table, row.length = n) ∧ L.length = n * n ∧
        ∀ (i : ℕ) (hi : i < L.length),
          L[i] ∈ squareBoard n ∧
            (table[(L[i].1 - 1).toNat]?.bind fun row ↦ row[(L[i].2 - 1).toNat]?) =
              some (i + 1)) := by
  rfl

/-- Logical equivalence unfolding `TourMatchesTable`. -/
theorem tourMatchesTable_iff {n : ℕ} {L : List (ℤ × ℤ)} {table : List (List ℕ)} :
    TourMatchesTable n L table ↔
      table.length = n ∧ (∀ row ∈ table, row.length = n) ∧ L.length = n * n ∧
        ∀ (i : ℕ) (hi : i < L.length),
          L[i] ∈ squareBoard n ∧
            (table[(L[i].1 - 1).toNat]?.bind fun row ↦ row[(L[i].2 - 1).toNat]?) =
              some (i + 1) := by
  rfl

private def checkTourTableSteps (n : ℕ) (table : List (List ℕ)) : ℕ → List (ℤ × ℤ) → Bool
  | _, [] => true
  | k, p :: rest =>
    decide (1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n) &&
      ((table[(p.1 - 1).toNat]?.bind fun row ↦ row[(p.2 - 1).toNat]?) == some (k + 1)) &&
      checkTourTableSteps n table (k + 1) rest

private def tourMatchesTableBool (n : ℕ) (L : List (ℤ × ℤ)) (table : List (List ℕ)) : Bool :=
  (table.length == n) && table.all (fun row ↦ row.length == n) && (L.length == n * n) &&
    checkTourTableSteps n table 0 L

private lemma checkTourTableSteps_eq_true (n : ℕ) (table : List (List ℕ)) :
    ∀ (k : ℕ) (L : List (ℤ × ℤ)),
      checkTourTableSteps n table k L = true ↔
        ∀ (i : ℕ) (hi : i < L.length),
          L[i] ∈ squareBoard n ∧
            (table[(L[i].1 - 1).toNat]?.bind fun row ↦ row[(L[i].2 - 1).toNat]?) =
              some (k + i + 1)
  | _, [] => by
    simp [checkTourTableSteps]
  | k, p :: rest => by
    rw [checkTourTableSteps]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, checkTourTableSteps_eq_true]
    rw [← mem_squareBoard_iff]
    constructor
    · rintro ⟨⟨hp, htab⟩, hrest⟩ i hi
      cases i with
      | zero => simpa using And.intro hp htab
      | succ j =>
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hrest j (Nat.succ_lt_succ_iff.mp hi)
    · intro h
      refine ⟨?_, fun j hj ↦ ?_⟩
      · simpa using h 0 (Nat.zero_lt_succ _)
      · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          h (j + 1) (Nat.succ_lt_succ_iff.mpr hj)

private lemma tourMatchesTable_of_bool {n : ℕ} {L : List (ℤ × ℤ)} {table : List (List ℕ)}
    (h : tourMatchesTableBool n L table = true) : TourMatchesTable n L table := by
  rw [tourMatchesTableBool] at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨htlen, hrows⟩, hlen⟩, hsteps⟩ := h
  refine tourMatchesTable_iff.mpr ⟨htlen, hrows, hlen, fun i hi ↦ ?_⟩
  simpa using (checkTourTableSteps_eq_true n table 0 L).mp hsteps i hi

/-- `knightTourEightList` passes the closed knight-tour list validator on `squareBoard 8`. -/
theorem isValid_knightTourEight : isValidClosedKnightList 8 knightTourEightList = true := by
  decide

/-- `fivePrinceTourEightList` passes the closed $5$-prince tour list validator on
`squareBoard 8`. -/
theorem isValid_fivePrinceTourEight :
    isValidClosedPrinceList 5 8 fivePrinceTourEightList = true := by
  decide

/-- `mellaSevenPrinceTourEightList` passes the closed $7$-prince tour list validator on
`squareBoard 8`. -/
theorem isValid_mellaSevenPrinceTourEight :
    isValidClosedPrinceList 7 8 mellaSevenPrinceTourEightList = true := by
  decide

/-- `mellaThreePrinceTourFourList` passes the closed $3$-prince tour list validator on
`squareBoard 4`. -/
theorem isValid_mellaThreePrinceTourFour :
    isValidClosedPrinceList 3 4 mellaThreePrinceTourFourList = true := by
  decide

/-- `knightTourSixList` passes the closed knight-tour list validator on `squareBoard 6`. -/
theorem isValid_knightTourSix : isValidClosedKnightList 6 knightTourSixList = true := by
  decide

/-- `mellaFivePrinceTourSixList` passes the closed $5$-prince tour list validator on
`squareBoard 6`. -/
theorem isValid_mellaFivePrinceTourSix :
    isValidClosedPrinceList 5 6 mellaFivePrinceTourSixList = true := by
  decide

/-- `mellaSevenPrinceTourEightList` matches Mella's $8 \times 8$ table entry by entry. -/
theorem mellaSevenPrinceTourEight_matches_table :
    TourMatchesTable 8 mellaSevenPrinceTourEightList mellaSevenPrinceTableEight :=
  tourMatchesTable_of_bool (by decide)

/-- `mellaThreePrinceTourFourList` matches Mella's $4 \times 4$ table entry by entry. -/
theorem mellaThreePrinceTourFour_matches_table :
    TourMatchesTable 4 mellaThreePrinceTourFourList mellaThreePrinceTableFour :=
  tourMatchesTable_of_bool (by decide)

/-- `mellaFivePrinceTourSixList` matches Mella's $6 \times 6$ table entry by entry. -/
theorem mellaFivePrinceTourSix_matches_table :
    TourMatchesTable 6 mellaFivePrinceTourSixList mellaFivePrinceTableSix :=
  tourMatchesTable_of_bool (by decide)

end TableChecks

/-! ### Tours on the $8 \times 8$ chessboard and classification -/

section EightByEight

/-- Existence of a closed knight's tour on `squareBoard 8`. -/
theorem existsClosedTourSeq_knight_eight :
    ExistsClosedTourSeq (knightGraph (squareBoard 8)) :=
  existsClosedTourSeq_knightGraph_of_list isValid_knightTourEight

/-- The standard knight graph on `squareBoard 8` is Hamiltonian. -/
theorem isHamiltonian_knightGraph_eight :
    (knightGraph (squareBoard 8)).IsHamiltonian :=
  (existsClosedTourSeq_iff_isHamiltonian (by rw [card_squareBoard]; norm_num)).mp
    existsClosedTourSeq_knight_eight

/-- Existence of a closed $1$-prince tour on `squareBoard 8`. -/
theorem existsClosedTourSeq_onePrince_eight :
    ExistsClosedTourSeq (princeGraph 1 (squareBoard 8)) :=
  existsClosedTourSeq_onePrince_two_mul (n := 4) (by decide)

/-- Existence of a closed $3$-prince tour on `squareBoard 8`, deduced from the closed knight's
tour via `knightGraph_le_princeGraph_three`. -/
theorem existsClosedTourSeq_threePrince_eight :
    ExistsClosedTourSeq (princeGraph 3 (squareBoard 8)) :=
  existsClosedTourSeq_knight_eight.mono (knightGraph_le_princeGraph_three (squareBoard 8))

/-- Existence of a closed $5$-prince tour on `squareBoard 8`. -/
theorem existsClosedTourSeq_fivePrince_eight :
    ExistsClosedTourSeq (princeGraph 5 (squareBoard 8)) :=
  existsClosedTourSeq_princeGraph_of_list isValid_fivePrinceTourEight

/-- Existence of a closed $7$-prince tour on `squareBoard 8`. -/
theorem existsClosedTourSeq_sevenPrince_eight :
    ExistsClosedTourSeq (princeGraph 7 (squareBoard 8)) :=
  existsClosedTourSeq_princeGraph_of_list isValid_mellaSevenPrinceTourEight

/-- An open $k$-prince tour exists on `squareBoard 8` if and only if `k` is odd and `k ≤ 7`. -/
theorem existsOpenTourSeq_princeGraph_eight_iff {k : ℕ} :
    ExistsOpenTourSeq (princeGraph k (squareBoard 8)) ↔ Odd k ∧ k ≤ 7 := by
  constructor
  · intro h
    have hodd : Odd k := by
      rcases Nat.even_or_odd k with hev | hod
      · exact False.elim (not_existsOpenTourSeq_princeGraph_squareBoard_of_even hev (by omega) h)
      · exact hod
    have hle : k ≤ 7 := by
      by_contra hgt
      exact not_existsOpenTourSeq_princeGraph_eight_of_gt_seven (by omega) h
    exact ⟨hodd, hle⟩
  · rintro ⟨hk, hle⟩
    rcases hk with ⟨m, rfl⟩
    have hm : 2 * m + 1 = 1 ∨ 2 * m + 1 = 3 ∨ 2 * m + 1 = 5 ∨ 2 * m + 1 = 7 := by omega
    rcases hm with h1 | h3 | h5 | h7
    · rw [h1]; exact existsOpenTourSeq_of_existsClosedTourSeq existsClosedTourSeq_onePrince_eight
    · rw [h3]
      exact existsOpenTourSeq_of_existsClosedTourSeq existsClosedTourSeq_threePrince_eight
    · rw [h5]; exact existsOpenTourSeq_of_existsClosedTourSeq existsClosedTourSeq_fivePrince_eight
    · rw [h7]
      exact existsOpenTourSeq_of_existsClosedTourSeq existsClosedTourSeq_sevenPrince_eight

/-- A closed $k$-prince tour exists on `squareBoard 8` if and only if `k` is odd and `k ≤ 7`. -/
theorem existsClosedTourSeq_princeGraph_eight_iff {k : ℕ} :
    ExistsClosedTourSeq (princeGraph k (squareBoard 8)) ↔ Odd k ∧ k ≤ 7 := by
  constructor
  · intro h
    exact existsOpenTourSeq_princeGraph_eight_iff.mp
      (existsOpenTourSeq_of_existsClosedTourSeq h)
  · rintro ⟨hk, hle⟩
    rcases hk with ⟨m, rfl⟩
    have hm : 2 * m + 1 = 1 ∨ 2 * m + 1 = 3 ∨ 2 * m + 1 = 5 ∨ 2 * m + 1 = 7 := by omega
    rcases hm with h1 | h3 | h5 | h7
    · rw [h1]; exact existsClosedTourSeq_onePrince_eight
    · rw [h3]; exact existsClosedTourSeq_threePrince_eight
    · rw [h5]; exact existsClosedTourSeq_fivePrince_eight
    · rw [h7]; exact existsClosedTourSeq_sevenPrince_eight

/-- `princeGraph k (squareBoard 8)` is Hamiltonian if and only if `k` is odd and `k ≤ 7`. -/
theorem isHamiltonian_princeGraph_eight_iff {k : ℕ} :
    (princeGraph k (squareBoard 8)).IsHamiltonian ↔ Odd k ∧ k ≤ 7 := by
  have hcard : 3 ≤ Fintype.card (squareBoard 8) := by rw [card_squareBoard]; norm_num
  exact (existsClosedTourSeq_iff_isHamiltonian hcard).symm.trans
    existsClosedTourSeq_princeGraph_eight_iff

end EightByEight

/-! ### Impossibility of a $4 \times 4$ closed knight's tour and $4 \times 4, 6 \times 6$ tours -/

section FourAndSix

private lemma knightAdj_four_corner_mem {u w : ℤ × ℤ} (hu : u = (1, 4) ∨ u = (4, 1))
    (hw : w ∈ squareBoard 4) (hadj : knightAdj u w) : w = (2, 2) ∨ w = (3, 3) := by
  rw [mem_squareBoard_iff] at hw
  rw [knightAdj_iff] at hadj
  rw [Prod.ext_iff, Prod.ext_iff]
  rcases hu with rfl | rfl
  · dsimp only at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (1 - w.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (4 - w.2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      omega
  · dsimp only at hadj
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (4 - w.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (1 - w.2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      omega

/-- There is no closed knight's tour on `squareBoard 4`: `(1, 4)` and `(4, 1)` each have only
neighbors `(2, 2)` and `(3, 3)`, forcing any closed tour to violate injectivity at step `4`. -/
theorem not_existsClosedTourSeq_knightGraph_four :
    ¬ ExistsClosedTourSeq (knightGraph (squareBoard 4)) := by
  intro h
  obtain ⟨c, hc⟩ := existsClosedTourSeq_iff.mp h
  have hcard : Fintype.card (squareBoard 4) = 16 := by rw [card_squareBoard]; norm_num
  let f : Fin 16 → squareBoard 4 := fun i ↦ c (Fin.cast hcard.symm i)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have := hc.isOpenTourSeq.injective hij
    exact Fin.ext (by simpa using Fin.val_eq_of_eq this)
  have hf_surj : Function.Surjective f := fun v ↦ by
    obtain ⟨j, hj⟩ := hc.isOpenTourSeq.surjective v
    exact ⟨Fin.cast hcard j, by simp [f, hj]⟩
  have hf_adj_succ : ∀ i : Fin 16, (knightGraph (squareBoard 4)).Adj (f i) (f (i + 1)) := by
    intro i
    by_cases hi : i.val + 1 < 16
    · have hcast : Fin.cast hcard.symm (i + 1) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hi])
      have hi_cast : Fin.cast hcard.symm i = ⟨i.val, by omega⟩ := rfl
      dsimp only [f]
      rw [hi_cast, hcast]
      exact hc.isOpenTourSeq.adj (by omega)
    · have hi15 : i.val = 15 := by omega
      have hcast1 : Fin.cast hcard.symm i =
          ⟨Fintype.card (squareBoard 4) - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
        Fin.ext (by simp [hcard, hi15])
      have hcast0 : Fin.cast hcard.symm (i + 1) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [Fin.val_add, hi15])
      dsimp only [f]
      rw [hcast1, hcast0]
      exact hc.adj_last_zero (by omega)
  have hf_adj_pred : ∀ i : Fin 16, (knightGraph (squareBoard 4)).Adj (f i) (f (i - 1)) := by
    intro i
    have h := (hf_adj_succ (i - 1)).symm
    simpa [sub_add_cancel] using h
  let a : squareBoard 4 := ⟨(1, 4), by rw [mem_squareBoard_iff]; omega⟩
  let b : squareBoard 4 := ⟨(4, 1), by rw [mem_squareBoard_iff]; omega⟩
  let x : squareBoard 4 := ⟨(2, 2), by rw [mem_squareBoard_iff]; omega⟩
  let y : squareBoard 4 := ⟨(3, 3), by rw [mem_squareBoard_iff]; omega⟩
  obtain ⟨ia, hia⟩ := hf_surj a
  obtain ⟨ib, hib⟩ := hf_surj b
  obtain ⟨ix, hix⟩ := hf_surj x
  obtain ⟨iy, hiy⟩ := hf_surj y
  have hiab : ia ≠ ib := by
    intro heq
    have hab : a = b := hia.symm.trans (heq ▸ hib)
    exact absurd (congrArg Subtype.val hab) (by decide)
  have hnbr : ∀ i : Fin 16, f i = a ∨ f i = b →
      ∀ j : Fin 16, (j = i - 1 ∨ j = i + 1) → j = ix ∨ j = iy := by
    intro i hi j hj
    have hadj : (knightGraph (squareBoard 4)).Adj (f i) (f j) := by
      rcases hj with rfl | rfl
      · exact hf_adj_pred i
      · exact hf_adj_succ i
    rw [knightGraph_adj] at hadj
    have hmem : (f i).1 = (1, 4) ∨ (f i).1 = (4, 1) := by
      rcases hi with h | h <;> [left; right] <;> simp [h, a, b]
    rcases knightAdj_four_corner_mem hmem (f j).2 hadj with hfj | hfj
    · left; exact hf_inj (Subtype.ext (by simpa [hix, x] using hfj))
    · right; exact hf_inj (Subtype.ext (by simpa [hiy, y] using hfj))
  have ha_nbr : (ia - 1 = ix ∨ ia - 1 = iy) ∧ (ia + 1 = ix ∨ ia + 1 = iy) :=
    ⟨hnbr ia (Or.inl hia) _ (Or.inl rfl), hnbr ia (Or.inl hia) _ (Or.inr rfl)⟩
  have hb_nbr : (ib - 1 = ix ∨ ib - 1 = iy) ∧ (ib + 1 = ix ∨ ib + 1 = iy) :=
    ⟨hnbr ib (Or.inr hib) _ (Or.inl rfl), hnbr ib (Or.inr hib) _ (Or.inr rfl)⟩
  have hia_ne : ia - 1 ≠ ia + 1 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_sub, Fin.val_add, Fin.coe_ofNat_eq_mod] at hval
    omega
  have hib_ne : ib - 1 ≠ ib + 1 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_sub, Fin.val_add, Fin.coe_ofNat_eq_mod] at hval
    omega
  have ha_mem : ∀ z : Fin 16, z = ix ∨ z = iy → z = ia - 1 ∨ z = ia + 1 := by
    intro z hz
    rcases ha_nbr with ⟨ha1 | ha1, ha2 | ha2⟩
    · exact absurd (ha1.trans ha2.symm) hia_ne
    · rcases hz with rfl | rfl <;> [exact Or.inl ha1.symm; exact Or.inr ha2.symm]
    · rcases hz with rfl | rfl <;> [exact Or.inr ha2.symm; exact Or.inl ha1.symm]
    · exact absurd (ha1.trans ha2.symm) hia_ne
  rcases ha_mem _ hb_nbr.1 with h1 | h1 <;> rcases ha_mem _ hb_nbr.2 with h2 | h2
  · exact hiab (by
      have hv1 := congrArg Fin.val h1
      simp only [Fin.val_sub, Fin.coe_ofNat_eq_mod] at hv1
      exact Fin.ext (by omega))
  · exact hiab (by
      have hv1 := congrArg Fin.val h1
      simp only [Fin.val_sub, Fin.coe_ofNat_eq_mod] at hv1
      exact Fin.ext (by omega))
  · have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    simp only [Fin.val_sub, Fin.val_add, Fin.coe_ofNat_eq_mod] at hv1 hv2
    omega
  · exact hib_ne (h1.trans h2.symm)

/-- The standard knight graph on `squareBoard 4` is not Hamiltonian. -/
theorem not_isHamiltonian_knightGraph_four :
    ¬ (knightGraph (squareBoard 4)).IsHamiltonian := by
  have hcard : 3 ≤ Fintype.card (squareBoard 4) := by rw [card_squareBoard]; norm_num
  rw [← existsClosedTourSeq_iff_isHamiltonian hcard]
  exact not_existsClosedTourSeq_knightGraph_four

/-- Existence of a closed $3$-prince tour on `squareBoard 4`. -/
theorem existsClosedTourSeq_threePrince_four :
    ExistsClosedTourSeq (princeGraph 3 (squareBoard 4)) :=
  existsClosedTourSeq_princeGraph_of_list isValid_mellaThreePrinceTourFour

/-- Existence of a closed knight's tour on `squareBoard 6`. -/
theorem existsClosedTourSeq_knight_six :
    ExistsClosedTourSeq (knightGraph (squareBoard 6)) :=
  existsClosedTourSeq_knightGraph_of_list isValid_knightTourSix

/-- Existence of a closed $3$-prince tour on `squareBoard 6`, deduced from the closed knight's
tour via `knightGraph_le_princeGraph_three`. -/
theorem existsClosedTourSeq_threePrince_six :
    ExistsClosedTourSeq (princeGraph 3 (squareBoard 6)) :=
  existsClosedTourSeq_knight_six.mono (knightGraph_le_princeGraph_three (squareBoard 6))

/-- Existence of a closed $5$-prince tour on `squareBoard 6`. -/
theorem existsClosedTourSeq_fivePrince_six :
    ExistsClosedTourSeq (princeGraph 5 (squareBoard 6)) :=
  existsClosedTourSeq_princeGraph_of_list isValid_mellaFivePrinceTourSix

/-- For `1 ≤ n ≤ 4` and every odd `k ≤ 2 * n - 1`, there exists a closed `k`-prince tour on
`squareBoard (2 * n)`. -/
theorem existsClosedTourSeq_princeGraph_small_two_mul {n k : ℕ} (hn : n ∈ Set.Icc 1 4)
    (hk : Odd k) (hkle : k ≤ 2 * n - 1) :
    ExistsClosedTourSeq (princeGraph k (squareBoard (2 * n))) := by
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by
    rw [Set.mem_Icc] at hn; omega
  rcases hn_cases with rfl | rfl | rfl | rfl
  · have hk1 : k = 1 := by rcases hk with ⟨m, rfl⟩; omega
    subst hk1; exact existsClosedTourSeq_onePrince_two_mul (n := 1) (by omega)
  · rcases hk with ⟨m, rfl⟩
    have hk_cases : 2 * m + 1 = 1 ∨ 2 * m + 1 = 3 := by omega
    rcases hk_cases with hk1 | hk3
    · rw [hk1]; exact existsClosedTourSeq_onePrince_two_mul (n := 2) (by omega)
    · rw [hk3]; exact existsClosedTourSeq_threePrince_four
  · rcases hk with ⟨m, rfl⟩
    have hk_cases : 2 * m + 1 = 1 ∨ 2 * m + 1 = 3 ∨ 2 * m + 1 = 5 := by omega
    rcases hk_cases with hk1 | hk3 | hk5
    · rw [hk1]; exact existsClosedTourSeq_onePrince_two_mul (n := 3) (by omega)
    · rw [hk3]; exact existsClosedTourSeq_threePrince_six
    · rw [hk5]; exact existsClosedTourSeq_fivePrince_six
  · exact existsClosedTourSeq_princeGraph_eight_iff.mpr ⟨hk, by omega⟩

/-- For `1 ≤ n ≤ 4` and every odd `k ≤ 2 * n - 1`, `princeGraph k (squareBoard (2 * n))` is
Hamiltonian. -/
theorem isHamiltonian_princeGraph_small_two_mul {n k : ℕ} (hn : n ∈ Set.Icc 1 4)
    (hk : Odd k) (hkle : k ≤ 2 * n - 1) :
    (princeGraph k (squareBoard (2 * n))).IsHamiltonian := by
  rw [Set.mem_Icc] at hn
  have hcard : 3 ≤ Fintype.card (squareBoard (2 * n)) := by
    rw [card_squareBoard, sq]; nlinarith
  exact (existsClosedTourSeq_iff_isHamiltonian hcard).mp
    (existsClosedTourSeq_princeGraph_small_two_mul hn hk hkle)

end FourAndSix

end Papers.arxiv_2307_16868
