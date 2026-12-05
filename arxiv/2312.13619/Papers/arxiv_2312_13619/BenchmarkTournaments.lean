module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Hamilton, Nicholas Tawn (Nick Tawn),
   and David Firth, "The many routes to the ubiquitous Bradley-Terry model", arXiv:2312.13619v2
   (2025-08-07 revision), https://arxiv.org/abs/2312.13619. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13619.Basic
public import Papers.arxiv_2312_13619.QuasiSymmetryEstimators

/-!
# Benchmark Tournament Examples for Bradley–Terry, PageRank, Scroogefactor, and Wei–Kendall

This module formalizes the Section 7 benchmark tournament examples (Tables 1, 2(a), 2(b), 3,
4(a), and 4(b), together with the Wei–Kendall iterates and dominant Perron–Frobenius limit) of
Ian Hamilton, Nicholas Tawn, and David Firth, *The many routes to the ubiquitous Bradley-Terry
model* (`arXiv:2312.13619v2`, 2025-08-07), under standard Lean axioms.

## Main declarations

- **Five-team round-robin tournament (`table1Competition`)**:
  - Structural properties: `isCompetitionMatrix_table1Competition`,
    `matchMatrix_table1Competition`, `rowWins_table1Competition`,
    `colLosses_table1Competition`, `isPrimitive_table1Competition`,
    `isIrreducible_table1Competition`, `not_isQuasiSymmetric_table1Competition`.
  - Undamped PageRank (`table1PageRank = ![1, 2 / 3, 4 / 9, 1 / 3, 1]`):
    `pageRankColMatrix_table1Competition_mulVec`, `table1PageRank_unique`,
    `table1PageRank_pos`, `table1PageRank_order` (`A = E > B > C > D`).
  - Scroogefactor and Fair Bets (`table1Scroogefactor = ![3, 2, 2 / 3, 1 / 3, 1]`):
    `scroogeMatrix_table1Competition_mulVec`, `isFairBetsRating_table1Competition`,
    `table1Scroogefactor_unique`, `table1Scroogefactor_eq_smul_div_colLosses`,
    `table1Scroogefactor_order` (`A > B > E > C > D`).
  - Exact Bradley–Terry MLE (`existsUnique_table1_bt_retrodictive`,
    `existsUnique_table1_bt_params`): unique positive Bradley–Terry rating vector with `π 4 = 1`
    satisfying `retrodictiveCriterion table1Competition (btProb π)`, given by
    `π = ![c ^ 2, c ^ 2, c, 1, 1]` where `c ^ 3 - c ^ 2 - 3 * c - 5 = 0`, with `2.75 < c < 2.76`
    (rounding to `2.75`), `7.56 < c ^ 2 < 7.58` (rounding to `7.57`), and tie/ranking order
    `A = B > C > D = E`.
  - Wei–Kendall iterates and dominant limit (`weiKendallIter_table1Competition_one` through
    `weiKendallIter_table1Competition_seven`, `weiKendallIter_table1Competition_rank_D`,
    `weiKendallIter_table1Competition_rank_C`, `table1WeiKendallLimit`,
    `tendsto_table1WeiKendallLimit`, `table1WeiKendallLimit_bounds`,
    `table1WeiKendallLimit_order`).
- **Three-team tournaments (`table2aCompetition`, `table2bCompetition`, `table2BTStrength`)**:
  - Structural properties, quasi-symmetry, expected Bradley–Terry decomposition, retrodictive
    criterion, and common Scroogefactor / Fair Bets vector `![4, 2, 1]` (`F > G > H`).
  - Undamped PageRank (`table2aPageRank = ![16 / 11, 15 / 11, 1]` with `F > G > H`, and
    `table2bPageRank = ![23 / 33, 20 / 33, 1]` with ranking reversal `H > F > G`, uniqueness
    `table2bPageRank_unique`, and numerical discrepancy witness `table2bPageRank_zero_ne`).

## Source correspondence

Corresponds to `Bradley-Terry.tex` (`arXiv:2312.13619v2`,
2025-08-07):
- Table 1 (`\label{tbl: tournament}`): `table1Competition`,
  `rowWins_table1Competition`, `colLosses_table1Competition`, `isPrimitive_table1Competition`.
- Table 2(a) & 2(b) (`\label{tbl: tournament 2}`): `table2aCompetition`,
  `table2bCompetition`, `table2BTStrength`, `btProb_table2BTStrength`,
  `table2aCompetition_eq_expectedBTMatrix`, `table2bCompetition_eq_expectedBTMatrix`.
- Table 3 (`\label{tbl: tournament ratings}`):
  `not_isQuasiSymmetric_table1Competition`, `table1PageRank`, `table1Scroogefactor`,
  `existsUnique_table1_bt_retrodictive`, `existsUnique_table1_bt_params`.
- Table 4(a) & 4(b) (`\label{tbl: tournament 2 rating}`):
  `isQuasiSymmetric_table2aCompetition`, `isQuasiSymmetric_table2bCompetition`,
  `scroogeMatrix_table2aCompetition_mulVec`, `scroogeMatrix_table2bCompetition_mulVec`,
  `table2aPageRank`, `table2bPageRank`, `table2aPageRank_order`, `table2bPageRank_order`.
- Wei–Kendall iterates and dominant limit (§7.3):
  `weiKendallIter_table1Competition_one`..`seven`, `table1WeiKendallLimit`,
  `tendsto_table1WeiKendallLimit`, `table1WeiKendallLimit_bounds`.

## Formalization notes

1. In Table 4(b) (`\label{tbl: tournament 2 rating}`), the caption
   states that PageRank is undamped with team `H` standardized to `1`, and reports `0.98(2)`,
   `0.86(3)`, `1(1)` (close to the leading eigenvector of `C_b D_a⁻¹ ≈ (0.9813, 0.8533, 1)`,
   which rounds to `0.98, 0.85, 1`, when the column-loss diagonal `D_a` from Table 2(a) is reused
   in place of `D_b`). The exact undamped PageRank fixed point of `C_b D_b⁻¹` with `α_H = 1` is
   `(23/33, 20/33, 1) ≈ (0.70, 0.61, 1)` (`table2bPageRank_unique`, `table2bPageRank_zero_ne`),
   which exhibits the same qualitative ranking reversal `H > F > G` (`table2bPageRank_order`).
2. In §7.3, team `E` strictly outranks `D` across all iterates
   `k = 2, …, 7` and strictly outranks `C` at `k = 2, 3, 6, 7` (as well as in the dominant
   Perron–Frobenius limit), while transiently satisfying `C > E > D` (`9 > 7 > 6`) at `k = 4`
   and `E = C > D` (`13 = 13 > 7`) at `k = 5`.
-/

public section

namespace Papers.arxiv_2312_13619

open scoped Matrix Topology
open Filter

/-! ### Five-team round-robin benchmark tournament -/

section FiveTeamTournament

/-- Five-team round-robin competition matrix on `Fin 5` (`A, B, C, D, E`) in which `A` beats
`B, C, D`; `B` beats `C, D, E`; `C` beats `D, E`; `D` beats `E`; and `E` beats `A`. -/
noncomputable def table1Competition : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, 1, 1, 1, 0],
      ![0, 0, 1, 1, 1],
      ![0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 0]]

/-- Definitional unfolding of `table1Competition`. -/
theorem table1Competition_def :
    table1Competition =
      Matrix.of
        ![![0, 1, 1, 1, 0],
          ![0, 0, 1, 1, 1],
          ![0, 0, 0, 1, 1],
          ![0, 0, 0, 0, 1],
          ![1, 0, 0, 0, 0]] := by
  rfl

@[simp, grind =]
theorem table1Competition_apply (i j : Fin 5) :
    table1Competition i j =
      (![![0, 1, 1, 1, 0],
         ![0, 0, 1, 1, 1],
         ![0, 0, 0, 1, 1],
         ![0, 0, 0, 0, 1],
         ![1, 0, 0, 0, 0]] : Fin 5 → Fin 5 → ℝ) i j := by
  rfl

/-- `table1Competition` is a valid competition matrix (nonnegative with zero diagonal). -/
theorem isCompetitionMatrix_table1Competition :
    IsCompetitionMatrix table1Competition := by
  rw [isCompetitionMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num

/-- Every distinct pair of teams in `table1Competition` plays exactly one game. -/
theorem matchMatrix_table1Competition (i j : Fin 5) :
    matchMatrix table1Competition i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [matchMatrix_apply]

/-- Row win totals of `table1Competition` equal `![3, 3, 2, 1, 1]`. -/
theorem rowWins_table1Competition :
    rowWins table1Competition = ![3, 3, 2, 1, 1] := by
  ext i
  fin_cases i <;> norm_num [rowWins_def, Fin.sum_univ_five]

/-- Column loss totals of `table1Competition` equal `![1, 1, 2, 3, 3]`. -/
theorem colLosses_table1Competition :
    colLosses table1Competition = ![1, 1, 2, 3, 3] := by
  ext i
  fin_cases i <;> norm_num [colLosses_def, Fin.sum_univ_five]

private lemma table1Competition_cube :
    table1Competition ^ 3 =
      Matrix.of
        ![![3, 0, 0, 1, 3],
          ![2, 1, 1, 1, 1],
          ![1, 1, 1, 1, 0],
          ![0, 1, 1, 1, 0],
          ![0, 0, 1, 2, 3]] := by
  have hsq :
      table1Competition ^ 2 =
        Matrix.of
          ![![0, 0, 1, 2, 3],
            ![1, 0, 0, 1, 2],
            ![1, 0, 0, 0, 1],
            ![1, 0, 0, 0, 0],
            ![0, 1, 1, 1, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_five]
  have hcube : table1Competition ^ 3 = table1Competition ^ 2 * table1Competition :=
    pow_succ table1Competition 2
  rw [hcube, hsq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_five]

/-- `table1Competition` is primitive: every entry of `table1Competition ^ 6` is strictly
positive. -/
theorem isPrimitive_table1Competition : table1Competition.IsPrimitive := by
  refine ⟨isCompetitionMatrix_table1Competition.nonneg, 6, by omega, fun i j ↦ ?_⟩
  have h6 : table1Competition ^ 6 = table1Competition ^ 3 * table1Competition ^ 3 := by
    rw [← pow_add]
  rw [h6, table1Competition_cube]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_five]

/-- `table1Competition` is irreducible. -/
theorem isIrreducible_table1Competition : table1Competition.IsIrreducible :=
  isPrimitive_table1Competition.isIrreducible

/-- `table1Competition` is not quasi-symmetric (`C 0 1 = 1` whereas `C 1 0 = 0`). -/
theorem not_isQuasiSymmetric_table1Competition :
    ¬ IsQuasiSymmetric table1Competition := by
  rw [isQuasiSymmetric_iff]
  rintro ⟨a, S, ha, hS, hC⟩
  have h01 : table1Competition 0 1 = a 0 * S 0 1 := by
    rw [hC, Matrix.diagonal_mul]
  have h10 : table1Competition 1 0 = a 1 * S 1 0 := by
    rw [hC, Matrix.diagonal_mul]
  have hsym : S 0 1 = S 1 0 := by
    have h := congrFun (congrFun hS 1) 0
    simpa [Matrix.transpose_apply] using h
  have hc01 : table1Competition 0 1 = 1 := by norm_num
  have hc10 : table1Competition 1 0 = 0 := by norm_num
  have ha1 : 0 < a 1 := ha 1
  rw [hc10] at h10
  have hs10 : S 1 0 = 0 := (mul_eq_zero.mp h10.symm).resolve_left ha1.ne'
  rw [hc01, hsym, hs10, mul_zero] at h01
  norm_num at h01

/-! #### Undamped PageRank and Scroogefactor on the five-team tournament -/

/-- Exact undamped PageRank rating vector for `table1Competition` standardized with team `4`
equal to `1`. -/
noncomputable def table1PageRank : Fin 5 → ℝ :=
  ![1, 2 / 3, 4 / 9, 1 / 3, 1]

/-- Definitional unfolding of `table1PageRank`. -/
theorem table1PageRank_def :
    table1PageRank = ![1, 2 / 3, 4 / 9, 1 / 3, 1] := by
  rfl

@[simp, grind =]
theorem table1PageRank_apply (i : Fin 5) :
    table1PageRank i = (![1, 2 / 3, 4 / 9, 1 / 3, 1] : Fin 5 → ℝ) i := by
  rfl

/-- Strict positivity of `table1PageRank`. -/
theorem table1PageRank_pos (i : Fin 5) : 0 < table1PageRank i := by
  fin_cases i <;> norm_num

/-- `table1PageRank` is an eigenvalue-`1` fixed point of `pageRankColMatrix table1Competition`. -/
theorem pageRankColMatrix_table1Competition_mulVec :
    pageRankColMatrix table1Competition *ᵥ table1PageRank = table1PageRank := by
  ext i
  fin_cases i <;>
    norm_num [pageRankColMatrix_apply, colLosses_table1Competition, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]

/-- Ranking order of `table1PageRank`: teams `0` and `4` tie for first, strictly ahead of
`1 > 2 > 3`. -/
theorem table1PageRank_order :
    table1PageRank 0 = table1PageRank 4 ∧
      table1PageRank 4 > table1PageRank 1 ∧
      table1PageRank 1 > table1PageRank 2 ∧
      table1PageRank 2 > table1PageRank 3 := by
  norm_num

/-- Exact Scroogefactor (and Fair Bets) rating vector for `table1Competition` standardized with
team `4` equal to `1`. -/
noncomputable def table1Scroogefactor : Fin 5 → ℝ :=
  ![3, 2, 2 / 3, 1 / 3, 1]

/-- Definitional unfolding of `table1Scroogefactor`. -/
theorem table1Scroogefactor_def :
    table1Scroogefactor = ![3, 2, 2 / 3, 1 / 3, 1] := by
  rfl

@[simp, grind =]
theorem table1Scroogefactor_apply (i : Fin 5) :
    table1Scroogefactor i = (![3, 2, 2 / 3, 1 / 3, 1] : Fin 5 → ℝ) i := by
  rfl

/-- Strict positivity of `table1Scroogefactor`. -/
theorem table1Scroogefactor_pos (i : Fin 5) : 0 < table1Scroogefactor i := by
  fin_cases i <;> norm_num

/-- `table1Scroogefactor` is a fixed point of `scroogeMatrix table1Competition`. -/
theorem scroogeMatrix_table1Competition_mulVec :
    scroogeMatrix table1Competition *ᵥ table1Scroogefactor = table1Scroogefactor := by
  ext i
  fin_cases i <;>
    norm_num [scroogeMatrix_apply, colLosses_table1Competition, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five]

/-- `table1Scroogefactor` satisfies the Fair Bets balance equations on `table1Competition`. -/
theorem isFairBetsRating_table1Competition :
    IsFairBetsRating table1Competition table1Scroogefactor := by
  have hd : ∀ i, 0 < colLosses table1Competition i :=
    colLosses_pos_of_isIrreducible isIrreducible_table1Competition
  exact (isFairBetsRating_iff_scroogeMatrix_mulVec hd table1Scroogefactor).mpr
    scroogeMatrix_table1Competition_mulVec

/-- `table1Scroogefactor` equals `3` times `table1PageRank` divided entrywise by column losses. -/
theorem table1Scroogefactor_eq_smul_div_colLosses :
    table1Scroogefactor =
      (3 : ℝ) • (fun i ↦ table1PageRank i / colLosses table1Competition i) := by
  ext i
  fin_cases i <;> norm_num [colLosses_table1Competition]

/-- Strict ranking order of `table1Scroogefactor`: `0 > 1 > 4 > 2 > 3` (`3 > 2 > 1 > 2/3 > 1/3`). -/
theorem table1Scroogefactor_order :
    table1Scroogefactor 0 > table1Scroogefactor 1 ∧
      table1Scroogefactor 1 > table1Scroogefactor 4 ∧
      table1Scroogefactor 4 > table1Scroogefactor 2 ∧
      table1Scroogefactor 2 > table1Scroogefactor 3 := by
  norm_num

/-- `table1Scroogefactor` is the unique nonnegative Scroogefactor fixed point of
`table1Competition` standardized with entry `4` equal to `1`. -/
theorem table1Scroogefactor_unique {π : Fin 5 → ℝ} (hπ : ∀ i, 0 ≤ π i) (hπ4 : π 4 = 1)
    (hfix : scroogeMatrix table1Competition *ᵥ π = π) :
    π = table1Scroogefactor := by
  have hSIrr := isIrreducible_scroogeMatrix isIrreducible_table1Competition
  have h1 : scroogeMatrix table1Competition *ᵥ table1Scroogefactor =
      (1 : ℝ) • table1Scroogefactor := by
    rw [one_smul]
    exact scroogeMatrix_table1Competition_mulVec
  have h2 : scroogeMatrix table1Competition *ᵥ π = (1 : ℝ) • π := by
    rw [one_smul]
    exact hfix
  have hne : π ≠ 0 := fun h0 ↦ by
    have h4 := congrFun h0 4
    simp [hπ4] at h4
  obtain ⟨c, _, rfl⟩ := hSIrr.exists_pos_eq_smul_of_mulVec_eq_smul
    table1Scroogefactor_pos h1 hπ hne h2
  have hc : c = 1 := by
    simpa [Pi.smul_apply, smul_eq_mul] using hπ4
  rw [hc, one_smul]

/-- `table1PageRank` is the unique nonnegative undamped PageRank fixed point of
`table1Competition` standardized with entry `4` equal to `1`. -/
theorem table1PageRank_unique {α : Fin 5 → ℝ} (hα : ∀ i, 0 ≤ α i) (hα4 : α 4 = 1)
    (hfix : pageRankColMatrix table1Competition *ᵥ α = α) :
    α = table1PageRank := by
  have hd : ∀ i, 0 < colLosses table1Competition i :=
    colLosses_pos_of_isIrreducible isIrreducible_table1Competition
  have hsc : scroogeMatrix table1Competition *ᵥ
      (fun i ↦ 3 * (α i / colLosses table1Competition i)) =
      fun i ↦ 3 * (α i / colLosses table1Competition i) := by
    have h0 := (scrooge_pageRank_equiv hd α).mp hfix
    have hsmul := congrArg ((3 : ℝ) • ·) h0
    rwa [← Matrix.mulVec_smul] at hsmul
  have h4 : 3 * (α 4 / colLosses table1Competition 4) = 1 := by
    norm_num [hα4, colLosses_table1Competition]
  have hnn : ∀ i, 0 ≤ 3 * (α i / colLosses table1Competition i) := fun i ↦
    mul_nonneg (by norm_num) (div_nonneg (hα i) (hd i).le)
  have heq := table1Scroogefactor_unique hnn h4 hsc
  ext i
  have hi := congrFun heq i
  have hrel := congrFun table1Scroogefactor_eq_smul_div_colLosses i
  dsimp only [Pi.smul_apply, smul_eq_mul] at hi hrel
  have hdiv : α i / colLosses table1Competition i =
      table1PageRank i / colLosses table1Competition i := by linarith
  exact (div_left_inj₀ (hd i).ne').mp hdiv

/-! #### Exact Bradley–Terry maximum likelihood estimate on the five-team tournament -/

private lemma exists_table1_cubic_root :
    ∃ c₀ : ℝ, 2751 / 1000 < c₀ ∧ c₀ < 2752 / 1000 ∧
      c₀ ^ 3 - c₀ ^ 2 - 3 * c₀ - 5 = 0 ∧
      ∀ c : ℝ, 0 < c → c ^ 3 - c ^ 2 - 3 * c - 5 = 0 → c = c₀ := by
  let f : ℝ → ℝ := fun c ↦ c ^ 3 - c ^ 2 - 3 * c - 5
  have hf_cont : Continuous f := by fun_prop
  have hlo : f (2751 / 1000) < 0 := by norm_num [f]
  have hhi : 0 < f (2752 / 1000) := by norm_num [f]
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := intermediate_value_Icc
    (by norm_num : (2751 / 1000 : ℝ) ≤ 2752 / 1000) hf_cont.continuousOn ⟨hlo.le, hhi.le⟩
  have hc₀_lo : 2751 / 1000 < c₀ :=
    lt_of_le_of_ne hc₀_mem.1 fun hEq ↦ by rw [hEq] at hlo; linarith
  have hc₀_hi : c₀ < 2752 / 1000 :=
    lt_of_le_of_ne hc₀_mem.2 fun hEq ↦ by rw [← hEq] at hhi; linarith
  dsimp only [f] at hc₀_eq
  refine ⟨c₀, hc₀_lo, hc₀_hi, hc₀_eq, fun c hc_pos hc_eq ↦ ?_⟩
  have hc_gt_two : 2 < c := by
    by_contra hle
    push Not at hle
    by_cases hc1 : c ≤ 1
    · have h1 : c ^ 2 * (1 - c) ≥ 0 := mul_nonneg (sq_nonneg c) (by linarith)
      linarith
    · push Not at hc1
      have h2 : (2 - c) * (c ^ 2 + c - 1) ≥ 0 :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
  have hc₀_gt_two : 2 < c₀ := by linarith
  have hdiff : (c - c₀) * (c ^ 2 + c * c₀ + c₀ ^ 2 - c - c₀ - 3) = 0 := by
    calc (c - c₀) * (c ^ 2 + c * c₀ + c₀ ^ 2 - c - c₀ - 3)
        = (c ^ 3 - c ^ 2 - 3 * c - 5) - (c₀ ^ 3 - c₀ ^ 2 - 3 * c₀ - 5) := by ring
      _ = 0 := by rw [hc_eq, hc₀_eq, sub_self]
  have hquad_pos : 0 < c ^ 2 + c * c₀ + c₀ ^ 2 - c - c₀ - 3 := by nlinarith
  rcases mul_eq_zero.mp hdiff with h | h <;> linarith

private lemma retrodictive_table1_iff_cubic {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    retrodictiveCriterion table1Competition (btProb ![a, a, c, 1, 1]) ↔
      a = c ^ 2 ∧ c ^ 3 - c ^ 2 - 3 * c - 5 = 0 := by
  rw [retrodictiveCriterion_iff]
  have hc0 : c ≠ 0 := hc.ne'
  have hac : c + a ≠ 0 := by positivity
  have hc1 : c + 1 ≠ 0 := by positivity
  constructor
  · intro hret
    have h2 := hret 2
    have h0 := hret 0
    simp only [rowWins_table1Competition, matchMatrix_table1Competition, btProb_def,
      Fin.sum_univ_five] at h0 h2
    norm_num at h0 h2
    have ha_eq : a = c ^ 2 := by
      have hid2 : c / (c + a) + c / (c + a) + c / (c + 1) + c / (c + 1) - 2 =
          2 * (c ^ 2 - a) / ((c + a) * (c + 1)) := by
        field_simp
        ring
      have hzero : 2 * (c ^ 2 - a) / ((c + a) * (c + 1)) = 0 := by linarith
      have hnum : 2 * (c ^ 2 - a) = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right (mul_ne_zero hac hc1)
      linarith
    refine ⟨ha_eq, ?_⟩
    subst ha_eq
    have hc21 : c ^ 2 + 1 ≠ 0 := by positivity
    have hcc2 : c ^ 2 + c ≠ 0 := by positivity
    have h2c2 : c ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hid0 : c ^ 2 / (c ^ 2 + c ^ 2) + c ^ 2 / (c ^ 2 + c) +
        c ^ 2 / (c ^ 2 + 1) + c ^ 2 / (c ^ 2 + 1) - 3 =
        c * (c ^ 3 - c ^ 2 - 3 * c - 5) / (2 * (c ^ 2 + c) * (c ^ 2 + 1)) := by
      field_simp
      ring
    have hzero : c * (c ^ 3 - c ^ 2 - 3 * c - 5) / (2 * (c ^ 2 + c) * (c ^ 2 + 1)) = 0 := by
      linarith
    have hden : 2 * (c ^ 2 + c) * (c ^ 2 + 1) ≠ 0 := by positivity
    have hnum : c * (c ^ 3 - c ^ 2 - 3 * c - 5) = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right hden
    exact (mul_eq_zero.mp hnum).resolve_left hc0
  · rintro ⟨rfl, hcubic⟩
    have hc21 : c ^ 2 + 1 ≠ 0 := by positivity
    have h1c2 : 1 + c ^ 2 ≠ 0 := by positivity
    have hcc2 : c ^ 2 + c ≠ 0 := by positivity
    have hc2c : c + c ^ 2 ≠ 0 := by positivity
    have h2c2 : c ^ 2 + c ^ 2 ≠ 0 := by positivity
    have h1c : 1 + c ≠ 0 := by positivity
    have hid0 : c ^ 2 / (c ^ 2 + c ^ 2) + c ^ 2 / (c ^ 2 + c) +
        c ^ 2 / (c ^ 2 + 1) + c ^ 2 / (c ^ 2 + 1) - 3 =
        c * (c ^ 3 - c ^ 2 - 3 * c - 5) / (2 * (c ^ 2 + c) * (c ^ 2 + 1)) := by
      field_simp
      ring
    have hid3 : (1 + c ^ 2)⁻¹ + (1 + c ^ 2)⁻¹ + (1 + c)⁻¹ + 1 / 2 - 1 =
        -(c ^ 3 - c ^ 2 - 3 * c - 5) / (2 * (1 + c ^ 2) * (1 + c)) := by
      field_simp
      ring
    rw [hcubic, mul_zero, zero_div] at hid0
    rw [hcubic, neg_zero, zero_div] at hid3
    intro i
    rw [rowWins_table1Competition]
    fin_cases i <;>
      simp only [matchMatrix_table1Competition, btProb_def, Fin.sum_univ_five] <;>
      norm_num
    · linarith
    · linarith
    · field_simp
      ring
    · linarith
    · linarith

/-- Existence, uniqueness, algebraic relation `a = c ^ 2`, and numerical bounds (`7.56 < a < 7.58`
and `2.75 < c < 2.76`, matching rounded `(7.57, 7.57, 2.75, 1.00, 1)`) for the symmetric
Bradley–Terry parameters `(a, c)` solving `retrodictiveCriterion` on `table1Competition`. -/
theorem existsUnique_table1_bt_params :
    ∃! p : ℝ × ℝ,
      (0 < p.1 ∧ 0 < p.2 ∧
        retrodictiveCriterion table1Competition (btProb ![p.1, p.1, p.2, 1, 1])) ∧
      ∃ c : ℝ,
        p = (c ^ 2, c) ∧
        c ^ 3 - c ^ 2 - 3 * c - 5 = 0 ∧
        2751 / 1000 < c ∧ c < 2752 / 1000 ∧
        7568 / 1000 < p.1 ∧ p.1 < 7574 / 1000 ∧
        1 < p.2 ∧ p.2 < p.1 := by
  obtain ⟨c₀, hc₀_lo, hc₀_hi, hc₀_eq, hc₀_uniq⟩ := exists_table1_cubic_root
  have hc₀_pos : 0 < c₀ := by linarith
  have ha₀_pos : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀_pos
  have ha₀_lo : 7568 / 1000 < c₀ ^ 2 := by nlinarith
  have ha₀_hi : c₀ ^ 2 < 7574 / 1000 := by nlinarith
  have hret₀ : retrodictiveCriterion table1Competition (btProb ![c₀ ^ 2, c₀ ^ 2, c₀, 1, 1]) :=
    (retrodictive_table1_iff_cubic ha₀_pos hc₀_pos).mpr ⟨rfl, hc₀_eq⟩
  refine ⟨(c₀ ^ 2, c₀),
    ⟨⟨ha₀_pos, hc₀_pos, hret₀⟩, c₀, rfl, hc₀_eq, hc₀_lo, hc₀_hi, ha₀_lo, ha₀_hi,
      by linarith, by nlinarith⟩, ?_⟩
  rintro ⟨a, c⟩ ⟨⟨ha, hc, hret⟩, _⟩
  dsimp only at ha hc hret
  obtain ⟨ha_eq, hcub⟩ := (retrodictive_table1_iff_cubic ha hc).mp hret
  have hceq : c = c₀ := hc₀_uniq c hc hcub
  rw [ha_eq, hceq]

/-- Full uniqueness and ordering of the Bradley–Terry MLE on `table1Competition` over all
strictly positive rating vectors `π : Fin 5 → ℝ` standardized with `π 4 = 1`: the unique solution
satisfies `π 0 = π 1 > π 2 > π 3 = π 4 = 1` with `7.56 < π 0 < 7.58` and `2.75 < π 2 < 2.76`
(and in particular does not align with `table1Scroogefactor`). -/
theorem existsUnique_table1_bt_retrodictive :
    (∃! π : Fin 5 → ℝ,
      (∀ i, 0 < π i) ∧ π 4 = 1 ∧ retrodictiveCriterion table1Competition (btProb π)) ∧
    ∀ π : Fin 5 → ℝ,
      (∀ i, 0 < π i) → π 4 = 1 → retrodictiveCriterion table1Competition (btProb π) →
        π 0 = π 1 ∧ π 1 > π 2 ∧ π 2 > π 3 ∧ π 3 = π 4 ∧
        756 / 100 < π 0 ∧ π 0 < 758 / 100 ∧
        275 / 100 < π 2 ∧ π 2 < 276 / 100 ∧
        π ≠ table1Scroogefactor := by
  obtain ⟨c₀, hc₀_lo, hc₀_hi, hc₀_eq, hc₀_uniq⟩ := exists_table1_cubic_root
  have hc₀_pos : 0 < c₀ := by linarith
  have ha₀_pos : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀_pos
  have ha₀_lo : 7568 / 1000 < c₀ ^ 2 := by nlinarith
  have ha₀_hi : c₀ ^ 2 < 7574 / 1000 := by nlinarith
  let π₀ : Fin 5 → ℝ := ![c₀ ^ 2, c₀ ^ 2, c₀, 1, 1]
  have hπ₀_pos : ∀ i, 0 < π₀ i := fun i ↦ by fin_cases i <;> simp [π₀, ha₀_pos, hc₀_pos]
  have hret₀ : retrodictiveCriterion table1Competition (btProb π₀) :=
    (retrodictive_table1_iff_cubic ha₀_pos hc₀_pos).mpr ⟨rfl, hc₀_eq⟩
  have hsym_of_ret : ∀ {π : Fin 5 → ℝ}, (∀ i, 0 < π i) → π 4 = 1 →
      retrodictiveCriterion table1Competition (btProb π) →
      π = ![π 0, π 0, π 2, 1, 1] := by
    intro π hπ hπ4 hret
    rw [retrodictiveCriterion_iff] at hret
    have hfull : ∀ i : Fin 5, ∑ j : Fin 5, btProb π i j = rowWins table1Competition i + 2⁻¹ := by
      intro i
      rw [hret i,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ btProb π i j) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ
          (fun j ↦ matchMatrix table1Competition i j * btProb π i j) (Finset.mem_univ i)]
      have hdiag : matchMatrix table1Competition i i = 0 := by
        rw [matchMatrix_table1Competition]
        simp
      have hrest : ∑ j ∈ Finset.univ.erase i,
          matchMatrix table1Competition i j * btProb π i j =
          ∑ j ∈ Finset.univ.erase i, btProb π i j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [matchMatrix_table1Competition]
        simp [hij]
      rw [hdiag, zero_mul, zero_add, hrest, btProb_self (hπ i).ne', add_comm]
    have hinj : ∀ i k : Fin 5, rowWins table1Competition i = rowWins table1Competition k →
        π i = π k := by
      intro i k hwin
      have hsum_eq : ∑ j : Fin 5, btProb π i j = ∑ j : Fin 5, btProb π k j := by
        rw [hfull i, hfull k, hwin]
      have hmono : ∀ {x y : ℝ}, 0 < x → 0 < y → x < y →
          ∑ j : Fin 5, x / (x + π j) < ∑ j : Fin 5, y / (y + π j) := by
        intro x y hx hy hxy
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ ?_
        have hπj := hπ j
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rcases lt_trichotomy (π i) (π k) with hlt | heq | hgt
      · exfalso
        have := hmono (hπ i) (hπ k) hlt
        simp only [← btProb_def] at this
        linarith
      · exact heq
      · exfalso
        have := hmono (hπ k) (hπ i) hgt
        simp only [← btProb_def] at this
        linarith
    have h01 : π 0 = π 1 := hinj 0 1 (by norm_num [rowWins_table1Competition])
    have h34 : π 3 = π 4 := hinj 3 4 (by norm_num [rowWins_table1Competition])
    ext i
    fin_cases i <;> simp [h01, h34, hπ4]
  have huniq : ∀ π : Fin 5 → ℝ, (∀ i, 0 < π i) → π 4 = 1 →
      retrodictiveCriterion table1Competition (btProb π) → π = π₀ := by
    intro π hπ hπ4 hret
    have hform := hsym_of_ret hπ hπ4 hret
    rw [hform] at hret
    obtain ⟨ha_sq, hcub⟩ := (retrodictive_table1_iff_cubic (hπ 0) (hπ 2)).mp hret
    have hc2_eq : π 2 = c₀ := hc₀_uniq (π 2) (hπ 2) hcub
    rw [hform, ha_sq, hc2_eq]
  refine ⟨⟨π₀, ⟨hπ₀_pos, rfl, hret₀⟩, fun π ⟨hπ, hπ4, hret⟩ ↦ huniq π hπ hπ4 hret⟩,
    fun π hπ hπ4 hret ↦ ?_⟩
  rw [huniq π hπ hπ4 hret]
  have h0 : π₀ 0 = c₀ ^ 2 := rfl
  have h1 : π₀ 1 = c₀ ^ 2 := rfl
  have h2 : π₀ 2 = c₀ := rfl
  have h3 : π₀ 3 = 1 := rfl
  have h4 : π₀ 4 = 1 := rfl
  rw [h0, h1, h2, h3, h4]
  refine ⟨rfl, by nlinarith, by linarith, rfl, by linarith, by linarith, by linarith,
    by linarith, fun hsc ↦ ?_⟩
  have hs0 := congrFun hsc 0
  have hs1 := congrFun hsc 1
  norm_num [π₀] at hs0 hs1
  linarith

/-! #### Wei–Kendall iterates and dominant Perron–Frobenius limit -/

/-- First Wei–Kendall iterate `weiKendallIter table1Competition 1 = ![3, 3, 2, 1, 1]`. -/
theorem weiKendallIter_table1Competition_one :
    weiKendallIter table1Competition 1 = ![3, 3, 2, 1, 1] := by
  rw [weiKendallIter_one, rowWins_table1Competition]

/-- Second Wei–Kendall iterate `weiKendallIter table1Competition 2 = ![6, 4, 2, 1, 3]`. -/
theorem weiKendallIter_table1Competition_two :
    weiKendallIter table1Competition 2 = ![6, 4, 2, 1, 3] := by
  rw [weiKendallIter_succ, weiKendallIter_table1Competition_one]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Third Wei–Kendall iterate `weiKendallIter table1Competition 3 = ![7, 6, 4, 3, 6]`. -/
theorem weiKendallIter_table1Competition_three :
    weiKendallIter table1Competition 3 = ![7, 6, 4, 3, 6] := by
  rw [weiKendallIter_succ, weiKendallIter_table1Competition_two]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Fourth Wei–Kendall iterate `weiKendallIter table1Competition 4 = ![13, 13, 9, 6, 7]`. -/
theorem weiKendallIter_table1Competition_four :
    weiKendallIter table1Competition 4 = ![13, 13, 9, 6, 7] := by
  rw [weiKendallIter_succ, weiKendallIter_table1Competition_three]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Fifth Wei–Kendall iterate `weiKendallIter table1Competition 5 = ![28, 22, 13, 7, 13]`. -/
theorem weiKendallIter_table1Competition_five :
    weiKendallIter table1Competition 5 = ![28, 22, 13, 7, 13] := by
  rw [weiKendallIter_succ, weiKendallIter_table1Competition_four]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Sixth Wei–Kendall iterate `weiKendallIter table1Competition 6 = ![42, 33, 20, 13, 28]`. -/
theorem weiKendallIter_table1Competition_six :
    weiKendallIter table1Competition 6 = ![42, 33, 20, 13, 28] := by
  rw [weiKendallIter_succ, weiKendallIter_table1Competition_five]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Seventh Wei–Kendall iterate `weiKendallIter table1Competition 7 = ![66, 61, 41, 28, 42]`. -/
theorem weiKendallIter_table1Competition_seven :
    weiKendallIter table1Competition 7 = ![66, 61, 41, 28, 42] := by
  rw [weiKendallIter_succ, weiKendallIter_table1Competition_six]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_five]

/-- Across every Wei–Kendall step `2 ≤ k ≤ 7`, team `4` (`E`) strictly outranks team `3` (`D`). -/
theorem weiKendallIter_table1Competition_rank_D {k : ℕ} (hk2 : 2 ≤ k) (hk7 : k ≤ 7) :
    weiKendallIter table1Competition k 4 > weiKendallIter table1Competition k 3 := by
  interval_cases k
  · rw [weiKendallIter_table1Competition_two]; norm_num
  · rw [weiKendallIter_table1Competition_three]; norm_num
  · rw [weiKendallIter_table1Competition_four]; norm_num
  · rw [weiKendallIter_table1Competition_five]; norm_num
  · rw [weiKendallIter_table1Competition_six]; norm_num
  · rw [weiKendallIter_table1Competition_seven]; norm_num

/-- Comparison between team `4` (`E`) and team `2` (`C`) across Wei–Kendall steps `2 ≤ k ≤ 7`:
`E` strictly outranks `C` at steps `2, 3, 6, 7` (with transient `C > E` at `k = 4` and tie
`E = C = 13` at `k = 5`). -/
theorem weiKendallIter_table1Competition_rank_C :
    (∀ k ∈ ({2, 3, 6, 7} : Finset ℕ),
      weiKendallIter table1Competition k 4 > weiKendallIter table1Competition k 2) ∧
    weiKendallIter table1Competition 5 4 = weiKendallIter table1Competition 5 2 ∧
    weiKendallIter table1Competition 4 2 > weiKendallIter table1Competition 4 4 := by
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · fin_cases hk
    · rw [weiKendallIter_table1Competition_two]; norm_num
    · rw [weiKendallIter_table1Competition_three]; norm_num
    · rw [weiKendallIter_table1Competition_six]; norm_num
    · rw [weiKendallIter_table1Competition_seven]; norm_num
  · rw [weiKendallIter_table1Competition_five]; norm_num
  · rw [weiKendallIter_table1Competition_four]; norm_num

/-- Normalized dominant Perron–Frobenius Wei–Kendall limit vector
`lim_{k → ∞} (C / ρ) ^ k *ᵥ 1` for `table1Competition`. -/
noncomputable def table1WeiKendallLimit : Fin 5 → ℝ :=
  isIrreducible_table1Competition.perronProjection *ᵥ (fun _ ↦ 1)

/-- Definitional unfolding of `table1WeiKendallLimit`. -/
theorem table1WeiKendallLimit_def :
    table1WeiKendallLimit =
      isIrreducible_table1Competition.perronProjection *ᵥ (fun _ ↦ 1) := by
  rfl

/-- Convergence of the normalized Wei–Kendall iterates to `table1WeiKendallLimit`. -/
theorem tendsto_table1WeiKendallLimit :
    Tendsto
      (fun k ↦ (Matrix.perronRoot table1Competition)⁻¹ ^ k • weiKendallIter table1Competition k)
      atTop (𝓝 table1WeiKendallLimit) :=
  tendsto_weiKendall_of_isPrimitive isPrimitive_table1Competition

private lemma perron_eigenstructure_table1Competition :
    let ρ := Matrix.perronRoot table1Competition
    171939 / 100000 < ρ ∧ ρ < 171940 / 100000 ∧
      ρ ^ 5 = 3 * ρ ^ 2 + 3 * ρ + 1 ∧
      table1WeiKendallLimit =
        (ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5)) •
          ![ρ ^ 4, (1 + ρ) ^ 2, ρ * (1 + ρ), ρ ^ 2, ρ ^ 3] := by
  let g : ℝ → ℝ := fun x ↦ x ^ 5 - 3 * x ^ 2 - 3 * x - 1
  have hg_cont : Continuous g := by fun_prop
  have hlo : g (171939 / 100000) < 0 := by norm_num [g]
  have hhi : 0 < g (171940 / 100000) := by norm_num [g]
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc
    (by norm_num : (171939 / 100000 : ℝ) ≤ 171940 / 100000) hg_cont.continuousOn ⟨hlo.le, hhi.le⟩
  have hr_lo : 171939 / 100000 < r :=
    lt_of_le_of_ne hr_mem.1 fun hEq ↦ by rw [hEq] at hlo; linarith
  have hr_hi : r < 171940 / 100000 :=
    lt_of_le_of_ne hr_mem.2 fun hEq ↦ by rw [← hEq] at hhi; linarith
  have hr_pos : 0 < r := by linarith
  have hr5 : r ^ 5 = 3 * r ^ 2 + 3 * r + 1 := by dsimp [g] at hr_eq; linarith
  let v : Fin 5 → ℝ := ![r ^ 4, (1 + r) ^ 2, r * (1 + r), r ^ 2, r ^ 3]
  let w : Fin 5 → ℝ := ![r ^ 3, r ^ 2, r * (1 + r), (1 + r) ^ 2, r ^ 4]
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> dsimp [v] <;> positivity
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> dsimp [w] <;> positivity
  have hCv : table1Competition *ᵥ v = r • v := by
    ext i
    fin_cases i <;> simp only [v, table1Competition_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul] <;> norm_num
    · linarith [hr5]
    · ring
    · ring
    · ring
    · ring
  have hCw : table1Competitionᵀ *ᵥ w = r • w := by
    ext i
    fin_cases i <;> simp only [w, Matrix.transpose_apply, table1Competition_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul] <;> norm_num
    · ring
    · ring
    · ring
    · ring
    · linarith [hr5]
  have hroot : Matrix.perronRoot table1Competition = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec isIrreducible_table1Competition
      hr_pos.le hv_pos hCv
  have hwv : w ⬝ᵥ v = r ^ 2 * (9 * r ^ 2 + 12 * r + 5) := by
    simp only [w, v, dotProduct, Fin.sum_univ_five]
    norm_num
    have hring :
        r ^ 3 * r ^ 4 + r ^ 2 * (1 + r) ^ 2 +
          r * (1 + r) * (r * (1 + r)) + (1 + r) ^ 2 * r ^ 2 + r ^ 4 * r ^ 3 =
          r ^ 2 * (2 * r ^ 5 + 3 * (1 + r) ^ 2) := by ring
    rw [hring, hr5]
    ring
  have hwv_pos : 0 < w ⬝ᵥ v := by rw [hwv]; positivity
  let w' : Fin 5 → ℝ := (w ⬝ᵥ v)⁻¹ • w
  have hw'_pos : ∀ i, 0 < w' i := fun i ↦ mul_pos (inv_pos.mpr hwv_pos) (hw_pos i)
  have hCw' : table1Competitionᵀ *ᵥ w' = r • w' := by
    dsimp only [w']
    rw [Matrix.mulVec_smul, hCw, smul_comm]
  have hw'v : w' ⬝ᵥ v = 1 := by
    dsimp only [w']
    rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hwv_pos.ne']
  have hproj : isIrreducible_table1Competition.perronProjection = Matrix.vecMulVec v w' :=
    (isIrreducible_table1Competition.vecMulVec_eq_perronProjection
      hv_pos hw'_pos hCv hCw' hw'v).symm
  have hw1 : ∑ j : Fin 5, w j = r ^ 3 * (r ^ 2 + r + 1) := by
    simp only [w, Fin.sum_univ_five]
    norm_num
    have hring :
        r ^ 3 + r ^ 2 + r * (1 + r) + (1 + r) ^ 2 + r ^ 4 =
          r ^ 4 + r ^ 3 + (3 * r ^ 2 + 3 * r + 1) := by ring
    rw [hring, ← hr5]
    ring
  intro ρ
  have hρ : ρ = r := hroot
  rw [hρ]
  refine ⟨hr_lo, hr_hi, hr5, ?_⟩
  rw [table1WeiKendallLimit_def, hproj]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_one, w', Pi.smul_apply,
    smul_eq_mul, ← Finset.mul_sum]
  have hwv_sum : ∑ j : Fin 5, w j * v j = r ^ 2 * (9 * r ^ 2 + 12 * r + 5) := hwv
  rw [hw1, hwv_sum]
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hden : 9 * r ^ 2 + 12 * r + 5 ≠ 0 := by positivity
  field_simp
  ring

/-- Every entry of `table1WeiKendallLimit` rounds to `![1.63, 1.38, 0.87, 0.55, 0.95]` within
`0.005` (two decimal places). -/
theorem table1WeiKendallLimit_bounds (i : Fin 5) :
    |table1WeiKendallLimit i - (![163 / 100, 138 / 100, 87 / 100, 55 / 100, 95 / 100] i)| <
      5 / 1000 := by
  obtain ⟨hlo, hhi, _, hlim⟩ := perron_eigenstructure_table1Competition
  set ρ := Matrix.perronRoot table1Competition
  let a : ℝ := 171939 / 100000
  let b : ℝ := 171940 / 100000
  have ha : a < ρ := hlo
  have hb : ρ < b := hhi
  have ha0 : 0 < a := by norm_num [a]
  have hρ0 : 0 < ρ := lt_trans ha0 ha
  have hN_lo : a * (a ^ 2 + a + 1) < ρ * (ρ ^ 2 + ρ + 1) := by
    have hpos : 0 < (ρ - a) * (ρ ^ 2 + ρ * a + a ^ 2 + ρ + a + 1) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  have hN_hi : ρ * (ρ ^ 2 + ρ + 1) < b * (b ^ 2 + b + 1) := by
    have hpos : 0 < (b - ρ) * (b ^ 2 + b * ρ + ρ ^ 2 + b + ρ + 1) :=
      mul_pos (by linarith) (by nlinarith)
    linarith
  have hD_pos : 0 < 9 * ρ ^ 2 + 12 * ρ + 5 := by positivity
  have hDa_pos : 0 < 9 * a ^ 2 + 12 * a + 5 := by norm_num [a]
  have hDb_pos : 0 < 9 * b ^ 2 + 12 * b + 5 := by norm_num [b]
  have hD_lo : 9 * a ^ 2 + 12 * a + 5 < 9 * ρ ^ 2 + 12 * ρ + 5 := by nlinarith
  have hD_hi : 9 * ρ ^ 2 + 12 * ρ + 5 < 9 * b ^ 2 + 12 * b + 5 := by nlinarith
  have hs_lo : a * (a ^ 2 + a + 1) / (9 * b ^ 2 + 12 * b + 5) <
      ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5) := by
    rw [div_lt_div_iff₀ hDb_pos hD_pos]
    exact mul_lt_mul'' hN_lo hD_hi (by positivity) (by positivity)
  have hs_hi : ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5) <
      b * (b ^ 2 + b + 1) / (9 * a ^ 2 + 12 * a + 5) := by
    rw [div_lt_div_iff₀ hD_pos hDa_pos]
    exact mul_lt_mul'' hN_hi hD_lo (by positivity) (by positivity)
  have hs_pos : 0 < ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5) := by positivity
  rw [hlim]
  fin_cases i
  · change |ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5) * ρ ^ 4 - 163 / 100| < 5 / 1000
    rw [abs_sub_lt_iff]
    have hv1 : a ^ 4 < ρ ^ 4 := pow_lt_pow_left₀ ha ha0.le (by omega)
    have hv2 : ρ ^ 4 < b ^ 4 := pow_lt_pow_left₀ hb hρ0.le (by omega)
    have h1 := mul_lt_mul'' hs_lo hv1 (by positivity) (by positivity)
    have h2 := mul_lt_mul'' hs_hi hv2 hs_pos.le (by positivity)
    have hn1 : 163 / 100 - 5 / 1000 <
        a * (a ^ 2 + a + 1) / (9 * b ^ 2 + 12 * b + 5) * a ^ 4 := by norm_num [a, b]
    have hn2 : b * (b ^ 2 + b + 1) / (9 * a ^ 2 + 12 * a + 5) * b ^ 4 <
        163 / 100 + 5 / 1000 := by norm_num [a, b]
    constructor <;> linarith
  · change |ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5) * (1 + ρ) ^ 2 - 138 / 100| <
        5 / 1000
    rw [abs_sub_lt_iff]
    have hv1 : (1 + a) ^ 2 < (1 + ρ) ^ 2 := by nlinarith
    have hv2 : (1 + ρ) ^ 2 < (1 + b) ^ 2 := by nlinarith
    have h1 := mul_lt_mul'' hs_lo hv1 (by positivity) (by positivity)
    have h2 := mul_lt_mul'' hs_hi hv2 hs_pos.le (by positivity)
    have hn1 : 138 / 100 - 5 / 1000 <
        a * (a ^ 2 + a + 1) / (9 * b ^ 2 + 12 * b + 5) * (1 + a) ^ 2 := by norm_num [a, b]
    have hn2 : b * (b ^ 2 + b + 1) / (9 * a ^ 2 + 12 * a + 5) * (1 + b) ^ 2 <
        138 / 100 + 5 / 1000 := by norm_num [a, b]
    constructor <;> linarith
  · change |ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5) * (ρ * (1 + ρ)) - 87 / 100| <
        5 / 1000
    rw [abs_sub_lt_iff]
    have hv1 : a * (1 + a) < ρ * (1 + ρ) := by nlinarith
    have hv2 : ρ * (1 + ρ) < b * (1 + b) := by nlinarith
    have h1 := mul_lt_mul'' hs_lo hv1 (by positivity) (by positivity)
    have h2 := mul_lt_mul'' hs_hi hv2 hs_pos.le (by positivity)
    have hn1 : 87 / 100 - 5 / 1000 <
        a * (a ^ 2 + a + 1) / (9 * b ^ 2 + 12 * b + 5) * (a * (1 + a)) := by norm_num [a, b]
    have hn2 : b * (b ^ 2 + b + 1) / (9 * a ^ 2 + 12 * a + 5) * (b * (1 + b)) <
        87 / 100 + 5 / 1000 := by norm_num [a, b]
    constructor <;> linarith
  · change |ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5) * ρ ^ 2 - 55 / 100| < 5 / 1000
    rw [abs_sub_lt_iff]
    have hv1 : a ^ 2 < ρ ^ 2 := by nlinarith
    have hv2 : ρ ^ 2 < b ^ 2 := by nlinarith
    have h1 := mul_lt_mul'' hs_lo hv1 (by positivity) (by positivity)
    have h2 := mul_lt_mul'' hs_hi hv2 hs_pos.le (by positivity)
    have hn1 : 55 / 100 - 5 / 1000 <
        a * (a ^ 2 + a + 1) / (9 * b ^ 2 + 12 * b + 5) * a ^ 2 := by norm_num [a, b]
    have hn2 : b * (b ^ 2 + b + 1) / (9 * a ^ 2 + 12 * a + 5) * b ^ 2 <
        55 / 100 + 5 / 1000 := by norm_num [a, b]
    constructor <;> linarith
  · change |ρ * (ρ ^ 2 + ρ + 1) / (9 * ρ ^ 2 + 12 * ρ + 5) * ρ ^ 3 - 95 / 100| < 5 / 1000
    rw [abs_sub_lt_iff]
    have hv1 : a ^ 3 < ρ ^ 3 := pow_lt_pow_left₀ ha ha0.le (by omega)
    have hv2 : ρ ^ 3 < b ^ 3 := pow_lt_pow_left₀ hb hρ0.le (by omega)
    have h1 := mul_lt_mul'' hs_lo hv1 (by positivity) (by positivity)
    have h2 := mul_lt_mul'' hs_hi hv2 hs_pos.le (by positivity)
    have hn1 : 95 / 100 - 5 / 1000 <
        a * (a ^ 2 + a + 1) / (9 * b ^ 2 + 12 * b + 5) * a ^ 3 := by norm_num [a, b]
    have hn2 : b * (b ^ 2 + b + 1) / (9 * a ^ 2 + 12 * a + 5) * b ^ 3 <
        95 / 100 + 5 / 1000 := by norm_num [a, b]
    constructor <;> linarith

/-- Strict ranking order of `table1WeiKendallLimit`: `0 > 1 > 4 > 2 > 3` (`A > B > E > C > D`),
so team `4` (`E`) strictly outranks both `2` (`C`) and `3` (`D`) in the Perron–Frobenius limit. -/
theorem table1WeiKendallLimit_order :
    table1WeiKendallLimit 0 > table1WeiKendallLimit 1 ∧
      table1WeiKendallLimit 1 > table1WeiKendallLimit 4 ∧
      table1WeiKendallLimit 4 > table1WeiKendallLimit 2 ∧
      table1WeiKendallLimit 2 > table1WeiKendallLimit 3 := by
  have h0 := abs_lt.mp (table1WeiKendallLimit_bounds 0)
  have h1 := abs_lt.mp (table1WeiKendallLimit_bounds 1)
  have h2 := abs_lt.mp (table1WeiKendallLimit_bounds 2)
  have h3 := abs_lt.mp (table1WeiKendallLimit_bounds 3)
  have h4 := abs_lt.mp (table1WeiKendallLimit_bounds 4)
  norm_num at h0 h1 h2 h3 h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end FiveTeamTournament

/-! ### Three-team quasi-symmetric benchmark tournaments -/

section ThreeTeamTournaments

/-- Balanced-schedule three-team competition matrix on `Fin 3` (`F, G, H`) in which every pair
plays `15` matches. -/
noncomputable def table2aCompetition : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 10, 12], ![5, 0, 10], ![3, 5, 0]]

/-- Definitional unfolding of `table2aCompetition`. -/
theorem table2aCompetition_def :
    table2aCompetition = Matrix.of ![![0, 10, 12], ![5, 0, 10], ![3, 5, 0]] := by
  rfl

@[simp, grind =]
theorem table2aCompetition_apply (i j : Fin 3) :
    table2aCompetition i j =
      (![![0, 10, 12], ![5, 0, 10], ![3, 5, 0]] : Fin 3 → Fin 3 → ℝ) i j := by
  rfl

/-- Unbalanced-schedule three-team competition matrix on `Fin 3` (`F, G, H`) in which `H` plays
six times as many matches (`90`) against both `F` and `G` while `F` and `G` play `15` matches. -/
noncomputable def table2bCompetition : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 10, 72], ![5, 0, 60], ![18, 30, 0]]

/-- Definitional unfolding of `table2bCompetition`. -/
theorem table2bCompetition_def :
    table2bCompetition = Matrix.of ![![0, 10, 72], ![5, 0, 60], ![18, 30, 0]] := by
  rfl

@[simp, grind =]
theorem table2bCompetition_apply (i j : Fin 3) :
    table2bCompetition i j =
      (![![0, 10, 72], ![5, 0, 60], ![18, 30, 0]] : Fin 3 → Fin 3 → ℝ) i j := by
  rfl

/-- Common Bradley–Terry and Scroogefactor strength vector `![4, 2, 1]` for the three-team
tournaments. -/
noncomputable def table2BTStrength : Fin 3 → ℝ :=
  ![4, 2, 1]

/-- Definitional unfolding of `table2BTStrength`. -/
theorem table2BTStrength_def :
    table2BTStrength = ![4, 2, 1] := by
  rfl

@[simp, grind =]
theorem table2BTStrength_apply (i : Fin 3) :
    table2BTStrength i = (![4, 2, 1] : Fin 3 → ℝ) i := by
  rfl

/-- Strict positivity of `table2BTStrength`. -/
theorem table2BTStrength_pos (i : Fin 3) : 0 < table2BTStrength i := by
  fin_cases i <;> norm_num

/-- Strict ranking order of `table2BTStrength`: `0 > 1 > 2` (`4 > 2 > 1`, `F > G > H`). -/
theorem table2BTStrength_order :
    table2BTStrength 0 > table2BTStrength 1 ∧ table2BTStrength 1 > table2BTStrength 2 := by
  norm_num

/-- Pairwise Bradley–Terry win probabilities under `table2BTStrength`: `2 / 3` for `0` over `1`,
`4 / 5` for `0` over `2`, and `2 / 3` for `1` over `2`. -/
theorem btProb_table2BTStrength :
    btProb table2BTStrength 0 1 = 2 / 3 ∧
      btProb table2BTStrength 0 2 = 4 / 5 ∧
      btProb table2BTStrength 1 2 = 2 / 3 := by
  norm_num [btProb_def]

/-- `table2aCompetition` is a valid competition matrix. -/
theorem isCompetitionMatrix_table2aCompetition :
    IsCompetitionMatrix table2aCompetition := by
  rw [isCompetitionMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num

/-- `table2bCompetition` is a valid competition matrix. -/
theorem isCompetitionMatrix_table2bCompetition :
    IsCompetitionMatrix table2bCompetition := by
  rw [isCompetitionMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num

/-- Every distinct pair in `table2aCompetition` plays `15` matches. -/
theorem matchMatrix_table2aCompetition (i j : Fin 3) :
    matchMatrix table2aCompetition i j = if i = j then 0 else 15 := by
  fin_cases i <;> fin_cases j <;> norm_num [matchMatrix_apply]

/-- Match-count matrix of `table2bCompetition` (`15` between `0` and `1`, `90` involving `2`). -/
theorem matchMatrix_table2bCompetition :
    matchMatrix table2bCompetition = Matrix.of ![![0, 15, 90], ![15, 0, 90], ![90, 90, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matchMatrix_apply]

/-- Row win totals of `table2aCompetition` equal `![22, 15, 8]`. -/
theorem rowWins_table2aCompetition :
    rowWins table2aCompetition = ![22, 15, 8] := by
  ext i
  fin_cases i <;> norm_num [rowWins_def, Fin.sum_univ_three]

/-- Column loss totals of `table2aCompetition` equal `![8, 15, 22]`. -/
theorem colLosses_table2aCompetition :
    colLosses table2aCompetition = ![8, 15, 22] := by
  ext i
  fin_cases i <;> norm_num [colLosses_def, Fin.sum_univ_three]

/-- Row win totals of `table2bCompetition` equal `![82, 65, 48]`. -/
theorem rowWins_table2bCompetition :
    rowWins table2bCompetition = ![82, 65, 48] := by
  ext i
  fin_cases i <;> norm_num [rowWins_def, Fin.sum_univ_three]

/-- Column loss totals of `table2bCompetition` equal `![23, 40, 132]`. -/
theorem colLosses_table2bCompetition :
    colLosses table2bCompetition = ![23, 40, 132] := by
  ext i
  fin_cases i <;> norm_num [colLosses_def, Fin.sum_univ_three]

/-- `table2aCompetition` is primitive (`table2aCompetition ^ 2` has strictly positive entries). -/
theorem isPrimitive_table2aCompetition : table2aCompetition.IsPrimitive := by
  refine ⟨isCompetitionMatrix_table2aCompetition.nonneg, 2, by omega, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- `table2aCompetition` is irreducible. -/
theorem isIrreducible_table2aCompetition : table2aCompetition.IsIrreducible :=
  isPrimitive_table2aCompetition.isIrreducible

/-- `table2bCompetition` is primitive (`table2bCompetition ^ 2` has strictly positive entries). -/
theorem isPrimitive_table2bCompetition : table2bCompetition.IsPrimitive := by
  refine ⟨isCompetitionMatrix_table2bCompetition.nonneg, 2, by omega, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- `table2bCompetition` is irreducible. -/
theorem isIrreducible_table2bCompetition : table2bCompetition.IsIrreducible :=
  isPrimitive_table2bCompetition.isIrreducible

/-- `table2aCompetition` equals the expected Bradley–Terry win matrix for `table2BTStrength`. -/
theorem table2aCompetition_eq_expectedBTMatrix :
    table2aCompetition = expectedBTMatrix (matchMatrix table2aCompetition) table2BTStrength := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [expectedBTMatrix_apply, matchMatrix_apply, btProb_def]

/-- `table2bCompetition` equals the expected Bradley–Terry win matrix for `table2BTStrength`. -/
theorem table2bCompetition_eq_expectedBTMatrix :
    table2bCompetition = expectedBTMatrix (matchMatrix table2bCompetition) table2BTStrength := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [expectedBTMatrix_apply, matchMatrix_apply, btProb_def]

/-- `table2aCompetition` is quasi-symmetric. -/
theorem isQuasiSymmetric_table2aCompetition : IsQuasiSymmetric table2aCompetition := by
  rw [table2aCompetition_eq_expectedBTMatrix]
  exact isQuasiSymmetric_expectedBTMatrix
    (matchMatrix_transpose table2aCompetition) table2BTStrength_pos

/-- `table2bCompetition` is quasi-symmetric. -/
theorem isQuasiSymmetric_table2bCompetition : IsQuasiSymmetric table2bCompetition := by
  rw [table2bCompetition_eq_expectedBTMatrix]
  exact isQuasiSymmetric_expectedBTMatrix
    (matchMatrix_transpose table2bCompetition) table2BTStrength_pos

/-- `table2BTStrength` satisfies `retrodictiveCriterion` on `table2aCompetition`. -/
theorem retrodictiveCriterion_table2aCompetition :
    retrodictiveCriterion table2aCompetition (btProb table2BTStrength) := by
  have h := retrodictiveCriterion_expectedBTMatrix_btProb
    (matchMatrix_transpose table2aCompetition) table2BTStrength_pos
  rwa [← table2aCompetition_eq_expectedBTMatrix] at h

/-- `table2BTStrength` satisfies `retrodictiveCriterion` on `table2bCompetition`. -/
theorem retrodictiveCriterion_table2bCompetition :
    retrodictiveCriterion table2bCompetition (btProb table2BTStrength) := by
  have h := retrodictiveCriterion_expectedBTMatrix_btProb
    (matchMatrix_transpose table2bCompetition) table2BTStrength_pos
  rwa [← table2bCompetition_eq_expectedBTMatrix] at h

/-- `table2BTStrength` is a Scroogefactor fixed point of `table2aCompetition`. -/
theorem scroogeMatrix_table2aCompetition_mulVec :
    scroogeMatrix table2aCompetition *ᵥ table2BTStrength = table2BTStrength := by
  ext i
  fin_cases i <;>
    norm_num [scroogeMatrix_apply, colLosses_table2aCompetition, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- `table2BTStrength` is a Scroogefactor fixed point of `table2bCompetition`. -/
theorem scroogeMatrix_table2bCompetition_mulVec :
    scroogeMatrix table2bCompetition *ᵥ table2BTStrength = table2BTStrength := by
  ext i
  fin_cases i <;>
    norm_num [scroogeMatrix_apply, colLosses_table2bCompetition, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- `table2BTStrength` is a Fair Bets rating vector for `table2aCompetition`. -/
theorem isFairBetsRating_table2aCompetition :
    IsFairBetsRating table2aCompetition table2BTStrength := by
  have hd : ∀ i, 0 < colLosses table2aCompetition i :=
    colLosses_pos_of_isIrreducible isIrreducible_table2aCompetition
  exact (isFairBetsRating_iff_scroogeMatrix_mulVec hd table2BTStrength).mpr
    scroogeMatrix_table2aCompetition_mulVec

/-- `table2BTStrength` is a Fair Bets rating vector for `table2bCompetition`. -/
theorem isFairBetsRating_table2bCompetition :
    IsFairBetsRating table2bCompetition table2BTStrength := by
  have hd : ∀ i, 0 < colLosses table2bCompetition i :=
    colLosses_pos_of_isIrreducible isIrreducible_table2bCompetition
  exact (isFairBetsRating_iff_scroogeMatrix_mulVec hd table2BTStrength).mpr
    scroogeMatrix_table2bCompetition_mulVec

/-! #### Undamped PageRank on the three-team tournaments -/

/-- Exact undamped PageRank vector `![16 / 11, 15 / 11, 1]` for `table2aCompetition` with team
`2` (`H`) standardized to `1`. -/
noncomputable def table2aPageRank : Fin 3 → ℝ :=
  ![16 / 11, 15 / 11, 1]

/-- Definitional unfolding of `table2aPageRank`. -/
theorem table2aPageRank_def :
    table2aPageRank = ![16 / 11, 15 / 11, 1] := by
  rfl

@[simp, grind =]
theorem table2aPageRank_apply (i : Fin 3) :
    table2aPageRank i = (![16 / 11, 15 / 11, 1] : Fin 3 → ℝ) i := by
  rfl

/-- Strict positivity of `table2aPageRank`. -/
theorem table2aPageRank_pos (i : Fin 3) : 0 < table2aPageRank i := by
  fin_cases i <;> norm_num

/-- `table2aPageRank` is an eigenvalue-`1` fixed point of `pageRankColMatrix table2aCompetition`. -/
theorem pageRankColMatrix_table2aCompetition_mulVec :
    pageRankColMatrix table2aCompetition *ᵥ table2aPageRank = table2aPageRank := by
  ext i
  fin_cases i <;>
    norm_num [pageRankColMatrix_apply, colLosses_table2aCompetition, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- `table2aPageRank` is the unique nonnegative undamped PageRank vector for `table2aCompetition`
with entry `2` equal to `1`. -/
theorem table2aPageRank_unique {α : Fin 3 → ℝ} (hα : ∀ i, 0 ≤ α i) (hα2 : α 2 = 1)
    (hfix : pageRankColMatrix table2aCompetition *ᵥ α = α) :
    α = table2aPageRank := by
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      matchMatrix table2aCompetition i j / (table2BTStrength i + table2BTStrength j)
  have hS : Sᵀ = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S, matchMatrix_apply]
  have hC : table2aCompetition = Matrix.diagonal table2BTStrength * S := by
    rw [table2aCompetition_eq_expectedBTMatrix]
    exact expectedBTMatrix_eq_diagonal_mul (matchMatrix table2aCompetition) table2BTStrength
  have hne : α ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2
    simp [hα2] at h2
  obtain ⟨c, _, hc⟩ := scrooge_pageRank_unique_of_quasiSymmetric
    isIrreducible_table2aCompetition table2BTStrength_pos hS hC hα hne hfix
  have hc_val : c = 1 / 22 := by
    have h2 := congrFun hc 2
    norm_num [hα2, colLosses_table2aCompetition] at h2
    linarith
  ext i
  have hi := congrFun hc i
  rw [hc_val] at hi
  fin_cases i <;> norm_num [colLosses_table2aCompetition] at hi ⊢ <;> linarith

/-- Strict ranking order and two-decimal-place bounds (`1.45, 1.36, 1`) for `table2aPageRank`:
`0 > 1 > 2` (`F > G > H`). -/
theorem table2aPageRank_order :
    table2aPageRank 0 > table2aPageRank 1 ∧
      table2aPageRank 1 > table2aPageRank 2 ∧
      |table2aPageRank 0 - 145 / 100| < 5 / 1000 ∧
      |table2aPageRank 1 - 136 / 100| < 5 / 1000 := by
  norm_num

/-- Exact undamped PageRank vector `![23 / 33, 20 / 33, 1]` for `table2bCompetition` with team
`2` (`H`) standardized to `1`. -/
noncomputable def table2bPageRank : Fin 3 → ℝ :=
  ![23 / 33, 20 / 33, 1]

/-- Definitional unfolding of `table2bPageRank`. -/
theorem table2bPageRank_def :
    table2bPageRank = ![23 / 33, 20 / 33, 1] := by
  rfl

@[simp, grind =]
theorem table2bPageRank_apply (i : Fin 3) :
    table2bPageRank i = (![23 / 33, 20 / 33, 1] : Fin 3 → ℝ) i := by
  rfl

/-- Strict positivity of `table2bPageRank`. -/
theorem table2bPageRank_pos (i : Fin 3) : 0 < table2bPageRank i := by
  fin_cases i <;> norm_num

/-- `table2bPageRank` is an eigenvalue-`1` fixed point of `pageRankColMatrix table2bCompetition`. -/
theorem pageRankColMatrix_table2bCompetition_mulVec :
    pageRankColMatrix table2bCompetition *ᵥ table2bPageRank = table2bPageRank := by
  ext i
  fin_cases i <;>
    norm_num [pageRankColMatrix_apply, colLosses_table2bCompetition, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- `table2bPageRank` is the unique nonnegative undamped PageRank vector for `table2bCompetition`
with entry `2` equal to `1`. -/
theorem table2bPageRank_unique {α : Fin 3 → ℝ} (hα : ∀ i, 0 ≤ α i) (hα2 : α 2 = 1)
    (hfix : pageRankColMatrix table2bCompetition *ᵥ α = α) :
    α = table2bPageRank := by
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      matchMatrix table2bCompetition i j / (table2BTStrength i + table2BTStrength j)
  have hS : Sᵀ = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S, matchMatrix_apply]
  have hC : table2bCompetition = Matrix.diagonal table2BTStrength * S := by
    rw [table2bCompetition_eq_expectedBTMatrix]
    exact expectedBTMatrix_eq_diagonal_mul (matchMatrix table2bCompetition) table2BTStrength
  have hne : α ≠ 0 := fun h0 ↦ by
    have h2 := congrFun h0 2
    simp [hα2] at h2
  obtain ⟨c, _, hc⟩ := scrooge_pageRank_unique_of_quasiSymmetric
    isIrreducible_table2bCompetition table2BTStrength_pos hS hC hα hne hfix
  have hc_val : c = 1 / 132 := by
    have h2 := congrFun hc 2
    norm_num [hα2, colLosses_table2bCompetition] at h2
    linarith
  ext i
  have hi := congrFun hc i
  rw [hc_val] at hi
  fin_cases i <;> norm_num [colLosses_table2bCompetition] at hi ⊢ <;> linarith

/-- Qualitative ranking reversal of undamped PageRank on `table2bCompetition`: team `2` (`H`) is
ranked strictly highest ahead of `0` (`F`) and `1` (`G`) (`1 > 23 / 33 > 20 / 33`), with exact
two-decimal approximations `0.70` and `0.61`. -/
theorem table2bPageRank_order :
    table2bPageRank 2 > table2bPageRank 0 ∧
      table2bPageRank 0 > table2bPageRank 1 ∧
      |table2bPageRank 0 - 70 / 100| < 5 / 1000 ∧
      |table2bPageRank 1 - 61 / 100| < 5 / 1000 := by
  norm_num

/-- Discrepancy witness for undamped PageRank on `table2bCompetition`: the exact first coordinate
`23 / 33` differs from `49 / 50` (`0.98`), and the second coordinate `20 / 33` differs from
`43 / 50` (`0.86`). -/
theorem table2bPageRank_zero_ne :
    table2bPageRank 0 ≠ 49 / 50 ∧ table2bPageRank 1 ≠ 43 / 50 := by
  norm_num

end ThreeTeamTournaments

end Papers.arxiv_2312_13619
