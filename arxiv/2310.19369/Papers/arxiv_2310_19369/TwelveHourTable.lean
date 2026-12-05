module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2310_19369.MinimalPartition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Twelve-Hour Benchmark and Table I Combinatorial Verification

Symbolic verification of all 12 rows of Table I, the Bell-number total
`B(12) = 4,213,597`, the `S(12, 3) = 86,526` statement discrepancy, and concrete 12-hour (`Fin 12`)
wind-availability and demand series realizing exact 3-cluster uniqueness, a strict 4-cluster
zero-error refinement, and a strict-error 2-cluster aggregation from
Section II-B of David Cardona-Vasquez, Thomas Klatzer, and Sonja Wogrin
(`arXiv:2310.19369v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_19369.twelveHourTotalPartitions_eq`,
  `Papers.arxiv_2310_19369.tableOnePossibleClusterings_eq`,
  `Papers.arxiv_2310_19369.tableOneThreeClusters_ne_printed_erratum`.
- `Papers.arxiv_2310_19369.twelveHourWMax`,
  `Papers.arxiv_2310_19369.twelveHourDemand`,
  `Papers.arxiv_2310_19369.twelveHour_nonneg`,
  `Papers.arxiv_2310_19369.twelveHour_strictRegime`,
  `Papers.arxiv_2310_19369.twelveHour_existsUnique_zero_error_card_three`,
  `Papers.arxiv_2310_19369.tableOneNoErrorClusterings_eq`.
- `Papers.arxiv_2310_19369.twelveHourFourCluster`,
  `Papers.arxiv_2310_19369.twelveHourFourCluster_spec`,
  `Papers.arxiv_2310_19369.twelveHourTwoCluster`,
  `Papers.arxiv_2310_19369.twelveHourTwoCluster_strict_error`.

## Source correspondence

- `bare_jrnl.tex`, Section II-B (`\label{ssec:minimBasis}`,
  lines 691–738), Table I, and Figs. 1a–1b.

## Formalization Notes

- **Erratum 2 (Table I row `|r| = 3` and line 694)**: the table and prose print `8 526` instead of
  `S(12, 3) = 86 526`, whereas the total `4 213 597` on line 693 sums `86 526`; formalized in
  `Papers.arxiv_2310_19369.tableOneThreeClusters_ne_printed_erratum` and
  `Papers.arxiv_2310_19369.twelveHourTotalPartitions_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

open Finset

/-! ### 1. Stirling numbers and possible clustering counts on 12 hours -/

private lemma stirlingSecond_12_row :
    Nat.stirlingSecond 12 1 = 1 ∧
    Nat.stirlingSecond 12 2 = 2047 ∧
    Nat.stirlingSecond 12 3 = 86526 ∧
    Nat.stirlingSecond 12 4 = 611501 ∧
    Nat.stirlingSecond 12 5 = 1379400 ∧
    Nat.stirlingSecond 12 6 = 1323652 ∧
    Nat.stirlingSecond 12 7 = 627396 ∧
    Nat.stirlingSecond 12 8 = 159027 ∧
    Nat.stirlingSecond 12 9 = 22275 ∧
    Nat.stirlingSecond 12 10 = 1705 ∧
    Nat.stirlingSecond 12 11 = 66 ∧
    Nat.stirlingSecond 12 12 = 1 := by
  decide

private lemma stirlingSecond_9_row :
    Nat.stirlingSecond 9 0 = 0 ∧
    Nat.stirlingSecond 9 1 = 1 ∧
    Nat.stirlingSecond 9 2 = 255 ∧
    Nat.stirlingSecond 9 3 = 3025 ∧
    Nat.stirlingSecond 9 4 = 7770 ∧
    Nat.stirlingSecond 9 5 = 6951 ∧
    Nat.stirlingSecond 9 6 = 2646 ∧
    Nat.stirlingSecond 9 7 = 462 ∧
    Nat.stirlingSecond 9 8 = 36 ∧
    Nat.stirlingSecond 9 9 = 1 ∧
    Nat.stirlingSecond 9 10 = 0 := by
  decide

/-- Total number of partitions of 12 hours: `Fintype.card (Finpartition (Finset.univ : Finset
(Fin 12))) = 4213597`. -/
theorem twelveHourTotalPartitions_eq :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin 12))) = 4213597 := by
  rw [Finpartition.card_finpartition, Finset.card_univ, Fintype.card_fin,
    Nat.bell_eq_sum_stirlingSecond]
  decide

/-- Exact counts of `r`-part partitions of `Finset.univ : Finset (Fin 12)` for `1 ≤ r ≤ 12`. -/
theorem tableOnePossibleClusterings_eq :
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 1} = 1 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 2} = 2047 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 3} = 86526 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 4} = 611501 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 5} = 1379400 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 6} = 1323652 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 7} = 627396 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 8} = 159027 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 9} = 22275 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 10} = 1705 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 11} = 66 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 12} = 1 := by
  simp_rw [Finpartition.card_filter_card_parts_eq, Finset.card_univ, Fintype.card_fin]
  exact stirlingSecond_12_row

/-- The exact number of 3-clusterings of 12 hours is `S(12, 3) = 86526`, strictly distinct from
`8526`. -/
theorem tableOneThreeClusters_ne_printed_erratum :
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 3} = 86526 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) | #P.parts = 3} ≠ 8526 := by
  have h := tableOnePossibleClusterings_eq.2.2.1
  exact ⟨h, by omega⟩

/-! ### 2. Concrete 12-hour series and zero-error clustering counts -/

/-- Explicit non-degenerate 12-hour wind availability series (MW) with 9 wind-abundant hours
(`k < 9`), 2 thermal-marginal hours (`k = 9, 10`), and 1 unserved-demand hour (`k = 11`) under
`capT = 1000`. -/
def twelveHourWMax (k : Fin 12) : ℝ :=
  if k.1 < 9 then 500
  else if k.1 = 9 then 200
  else if k.1 = 10 then 250
  else 100

/-- Unfolding identity for `twelveHourWMax`. -/
theorem twelveHourWMax_def (k : Fin 12) :
    twelveHourWMax k =
      if k.1 < 9 then 500 else if k.1 = 9 then 200 else if k.1 = 10 then 250 else 100 :=
  rfl

/-- Explicit non-degenerate 12-hour electricity demand series (MW) paired with `twelveHourWMax`. -/
def twelveHourDemand (k : Fin 12) : ℝ :=
  if k.1 < 9 then 300 + 10 * (k.1 : ℝ)
  else if k.1 = 9 then 600
  else if k.1 = 10 then 700
  else 1200

/-- Unfolding identity for `twelveHourDemand`. -/
theorem twelveHourDemand_def (k : Fin 12) :
    twelveHourDemand k =
      if k.1 < 9 then 300 + 10 * (k.1 : ℝ)
      else if k.1 = 9 then 600 else if k.1 = 10 then 700 else 1200 :=
  rfl

/-- Nonnegativity of `twelveHourWMax` and `twelveHourDemand` across all 12 hours. -/
theorem twelveHour_nonneg : ∀ k : Fin 12, 0 ≤ twelveHourWMax k ∧ 0 ≤ twelveHourDemand k := by
  intro k
  fin_cases k <;> simp [twelveHourWMax_def, twelveHourDemand_def] <;> norm_num

/-- Strict open-cone membership of all 12 hours `(twelveHourWMax, twelveHourDemand)` with
`capT = 1000`. -/
theorem twelveHour_strictRegime :
    ∀ k : Fin 12,
      twelveHourDemand k < twelveHourWMax k ∨
        (twelveHourWMax k < twelveHourDemand k ∧
          twelveHourDemand k < twelveHourWMax k + 1000) ∨
        twelveHourWMax k + 1000 < twelveHourDemand k := by
  intro k
  fin_cases k <;> simp [twelveHourWMax_def, twelveHourDemand_def] <;> norm_num

private lemma twelveHour_regime_values (k : Fin 12) :
    threeRegimeIndex 1000 (twelveHourWMax k) (twelveHourDemand k) =
      if k.1 < 9 then 0 else if k.1 < 11 then 1 else 2 := by
  fin_cases k <;>
    simp only [twelveHourWMax_def, twelveHourDemand_def, threeRegimeIndex_def] <;>
    norm_num

private lemma twelveHour_basis_parts :
    let B₀ : Finset (Fin 12) := Finset.univ.filter (fun k ↦ k.1 < 9)
    let B₁ : Finset (Fin 12) := Finset.univ.filter (fun k ↦ k.1 = 9 ∨ k.1 = 10)
    let B₂ : Finset (Fin 12) := Finset.univ.filter (fun k ↦ k.1 = 11)
    (basisRegimePartition 1000 twelveHourWMax twelveHourDemand).parts = {B₀, B₁, B₂} ∧
      B₀ ≠ B₁ ∧ B₀ ≠ B₂ ∧ B₁ ≠ B₂ ∧ #B₀ = 9 ∧ #B₁ = 2 ∧ #B₂ = 1 := by
  intro B₀ B₁ B₂
  have hB0_mem : B₀ ∈ (basisRegimePartition 1000 twelveHourWMax twelveHourDemand).parts := by
    rw [mem_parts_basisRegimePartition_iff]
    refine ⟨0, Finset.ext fun j ↦ ?_⟩
    simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, twelveHour_regime_values 0,
      twelveHour_regime_values j]
    fin_cases j <;> decide
  have hB1_mem : B₁ ∈ (basisRegimePartition 1000 twelveHourWMax twelveHourDemand).parts := by
    rw [mem_parts_basisRegimePartition_iff]
    refine ⟨9, Finset.ext fun j ↦ ?_⟩
    simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, twelveHour_regime_values 9,
      twelveHour_regime_values j]
    fin_cases j <;> decide
  have hB2_mem : B₂ ∈ (basisRegimePartition 1000 twelveHourWMax twelveHourDemand).parts := by
    rw [mem_parts_basisRegimePartition_iff]
    refine ⟨11, Finset.ext fun j ↦ ?_⟩
    simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, twelveHour_regime_values 11,
      twelveHour_regime_values j]
    fin_cases j <;> decide
  have hsub : (basisRegimePartition 1000 twelveHourWMax twelveHourDemand).parts = {B₀, B₁, B₂} := by
    ext C
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hC
      rw [mem_parts_basisRegimePartition_iff] at hC
      obtain ⟨k, rfl⟩ := hC
      have hfib : ∀ j : Fin 12,
          threeRegimeIndex 1000 (twelveHourWMax k) (twelveHourDemand k) =
            threeRegimeIndex 1000 (twelveHourWMax j) (twelveHourDemand j) ↔
          (if k.1 < 9 then (0 : Fin 3) else if k.1 < 11 then 1 else 2) =
            (if j.1 < 9 then 0 else if j.1 < 11 then 1 else 2) := fun j ↦ by
        rw [twelveHour_regime_values k, twelveHour_regime_values j]
      have hval : (if k.1 < 9 then (0 : Fin 3) else if k.1 < 11 then 1 else 2) = 0 ∨
          (if k.1 < 9 then (0 : Fin 3) else if k.1 < 11 then 1 else 2) = 1 ∨
          (if k.1 < 9 then (0 : Fin 3) else if k.1 < 11 then 1 else 2) = 2 := by
        split_ifs <;> simp
      rcases hval with hval | hval | hval
      · refine Or.inl (Finset.ext fun j ↦ ?_)
        simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, hfib j, hval]
        split_ifs with hj1 hj2
        · exact iff_of_true rfl hj1
        · exact iff_of_false (by decide) hj1
        · exact iff_of_false (by decide) hj1
      · refine Or.inr (Or.inl (Finset.ext fun j ↦ ?_))
        simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, hfib j, hval]
        split_ifs with hj1 hj2
        · exact iff_of_false (by decide) (by omega)
        · exact iff_of_true rfl (by omega)
        · exact iff_of_false (by decide) (by omega)
      · refine Or.inr (Or.inr (Finset.ext fun j ↦ ?_))
        simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, hfib j, hval]
        split_ifs with hj1 hj2
        · exact iff_of_false (by decide) (by omega)
        · exact iff_of_false (by decide) (by omega)
        · exact iff_of_true rfl (by omega)
    · rintro (rfl | rfl | rfl)
      exacts [hB0_mem, hB1_mem, hB2_mem]
  have h01 : B₀ ≠ B₁ := by
    intro h
    have hm : (0 : Fin 12) ∈ B₁ := h ▸ (by simp [B₀])
    simp [B₁] at hm
  have h02 : B₀ ≠ B₂ := by
    intro h
    have hm : (0 : Fin 12) ∈ B₂ := h ▸ (by simp [B₀])
    simp [B₂] at hm
  have h12 : B₁ ≠ B₂ := by
    intro h
    have hm : (9 : Fin 12) ∈ B₂ := h ▸ (by simp [B₁])
    simp [B₂] at hm
  have hc0 : #B₀ = 9 := by
    have hB0eq : B₀ = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 12)) := by
      ext j; simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases j <;> decide
    rw [hB0eq]; decide
  have hc1 : #B₁ = 2 := by
    have hB1eq : B₁ = ({9, 10} : Finset (Fin 12)) := by
      ext j; simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases j <;> decide
    rw [hB1eq]; decide
  have hc2 : #B₂ = 1 := by
    have hB2eq : B₂ = ({11} : Finset (Fin 12)) := by
      ext j; simp only [B₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases j <;> decide
    rw [hB2eq]; decide
  exact ⟨hsub, h01, h02, h12, hc0, hc1, hc2⟩

/-- The Basis-Oriented partition of `(twelveHourWMax, twelveHourDemand)` has `3` clusters
(of sizes `9`, `2`, `1`), and is the unique 3-cluster zero-error aggregation under
`cW = 3 < cT = 24 < cNsp = 5000` and `capT = 1000`. -/
theorem twelveHour_existsUnique_zero_error_card_three :
    ∃! P : Finpartition (Finset.univ : Finset (Fin 12)),
      aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
        fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧ #P.parts = 3 := by
  refine existsUnique_zero_error_card_three (cW := 3) (cT := 24) (cNsp := 5000) (capT := 1000)
    (wMax := twelveHourWMax) (D := twelveHourDemand)
    (by norm_num) (by norm_num) (by norm_num) twelveHour_strictRegime ?_ ?_ ?_
  · refine ⟨0, ?_⟩; simp [twelveHourWMax_def, twelveHourDemand_def]; norm_num
  · refine ⟨9, ?_⟩; simp [twelveHourWMax_def, twelveHourDemand_def]; norm_num
  · refine ⟨11, ?_⟩; simp [twelveHourWMax_def, twelveHourDemand_def]; norm_num

/-- Exact counts of zero-error `r`-cluster partitions of `Finset.univ : Finset (Fin 12)` for all
`1 ≤ r ≤ 12` on `(twelveHourWMax, twelveHourDemand)` with `cW = 3, cT = 24, cNsp = 5000,
capT = 1000`. -/
theorem tableOneNoErrorClusterings_eq :
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 1} = 0 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 2} = 0 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 3} = 1 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 4} = 256 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 5} = 3280 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 6} = 10795 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 7} = 14721 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 8} = 9597 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 9} = 3108 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 10} = 498 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 11} = 37 ∧
    #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧
          #P.parts = 12} = 1 := by
  classical
  have hchar : ∀ P : Finpartition (Finset.univ : Finset (Fin 12)),
      (aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
        fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand) ↔
      P ≤ basisRegimePartition 1000 twelveHourWMax twelveHourDemand := fun P ↦
    zero_aggregation_error_iff_le_basisRegimePartition P
      (by norm_num) (by norm_num) (by norm_num) twelveHour_strictRegime
  have hcount : ∀ r : ℕ,
      #{P : Finpartition (Finset.univ : Finset (Fin 12)) |
        aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
          fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧ #P.parts = r} =
      if r < 3 then 0 else (9).stirlingSecond (r - 2) + (9).stirlingSecond (r - 3) := by
    intro r
    have hfilt :
        Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin 12)) ↦
          aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand P =
            fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand ∧ #P.parts = r) =
        Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin 12)) ↦
          P ≤ basisRegimePartition 1000 twelveHourWMax twelveHourDemand ∧ #P.parts = r) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hchar P]
    rw [hfilt]
    obtain ⟨hparts, h01, h02, h12, hc0, hc1, hc2⟩ := twelveHour_basis_parts
    have hform := threePartRefinement_card_filter_eq
      (basisRegimePartition 1000 twelveHourWMax twelveHourDemand)
      hparts h01 h02 h12 (by omega) hc1 hc2 r
    simpa [hc0] using hform
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := stirlingSecond_9_row
  simp_rw [hcount]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

/-! ### 3. Concrete 4-cluster refinement and 2-cluster strict-error partition -/

/-- Explicit 4-cluster partition on `Fin 12` splitting the 2-element thermal-marginal regime into
`{9}` and `{10}`, strictly refining `basisRegimePartition` while preserving zero aggregation error.
-/
def twelveHourFourCluster : Finpartition (Finset.univ : Finset (Fin 12)) where
  parts :=
    { Finset.univ.filter (fun k : Fin 12 ↦ k.1 < 9),
      ({9} : Finset (Fin 12)),
      ({10} : Finset (Fin 12)),
      ({11} : Finset (Fin 12)) }
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxA hxB
    have hlt9 : ∀ y ∈ Finset.univ.filter (fun k : Fin 12 ↦ k.1 < 9), y.1 < 9 := fun y hy ↦
      (Finset.mem_filter.1 hy).2
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl
    · exact absurd rfl hAB
    · have := hlt9 x hxA; rw [Finset.mem_singleton.1 hxB] at this; omega
    · have := hlt9 x hxA; rw [Finset.mem_singleton.1 hxB] at this; omega
    · have := hlt9 x hxA; rw [Finset.mem_singleton.1 hxB] at this; omega
    · have := hlt9 x hxB; rw [Finset.mem_singleton.1 hxA] at this; omega
    · exact absurd rfl hAB
    · rw [Finset.mem_singleton.1 hxA] at hxB; exact absurd hxB (by decide)
    · rw [Finset.mem_singleton.1 hxA] at hxB; exact absurd hxB (by decide)
    · have := hlt9 x hxB; rw [Finset.mem_singleton.1 hxA] at this; omega
    · rw [Finset.mem_singleton.1 hxA] at hxB; exact absurd hxB (by decide)
    · exact absurd rfl hAB
    · rw [Finset.mem_singleton.1 hxA] at hxB; exact absurd hxB (by decide)
    · have := hlt9 x hxB; rw [Finset.mem_singleton.1 hxA] at this; omega
    · rw [Finset.mem_singleton.1 hxA] at hxB; exact absurd hxB (by decide)
    · rw [Finset.mem_singleton.1 hxA] at hxB; exact absurd hxB (by decide)
    · exact absurd rfl hAB
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true]
    by_cases h9 : x.1 < 9
    · exact ⟨_, Or.inl rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, h9⟩⟩
    · have hcase : x = 9 ∨ x = 10 ∨ x = 11 := by
        rcases x with ⟨n, hn⟩
        change ¬ (n < 9) at h9
        have : n = 9 ∨ n = 10 ∨ n = 11 := by omega
        rcases this with rfl | rfl | rfl <;> simp [Fin.ext_iff]
      rcases hcase with rfl | rfl | rfl
      · exact ⟨{9}, Or.inr (Or.inl rfl), Finset.mem_singleton_self _⟩
      · exact ⟨{10}, Or.inr (Or.inr (Or.inl rfl)), Finset.mem_singleton_self _⟩
      · exact ⟨{11}, Or.inr (Or.inr (Or.inr rfl)), Finset.mem_singleton_self _⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ Finset.notMem_empty (0 : Fin 12)
      (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩),
      (Finset.singleton_ne_empty (9 : Fin 12)).symm,
      (Finset.singleton_ne_empty (10 : Fin 12)).symm,
      (Finset.singleton_ne_empty (11 : Fin 12)).symm⟩

/-- `twelveHourFourCluster` has 4 parts, strictly refines `basisRegimePartition`, and achieves zero
aggregation error. -/
theorem twelveHourFourCluster_spec :
    #twelveHourFourCluster.parts = 4 ∧
      twelveHourFourCluster < basisRegimePartition 1000 twelveHourWMax twelveHourDemand ∧
      aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand
        twelveHourFourCluster =
        fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand := by
  have hcard : #twelveHourFourCluster.parts = 4 := by
    let B₀ : Finset (Fin 12) := Finset.univ.filter (fun k : Fin 12 ↦ k.1 < 9)
    have h09 : B₀ ≠ ({9} : Finset (Fin 12)) := fun h ↦ by
      have hm : (0 : Fin 12) ∈ ({9} : Finset (Fin 12)) :=
        h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
      simp at hm
    have h010 : B₀ ≠ ({10} : Finset (Fin 12)) := fun h ↦ by
      have hm : (0 : Fin 12) ∈ ({10} : Finset (Fin 12)) :=
        h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
      simp at hm
    have h011 : B₀ ≠ ({11} : Finset (Fin 12)) := fun h ↦ by
      have hm : (0 : Fin 12) ∈ ({11} : Finset (Fin 12)) :=
        h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩
      simp at hm
    change #(insert B₀ (insert ({9} : Finset (Fin 12)) (insert ({10} : Finset (Fin 12))
      {({11} : Finset (Fin 12))}))) = 4
    rw [Finset.card_insert_of_notMem (by simp [h09, h010, h011]),
      Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  have hle : twelveHourFourCluster ≤
      basisRegimePartition 1000 twelveHourWMax twelveHourDemand := by
    rw [le_basisRegimePartition_iff]
    intro C hC k₁ hk₁ k₂ hk₂
    rw [twelveHour_regime_values k₁, twelveHour_regime_values k₂]
    change C ∈ ({ Finset.univ.filter (fun k : Fin 12 ↦ k.1 < 9), ({9} : Finset (Fin 12)),
      ({10} : Finset (Fin 12)), ({11} : Finset (Fin 12)) } : Finset (Finset (Fin 12))) at hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      simp [hk₁, hk₂]
    · simp only [Finset.mem_singleton] at hk₁ hk₂; subst hk₁; subst hk₂; rfl
    · simp only [Finset.mem_singleton] at hk₁ hk₂; subst hk₁; subst hk₂; rfl
    · simp only [Finset.mem_singleton] at hk₁ hk₂; subst hk₁; subst hk₂; rfl
  have hlt : twelveHourFourCluster <
      basisRegimePartition 1000 twelveHourWMax twelveHourDemand := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨hparts, h01, h02, h12, _⟩ := twelveHour_basis_parts
    have h3 : #(basisRegimePartition 1000 twelveHourWMax twelveHourDemand).parts = 3 := by
      rw [hparts, Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    rw [heq, h3] at hcard; omega
  exact ⟨hcard, hlt, (zero_aggregation_error_iff_le_basisRegimePartition _
    (by norm_num) (by norm_num) (by norm_num) twelveHour_strictRegime).2 hle⟩

/-- Explicit 2-cluster partition on `Fin 12` merging regimes `1` and `2`, incurring strictly
positive aggregation error for fewer than `3` clusters. -/
def twelveHourTwoCluster : Finpartition (Finset.univ : Finset (Fin 12)) where
  parts :=
    { Finset.univ.filter (fun k : Fin 12 ↦ k.1 < 9),
      Finset.univ.filter (fun k : Fin 12 ↦ 9 ≤ k.1) }
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxA hxB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · have h1 := (Finset.mem_filter.1 hxA).2; have h2 := (Finset.mem_filter.1 hxB).2; omega
    · have h1 := (Finset.mem_filter.1 hxA).2; have h2 := (Finset.mem_filter.1 hxB).2; omega
    · exact absurd rfl hAB
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      iff_true]
    by_cases hx : x.1 < 9
    · exact ⟨_, Or.inl rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    · exact ⟨_, Or.inr rfl, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ Finset.notMem_empty (0 : Fin 12)
      (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩),
      fun h ↦ Finset.notMem_empty (9 : Fin 12)
      (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩)⟩

/-- `twelveHourTwoCluster` has 2 parts and incurs strictly positive aggregation error. -/
theorem twelveHourTwoCluster_strict_error :
    #twelveHourTwoCluster.parts = 2 ∧
      aggregatedThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand
        twelveHourTwoCluster <
        fullThreeRegimeCost 3 24 5000 1000 twelveHourWMax twelveHourDemand := by
  have hcard : #twelveHourTwoCluster.parts = 2 := by
    let B₀ : Finset (Fin 12) := Finset.univ.filter (fun k : Fin 12 ↦ k.1 < 9)
    let B₁ : Finset (Fin 12) := Finset.univ.filter (fun k : Fin 12 ↦ 9 ≤ k.1)
    have hne : B₀ ≠ B₁ := fun h ↦ by
      have hm : (0 : Fin 12) ∈ B₁ := h ▸ (by simp [B₀])
      simp [B₁] at hm
    change #(insert B₀ {B₁}) = 2
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  refine ⟨hcard, no_zero_error_of_card_parts_lt_three (cW := 3) (cT := 24) (cNsp := 5000)
    (capT := 1000) (by norm_num) (by norm_num) (by norm_num) twelveHour_strictRegime
    ⟨0, by simp [twelveHourWMax_def, twelveHourDemand_def]; norm_num⟩
    ⟨9, by simp [twelveHourWMax_def, twelveHourDemand_def]; norm_num⟩
    ⟨11, by simp [twelveHourWMax_def, twelveHourDemand_def]; norm_num⟩
    (by omega)⟩

end Papers.arxiv_2310_19369
