module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gu, Shuaichao Wang, "On extremal
   problems on multigraphs", arXiv:2301.10430, https://arxiv.org/abs/2301.10430, DOI:
   https://doi.org/10.1007/s00373-024-02850-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10430.SmallCasesAndAsymptotics
public import Papers.arxiv_2301_10430.CaseN7

/-!
# Main Results: Extremal Multiplicity-Product Problems on Multigraphs

This module gathers the main theorem and standing-hypothesis inhabitation check for the Lean 4
formalization of Ran Gu and Shuaichao Wang ("On extremal problems on multigraphs",
`arXiv:2301.10430`, DOI `10.1007/s00373-024-02850-0`) under standard Lean axioms.

## Main declarations

- `theorem_one`: unified statement of all four parts `(i)`–`(iv)` of the paper's main theorem.
- `conjecture_pointwise_equality_summary`: verifies `Σ_{2,2}(a, 5) = 10a + 4`, exact equality
  at `n = 5`, and strict failure of the pointwise Turán-product equality at `n = 6` for `a ≥ 3`.
- `standing_hypotheses_inhabited`: non-vacuity check exhibiting concrete `(n, 5, 10a + 4)`- and
  `T_{2,2}(a, n)`-multigraphs for `a = 3` and `n ∈ {5, 6, 7, 8}` with positive products.

## Source correspondence

- `MULTIGRAPH.tex`:
  - Theorem 1 (`\label{MS1}`, lines 137–159): `theorem_one`.
  - Lines 162–163: `conjecture_pointwise_equality_summary`.
  - Section 1 & Section 3 standing hypotheses: `standing_hypotheses_inhabited`.

## Formalization Notes

See `README.md#formalization-notes` for three Case-1 discrepancies recorded and repaired in
`SmallCasesAndAsymptotics.lean`, `CaseN7.lean`, and the shared Turán multigraph module.
-/

namespace Papers.arxiv_2301_10430

public section

open Finset Filter Topology ExtremalMultigraph TauCeti.UniformHypergraph

/-- Unified main theorem for `(s, q) = (5, 10a + 4)` and `d = 2`:
(i) asymptotic equivalence `ex_Π(n, 5, 10a + 4) / Π_{2,2}(a, n) → 1` for `n ≥ 8`;
(ii) non-asymptotic bounds and `a → ∞` limit at `n = 7` for `a ≥ 3`;
(iii) exact value `ex_Π(6, 5, 10a + 4) = a ^ 9 * (a + 1) ^ 6 > Π_{2,2}(a, 6)` at `n = 6`;
(iv) exact value `ex_Π(5, 5, 10a + 4) = Π_{2,2}(a, 5) = (a + 1) ^ 4 * a ^ 6` at `n = 5`. -/
theorem theorem_one {a : ℕ} (ha : 3 ≤ a) :
    (∀ {n : ℕ}, 8 ≤ n →
      Tendsto (fun k : ℕ ↦
        (prodExtremal n 5 (10 * k + 4) : ℝ) / (turanMaxProd 2 2 k n : ℝ)) atTop (𝓝 1)) ∧
    ((a - 2) * (a + 1) ^ 10 * a ^ 10 ≤ prodExtremal 7 5 (10 * a + 4) ∧
      prodExtremal 7 5 (10 * a + 4) < (a - 1) * a ^ 11 * (a + 1) ^ 9 ∧
      Tendsto (fun k : ℕ ↦
        (prodExtremal 7 5 (10 * k + 4) : ℝ) / (turanMaxProd 2 2 k 7 : ℝ)) atTop (𝓝 1)) ∧
    (prodExtremal 6 5 (10 * a + 4) = a ^ 9 * (a + 1) ^ 6 ∧
      turanMaxProd 2 2 a 6 < prodExtremal 6 5 (10 * a + 4) ∧
      turanMaxProd 2 2 a 6 =
        if a ≤ 4 then (a + 1) ^ 5 * a ^ 10 else (a - 2) * (a + 1) ^ 8 * a ^ 6) ∧
    (prodExtremal 5 5 (10 * a + 4) = turanMaxProd 2 2 a 5 ∧
      turanMaxProd 2 2 a 5 = (a + 1) ^ 4 * a ^ 6) :=
  ⟨fun hn ↦ theorem_one_part_i hn,
   ⟨(theorem_one_part_ii_bounds ha).1, (theorem_one_part_ii_bounds ha).2,
     theorem_one_part_ii_tendsto⟩,
   theorem_one_part_iii ha,
   theorem_one_part_iv ha⟩

/-- For all `a ≥ 3`, `Σ_{2,2}(a, 5) = 10a + 4`, equality holds in the extremal-product identity
at `n = 5`, and strict inequality holds at `n = 6`. -/
theorem conjecture_pointwise_equality_summary {a : ℕ} (ha : 3 ≤ a) :
    turanMaxEdges 2 2 a 5 = 10 * a + 4 ∧
      prodExtremal 5 5 (turanMaxEdges 2 2 a 5) = turanMaxProd 2 2 a 5 ∧
      turanMaxProd 2 2 a 6 < prodExtremal 6 5 (turanMaxEdges 2 2 a 5) := by
  have hs := sigma_two_two_five (a := a) (by omega)
  refine ⟨hs, ?_, (conj_pointwise_fails_at_six ha).1⟩
  rw [hs]
  exact (theorem_one_part_iv ha).1

/-- Joint non-vacuity check on non-degenerate `a = 3` multigraphs: `c6CycleWeight 3` is a
`(6, 5, 34)`-multigraph with positive product `3 ^ 9 * 4 ^ 6`, and canonical `T_{2,2}(3, n)`
multigraphs inhabit `IsTuranMultigraph 2 2 3` and `IsSQMultigraph 5 34` with positive products
for `n ∈ {5, 6, 7, 8}`. -/
theorem standing_hypotheses_inhabited :
    IsSQMultigraph 5 34 (c6CycleWeight 3) ∧
      uniformTotalProd 2 (c6CycleWeight 3) = 3 ^ 9 * 4 ^ 6 ∧
      (∃ c₇ : Fin 7 → Fin 2,
        IsTuranMultigraph 2 2 3 (turanWeight 2 2 3 c₇) ∧
        IsSQMultigraph 5 34 (turanWeight 2 2 3 c₇) ∧
        uniformTotalProd 2 (turanWeight 2 2 3 c₇) = turanMaxProd 2 2 3 7 ∧
        0 < uniformTotalProd 2 (turanWeight 2 2 3 c₇)) ∧
      (∃ c₈ : Fin 8 → Fin 2,
        IsTuranMultigraph 2 2 3 (turanWeight 2 2 3 c₈) ∧
        IsSQMultigraph 5 34 (turanWeight 2 2 3 c₈) ∧
        0 < uniformTotalProd 2 (turanWeight 2 2 3 c₈)) := by
  obtain ⟨c₇, hc₇⟩ := exists_partition_card_zero (n := 7) (x := 2) (by decide)
  obtain ⟨c₈, hc₈⟩ := exists_partition_card_zero (n := 8) (x := 2) (by decide)
  refine ⟨isSQMultigraph_c6CycleWeight 3, uniformTotalProd_c6CycleWeight 3, ?_, ?_⟩
  · refine ⟨c₇, isTuranMultigraph_turanWeight 2 2 3 c₇, ?_, ?_, ?_⟩
    · simpa [sigma_two_two_five (by decide : 2 ≤ 3)] using
        isSQMultigraph_of_isTuranMultigraph (s := 5) (isTuranMultigraph_turanWeight 2 2 3 c₇)
    · rw [uniformTotalProd_turanWeight_two_two c₇, hc₇, pi_two_two_seven (by decide),
        turan22Prod_apply, show (2 : ℕ).choose 2 = 1 by decide,
        show (7 - 2 : ℕ).choose 2 = 10 by decide, show 2 * (7 - 2) = 10 by decide]
      ring
    · rw [uniformTotalProd_turanWeight_two_two c₇, hc₇, turan22Prod_apply]
      positivity
  · refine ⟨c₈, isTuranMultigraph_turanWeight 2 2 3 c₈, ?_, ?_⟩
    · simpa [sigma_two_two_five (by decide : 2 ≤ 3)] using
        isSQMultigraph_of_isTuranMultigraph (s := 5) (isTuranMultigraph_turanWeight 2 2 3 c₈)
    · rw [uniformTotalProd_turanWeight_two_two c₈, hc₈, turan22Prod_apply]
      positivity

end

end Papers.arxiv_2301_10430
