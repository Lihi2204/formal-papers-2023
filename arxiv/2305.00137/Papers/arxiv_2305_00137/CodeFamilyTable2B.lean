module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.CodeFamilyMatrices

import Mathlib.Tactic.NormNum

/-!
# Table II Cycle-Count Verification (Part B: `3_7_gd_m1`, `3_7_gd_m12`, `3_7_gd_m3`)

Exact machine-checked `N_4`, `N_6`, `N_8^rep`, and `N_8^lit` flexible-cycle count verification
under Lemma 2 eq. (61) (`eqn: count cycles sc HGP`, `SC_QLDPC_QuantumJournal.tex:1107-1119`) for
the remaining three Table II (`[[5800, >= 1600]]`) codes (`SC_QLDPC_QuantumJournal.tex:1400-1422`,
counts at `:1414-1416`; partitioning matrices `graph/constructions.tex:151-190`), under standard
Lean axioms:

- `code3_7_gd_m1_table_counts` (`3_7_gd_m1`, Code 5)
- `code3_7_gd_m12_table_counts` (`3_7_gd_m12`, Code 6, proving `N_6 = 60 ≠ 70`)
- `code3_7_gd_m3_table_counts` (`3_7_gd_m3`, Code 7)
-/

public section

namespace Papers.arxiv_2305_00137

section Table2B

/-- **Table II Code 5 (`3_7_gd_m1`, `graph/constructions.tex:151-162`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 320` (matching `SC_QLDPC_QuantumJournal.tex`
Table II, `:1414-1415`), `0`-sum 8-cycle counts `(107, 103)`, and eq. (61) counts
`N_8^rep = 74092`, `N_8^lit = 125924` (Table II `:1416` prints `30424`). -/
theorem code3_7_gd_m1_table_counts :
    let C4 := allOnesC4Set 7; let C6 := allOnesC6Set 7; let C8 := allOnesC8ESSet 7
    countAltModZero C4 10 10 code3_7_gd_m1PartA = 0 ∧
    countAltModZero C4 10 10 code3_7_gd_m1PartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_7_gd_m1PartA code3_7_gd_m1PartB = 320 ∧
    countAltModZero C8 10 10 code3_7_gd_m1PartA = 107 ∧
    countAltModZero C8 10 10 code3_7_gd_m1PartB = 103 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m1PartA code3_7_gd_m1PartB = 74092 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m1PartA code3_7_gd_m1PartB =
      125924 := by
  have h := eval_pair_counts (n := 7) (m₁ := 1) (m₂ := 1)
    code3_7_gd_m1IntA code3_7_gd_m1IntB code3_7_gd_m1PartA code3_7_gd_m1PartB rfl rfl
    0 0 15 17 107 103 418
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Table II Code 6 (`3_7_gd_m12`, `graph/constructions.tex:165-176`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 60` (proving `60 ≠ 70`, refuting the printed
`70` in `SC_QLDPC_QuantumJournal.tex` Table II, `:1415`), `0`-sum 8-cycle counts `(68, 63)`, and
eq. (61) counts `N_8^rep = 30758`, `N_8^lit = 56426` (Table II `:1416` prints `8594`). -/
theorem code3_7_gd_m12_table_counts :
    let C4 := allOnesC4Set 7; let C6 := allOnesC6Set 7; let C8 := allOnesC8ESSet 7
    countAltModZero C4 10 10 code3_7_gd_m12PartA = 0 ∧
    countAltModZero C4 10 10 code3_7_gd_m12PartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB = 60 ∧
    lemma2N6 C6 C6 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB ≠ 70 ∧
    countAltModZero C8 10 10 code3_7_gd_m12PartA = 68 ∧
    countAltModZero C8 10 10 code3_7_gd_m12PartB = 63 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB = 30758 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB =
      56426 := by
  have h := eval_pair_counts (n := 7) (m₁ := 1) (m₂ := 2)
    code3_7_gd_m12IntA code3_7_gd_m12IntB code3_7_gd_m12PartA code3_7_gd_m12PartB rfl rfl
    0 0 3 3 68 63 207
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, by rw [h.2.2.2.1]; decide,
    h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Table II Code 7 (`3_7_gd_m3`, `graph/constructions.tex:179-190`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 0` (matching `SC_QLDPC_QuantumJournal.tex`
Table II, `:1414-1415`), `0`-sum 8-cycle counts `(18, 23)`, and eq. (61) counts
`N_8^rep = 10454`, `N_8^lit = 20498` (Table II `:1416` prints `380`). -/
theorem code3_7_gd_m3_table_counts :
    let C4 := allOnesC4Set 7; let C6 := allOnesC6Set 7; let C8 := allOnesC8ESSet 7
    countAltModZero C4 10 10 code3_7_gd_m3PartA = 0 ∧
    countAltModZero C4 10 10 code3_7_gd_m3PartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_7_gd_m3PartA code3_7_gd_m3PartB = 0 ∧
    countAltModZero C8 10 10 code3_7_gd_m3PartA = 18 ∧
    countAltModZero C8 10 10 code3_7_gd_m3PartB = 23 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m3PartA code3_7_gd_m3PartB = 10454 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m3PartA code3_7_gd_m3PartB =
      20498 := by
  have h := eval_pair_counts (n := 7) (m₁ := 3) (m₂ := 3)
    code3_7_gd_m3IntA code3_7_gd_m3IntB code3_7_gd_m3PartA code3_7_gd_m3PartB rfl rfl
    0 0 0 0 18 23 81
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

end Table2B

end Papers.arxiv_2305_00137
