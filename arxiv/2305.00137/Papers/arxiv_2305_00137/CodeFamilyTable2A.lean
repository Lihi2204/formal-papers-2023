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
# Table II Cycle-Count Verification (Part A: `3_7_uni_*` and `3_7_gd_opt`, `3_7_gd_ini`)

Exact machine-checked `N_4`, `N_6`, `N_8^rep`, and `N_8^lit` flexible-cycle count verification
under Lemma 2 eq. (61) (`eqn: count cycles sc HGP`, `SC_QLDPC_QuantumJournal.tex:1107-1119`) for
the first four Table II (`[[5800, >= 1600]]`) codes (`SC_QLDPC_QuantumJournal.tex:1400-1422`,
counts at `:1414-1416`; partitioning matrices `graph/constructions.tex:92-149`), under standard
Lean axioms:

- `code3_7_uni_opt_table_counts` (`3_7_uni_opt`, Code 1)
- `code3_7_uni_ini_table_counts` (`3_7_uni_ini`, Code 2)
- `code3_7_gd_opt_table_counts` (`3_7_gd_opt`, Code 3)
- `code3_7_gd_ini_table_counts` (`3_7_gd_ini`, Code 4)
-/

public section

namespace Papers.arxiv_2305_00137

section Table2A

/-- **Table II Code 1 (`3_7_uni_opt`, `graph/constructions.tex:92-103`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 0` (matching `SC_QLDPC_QuantumJournal.tex`
Table II, `:1414-1415`), `0`-sum 8-cycle counts `(31, 30)`, and eq. (61) counts
`N_8^rep = 15366`, `N_8^lit = 30122` (Table II `:1416` prints `2316`). -/
theorem code3_7_uni_opt_table_counts :
    let C4 := allOnesC4Set 7; let C6 := allOnesC6Set 7; let C8 := allOnesC8ESSet 7
    countAltModZero C4 10 10 code3_7_uni_optPartA = 0 ∧
    countAltModZero C4 10 10 code3_7_uni_optPartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_7_uni_optPartA code3_7_uni_optPartB = 0 ∧
    countAltModZero C8 10 10 code3_7_uni_optPartA = 31 ∧
    countAltModZero C8 10 10 code3_7_uni_optPartB = 30 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_uni_optPartA code3_7_uni_optPartB = 15366 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_uni_optPartA code3_7_uni_optPartB =
      30122 := by
  have h := eval_pair_counts (n := 7) (m₁ := 2) (m₂ := 2)
    code3_7_uni_optIntA code3_7_uni_optIntB code3_7_uni_optPartA code3_7_uni_optPartB rfl rfl
    0 0 0 0 31 30 119
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Table II Code 2 (`3_7_uni_ini`, `graph/constructions.tex:105-122`)**: `0`-alternating-sum
4-cycle counts `(3, 0)` giving `N_4 = (3 + 0) * 10 = 30`, Lemma 2 `N_6 = 150` (matching
`SC_QLDPC_QuantumJournal.tex` Table II, `:1414-1415`), `0`-sum 8-cycle counts `(39, 49)`, and
eq. (61) counts `N_8^rep = 33394`, `N_8^lit = 56458` (Table II `:1414-1416` prints `N_4 = 30`,
`N_6 = 150`, `N_8 > 17804`). -/
theorem code3_7_uni_ini_table_counts :
    let C4 := allOnesC4Set 7; let C6 := allOnesC6Set 7; let C8 := allOnesC8ESSet 7
    countAltModZero C4 10 10 code3_7_uni_iniPartA = 3 ∧
    countAltModZero C4 10 10 code3_7_uni_iniPartB = 0 ∧
    (countAltModZero C4 10 10 code3_7_uni_iniPartA +
      countAltModZero C4 10 10 code3_7_uni_iniPartB) * 10 = 30 ∧
    lemma2N6 C6 C6 10 10 code3_7_uni_iniPartA code3_7_uni_iniPartB = 150 ∧
    countAltModZero C8 10 10 code3_7_uni_iniPartA = 39 ∧
    countAltModZero C8 10 10 code3_7_uni_iniPartB = 49 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_uni_iniPartA code3_7_uni_iniPartB = 33394 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_uni_iniPartA code3_7_uni_iniPartB =
      56458 := by
  have h := eval_pair_counts (n := 7) (m₁ := 2) (m₂ := 2)
    code3_7_uni_iniIntA code3_7_uni_iniIntB code3_7_uni_iniPartA code3_7_uni_iniPartB rfl rfl
    3 0 7 8 39 49 186
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, by rw [h.1.1, h.1.2], h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1,
    h.2.2.2.2.2⟩

/-- **Table II Code 3 (`3_7_gd_opt`, `graph/constructions.tex:125-136`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 0` (matching `SC_QLDPC_QuantumJournal.tex`
Table II, `:1414-1415`), `0`-sum 8-cycle counts `(37, 40)`, and eq. (61) counts
`N_8^rep = 18626`, `N_8^lit = 36482` (Table II `:1416` prints `2466`). -/
theorem code3_7_gd_opt_table_counts :
    let C4 := allOnesC4Set 7; let C6 := allOnesC6Set 7; let C8 := allOnesC8ESSet 7
    countAltModZero C4 10 10 code3_7_gd_optPartA = 0 ∧
    countAltModZero C4 10 10 code3_7_gd_optPartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_7_gd_optPartA code3_7_gd_optPartB = 0 ∧
    countAltModZero C8 10 10 code3_7_gd_optPartA = 37 ∧
    countAltModZero C8 10 10 code3_7_gd_optPartB = 40 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_optPartA code3_7_gd_optPartB = 18626 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_optPartA code3_7_gd_optPartB =
      36482 := by
  have h := eval_pair_counts (n := 7) (m₁ := 2) (m₂ := 2)
    code3_7_gd_optIntA code3_7_gd_optIntB code3_7_gd_optPartA code3_7_gd_optPartB rfl rfl
    0 0 0 0 37 40 144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Table II Code 4 (`3_7_gd_ini`, `graph/constructions.tex:138-149`)**: `0`-alternating-sum
4-cycle counts `(3, 1)` giving `N_4 = (3 + 1) * 10 = 40`, Lemma 2 `N_6 = 140` (matching
`SC_QLDPC_QuantumJournal.tex` Table II, `:1414-1415`), `0`-sum 8-cycle counts `(24, 36)`, and
eq. (61) counts `N_8^rep = 31740`, `N_8^lit = 53316` (Table II `:1416` prints `>18710`). -/
theorem code3_7_gd_ini_table_counts :
    let C4 := allOnesC4Set 7; let C6 := allOnesC6Set 7; let C8 := allOnesC8ESSet 7
    countAltModZero C4 10 10 code3_7_gd_iniPartA = 3 ∧
    countAltModZero C4 10 10 code3_7_gd_iniPartB = 1 ∧
    (countAltModZero C4 10 10 code3_7_gd_iniPartA +
      countAltModZero C4 10 10 code3_7_gd_iniPartB) * 10 = 40 ∧
    lemma2N6 C6 C6 10 10 code3_7_gd_iniPartA code3_7_gd_iniPartB = 140 ∧
    countAltModZero C8 10 10 code3_7_gd_iniPartA = 24 ∧
    countAltModZero C8 10 10 code3_7_gd_iniPartB = 36 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_iniPartA code3_7_gd_iniPartB = 31740 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_iniPartA code3_7_gd_iniPartB =
      53316 := by
  have h := eval_pair_counts (n := 7) (m₁ := 2) (m₂ := 2)
    code3_7_gd_iniIntA code3_7_gd_iniIntB code3_7_gd_iniPartA code3_7_gd_iniPartB rfl rfl
    3 1 7 7 24 36 180
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, by rw [h.1.1, h.1.2], h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1,
    h.2.2.2.2.2⟩

end Table2A

end Papers.arxiv_2305_00137
