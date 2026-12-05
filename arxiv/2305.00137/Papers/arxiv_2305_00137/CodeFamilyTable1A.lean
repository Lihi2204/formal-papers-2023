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
# Table I Cycle-Count Verification (Part A: `3_8_uni_*` and `3_8_gd_opt`, `3_8_gd_ini`)

Exact machine-checked `N_4`, `N_6`, `N_8^rep`, and `N_8^lit` flexible-cycle count verification
under Lemma 2 eq. (61) (`eqn: count cycles sc HGP`, `SC_QLDPC_QuantumJournal.tex:1107-1119`) for
the first four Table I (`[[7300, >= 2500]]`) codes (`SC_QLDPC_QuantumJournal.tex:1370-1398`;
partitioning matrices `graph/constructions.tex:1-52`), under standard Lean axioms:

- `code3_8_uni_opt_table_counts` (`3_8_uni_opt`, Code 1)
- `code3_8_uni_ini_table_counts` (`3_8_uni_ini`, Code 2)
- `code3_8_gd_opt_table_counts` (`3_8_gd_opt`, Code 3)
- `code3_8_gd_ini_table_counts` (`3_8_gd_ini`, Code 4)
-/

public section

namespace Papers.arxiv_2305_00137

section Table1A

/-- **Table I Code 1 (`3_8_uni_opt`, `graph/constructions.tex:1-12`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 11` (matching `SC_QLDPC_QuantumJournal.tex`
Table I, `:1390-1391`), `0`-sum 8-cycle counts `(71, 72)`, and eq. (61) counts
`N_8^rep = 32301`, `N_8^lit = 62309` (Table I `:1392` prints `5113`). -/
theorem code3_8_uni_opt_table_counts :
    let C4 := allOnesC4Set 8; let C6 := allOnesC6Set 8; let C8 := allOnesC8ESSet 8
    countAltModZero C4 10 10 code3_8_uni_optPartA = 0 ∧
    countAltModZero C4 10 10 code3_8_uni_optPartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_8_uni_optPartA code3_8_uni_optPartB = 11 ∧
    countAltModZero C8 10 10 code3_8_uni_optPartA = 71 ∧
    countAltModZero C8 10 10 code3_8_uni_optPartB = 72 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_uni_optPartA code3_8_uni_optPartB = 32301 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_uni_optPartA code3_8_uni_optPartB =
      62309 := by
  have h := eval_pair_counts (n := 8) (m₁ := 2) (m₂ := 2)
    code3_8_uni_optIntA code3_8_uni_optIntB code3_8_uni_optPartA code3_8_uni_optPartB rfl rfl
    0 0 1 0 71 72 242
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Table I Code 2 (`3_8_uni_ini`, `graph/constructions.tex:14-25`)**: `0`-alternating-sum
4-cycle counts `(7, 3)` giving `N_4 = (7 + 3) * 11 = 110`, Lemma 2 `N_6 = 264` (matching
`SC_QLDPC_QuantumJournal.tex` Table I, `:1390-1391`), `0`-sum 8-cycle counts `(97, 83)`, and
eq. (61) counts `N_8^rep = 66380`, `N_8^lit = 108292` (Table I `:1392` prints `>48142`). -/
theorem code3_8_uni_ini_table_counts :
    let C4 := allOnesC4Set 8; let C6 := allOnesC6Set 8; let C8 := allOnesC8ESSet 8
    countAltModZero C4 10 10 code3_8_uni_iniPartA = 7 ∧
    countAltModZero C4 10 10 code3_8_uni_iniPartB = 3 ∧
    (countAltModZero C4 10 10 code3_8_uni_iniPartA +
      countAltModZero C4 10 10 code3_8_uni_iniPartB) * 11 = 110 ∧
    lemma2N6 C6 C6 10 10 code3_8_uni_iniPartA code3_8_uni_iniPartB = 264 ∧
    countAltModZero C8 10 10 code3_8_uni_iniPartA = 97 ∧
    countAltModZero C8 10 10 code3_8_uni_iniPartB = 83 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_uni_iniPartA code3_8_uni_iniPartB = 66380 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_uni_iniPartA code3_8_uni_iniPartB =
      108292 := by
  have h := eval_pair_counts (n := 8) (m₁ := 2) (m₂ := 2)
    code3_8_uni_iniIntA code3_8_uni_iniIntB code3_8_uni_iniPartA code3_8_uni_iniPartB rfl rfl
    7 3 18 6 97 83 380
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, by rw [h.1.1, h.1.2], h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1,
    h.2.2.2.2.2⟩

/-- **Table I Code 3 (`3_8_gd_opt`, `graph/constructions.tex:27-38`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 11` (matching `SC_QLDPC_QuantumJournal.tex`
Table I, `:1390-1391`), `0`-sum 8-cycle counts `(85, 66)`, and eq. (61) counts
`N_8^rep = 30777`, `N_8^lit = 59173` (Table I `:1392` prints `5131`). -/
theorem code3_8_gd_opt_table_counts :
    let C4 := allOnesC4Set 8; let C6 := allOnesC6Set 8; let C8 := allOnesC8ESSet 8
    countAltModZero C4 10 10 code3_8_gd_optPartA = 0 ∧
    countAltModZero C4 10 10 code3_8_gd_optPartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_8_gd_optPartA code3_8_gd_optPartB = 11 ∧
    countAltModZero C8 10 10 code3_8_gd_optPartA = 85 ∧
    countAltModZero C8 10 10 code3_8_gd_optPartB = 66 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_optPartA code3_8_gd_optPartB = 30777 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_optPartA code3_8_gd_optPartB =
      59173 := by
  have h := eval_pair_counts (n := 8) (m₁ := 2) (m₂ := 2)
    code3_8_gd_optIntA code3_8_gd_optIntB code3_8_gd_optPartA code3_8_gd_optPartB rfl rfl
    0 0 1 0 85 66 229
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Table I Code 4 (`3_8_gd_ini`, `graph/constructions.tex:40-51`)**: `0`-alternating-sum
4-cycle counts `(2, 4)` giving `N_4 = (2 + 4) * 11 = 66`, Lemma 2 `N_6 = 143` (matching
`SC_QLDPC_QuantumJournal.tex` Table I, `:1390-1391`), `0`-sum 8-cycle counts `(72, 77)`, and
eq. (61) counts `N_8^rep = 46959`, `N_8^lit = 80935` (Table I `:1392` prints `>23120`). -/
theorem code3_8_gd_ini_table_counts :
    let C4 := allOnesC4Set 8; let C6 := allOnesC6Set 8; let C8 := allOnesC8ESSet 8
    countAltModZero C4 10 10 code3_8_gd_iniPartA = 2 ∧
    countAltModZero C4 10 10 code3_8_gd_iniPartB = 4 ∧
    (countAltModZero C4 10 10 code3_8_gd_iniPartA +
      countAltModZero C4 10 10 code3_8_gd_iniPartB) * 11 = 66 ∧
    lemma2N6 C6 C6 10 10 code3_8_gd_iniPartA code3_8_gd_iniPartB = 143 ∧
    countAltModZero C8 10 10 code3_8_gd_iniPartA = 72 ∧
    countAltModZero C8 10 10 code3_8_gd_iniPartB = 77 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_iniPartA code3_8_gd_iniPartB = 46959 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_iniPartA code3_8_gd_iniPartB =
      80935 := by
  have h := eval_pair_counts (n := 8) (m₁ := 2) (m₂ := 2)
    code3_8_gd_iniIntA code3_8_gd_iniIntB code3_8_gd_iniPartA code3_8_gd_iniPartB rfl rfl
    2 4 4 9 72 77 290
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, by rw [h.1.1, h.1.2], h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1,
    h.2.2.2.2.2⟩

end Table1A

end Papers.arxiv_2305_00137
