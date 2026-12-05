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
public import Papers.arxiv_2305_00137.CodeFamilyTable1A
public import Papers.arxiv_2305_00137.CodeFamilyTable1B
public import Papers.arxiv_2305_00137.CodeFamilyTable2A
public import Papers.arxiv_2305_00137.CodeFamilyTable2B
public import Papers.arxiv_2305_00137.CodeFamilyTableN8LowerBounds

/-!
# Table I & II Summary Re-Exports and Verification

Re-exports all Table I and II verification modules and proves `code3_7_gd_m12_table_n6_mismatch`,
`table2_all_verified`, and `table_all_four_gt_n8_verified`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00137

section TableVerification

/-- **Table II Code 6 (`3_7_gd_m12`, `SC_QLDPC_QuantumJournal.tex:1415`) `N_6` discrepancy**: the
exact `lemma2N6` count is `60`, whereas Table II prints `70`. -/
theorem code3_7_gd_m12_table_n6_mismatch :
    let C6 := allOnesC6Set 7
    lemma2N6 C6 C6 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB = 60 ∧
    lemma2N6 C6 C6 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB ≠ 70 :=
  ⟨code3_7_gd_m12_table_counts.2.2.1, code3_7_gd_m12_table_counts.2.2.2.1⟩

/-- Summary verification bundling all 7 Table II (`[[5800, >= 1600]]`) code count theorems
(`N_4`, `N_6`, `N_8^rep`, `N_8^lit`, including the `3_7_gd_m12` `N_6 = 60 ≠ 70` discrepancy). -/
theorem table2_all_verified :
    let C4 := allOnesC4Set 7; let C6 := allOnesC6Set 7; let C8 := allOnesC8ESSet 7
    ((countAltModZero C4 10 10 code3_7_uni_optPartA = 0 ∧
      countAltModZero C4 10 10 code3_7_uni_optPartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_7_uni_optPartA code3_7_uni_optPartB = 0 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_uni_optPartA code3_7_uni_optPartB =
        15366 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_uni_optPartA code3_7_uni_optPartB =
        30122) ∧
     ((countAltModZero C4 10 10 code3_7_uni_iniPartA +
        countAltModZero C4 10 10 code3_7_uni_iniPartB) * 10 = 30 ∧
      lemma2N6 C6 C6 10 10 code3_7_uni_iniPartA code3_7_uni_iniPartB = 150 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_uni_iniPartA code3_7_uni_iniPartB =
        33394 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_uni_iniPartA code3_7_uni_iniPartB =
        56458) ∧
     (countAltModZero C4 10 10 code3_7_gd_optPartA = 0 ∧
      countAltModZero C4 10 10 code3_7_gd_optPartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_7_gd_optPartA code3_7_gd_optPartB = 0 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_optPartA code3_7_gd_optPartB =
        18626 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_optPartA code3_7_gd_optPartB =
        36482) ∧
     ((countAltModZero C4 10 10 code3_7_gd_iniPartA +
        countAltModZero C4 10 10 code3_7_gd_iniPartB) * 10 = 40 ∧
      lemma2N6 C6 C6 10 10 code3_7_gd_iniPartA code3_7_gd_iniPartB = 140 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_iniPartA code3_7_gd_iniPartB =
        31740 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_iniPartA code3_7_gd_iniPartB =
        53316) ∧
     (countAltModZero C4 10 10 code3_7_gd_m1PartA = 0 ∧
      countAltModZero C4 10 10 code3_7_gd_m1PartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_7_gd_m1PartA code3_7_gd_m1PartB = 320 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m1PartA code3_7_gd_m1PartB = 74092 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m1PartA code3_7_gd_m1PartB = 125924) ∧
     (countAltModZero C4 10 10 code3_7_gd_m12PartA = 0 ∧
      countAltModZero C4 10 10 code3_7_gd_m12PartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB = 60 ∧
      lemma2N6 C6 C6 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB ≠ 70 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB =
        30758 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB =
        56426) ∧
     (countAltModZero C4 10 10 code3_7_gd_m3PartA = 0 ∧
      countAltModZero C4 10 10 code3_7_gd_m3PartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_7_gd_m3PartA code3_7_gd_m3PartB = 0 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m3PartA code3_7_gd_m3PartB = 10454 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_7_gd_m3PartA code3_7_gd_m3PartB = 20498)) :=
  ⟨⟨code3_7_uni_opt_table_counts.1, code3_7_uni_opt_table_counts.2.1,
    code3_7_uni_opt_table_counts.2.2.1, code3_7_uni_opt_table_counts.2.2.2.2.2.1,
    code3_7_uni_opt_table_counts.2.2.2.2.2.2⟩,
   ⟨code3_7_uni_ini_table_counts.2.2.1, code3_7_uni_ini_table_counts.2.2.2.1,
    code3_7_uni_ini_table_counts.2.2.2.2.2.2.1, code3_7_uni_ini_table_counts.2.2.2.2.2.2.2⟩,
   ⟨code3_7_gd_opt_table_counts.1, code3_7_gd_opt_table_counts.2.1,
    code3_7_gd_opt_table_counts.2.2.1, code3_7_gd_opt_table_counts.2.2.2.2.2.1,
    code3_7_gd_opt_table_counts.2.2.2.2.2.2⟩,
   ⟨code3_7_gd_ini_table_counts.2.2.1, code3_7_gd_ini_table_counts.2.2.2.1,
    code3_7_gd_ini_table_counts.2.2.2.2.2.2.1, code3_7_gd_ini_table_counts.2.2.2.2.2.2.2⟩,
   ⟨code3_7_gd_m1_table_counts.1, code3_7_gd_m1_table_counts.2.1,
    code3_7_gd_m1_table_counts.2.2.1, code3_7_gd_m1_table_counts.2.2.2.2.2.1,
    code3_7_gd_m1_table_counts.2.2.2.2.2.2⟩,
   ⟨code3_7_gd_m12_table_counts.1, code3_7_gd_m12_table_counts.2.1,
    code3_7_gd_m12_table_counts.2.2.1, code3_7_gd_m12_table_counts.2.2.2.1,
    code3_7_gd_m12_table_counts.2.2.2.2.2.2.1, code3_7_gd_m12_table_counts.2.2.2.2.2.2.2⟩,
   ⟨code3_7_gd_m3_table_counts.1, code3_7_gd_m3_table_counts.2.1,
    code3_7_gd_m3_table_counts.2.2.1, code3_7_gd_m3_table_counts.2.2.2.2.2.1,
    code3_7_gd_m3_table_counts.2.2.2.2.2.2⟩⟩

/-- Verification that all four `>` printed `N_8` lower bounds in Tables I & II
(`SC_QLDPC_QuantumJournal.tex:1392, 1416`: `3_8_uni_ini > 48142`, `3_8_gd_ini > 23120`,
`3_7_uni_ini > 17804`, `3_7_gd_ini > 18710`) hold strictly for both `lemma2N8Repaired` and
`lemma2N8Literal`. -/
theorem table_all_four_gt_n8_verified :
    let C4_8 := allOnesC4Set 8; let C6_8 := allOnesC6Set 8; let C8_8 := allOnesC8ESSet 8
    let C4_7 := allOnesC4Set 7; let C6_7 := allOnesC6Set 7; let C8_7 := allOnesC8ESSet 7
    (48142 < lemma2N8Repaired C4_8 C6_8 C8_8 C4_8 C6_8 C8_8 10 10
        code3_8_uni_iniPartA code3_8_uni_iniPartB ∧
     48142 < lemma2N8Literal C4_8 C6_8 C8_8 C4_8 C6_8 C8_8 10 10
        code3_8_uni_iniPartA code3_8_uni_iniPartB) ∧
    (23120 < lemma2N8Repaired C4_8 C6_8 C8_8 C4_8 C6_8 C8_8 10 10
        code3_8_gd_iniPartA code3_8_gd_iniPartB ∧
     23120 < lemma2N8Literal C4_8 C6_8 C8_8 C4_8 C6_8 C8_8 10 10
        code3_8_gd_iniPartA code3_8_gd_iniPartB) ∧
    (17804 < lemma2N8Repaired C4_7 C6_7 C8_7 C4_7 C6_7 C8_7 10 10
        code3_7_uni_iniPartA code3_7_uni_iniPartB ∧
     17804 < lemma2N8Literal C4_7 C6_7 C8_7 C4_7 C6_7 C8_7 10 10
        code3_7_uni_iniPartA code3_7_uni_iniPartB) ∧
    (18710 < lemma2N8Repaired C4_7 C6_7 C8_7 C4_7 C6_7 C8_7 10 10
        code3_7_gd_iniPartA code3_7_gd_iniPartB ∧
     18710 < lemma2N8Literal C4_7 C6_7 C8_7 C4_7 C6_7 C8_7 10 10
        code3_7_gd_iniPartA code3_7_gd_iniPartB) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [code3_8_uni_ini_table_counts.2.2.2.2.2.2.1]; decide
  · rw [code3_8_uni_ini_table_counts.2.2.2.2.2.2.2]; decide
  · rw [code3_8_gd_ini_table_counts.2.2.2.2.2.2.1]; decide
  · rw [code3_8_gd_ini_table_counts.2.2.2.2.2.2.2]; decide
  · rw [code3_7_uni_ini_table_counts.2.2.2.2.2.2.1]; decide
  · rw [code3_7_uni_ini_table_counts.2.2.2.2.2.2.2]; decide
  · rw [code3_7_gd_ini_table_counts.2.2.2.2.2.2.1]; decide
  · rw [code3_7_gd_ini_table_counts.2.2.2.2.2.2.2]; decide

end TableVerification

end Papers.arxiv_2305_00137
