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
public import Papers.arxiv_2305_00137.CodeFamilyTableN8LB1

import Mathlib.Tactic.NormNum

/-! # Table II Individual `N_8` Bounds and Combined Table I–II Impossibility Proofs -/

public section

namespace Papers.arxiv_2305_00137

private theorem table2_n8_lb_uni_opt (A B C D) :
    let c := allOnesC4Set 7; let p := code3_7_uni_optPartA; let q := code3_7_uni_optPartB
    14756 ≤ lemma2N8Repaired c A B c C D 10 10 p q ∧
    lemma2N8Repaired c A B c C D 10 10 p q ≠ 2316 ∧
    lemma2N8Literal c A B c C D 10 10 p q ≠ 2316 := by
  have h := n8_lower_bound_of_s44 (n := 7) (m₁ := 2) (m₂ := 2) code3_7_uni_optIntA
    code3_7_uni_optIntB code3_7_uni_optPartA code3_7_uni_optPartB rfl rfl 119 2316
    (by decide) (by decide) (by omega) A B C D
  norm_num only at h; dsimp only; exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
private theorem table2_n8_lb_gd_opt (A B C D) :
    let c := allOnesC4Set 7; let p := code3_7_gd_optPartA; let q := code3_7_gd_optPartB
    17856 ≤ lemma2N8Repaired c A B c C D 10 10 p q ∧
    lemma2N8Repaired c A B c C D 10 10 p q ≠ 2466 ∧
    lemma2N8Literal c A B c C D 10 10 p q ≠ 2466 := by
  have h := n8_lower_bound_of_s44 (n := 7) (m₁ := 2) (m₂ := 2) code3_7_gd_optIntA
    code3_7_gd_optIntB code3_7_gd_optPartA code3_7_gd_optPartB rfl rfl 144 2466
    (by decide) (by decide) (by omega) A B C D
  norm_num only at h; dsimp only; exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
private theorem table2_n8_lb_gd_m1 (A B C D) :
    let c := allOnesC4Set 7; let p := code3_7_gd_m1PartA; let q := code3_7_gd_m1PartB
    51832 ≤ lemma2N8Repaired c A B c C D 10 10 p q ∧
    lemma2N8Repaired c A B c C D 10 10 p q ≠ 30424 ∧
    lemma2N8Literal c A B c C D 10 10 p q ≠ 30424 := by
  have h := n8_lower_bound_of_s44 (n := 7) (m₁ := 1) (m₂ := 1) code3_7_gd_m1IntA
    code3_7_gd_m1IntB code3_7_gd_m1PartA code3_7_gd_m1PartB rfl rfl 418 30424
    (by decide) (by decide) (by omega) A B C D
  norm_num only at h; dsimp only; exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
private theorem table2_n8_lb_gd_m12 (A B C D) :
    let c := allOnesC4Set 7; let p := code3_7_gd_m12PartA; let q := code3_7_gd_m12PartB
    25668 ≤ lemma2N8Repaired c A B c C D 10 10 p q ∧
    lemma2N8Repaired c A B c C D 10 10 p q ≠ 8594 ∧
    lemma2N8Literal c A B c C D 10 10 p q ≠ 8594 := by
  have h := n8_lower_bound_of_s44 (n := 7) (m₁ := 1) (m₂ := 2) code3_7_gd_m12IntA
    code3_7_gd_m12IntB code3_7_gd_m12PartA code3_7_gd_m12PartB rfl rfl 207 8594
    (by decide) (by decide) (by omega) A B C D
  norm_num only at h; dsimp only; exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
private theorem table2_n8_lb_gd_m3 (A B C D) :
    let c := allOnesC4Set 7; let p := code3_7_gd_m3PartA; let q := code3_7_gd_m3PartB
    10044 ≤ lemma2N8Repaired c A B c C D 10 10 p q ∧ 20088 ≤ lemma2N8Literal c A B c C D 10 10 p q ∧
    380 < lemma2N8Repaired c A B c C D 10 10 p q ∧ 380 < lemma2N8Literal c A B c C D 10 10 p q ∧
    lemma2N8Repaired c A B c C D 10 10 p q ≠ 380 ∧ lemma2N8Literal c A B c C D 10 10 p q ≠ 380 := by
  have h := n8_lower_bound_of_s44 (n := 7) (m₁ := 3) (m₂ := 3) code3_7_gd_m3IntA
    code3_7_gd_m3IntB code3_7_gd_m3PartA code3_7_gd_m3PartB rfl rfl 81 380
    (by decide) (by decide) (by omega) A B C D
  norm_num only at h; dsimp only; exact h

/-- Lower-bound impossibility for Table II Code 7 (`3_7_gd_m3`, `380`) and Table I Code 7
(`3_8_gd_m3`, `1144`) (`SC_QLDPC_QuantumJournal.tex:1392, 1416`). -/
theorem table_code7_n8_lower_bound_impossible :
    (∀ C6A C8A C6B C8B, 10044 ≤ lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7)
        C6B C8B 10 10 code3_7_gd_m3PartA code3_7_gd_m3PartB ∧
      20088 ≤ lemma2N8Literal (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m3PartA code3_7_gd_m3PartB ∧
      380 < lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m3PartA code3_7_gd_m3PartB ∧
      380 < lemma2N8Literal (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m3PartA code3_7_gd_m3PartB) ∧
    (∀ C6A C8A C6B C8B, 17856 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8)
        C6B C8B 10 10 code3_8_gd_m3PartA code3_8_gd_m3PartB ∧
      35712 ≤ lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ∧
      1144 < lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ∧
      1144 < lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB) :=
  ⟨fun A B C D ↦ let h := table2_n8_lb_gd_m3 A B C D; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
   fun A B C D ↦ let h := table1_n8_lb_gd_m3 A B C D; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

/-- Lower-bound impossibility for all 10 exact `N_8` entries in Tables I & II
(`SC_QLDPC_QuantumJournal.tex:1392, 1416`). -/
theorem table_all_ten_n8_lower_bound_impossible :
    (∀ C6A C8A C6B C8B, 30008 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8)
        C6B C8B 10 10 code3_8_uni_optPartA code3_8_uni_optPartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_uni_optPartA code3_8_uni_optPartB ≠ 5113 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_uni_optPartA code3_8_uni_optPartB ≠ 5113) ∧
    (∀ C6A C8A C6B C8B, 28396 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8)
        C6B C8B 10 10 code3_8_gd_optPartA code3_8_gd_optPartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_optPartA code3_8_gd_optPartB ≠ 5131 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_optPartA code3_8_gd_optPartB ≠ 5131) ∧
    (∀ C6A C8A C6B C8B, 94860 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8)
        C6B C8B 10 10 code3_8_gd_m1PartA code3_8_gd_m1PartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB ≠ 64585 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB ≠ 64585) ∧
    (∀ C6A C8A C6B C8B, 48856 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8)
        C6B C8B 10 10 code3_8_gd_m12PartA code3_8_gd_m12PartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m12PartA code3_8_gd_m12PartB ≠ 23266 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m12PartA code3_8_gd_m12PartB ≠ 23266) ∧
    (∀ C6A C8A C6B C8B, 17856 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8)
        C6B C8B 10 10 code3_8_gd_m3PartA code3_8_gd_m3PartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ≠ 1144 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ≠ 1144) ∧
    (∀ C6A C8A C6B C8B, 14756 ≤ lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7)
        C6B C8B 10 10 code3_7_uni_optPartA code3_7_uni_optPartB ∧
      lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_uni_optPartA code3_7_uni_optPartB ≠ 2316 ∧
      lemma2N8Literal (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_uni_optPartA code3_7_uni_optPartB ≠ 2316) ∧
    (∀ C6A C8A C6B C8B, 17856 ≤ lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7)
        C6B C8B 10 10 code3_7_gd_optPartA code3_7_gd_optPartB ∧
      lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_optPartA code3_7_gd_optPartB ≠ 2466 ∧
      lemma2N8Literal (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_optPartA code3_7_gd_optPartB ≠ 2466) ∧
    (∀ C6A C8A C6B C8B, 51832 ≤ lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7)
        C6B C8B 10 10 code3_7_gd_m1PartA code3_7_gd_m1PartB ∧
      lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m1PartA code3_7_gd_m1PartB ≠ 30424 ∧
      lemma2N8Literal (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m1PartA code3_7_gd_m1PartB ≠ 30424) ∧
    (∀ C6A C8A C6B C8B, 25668 ≤ lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7)
        C6B C8B 10 10 code3_7_gd_m12PartA code3_7_gd_m12PartB ∧
      lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m12PartA code3_7_gd_m12PartB ≠ 8594 ∧
      lemma2N8Literal (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m12PartA code3_7_gd_m12PartB ≠ 8594) ∧
    (∀ C6A C8A C6B C8B, 10044 ≤ lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7)
        C6B C8B 10 10 code3_7_gd_m3PartA code3_7_gd_m3PartB ∧
      lemma2N8Repaired (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m3PartA code3_7_gd_m3PartB ≠ 380 ∧
      lemma2N8Literal (allOnesC4Set 7) C6A C8A (allOnesC4Set 7) C6B C8B 10 10
        code3_7_gd_m3PartA code3_7_gd_m3PartB ≠ 380) :=
  ⟨table1_n8_lb_uni_opt, table1_n8_lb_gd_opt, table1_n8_lb_gd_m1, table1_n8_lb_gd_m12,
   fun A B C D ↦ let h := table1_n8_lb_gd_m3 A B C D; ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
   table2_n8_lb_uni_opt, table2_n8_lb_gd_opt, table2_n8_lb_gd_m1, table2_n8_lb_gd_m12,
   fun A B C D ↦ let h := table2_n8_lb_gd_m3 A B C D; ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

end Papers.arxiv_2305_00137
