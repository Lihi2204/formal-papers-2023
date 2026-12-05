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
# Table I Individual `N_8` Lower-Bound Impossibility Theorems

Separate per-code `s_{44}` lower-bound impossibility theorems for all five Table I (`3_8_*`)
codes with exact printed `N_8` entries (`SC_QLDPC_QuantumJournal.tex:1392`), under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2305_00137

/-- Lower-bound impossibility for Table I Code 1 (`3_8_uni_opt`, printed `N_8 = 5113`). -/
theorem table1_n8_lb_uni_opt :
    ∀ C6A C8A C6B C8B,
      30008 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_uni_optPartA code3_8_uni_optPartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_uni_optPartA code3_8_uni_optPartB ≠ 5113 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_uni_optPartA code3_8_uni_optPartB ≠ 5113 := by
  have h := n8_lower_bound_of_s44 (n := 8) (m₁ := 2) (m₂ := 2)
    code3_8_uni_optIntA code3_8_uni_optIntB code3_8_uni_optPartA code3_8_uni_optPartB
    rfl rfl 242 5113 (by decide) (by decide) (by omega)
  norm_num only at h
  exact fun A B C D ↦ ⟨(h A B C D).1, (h A B C D).2.2.2.2.1, (h A B C D).2.2.2.2.2⟩

/-- Lower-bound impossibility for Table I Code 3 (`3_8_gd_opt`, printed `N_8 = 5131`). -/
theorem table1_n8_lb_gd_opt :
    ∀ C6A C8A C6B C8B,
      28396 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_optPartA code3_8_gd_optPartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_optPartA code3_8_gd_optPartB ≠ 5131 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_optPartA code3_8_gd_optPartB ≠ 5131 := by
  have h := n8_lower_bound_of_s44 (n := 8) (m₁ := 2) (m₂ := 2)
    code3_8_gd_optIntA code3_8_gd_optIntB code3_8_gd_optPartA code3_8_gd_optPartB
    rfl rfl 229 5131 (by decide) (by decide) (by omega)
  norm_num only at h
  exact fun A B C D ↦ ⟨(h A B C D).1, (h A B C D).2.2.2.2.1, (h A B C D).2.2.2.2.2⟩

/-- Lower-bound impossibility for Table I Code 5 (`3_8_gd_m1`, printed `N_8 = 64585`). -/
theorem table1_n8_lb_gd_m1 :
    ∀ C6A C8A C6B C8B,
      94860 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB ≠ 64585 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB ≠ 64585 := by
  have h := n8_lower_bound_of_s44 (n := 8) (m₁ := 1) (m₂ := 1)
    code3_8_gd_m1IntA code3_8_gd_m1IntB code3_8_gd_m1PartA code3_8_gd_m1PartB
    rfl rfl 765 64585 (by decide) (by decide) (by omega)
  norm_num only at h
  exact fun A B C D ↦ ⟨(h A B C D).1, (h A B C D).2.2.2.2.1, (h A B C D).2.2.2.2.2⟩

/-- Lower-bound impossibility for Table I Code 6 (`3_8_gd_m12`, printed `N_8 = 23266`). -/
theorem table1_n8_lb_gd_m12 :
    ∀ C6A C8A C6B C8B,
      48856 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m12PartA code3_8_gd_m12PartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m12PartA code3_8_gd_m12PartB ≠ 23266 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m12PartA code3_8_gd_m12PartB ≠ 23266 := by
  have h := n8_lower_bound_of_s44 (n := 8) (m₁ := 1) (m₂ := 2)
    code3_8_gd_m12IntA code3_8_gd_m12IntB code3_8_gd_m12PartA code3_8_gd_m12PartB
    rfl rfl 394 23266 (by decide) (by decide) (by omega)
  norm_num only at h
  exact fun A B C D ↦ ⟨(h A B C D).1, (h A B C D).2.2.2.2.1, (h A B C D).2.2.2.2.2⟩

/-- Lower-bound impossibility for Table I Code 7 (`3_8_gd_m3`, printed `N_8 = 1144`). -/
theorem table1_n8_lb_gd_m3 :
    ∀ C6A C8A C6B C8B,
      17856 ≤ lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ∧
      35712 ≤ lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ∧
      1144 < lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ∧
      1144 < lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ∧
      lemma2N8Repaired (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ≠ 1144 ∧
      lemma2N8Literal (allOnesC4Set 8) C6A C8A (allOnesC4Set 8) C6B C8B 10 10
        code3_8_gd_m3PartA code3_8_gd_m3PartB ≠ 1144 := by
  have h := n8_lower_bound_of_s44 (n := 8) (m₁ := 3) (m₂ := 3)
    code3_8_gd_m3IntA code3_8_gd_m3IntB code3_8_gd_m3PartA code3_8_gd_m3PartB
    rfl rfl 144 1144 (by decide) (by decide) (by omega)
  norm_num only at h
  exact h

end Papers.arxiv_2305_00137
