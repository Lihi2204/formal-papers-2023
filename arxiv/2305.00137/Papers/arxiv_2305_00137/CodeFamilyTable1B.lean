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

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Table I Cycle-Count Verification (Part B: `3_8_gd_m1`, `3_8_gd_m12`, `3_8_gd_m3`, Summary)

Exact machine-checked `N_4`, `N_6`, `N_8^rep`, and `N_8^lit` verification under Lemma 2 eq. (61)
(`eqn: count cycles sc HGP`, `SC_QLDPC_QuantumJournal.tex:1107-1119`) for the remaining three
Table I (`[[7300, >= 2500]]`) codes (`SC_QLDPC_QuantumJournal.tex:1370-1398`; partitioning
matrices `graph/constructions.tex:53-91`), structural parity impossibility for `3_8_gd_m1`, and the
combined Table I summary, under standard Lean axioms:

- `code3_8_gd_m1_table_counts` (`3_8_gd_m1`, Code 5)
- `code3_8_gd_m12_table_counts` (`3_8_gd_m12`, Code 6)
- `code3_8_gd_m3_table_counts` (`3_8_gd_m3`, Code 7)
- `code3_8_gd_m1_table_n8_parity_impossible` (odd `64585` vs. even eq. (61) parity)
- `table1_all_verified` (combined 7-code Table I summary)
-/

public section

namespace Papers.arxiv_2305_00137

open scoped BigOperators

section Table1B

/-- **Table I Code 5 (`3_8_gd_m1`, `graph/constructions.tex:53-64`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 583` (matching `SC_QLDPC_QuantumJournal.tex`
Table I, `:1390-1391`), `0`-sum 8-cycle counts `(221, 225)`, and eq. (61) counts
`N_8^rep = 137926`, `N_8^lit = 232786` (Table I `:1392` prints `64585`). -/
theorem code3_8_gd_m1_table_counts :
    let C4 := allOnesC4Set 8; let C6 := allOnesC6Set 8; let C8 := allOnesC8ESSet 8
    countAltModZero C4 10 10 code3_8_gd_m1PartA = 0 ∧
    countAltModZero C4 10 10 code3_8_gd_m1PartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_8_gd_m1PartA code3_8_gd_m1PartB = 583 ∧
    countAltModZero C8 10 10 code3_8_gd_m1PartA = 221 ∧
    countAltModZero C8 10 10 code3_8_gd_m1PartB = 225 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m1PartA code3_8_gd_m1PartB = 137926 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m1PartA code3_8_gd_m1PartB =
      232786 := by
  have h := eval_pair_counts (n := 8) (m₁ := 1) (m₂ := 1)
    code3_8_gd_m1IntA code3_8_gd_m1IntB code3_8_gd_m1PartA code3_8_gd_m1PartB rfl rfl
    0 0 27 26 221 225 765
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Table I Code 6 (`3_8_gd_m12`, `graph/constructions.tex:66-77`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 198` (matching `SC_QLDPC_QuantumJournal.tex`
Table I, `:1390-1391`), `0`-sum 8-cycle counts `(113, 121)`, and eq. (61) counts
`N_8^rep = 64390`, `N_8^lit = 113246` (Table I `:1392` prints `23266`). -/
theorem code3_8_gd_m12_table_counts :
    let C4 := allOnesC4Set 8; let C6 := allOnesC6Set 8; let C8 := allOnesC8ESSet 8
    countAltModZero C4 10 10 code3_8_gd_m12PartA = 0 ∧
    countAltModZero C4 10 10 code3_8_gd_m12PartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_8_gd_m12PartA code3_8_gd_m12PartB = 198 ∧
    countAltModZero C8 10 10 code3_8_gd_m12PartA = 113 ∧
    countAltModZero C8 10 10 code3_8_gd_m12PartB = 121 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m12PartA code3_8_gd_m12PartB = 64390 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m12PartA code3_8_gd_m12PartB =
      113246 := by
  have h := eval_pair_counts (n := 8) (m₁ := 1) (m₂ := 2)
    code3_8_gd_m12IntA code3_8_gd_m12IntB code3_8_gd_m12PartA code3_8_gd_m12PartB rfl rfl
    0 0 10 8 113 121 394
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Table I Code 7 (`3_8_gd_m3`, `graph/constructions.tex:79-90`)**: `0`-alternating-sum
4-cycle counts `(0, 0)` (`N_4 = 0`), Lemma 2 `N_6 = 0` (matching `SC_QLDPC_QuantumJournal.tex`
Table I, `:1390-1391`), `0`-sum 8-cycle counts `(49, 39)`, and eq. (61) counts
`N_8^rep = 18824`, `N_8^lit = 36680` (Table I `:1392` prints `1144`). -/
theorem code3_8_gd_m3_table_counts :
    let C4 := allOnesC4Set 8; let C6 := allOnesC6Set 8; let C8 := allOnesC8ESSet 8
    countAltModZero C4 10 10 code3_8_gd_m3PartA = 0 ∧
    countAltModZero C4 10 10 code3_8_gd_m3PartB = 0 ∧
    lemma2N6 C6 C6 10 10 code3_8_gd_m3PartA code3_8_gd_m3PartB = 0 ∧
    countAltModZero C8 10 10 code3_8_gd_m3PartA = 49 ∧
    countAltModZero C8 10 10 code3_8_gd_m3PartB = 39 ∧
    lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m3PartA code3_8_gd_m3PartB = 18824 ∧
    lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m3PartA code3_8_gd_m3PartB =
      36680 := by
  have h := eval_pair_counts (n := 8) (m₁ := 3) (m₂ := 3)
    code3_8_gd_m3IntA code3_8_gd_m3IntB code3_8_gd_m3PartA code3_8_gd_m3PartB rfl rfl
    0 0 0 0 49 39 144
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num only at h
  exact ⟨h.1.1, h.1.2, h.2.2.2.1, h.2.2.1.1, h.2.2.1.2, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Structural parity impossibility for Table I Code 5 (`3_8_gd_m1`,
`SC_QLDPC_QuantumJournal.tex:1392`)**: for any cycle sets `C8A, C8B` whose `0`-sum counts satisfy
`Even (n8A + n8B)` (including `allOnesC8ESSet 8`, where `221 + 225 = 446`), and any
`C4A, C6A, C4B, C6B`, both `lemma2N8Repaired` and `lemma2N8Literal` are even and therefore cannot
equal the printed odd entry `64585`. -/
theorem code3_8_gd_m1_table_n8_parity_impossible
    (C4A : Finset (CycleCandidate (allOnesMatrix 3 8) 2))
    (C6A : Finset (CycleCandidate (allOnesMatrix 3 8) 3))
    (C8A : Finset (CycleCandidate (allOnesMatrix 3 8) 4))
    (C4B : Finset (CycleCandidate (allOnesMatrix 3 8) 2))
    (C6B : Finset (CycleCandidate (allOnesMatrix 3 8) 3))
    (C8B : Finset (CycleCandidate (allOnesMatrix 3 8) 4))
    (heven : Even (countAltModZero C8A 10 10 code3_8_gd_m1PartA +
      countAltModZero C8B 10 10 code3_8_gd_m1PartB)) :
    Even (lemma2N8Repaired C4A C6A C8A C4B C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB) ∧
      Even (lemma2N8Literal C4A C6A C8A C4B C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB) ∧
      lemma2N8Repaired C4A C6A C8A C4B C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB ≠ 64585 ∧
      lemma2N8Literal C4A C6A C8A C4B C6B C8B 10 10
        code3_8_gd_m1PartA code3_8_gd_m1PartB ≠ 64585 := by
  rcases heven with ⟨k, hk⟩
  have hlead : countAltModZero C8A 10 10 code3_8_gd_m1PartA * (8 + 3) +
      countAltModZero C8B 10 10 code3_8_gd_m1PartB * (8 + 3) = 2 * (11 * k) := by
    calc countAltModZero C8A 10 10 code3_8_gd_m1PartA * (8 + 3) +
          countAltModZero C8B 10 10 code3_8_gd_m1PartB * (8 + 3)
        = (countAltModZero C8A 10 10 code3_8_gd_m1PartA +
            countAltModZero C8B 10 10 code3_8_gd_m1PartB) * 11 := by ring
      _ = (k + k) * 11 := by rw [hk]
      _ = 2 * (11 * k) := by ring
  have hrep : Even (lemma2N8Repaired C4A C6A C8A C4B C6B C8B 10 10
      code3_8_gd_m1PartA code3_8_gd_m1PartB) := by
    rw [lemma2N8Repaired_def, hlead]
    refine ⟨11 * k + 15 * (countAltModZero C6A 10 10 code3_8_gd_m1PartA *
        numEdges (allOnesMatrix 3 8) +
        countAltModZero C6B 10 10 code3_8_gd_m1PartB * numEdges (allOnesMatrix 3 8)) +
      62 * ∑ v : ZMod 10 × ZMod 10,
        countAltModVal C4A 10 10 code3_8_gd_m1PartA v *
          (countAltModVal C4B 10 10 code3_8_gd_m1PartB v +
            countAltModVal C4B 10 10 code3_8_gd_m1PartB (-v)), ?_⟩
    ring
  have hlit : Even (lemma2N8Literal C4A C6A C8A C4B C6B C8B 10 10
      code3_8_gd_m1PartA code3_8_gd_m1PartB) := by
    rw [lemma2N8Literal_def, hlead]
    refine ⟨11 * k + 15 * (countAltModZero C6A 10 10 code3_8_gd_m1PartA *
        numEdges (allOnesMatrix 3 8) +
        countAltModZero C6B 10 10 code3_8_gd_m1PartB * numEdges (allOnesMatrix 3 8)) +
      62 * (2 * countAltModVal C4A 10 10 code3_8_gd_m1PartA (0, 0) *
          countAltModVal C4B 10 10 code3_8_gd_m1PartB (0, 0) +
        ∑ v ∈ (Finset.univ.erase (0, 0) : Finset (ZMod 10 × ZMod 10)),
          (countAltModVal C4A 10 10 code3_8_gd_m1PartA v +
            countAltModVal C4A 10 10 code3_8_gd_m1PartA (-v)) *
            (countAltModVal C4B 10 10 code3_8_gd_m1PartB v +
              countAltModVal C4B 10 10 code3_8_gd_m1PartB (-v))), ?_⟩
    ring
  have hodd : ¬Even (64585 : ℕ) := by decide
  exact ⟨hrep, hlit, fun h ↦ hodd (h ▸ hrep), fun h ↦ hodd (h ▸ hlit)⟩

/-- Summary verification bundling all 7 Table I (`[[7300, >= 2500]]`) code count theorems
(`N_4`, `N_6`, `N_8^rep`, `N_8^lit`). -/
theorem table1_all_verified :
    let C4 := allOnesC4Set 8; let C6 := allOnesC6Set 8; let C8 := allOnesC8ESSet 8
    ((countAltModZero C4 10 10 code3_8_uni_optPartA = 0 ∧
      countAltModZero C4 10 10 code3_8_uni_optPartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_8_uni_optPartA code3_8_uni_optPartB = 11 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_uni_optPartA code3_8_uni_optPartB =
        32301 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_uni_optPartA code3_8_uni_optPartB =
        62309) ∧
     ((countAltModZero C4 10 10 code3_8_uni_iniPartA +
        countAltModZero C4 10 10 code3_8_uni_iniPartB) * 11 = 110 ∧
      lemma2N6 C6 C6 10 10 code3_8_uni_iniPartA code3_8_uni_iniPartB = 264 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_uni_iniPartA code3_8_uni_iniPartB =
        66380 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_uni_iniPartA code3_8_uni_iniPartB =
        108292) ∧
     (countAltModZero C4 10 10 code3_8_gd_optPartA = 0 ∧
      countAltModZero C4 10 10 code3_8_gd_optPartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_8_gd_optPartA code3_8_gd_optPartB = 11 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_optPartA code3_8_gd_optPartB =
        30777 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_optPartA code3_8_gd_optPartB =
        59173) ∧
     ((countAltModZero C4 10 10 code3_8_gd_iniPartA +
        countAltModZero C4 10 10 code3_8_gd_iniPartB) * 11 = 66 ∧
      lemma2N6 C6 C6 10 10 code3_8_gd_iniPartA code3_8_gd_iniPartB = 143 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_iniPartA code3_8_gd_iniPartB =
        46959 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_iniPartA code3_8_gd_iniPartB =
        80935) ∧
     (countAltModZero C4 10 10 code3_8_gd_m1PartA = 0 ∧
      countAltModZero C4 10 10 code3_8_gd_m1PartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_8_gd_m1PartA code3_8_gd_m1PartB = 583 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m1PartA code3_8_gd_m1PartB = 137926 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m1PartA code3_8_gd_m1PartB = 232786) ∧
     (countAltModZero C4 10 10 code3_8_gd_m12PartA = 0 ∧
      countAltModZero C4 10 10 code3_8_gd_m12PartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_8_gd_m12PartA code3_8_gd_m12PartB = 198 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m12PartA code3_8_gd_m12PartB =
        64390 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m12PartA code3_8_gd_m12PartB =
        113246) ∧
     (countAltModZero C4 10 10 code3_8_gd_m3PartA = 0 ∧
      countAltModZero C4 10 10 code3_8_gd_m3PartB = 0 ∧
      lemma2N6 C6 C6 10 10 code3_8_gd_m3PartA code3_8_gd_m3PartB = 0 ∧
      lemma2N8Repaired C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m3PartA code3_8_gd_m3PartB = 18824 ∧
      lemma2N8Literal C4 C6 C8 C4 C6 C8 10 10 code3_8_gd_m3PartA code3_8_gd_m3PartB = 36680)) :=
  ⟨⟨code3_8_uni_opt_table_counts.1, code3_8_uni_opt_table_counts.2.1,
    code3_8_uni_opt_table_counts.2.2.1, code3_8_uni_opt_table_counts.2.2.2.2.2.1,
    code3_8_uni_opt_table_counts.2.2.2.2.2.2⟩,
   ⟨code3_8_uni_ini_table_counts.2.2.1, code3_8_uni_ini_table_counts.2.2.2.1,
    code3_8_uni_ini_table_counts.2.2.2.2.2.2.1, code3_8_uni_ini_table_counts.2.2.2.2.2.2.2⟩,
   ⟨code3_8_gd_opt_table_counts.1, code3_8_gd_opt_table_counts.2.1,
    code3_8_gd_opt_table_counts.2.2.1, code3_8_gd_opt_table_counts.2.2.2.2.2.1,
    code3_8_gd_opt_table_counts.2.2.2.2.2.2⟩,
   ⟨code3_8_gd_ini_table_counts.2.2.1, code3_8_gd_ini_table_counts.2.2.2.1,
    code3_8_gd_ini_table_counts.2.2.2.2.2.2.1, code3_8_gd_ini_table_counts.2.2.2.2.2.2.2⟩,
   ⟨code3_8_gd_m1_table_counts.1, code3_8_gd_m1_table_counts.2.1,
    code3_8_gd_m1_table_counts.2.2.1, code3_8_gd_m1_table_counts.2.2.2.2.2.1,
    code3_8_gd_m1_table_counts.2.2.2.2.2.2⟩,
   ⟨code3_8_gd_m12_table_counts.1, code3_8_gd_m12_table_counts.2.1,
    code3_8_gd_m12_table_counts.2.2.1, code3_8_gd_m12_table_counts.2.2.2.2.2.1,
    code3_8_gd_m12_table_counts.2.2.2.2.2.2⟩,
   ⟨code3_8_gd_m3_table_counts.1, code3_8_gd_m3_table_counts.2.1,
    code3_8_gd_m3_table_counts.2.2.1, code3_8_gd_m3_table_counts.2.2.2.2.2.1,
    code3_8_gd_m3_table_counts.2.2.2.2.2.2⟩⟩

end Table1B

end Papers.arxiv_2305_00137
