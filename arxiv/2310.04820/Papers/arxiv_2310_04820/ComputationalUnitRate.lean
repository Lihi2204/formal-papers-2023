module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihua Deng, Hexiang Huang, Guobiao Weng,
   Qing Xiang, "The BCH Family of Storage Codes on Triangle-Free Graphs is of Unit Rate",
   arXiv:2310.04820 (v1), https://arxiv.org/abs/2310.04820. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04820.CayleyBCH
public import Papers.arxiv_2310_04820.ComputationalCert11
public import Papers.arxiv_2310_04820.ComputationalCert13
public import Papers.arxiv_2310_04820.ComputationalCert7
public import Papers.arxiv_2310_04820.PolynomialRank

import Mathlib.Tactic.NormNum

/-!
# Unit Rate for the Generalized BCH Families $F_7$, $F_{11}$, and $F_{13}$

This module combines the general polynomial-rank unit-rate criterion
(`isUnitRateFamily_of_polyRank_lt`) with the verified computational rank bounds for
`bchDiffPoly 7 ^ (2 ^ 6 - 1)`, `bchDiffPoly 11 ^ (2 ^ 7 - 1)`, and
`bchDiffPoly 13 ^ (2 ^ 7 - 1)` to prove that the generalized BCH storage code families
$F_7$, $F_{11}$, and $F_{13}$ are all of unit rate (Section 5 Corollary, `main.tex` L898–900).
For $F_7$ ($7 = 2^3 - 1$), it also records the infinite connected triangle-free subfamily
`{m : ℕ | 6 ≤ m ∧ Odd m}` via `bchGraph_connected` and `bchGraph_two_pow_sub_one_cliqueFree_iff`.

All results are proved under standard Lean axioms.

## Main declarations

- `F7_isUnitRateFamily`: `IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 7 m))`, plus
  connectedness and triangle-freeness of `bchGraph 7 m` for odd `m ≥ 7`.
- `F11_isUnitRateFamily`: `IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 11 m))`.
- `F13_isUnitRateFamily`: `IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 13 m))`.
- `generalized_bch_7_11_13_isUnitRateFamily`: combined Section 5 Corollary (L898–900).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.04820v1`), Section 5:
- Line 895–897: `polyRank_bchDiffPoly_seven`, `polyRank_bchDiffPoly_eleven`,
  `polyRank_bchDiffPoly_thirteen`.
- Corollary (L898–900): `F7_isUnitRateFamily`, `F11_isUnitRateFamily`, `F13_isUnitRateFamily`,
  `generalized_bch_7_11_13_isUnitRateFamily`.
-/

public section

namespace Papers.arxiv_2310_04820

open Filter

/-- Section 5 unit-rate theorem for `F_7`: the generalized BCH storage code family
`{bchStorageCode 7 m}` is of unit rate, and for every odd `m ≥ 7` the ambient graph
`bchGraph 7 m` is connected and triangle-free. -/
theorem F7_isUnitRateFamily :
    IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 7 m)) ∧
      (∀ m : ℕ, 7 ≤ m → Odd m → (bchGraph 7 m).Connected ∧ (bchGraph 7 m).CliqueFree 3) := by
  refine ⟨isUnitRateFamily_of_polyRank_lt (n := 7) (t := 6) (by decide) (by decide) ?_, ?_⟩
  · simpa using polyRank_bchDiffPoly_seven
  · intro m hm7 hm_odd
    have hpow : (7 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) + 1 := by
      have hm_le : (6 : ℝ) / 2 < (m : ℝ) / 2 := by
        have : (6 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 6 < m)
        linarith
      have h2pow : (2 : ℝ) ^ (3 : ℝ) < (2 : ℝ) ^ ((m : ℝ) / 2) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      linarith
    have hconn : (bchGraph 7 m).Connected :=
      bchGraph_connected (by decide) ⟨3, rfl⟩ (by omega) hpow
    have hcf : (bchGraph 7 m).CliqueFree 3 := by
      have hiff := bchGraph_two_pow_sub_one_cliqueFree_iff (r := 3) (m := m) (by decide) (by omega)
      rw [show (2 : ℕ) ^ 3 - 1 = 7 by decide, show (3 : ℕ) - 1 = 2 by decide] at hiff
      exact hiff.mpr (Nat.Coprime.symm (Nat.coprime_two_right.mpr hm_odd))
    exact ⟨hconn, hcf⟩

/-- Section 5 unit-rate theorem for `F_{11}`: `{bchStorageCode 11 m}` is of unit rate. -/
theorem F11_isUnitRateFamily :
    IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 11 m)) := by
  refine isUnitRateFamily_of_polyRank_lt (n := 11) (t := 7) (by decide) (by decide) ?_
  simpa using polyRank_bchDiffPoly_eleven

/-- Section 5 unit-rate theorem for `F_{13}`: `{bchStorageCode 13 m}` is of unit rate. -/
theorem F13_isUnitRateFamily :
    IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 13 m)) := by
  refine isUnitRateFamily_of_polyRank_lt (n := 13) (t := 7) (by decide) (by decide) ?_
  simpa using polyRank_bchDiffPoly_thirteen

/-- Section 5 Corollary (`main.tex` L898–900): the generalized BCH families
`F_7`, `F_{11}`, and `F_{13}` are all of unit rate. -/
theorem generalized_bch_7_11_13_isUnitRateFamily :
    IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 7 m)) ∧
      IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 11 m)) ∧
      IsUnitRateFamily (fun m ↦ codeRate (bchStorageCode 13 m)) :=
  ⟨F7_isUnitRateFamily.1, F11_isUnitRateFamily, F13_isUnitRateFamily⟩

end Papers.arxiv_2310_04820
