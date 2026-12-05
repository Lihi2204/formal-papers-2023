module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby Kumari, Jai Gopal Pandey, Abhijit
   Karmakar, "An RTL Implementation of the Data Encryption Standard (DES)", arXiv:2301.05530,
   https://arxiv.org/abs/2301.05530. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05530.Tables

/-!
# Formalization Notes: Verification of Printed Table Discrepancies in `arXiv:2301.05530`

This module encodes the literal 8×8 tables printed in `main.tex`
(Tables II–VII) and provides compiling counterexample theorems under standard Lean axioms showing
where each printed table departs from the standard FIPS 46-3 tables actually used in the paper's
prose definitions and worked numerical trace (§5–§6):

1. **Table II (`Tab:Final Permutation`, `main.tex:651–666`)**: entry `(6, 3)` (`main.tex:662`) is
   printed as `53` instead of `43`, so the literal table is non-injective, omits bit `43`, and
   fails to invert Table I (`IP`) on bit `43` (`printedTableII_not_leftInverse_ip`).
2. **Table III ("Expansion Permutation", `main.tex:690–704`)**: columns `1–6` match `expandTable`
   (`printedTableIII_first6Cols_eq_expandTable`), while stray columns `7–8` contain out-of-range
   indices `57..64 > 32` (`printedTableIII_has_outOfRange_entry`).
3. **Table IV ("Straight Permutation Table", `main.tex:728–742`)**: rows `1–4` match `pBoxTable`
   (`printedTableIV_first4Rows_eq_pBoxTable`), while stray rows `5–8` contain out-of-range indices
   `57..60 > 32` (`printedTableIV_has_outOfRange_entry`).
4. **Table V ("Permuted Choice-1", `main.tex:760–774`)**: columns `1–7` match `pc1Table`
   (`printedTableV_first7Cols_eq_pc1Table`), while stray column `8` duplicates entries from
   columns `1–7` (`printedTableV_not_injective`).
5. **Table VI ("Permuted choice-2", `main.tex:861–875`)**: columns `1–6` match `pc2Table`
   (`printedTableVI_first6Cols_eq_pc2Table`), while stray columns `7–8` duplicate entries from
   columns `1–6` (`printedTableVI_not_injective`).
6. **Table VII ("Permutation", `main.tex:966–980`)**: columns `1–4` match `pBoxTable` except row 7
   col 2 (`main.tex:977`) is printed as `23` instead of `13`, making the 32-entry left block
   non-injective and omitting bit `13` (`printedTableVIILeft4_not_injective`,
   `printedTableVIILeft4_omits_bit13`), while stray columns `5–8` contain values `33..55 > 32`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_05530

open Cslib

/-! ### Table II: Printed Final Permutation (`main.tex:651–666`) -/

/-- Literal 1-indexed entries of printed Table II (`Tab:Final Permutation`, `main.tex:657–664`),
where row 6 col 3 (`main.tex:662`) prints `53` instead of `43`. -/
@[expose] def printedTableIIRaw : Array ℕ :=
  #[40, 8, 48, 16, 56, 24, 64, 32,
    39, 7, 47, 15, 55, 23, 63, 31,
    38, 6, 46, 14, 54, 22, 62, 30,
    37, 5, 45, 13, 53, 21, 61, 29,
    36, 4, 44, 12, 52, 20, 60, 28,
    35, 3, 53, 11, 51, 19, 59, 27,
    34, 2, 42, 10, 50, 18, 58, 26,
    33, 1, 41, 9,  49, 17, 57, 25]

/-- 0-indexed index map of printed Table II (`main.tex:651–666`). -/
@[expose] def printedTableII : Fin 64 → Fin 64 := tableIdxNZ printedTableIIRaw

/-- Printed Table II is not injective: positions `28` (row 4 col 5) and `42` (row 6 col 3) both
map to 0-index `52` (1-indexed bit `53`). -/
theorem printedTableII_not_injective : ¬ Function.Injective printedTableII := by
  intro hinj
  have heq : printedTableII ⟨28, by omega⟩ = printedTableII ⟨42, by omega⟩ := by decide
  have hne : (⟨28, by omega⟩ : Fin 64) ≠ ⟨42, by omega⟩ := by decide
  exact hne (hinj heq)

/-- Printed Table II omits 1-indexed bit `43` (0-index `42`). -/
theorem printedTableII_omits_bit43 (i : Fin 64) : printedTableII i ≠ ⟨42, by omega⟩ := by
  revert i; decide

/-- Printed Table II fails to be a left inverse of Table I (`desInitialPerm`), witnessed by the
single-bit indicator block at 1-indexed bit `43` (0-index `42`). -/
theorem printedTableII_not_leftInverse_ip :
    ¬ Function.LeftInverse (applyBitTable printedTableII) desInitialPerm := by
  intro hinv
  let e43 : BitString 64 := fun j => decide (j.val = 42)
  have h42 := congrFun (hinv e43) ⟨42, by omega⟩
  have hlhs : applyBitTable printedTableII (desInitialPerm e43) ⟨42, by omega⟩ = false := by
    rw [applyBitTable_apply, desInitialPerm_apply]
    decide
  have hrhs : e43 ⟨42, by omega⟩ = true := by decide
  rw [hlhs, hrhs] at h42
  exact Bool.noConfusion h42

/-- Printed Table II agrees with standard `fpTable` at every position except index `42`
(row 6 col 3, `main.tex:662`). -/
theorem printedTableII_eq_fpTable_of_ne (i : Fin 64) (hi : i ≠ ⟨42, by omega⟩) :
    printedTableII i = fpTable i := by
  revert i hi; decide

/-! ### Table III: Printed Expansion Permutation (`main.tex:690–704`) -/

/-- Literal 1-indexed 8×8 entries of printed Table III (`main.tex:695–702`). -/
@[expose] def printedTableIIIRaw : Array ℕ :=
  #[32, 1,  2,  3,  4,  5,  64, 32,
    4,  5,  6,  7,  8,  9,  63, 31,
    8,  9,  10, 11, 12, 13, 62, 30,
    12, 13, 14, 15, 16, 17, 61, 29,
    16, 17, 18, 19, 20, 21, 60, 28,
    20, 21, 22, 23, 24, 25, 59, 27,
    24, 25, 26, 27, 28, 29, 58, 26,
    28, 29, 30, 31, 32, 1,  57, 25]

/-- Columns `1–6` of printed Table III agree identically with `expandTable` (`Fin 48 → Fin 32`). -/
theorem printedTableIII_first6Cols_eq_expandTable (i : Fin 48) :
    printedTableIIIRaw.getD (8 * (i.val / 6) + i.val % 6) 0 = (expandTable i).val + 1 := by
  revert i; decide

/-- Printed Table III has stray entries exceeding `32` (for example row 1 col 7 equals `64`,
which cannot index a 32-bit half-block). -/
theorem printedTableIII_has_outOfRange_entry :
    ∃ idx : Fin 64, 32 < printedTableIIIRaw.getD idx.val 0 :=
  ⟨⟨6, by omega⟩, by decide⟩

/-! ### Table IV: Printed Straight Permutation Table (`main.tex:728–742`) -/

/-- Literal 1-indexed 8×8 entries of printed Table IV (`main.tex:733–740`). -/
@[expose] def printedTableIVRaw : Array ℕ :=
  #[16, 7,  20, 21, 29, 12, 28, 17,
    1,  15, 23, 26, 5,  18, 31, 10,
    2,  8,  24, 14, 32, 27, 3,  9,
    19, 13, 30, 6,  22, 11, 4,  25,
    16, 17, 18, 19, 20, 21, 60, 28,
    20, 21, 22, 23, 24, 25, 59, 27,
    24, 25, 26, 27, 28, 29, 58, 26,
    28, 29, 30, 31, 32, 1,  57, 25]

/-- Rows `1–4` of printed Table IV agree identically with `pBoxTable` (`Fin 32 → Fin 32`). -/
theorem printedTableIV_first4Rows_eq_pBoxTable (i : Fin 32) :
    printedTableIVRaw.getD i.val 0 = (pBoxTable i).val + 1 := by
  revert i; decide

/-- Rows `5–8` of printed Table IV contain stray entries exceeding `32` (e.g. row 5 col 7 equals
`60`). -/
theorem printedTableIV_has_outOfRange_entry :
    ∃ idx : Fin 64, 32 < printedTableIVRaw.getD idx.val 0 :=
  ⟨⟨38, by omega⟩, by decide⟩

/-! ### Table V: Printed Permuted Choice-1 (`main.tex:760–774`) -/

/-- Literal 1-indexed 8×8 entries of printed Table V (`main.tex:765–772`). -/
@[expose] def printedTableVRaw : Array ℕ :=
  #[57, 49, 41, 33, 25, 17, 9,  17,
    1,  58, 50, 42, 34, 26, 18, 10,
    10, 2,  59, 51, 43, 35, 27, 9,
    19, 11, 3,  60, 52, 44, 36, 25,
    63, 55, 47, 39, 31, 23, 15, 28,
    7,  62, 54, 46, 38, 30, 22, 27,
    14, 6,  61, 53, 45, 37, 29, 26,
    21, 13, 5,  28, 20, 12, 4,  25]

/-- Columns `1–7` of printed Table V agree identically with `pc1Table` (`Fin 56 → Fin 64`). -/
theorem printedTableV_first7Cols_eq_pc1Table (i : Fin 56) :
    printedTableVRaw.getD (8 * (i.val / 7) + i.val % 7) 0 = (pc1Table i).val + 1 := by
  revert i; decide

/-- Printed Table V as an 8×8 table is not injective: row 1 col 6 and stray row 1 col 8 both
contain `17`. -/
theorem printedTableV_not_injective :
    ¬ Function.Injective (fun idx : Fin 64 => printedTableVRaw.getD idx.val 0) := by
  intro hinj
  have heq : printedTableVRaw.getD (⟨5, by omega⟩ : Fin 64).val 0 =
      printedTableVRaw.getD (⟨7, by omega⟩ : Fin 64).val 0 := by decide
  have hne : (⟨5, by omega⟩ : Fin 64) ≠ ⟨7, by omega⟩ := by decide
  exact hne (hinj heq)

/-! ### Table VI: Printed Permuted Choice-2 (`main.tex:861–875`) -/

/-- Literal 1-indexed 8×8 entries of printed Table VI (`main.tex:866–873`). -/
@[expose] def printedTableVIRaw : Array ℕ :=
  #[14, 17, 11, 24, 1,  5,  9,  17,
    3,  28, 15, 6,  21, 10, 18, 10,
    23, 19, 12, 4,  26, 8,  27, 9,
    16, 7,  27, 20, 13, 2,  36, 25,
    41, 52, 31, 37, 47, 55, 15, 28,
    30, 40, 51, 45, 33, 48, 22, 27,
    44, 49, 39, 56, 34, 53, 29, 26,
    46, 42, 50, 36, 29, 32, 4,  25]

/-- Columns `1–6` of printed Table VI agree identically with `pc2Table` (`Fin 48 → Fin 56`). -/
theorem printedTableVI_first6Cols_eq_pc2Table (i : Fin 48) :
    printedTableVIRaw.getD (8 * (i.val / 6) + i.val % 6) 0 = (pc2Table i).val + 1 := by
  revert i; decide

/-- Printed Table VI as an 8×8 table is not injective: row 1 col 2 and stray row 1 col 8 both
contain `17`. -/
theorem printedTableVI_not_injective :
    ¬ Function.Injective (fun idx : Fin 64 => printedTableVIRaw.getD idx.val 0) := by
  intro hinj
  have heq : printedTableVIRaw.getD (⟨1, by omega⟩ : Fin 64).val 0 =
      printedTableVIRaw.getD (⟨7, by omega⟩ : Fin 64).val 0 := by decide
  have hne : (⟨1, by omega⟩ : Fin 64) ≠ ⟨7, by omega⟩ := by decide
  exact hne (hinj heq)

/-! ### Table VII: Printed Round Permutation Table (`main.tex:966–980`) -/

/-- Literal 1-indexed 8×8 entries of printed Table VII (`main.tex:971–978`). -/
@[expose] def printedTableVIIRaw : Array ℕ :=
  #[16, 7,  20, 21, 1,  5,  9,  17,
    29, 12, 28, 17, 21, 10, 18, 10,
    1,  15, 23, 26, 26, 8,  27, 9,
    5,  18, 31, 10, 13, 2,  36, 25,
    2,  8,  24, 14, 47, 55, 15, 28,
    32, 27, 3,  9,  33, 48, 22, 27,
    19, 23, 30, 6,  34, 53, 29, 26,
    22, 11, 4,  25, 29, 32, 4,  25]

/-- Left 4 columns (32 entries, 0-indexed) of printed Table VII (`main.tex:971–978`), where
row 7 col 2 (`main.tex:977`, index `25`) prints `23` instead of `13`. -/
@[expose] def printedTableVIILeft4 (i : Fin 32) : Fin 32 :=
  let v := printedTableVIIRaw.getD (8 * (i.val / 4) + i.val % 4) 1 - 1
  if h : v < 32 then ⟨v, h⟩ else ⟨0, by omega⟩

/-- The 32-entry left block of printed Table VII is not injective: positions `10` (row 3 col 3)
and `25` (row 7 col 2) both map to 0-index `22` (1-indexed bit `23`). -/
theorem printedTableVIILeft4_not_injective : ¬ Function.Injective printedTableVIILeft4 := by
  intro hinj
  have heq : printedTableVIILeft4 ⟨10, by omega⟩ = printedTableVIILeft4 ⟨25, by omega⟩ := by decide
  have hne : (⟨10, by omega⟩ : Fin 32) ≠ ⟨25, by omega⟩ := by decide
  exact hne (hinj heq)

/-- The 32-entry left block of printed Table VII omits 1-indexed bit `13` (0-index `12`). -/
theorem printedTableVIILeft4_omits_bit13 (i : Fin 32) :
    printedTableVIILeft4 i ≠ ⟨12, by omega⟩ := by
  revert i; decide

/-- The right 4 columns of printed Table VII contain stray entries exceeding `32` (e.g. row 5
col 6 equals `55`). -/
theorem printedTableVII_has_outOfRange_entry :
    ∃ idx : Fin 64, 32 < printedTableVIIRaw.getD idx.val 0 :=
  ⟨⟨37, by omega⟩, by decide⟩

end Papers.arxiv_2301_05530
