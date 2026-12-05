module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Liu, Mengting Wang, Zixian Li,
   "Quantum All-Subkeys-Recovery Attacks on 6-round Feistel-2* Structure Based on
   Multi-Equations Quantum Claw Finding", arXiv:2309.13548, https://arxiv.org/abs/2309.13548,
   DOI: https://doi.org/10.1007/s11128-023-03877-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13548.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# Application to 6-Round Simeck32/64 (Section 4.3)

Formal verification of Section 4.3 (`\label{subsec4.3}`, Tables 4–6 and eqs. (21)–(24)) of
arXiv:2309.13548 on 6-round Simeck32/64, including:

1. Exact bridge between the computable `BitVec 16` Simeck32/64 round function and the general
   `feistel2Star6` permutation on `Cslib.BitString 16`.
2. Machine-checked verification of discrepancies in the printed Tables 4 and 6 of Section 4.3
   (MSB flip in `R₁^(2)` of Table 4, mismatch between 6-round encryption and Table 6 rows 2–3,
   and failure of the claw equations on the printed Table 4 / Table 6 values).
3. Machine-checked verification of the repaired 6-round Simeck32/64 attack vectors (with
   `R₁^(2) = 0x7CDD` and exact 6-round ciphertexts), confirming the `(K₂', K₆)` claw,
   `K₅` matching equation, direct `K₄` and `K₁ ⊕ K₃` recovery, explicit coset key-equivalence
   witness, 4th-pair `K₁, K₂, K₃` recovery, and the exact qubit formula `132 + 98 * 2^(32/3)`.
-/

public section

namespace Papers.arxiv_2309_13548

open Cslib.BitString

/-- Simeck32/64 round function transported to `Cslib.BitString 16` via `equivBitVec`. -/
def simeckBitStringFn (x : Cslib.BitString 16) : Cslib.BitString 16 :=
  equivBitVec.symm (simeckRoundFn (equivBitVec x))

/-- One computable `BitVec 16` round of Simeck32/64: `(L, R) ↦ (R ^^^ f(L) ^^^ K, L)`. -/
@[expose] def simeckRoundBitVec (K : BitVec 16) (p : BitVec 16 × BitVec 16) :
    BitVec 16 × BitVec 16 :=
  (p.2 ^^^ simeckRoundFn p.1 ^^^ K, p.1)

/-- Six computable `BitVec 16` rounds of Simeck32/64 for subkeys `K : Fin 6 → BitVec 16`. -/
@[expose] def simeck6BitVec (K : Fin 6 → BitVec 16) (p : BitVec 16 × BitVec 16) :
    BitVec 16 × BitVec 16 :=
  simeckRoundBitVec (K 5) (simeckRoundBitVec (K 4) (simeckRoundBitVec (K 3)
    (simeckRoundBitVec (K 2) (simeckRoundBitVec (K 1) (simeckRoundBitVec (K 0) p)))))

/-- Equivalence between `BitString 16 × BitString 16` and `BitVec 16 × BitVec 16`. -/
def prodEquivBitVec16 : Cslib.BitString 16 × Cslib.BitString 16 ≃ BitVec 16 × BitVec 16 :=
  Equiv.prodCongr equivBitVec equivBitVec

theorem feistel2StarRoundEquiv_simeck_eq_bitVec (K : BitVec 16)
    (p : Cslib.BitString 16 × Cslib.BitString 16) :
    prodEquivBitVec16
        (feistel2StarRoundEquiv simeckBitStringFn (equivBitVec.symm K) p) =
      simeckRoundBitVec K (prodEquivBitVec16 p) := by
  rcases p with ⟨L, R⟩
  simp only [prodEquivBitVec16, Equiv.prodCongr_apply, Prod.map_apply,
    feistel2StarRoundEquiv_apply, simeckRoundBitVec, simeckBitStringFn,
    equivBitVec_add, Equiv.apply_symm_apply]

/-- The abstract 6-round Feistel-2* permutation `feistel2Star6` instantiated with
`simeckBitStringFn` agrees identically with computable `simeck6BitVec` under `equivBitVec`. -/
theorem feistel2Star6_simeck_eq_bitVec (K : Fin 6 → BitVec 16)
    (p : Cslib.BitString 16 × Cslib.BitString 16) :
    prodEquivBitVec16
        (feistel2Star6 (fun _ ↦ simeckBitStringFn) (fun i ↦ equivBitVec.symm (K i)) p) =
      simeck6BitVec K (prodEquivBitVec16 p) := by
  rw [feistel2Star6_eq_network]
  simp only [feistel2StarNetwork_cons, feistel2StarNetwork_nil,
    Equiv.trans_apply, Equiv.refl_apply, simeck6BitVec,
    feistel2StarRoundEquiv_simeck_eq_bitVec]

/-! ### Printed Section 4.3 test vectors (Tables 4, 5, 6) -/

/-- The target plaintext-selection constant `C = (FFEE)₁₆` (Section 4.3, line 507). -/
@[expose] def simeckConstC : BitVec 16 := 0xFFEE#16

/-- Printed plaintext inputs `(L₁^(i), R₁^(i))` from Table 4 (lines 523–525). -/
@[expose] def table4Plaintexts : Fin 3 → BitVec 16 × BitVec 16
  | ⟨0, _⟩ => (0xCDF5#16, 0xE8B4#16)
  | ⟨1, _⟩ => (0xC191#16, 0xFCDD#16)
  | ⟨2, _⟩ => (0xD0C4#16, 0x4EE7#16)

/-- Printed 6-round subkeys `k₁, ..., k₆` from Table 5 (lines 540–545). -/
@[expose] def table5Subkeys : Fin 6 → BitVec 16
  | ⟨0, _⟩ => 0xB0AE#16
  | ⟨1, _⟩ => 0xC7E9#16
  | ⟨2, _⟩ => 0xC3CE#16
  | ⟨3, _⟩ => 0xE6C3#16
  | ⟨4, _⟩ => 0x05A9#16
  | ⟨5, _⟩ => 0xFE40#16

/-- Printed ciphertext outputs `(L₇^(i), R₇^(i))` from Table 6 (lines 559–561). -/
@[expose] def table6Ciphertexts : Fin 3 → BitVec 16 × BitVec 16
  | ⟨0, _⟩ => (0xBE3A#16, 0x8ECF#16)
  | ⟨1, _⟩ => (0x79F4#16, 0x5174#16)
  | ⟨2, _⟩ => (0xB468#16, 0xCA34#16)

/-- Simeck32/64 encryption-side matching function `f_k(x₁)` on `BitVec 16` (eqs. (21)–(22)). -/
@[expose] def simeckAttackF (L₁ L₁' x₁ : BitVec 16) : BitVec 16 :=
  simeckRoundFn (L₁ ^^^ x₁) ^^^ simeckRoundFn (L₁' ^^^ x₁)

/-- Simeck32/64 decryption-side matching function `g_k(x₂)` on `BitVec 16` (eqs. (23)–(24)). -/
@[expose] def simeckAttackG (L₇ R₇ L₇' R₇' x₂ : BitVec 16) : BitVec 16 :=
  R₇ ^^^ R₇' ^^^ simeckRoundFn (L₇ ^^^ simeckRoundFn R₇ ^^^ x₂) ^^^
    simeckRoundFn (L₇' ^^^ simeckRoundFn R₇' ^^^ x₂)

/-- True equivalent subkey `K₁' = f(K₁ ⊕ C) = 0xD680` for Table 5 and `C = 0xFFEE`. -/
@[expose] def simeckTrueK1Prime : BitVec 16 :=
  simeckRoundFn (table5Subkeys 0 ^^^ simeckConstC)

/-- True equivalent subkey `K₂' = K₁' ⊕ K₂ = 0x1169` for Table 5 and `C = 0xFFEE`. -/
@[expose] def simeckTrueK2Prime : BitVec 16 :=
  simeckTrueK1Prime ^^^ table5Subkeys 1

theorem simeckTrueK1Prime_eq : simeckTrueK1Prime = 0xD680#16 := by decide

theorem simeckTrueK2Prime_eq : simeckTrueK2Prime = 0x1169#16 := by decide

/-! ### Verified discrepancies in printed Tables 4 and 6 -/

/-- Table 4 rows `i = 1` and `i = 3` satisfy `f(L₁^(i)) ⊕ R₁^(i) = 0xFFEE`. -/
theorem table4_rows13_satisfy_rule :
    simeckRoundFn (table4Plaintexts 0).1 ^^^ (table4Plaintexts 0).2 = simeckConstC ∧
    simeckRoundFn (table4Plaintexts 2).1 ^^^ (table4Plaintexts 2).2 = simeckConstC := by
  decide

/-- Table 4 row `i = 2` has its MSB flipped (`0xFCDD` vs `0x7CDD`), yielding `0x7FEE ≠ 0xFFEE`. -/
theorem table4_row2_discrepancy :
    simeckRoundFn (table4Plaintexts 1).1 ^^^ (table4Plaintexts 1).2 = 0x7FEE#16 ∧
    simeckRoundFn (table4Plaintexts 1).1 ^^^ (table4Plaintexts 1).2 ≠ simeckConstC := by
  decide

/-- Table 6 row `i = 1` matches 6-round Simeck32/64 encryption of Table 4 row `i = 1` under
Table 5 subkeys. -/
theorem table6_row1_matches_encryption :
    simeck6BitVec table5Subkeys (table4Plaintexts 0) = table6Ciphertexts 0 := by
  decide

/-- Table 6 rows `i = 2` and `i = 3` do not equal the 6-round Simeck32/64 encryption of Table 4
rows `i = 2, 3` under Table 5 subkeys. -/
theorem table6_rows23_discrepancy :
    simeck6BitVec table5Subkeys (table4Plaintexts 1) ≠ table6Ciphertexts 1 ∧
    simeck6BitVec table5Subkeys (table4Plaintexts 2) ≠ table6Ciphertexts 2 := by
  decide

/-- On the printed Table 4 / Table 6 values, `(K₂', K₆) = (0x1169, 0xFE40)` is not a claw of
`(f₁, g₁)` or `(f₂, g₂)`. -/
theorem printed_tables_true_keys_not_claw :
    simeckAttackF (table4Plaintexts 0).1 (table4Plaintexts 1).1 simeckTrueK2Prime ≠
      simeckAttackG (table6Ciphertexts 0).1 (table6Ciphertexts 0).2
        (table6Ciphertexts 1).1 (table6Ciphertexts 1).2 (table5Subkeys 5) ∧
    simeckAttackF (table4Plaintexts 0).1 (table4Plaintexts 2).1 simeckTrueK2Prime ≠
      simeckAttackG (table6Ciphertexts 0).1 (table6Ciphertexts 0).2
        (table6Ciphertexts 2).1 (table6Ciphertexts 2).2 (table5Subkeys 5) := by
  decide

/-! ### Repaired 6-round Simeck32/64 attack verification -/

/-- Repaired plaintext inputs fixing the MSB typo in `R₁^(2)` (`0x7CDD` in place of `0xFCDD`). -/
@[expose] def repairedPlaintexts : Fin 3 → BitVec 16 × BitVec 16
  | ⟨0, _⟩ => (0xCDF5#16, 0xE8B4#16)
  | ⟨1, _⟩ => (0xC191#16, 0x7CDD#16)
  | ⟨2, _⟩ => (0xD0C4#16, 0x4EE7#16)

/-- Exact 6-round Simeck32/64 ciphertexts of `repairedPlaintexts` under `table5Subkeys`. -/
@[expose] def repairedCiphertexts (i : Fin 3) : BitVec 16 × BitVec 16 :=
  simeck6BitVec table5Subkeys (repairedPlaintexts i)

theorem repairedCiphertexts_values :
    repairedCiphertexts 0 = (0xBE3A#16, 0x8ECF#16) ∧
    repairedCiphertexts 1 = (0x544D#16, 0xF9EA#16) ∧
    repairedCiphertexts 2 = (0x63CB#16, 0x541A#16) := by
  decide

/-- All three repaired plaintexts satisfy `f(L₁^(i)) ⊕ R₁^(i) = 0xFFEE`. -/
theorem repairedPlaintexts_satisfy_rule :
    ∀ i : Fin 3,
      simeckRoundFn (repairedPlaintexts i).1 ^^^ (repairedPlaintexts i).2 = simeckConstC := by
  decide

/-- On the repaired Simeck32/64 pairs, `(K₂', K₆) = (0x1169, 0xFE40)` is a genuine
multi-equation claw satisfying both `f₁(K₂') = g₁(K₆)` and `f₂(K₂') = g₂(K₆)`. -/
theorem simeck_repaired_is_multi_claw :
    simeckAttackF (repairedPlaintexts 0).1 (repairedPlaintexts 1).1 simeckTrueK2Prime =
      simeckAttackG (repairedCiphertexts 0).1 (repairedCiphertexts 0).2
        (repairedCiphertexts 1).1 (repairedCiphertexts 1).2 (table5Subkeys 5) ∧
    simeckAttackF (repairedPlaintexts 0).1 (repairedPlaintexts 2).1 simeckTrueK2Prime =
      simeckAttackG (repairedCiphertexts 0).1 (repairedCiphertexts 0).2
        (repairedCiphertexts 2).1 (repairedCiphertexts 2).2 (table5Subkeys 5) := by
  decide

/-- Repaired `K₅` matching expression for Simeck32/64. -/
@[expose] def simeckK5Match (L₇ R₇ L₇' R₇' K₆ K₅ : BitVec 16) : BitVec 16 :=
  L₇ ^^^ L₇' ^^^ simeckRoundFn R₇ ^^^ simeckRoundFn R₇' ^^^
    simeckRoundFn (R₇ ^^^ K₅ ^^^ simeckRoundFn (L₇ ^^^ K₆ ^^^ simeckRoundFn R₇)) ^^^
    simeckRoundFn (R₇' ^^^ K₅ ^^^ simeckRoundFn (L₇' ^^^ K₆ ^^^ simeckRoundFn R₇'))

/-- On the repaired Simeck32/64 pairs, `K₅ = 0x05A9` satisfies the `K₅` matching equation on
both differential pairs `(0, 1)` and `(0, 2)`. -/
theorem simeck_repaired_k5_match :
    simeckK5Match (repairedCiphertexts 0).1 (repairedCiphertexts 0).2
        (repairedCiphertexts 1).1 (repairedCiphertexts 1).2
        (table5Subkeys 5) (table5Subkeys 4) =
      (repairedPlaintexts 0).1 ^^^ (repairedPlaintexts 1).1 ∧
    simeckK5Match (repairedCiphertexts 0).1 (repairedCiphertexts 0).2
        (repairedCiphertexts 2).1 (repairedCiphertexts 2).2
        (table5Subkeys 5) (table5Subkeys 4) =
      (repairedPlaintexts 0).1 ^^^ (repairedPlaintexts 2).1 := by
  decide

/-- Direct algebraic recovery of `K₄ = 0xE6C3` and `K₁ ⊕ K₃ = 0x7360` from pair `i = 1` once
`(K₂', K₆, K₅)` are known. -/
theorem simeck_repaired_k4_and_k1_xor_k3 :
    let L₇ := (repairedCiphertexts 0).1
    let R₇ := (repairedCiphertexts 0).2
    let L₅ := L₇ ^^^ simeckRoundFn R₇ ^^^ table5Subkeys 5
    let L₄ := R₇ ^^^ simeckRoundFn L₅ ^^^ table5Subkeys 4
    L₅ ^^^ simeckRoundFn L₄ ^^^ (repairedPlaintexts 0).1 ^^^ simeckTrueK2Prime =
      table5Subkeys 3 ∧
    L₄ ^^^ simeckRoundFn ((repairedPlaintexts 0).1 ^^^ simeckTrueK2Prime) ^^^ simeckConstC =
      table5Subkeys 0 ^^^ table5Subkeys 2 := by
  decide

/-- Alternative subkey schedule obtained by shifting `(K₁, K₃)` by `δ = 0x0001` while adjusting
`K₂` to preserve `K₂'`: distinct from `table5Subkeys`, yet produces identical ciphertexts on all
three `repairedPlaintexts`, illustrating why a 4th off-coset pair is needed to identify
`(K₁, K₂, K₃)`. -/
@[expose] def simeckCosetEquivSubkeys : Fin 6 → BitVec 16
  | ⟨0, _⟩ => table5Subkeys 0 ^^^ 0x0001#16
  | ⟨1, _⟩ =>
      table5Subkeys 1 ^^^ simeckRoundFn (table5Subkeys 0 ^^^ simeckConstC) ^^^
        simeckRoundFn (table5Subkeys 0 ^^^ 0x0001#16 ^^^ simeckConstC)
  | ⟨2, _⟩ => table5Subkeys 2 ^^^ 0x0001#16
  | ⟨3, _⟩ => table5Subkeys 3
  | ⟨4, _⟩ => table5Subkeys 4
  | ⟨5, _⟩ => table5Subkeys 5

theorem simeck_coset_equiv_witness :
    simeckCosetEquivSubkeys 0 ≠ table5Subkeys 0 ∧
    (∀ i : Fin 3,
      simeck6BitVec simeckCosetEquivSubkeys (repairedPlaintexts i) = repairedCiphertexts i) ∧
    simeck6BitVec simeckCosetEquivSubkeys (0x0000#16, 0x0000#16) ≠
      simeck6BitVec table5Subkeys (0x0000#16, 0x0000#16) := by
  decide

/-- Using a 4th plaintext-ciphertext pair `(0x0000, 0x0000) ↦ (0xBEDD, 0x19A8)` with
`C' = 0x0000 ≠ 0xFFEE`, `K₁ = 0xB0AE` satisfies the 4th-pair matching equation and recovers
`K₂ = 0xC7E9` and `K₃ = 0xC3CE`. -/
theorem simeck_fourth_pair_recovery :
    let ct4 := simeck6BitVec table5Subkeys (0x0000#16, 0x0000#16)
    let L₅ := ct4.1 ^^^ simeckRoundFn ct4.2 ^^^ table5Subkeys 5
    let L₄ := ct4.2 ^^^ simeckRoundFn L₅ ^^^ table5Subkeys 4
    let R₄ := L₅ ^^^ simeckRoundFn L₄ ^^^ table5Subkeys 3
    let C' := simeckRoundFn 0x0000#16 ^^^ 0x0000#16
    ct4 = (0xBEDD#16, 0x19A8#16) ∧
    C' ≠ simeckConstC ∧
    simeckRoundFn (C' ^^^ table5Subkeys 0) ^^^ simeckRoundFn (simeckConstC ^^^ table5Subkeys 0) =
      R₄ ^^^ 0x0000#16 ^^^ simeckTrueK2Prime ∧
    simeckTrueK2Prime ^^^ simeckRoundFn (table5Subkeys 0 ^^^ simeckConstC) = table5Subkeys 1 ∧
    (table5Subkeys 0 ^^^ table5Subkeys 2) ^^^ table5Subkeys 0 = table5Subkeys 2 := by
  decide

/-- Exact verification of the Simeck32/64 qubit count `132 + 98 * 2^(32/3)` from Section 4.3
(line 613), obtained by evaluating `algo3Qubits` at `u = 16, v = 16, w = 2, r = 2^(32/3)`. -/
theorem simeck_qubit_count_formula :
    algo3Qubits 16 16 2 ((2 : ℝ) ^ ((32 : ℝ) / 3)) =
      132 + 98 * (2 : ℝ) ^ ((32 : ℝ) / 3) := by
  rw [algo3Qubits_eq]
  norm_num
  ring

end Papers.arxiv_2309_13548
