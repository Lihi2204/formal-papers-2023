# Formalization of *An RTL Implementation of the Data Encryption Standard (DES)* (`arXiv:2301.05530`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 (`v4.36.0`) formalization of the mathematical definitions, cryptographic properties, and worked numerical trace in *An RTL Implementation of the Data Encryption Standard (DES)* (`arXiv:2301.05530`), built under standard Lean axioms without `sorry` or `native_decide`.

## Source & Attribution

- **Title**: *An RTL Implementation of the Data Encryption Standard (DES)*
- **Author(s)**: Ruby Kumari, Jai Gopal Pandey, Abhijit Karmakar
- **Copyright**: Copyright © 2023 Ruby Kumari, Jai Gopal Pandey, Abhijit Karmakar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.05530 (`arXiv:2301.05530v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the mathematical specification and theoretical claims of `arXiv:2301.05530` (§1.2–§1.3, §3–§8, §10) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **DES permutations, S-boxes, and bit-string bridge** (`Papers/arxiv_2301_05530/Tables.lean`):
  - Initial permutation `IP` (Table I, `main.tex:633–648`) and exact FIPS 46-3 inverse `IP⁻¹` (`desInitialPerm`, `desFinalPerm`), proving mutual inversion and the bit-58 / bit-1 correspondence (`desFinalPerm_desInitialPerm`, `desInitialPerm_desFinalPerm`, `desInitialPerm_bit1_and_bit58`; §3.1, `main.tex:622–648`).
  - Expansion D-box `E` (`expandTable`), proved equal to the closed-form cyclic 4-to-6-bit prose rule (`expandTable_eq_proseRule`, `expandTable_surjective`; §4.2, `main.tex:688`).
  - Straight P-box permutation `P` (`desPBox`; §4.5, `main.tex:726–742`), the eight 4×16 DES S-boxes `S₁..S₈` with row-bijectivity proved for every box and row (`sBoxRow_bijective`; §4.4, `main.tex:718–725`), key-schedule permutations `PC-1` and `PC-2` (`pc1Table_injective`, `pc1Table_omits_parityBits`, `pc1Table_range_eq_nonParity`, `pc2Table_injective`; §5–§6, `main.tex:753–875`), and the 16-round shift schedule summing to `28` (`sum_shiftSchedule`).
  - Big-endian equivalence `bitStringEquivBitVecBE : Cslib.BitString n ≃ BitVec n` matching the left-to-right bit numbering of §5 (`main.tex:748–756`).
- **DES key schedule, Feistel structure, and correctness** (`Papers/arxiv_2301_05530/Cipher.lean`):
  - 28-bit circular left shifts (`rotLeft28`, `rotLeft28Equiv`), half-key states `(C_r, D_r)` (`desKeyCD`), cyclic return `(C₁₆, D₁₆) = (C₀, D₀)` (`desKeyCD_sixteen_eq_zero`), and parity-bit invariance of subkeys (`desRoundKeys_parity_invariant`).
  - Round function `f(R, K) = P(S(E(R) ⊕ K))` (`desRoundFn`; §6 eq. (5), `main.tex:960`) and 16-round Feistel-with-swap network (`feistelWithSwapEquiv`, `desFeistelEquiv`) built directly on `Cslib.Crypto.LubyRackoff.feistelNetwork`.
  - Exact two-sided decryption invertibility (`desEncryptEquiv_symm`, `desDecrypt_desEncrypt`, `desEncrypt_desDecrypt`, `desEncrypt_bijective`; §1.2 `main.tex:553–554`, §6 `main.tex:1014`, §10 `main.tex:1260`), parity-bit invariance (`desEncrypt_parity_invariant`; §5 `main.tex:753`), the DES complementation law (`desEncrypt_compl`, `desDecrypt_compl`), canonical `Cslib.Crypto.Cipher` packaging (`desCipher`, `desCipher_correct`), and two-round 8-bit Feistel invertibility for Simplified DES (`sdesFeistelEquiv`, `sdesFeistelEquiv_symm`, `sdesFeistelEquiv_nondegenerate`; §1.3 `main.tex:559`).
- **Full worked DES test vector** (`Papers/arxiv_2301_05530/TestVector.lean`):
  - Concrete `BitVec` evaluator (`desEncryptBV`, `desDecryptBV`) proved equivalent to the `Cslib.BitString` specification (`desEncrypt_bitStringOfBE`, `desDecrypt_bitStringOfBE`).
  - Kernel-verified proofs of every intermediate and final value in §5–§6 (`main.tex:747–1014`): `M = 0x0123456789ABCDEF`, `K = 0x133457799BBCDFF1`, `K_+`, all 17 pairs `(C_0, D_0), …, (C_16, D_16)`, all 16 subkeys `K_1, …, K_16`, `IP(M)`, `(L_0, R_0)`, Round 1 (`E(R_0)`, `K_1 ⊕ E(R_0)`, `S(B)`, `f(R_0, K_1)`, `(L_1, R_1)`), Round 16 (`(L_16, R_16)`, `R_16 L_16`), final ciphertext `C = 0x85E813540F0AB405` (`example_desEncrypt_eq`), round-trip decryption (`example_desDecrypt_eq`), and non-degeneracy / key-sensitivity witnesses (`example_desEncrypt_ne_plaintext`, `desEncrypt_distinct_keys_witness`).
- **Modes of operation, error propagation, padding, and key scaling** (`Papers/arxiv_2301_05530/ModesAndCrypto.lean`):
  - All five NIST modes of operation (ECB, CBC, CFB, OFB, CTR; §8.1 `main.tex:1035–1065`) instantiated with DES via `CslibFrontier.Crypto.Primitives.BlockCipher.{ECB,Modes}`, including round-trip correctness for every mode, the ECB identical-block property and advantage-`1` two-block distinguisher (`desECB_identical_blocks`, `desECB_twoBlockAdversary_advantage`), and single-bit ciphertext error-propagation laws (`desCBC_flipBit`, `desCFB_flipBit`, `desOFB_flipBit`, `desCTR_flipBit`).
  - Stream-cipher zero cross-bit error propagation (`streamDecrypt_flipBit`; §7 `main.tex:1020`), injective `10*` bit padding (`padOneZero_length_dvd`, `unpadOneZero_padOneZero`, `padOneZero_injective`; §7 `main.tex:1024`), and symmetric vs. asymmetric key-distribution scaling (`card_symmetricNetworkKeys`, `card_userSymmetricKeys`, `asymmetric_fewer_keys_than_symmetric`; §8 `main.tex:1031`).
- **Printed table discrepancy witnesses** (`Papers/arxiv_2301_05530/TableNotes.lean`):
  - Compiling counterexample theorems documenting the transcription discrepancies in printed Tables II–VII of `main.tex`.

Hardware synthesis measurements reported in §9 (Virtex-7 FPGA frequency, delay, dynamic power, and slice/LUT/flip-flop counts) are empirical RTL implementation metrics rather than mathematical claims and are outside the scope of formal proof. Similarly, §1.3 describes Simplified DES (S-DES) in prose without printing concrete S-DES permutation or S-box tables, so we formalize the general 8-bit two-round Feistel invertibility (`sdesFeistelEquiv_symm`) without assuming unprinted S-DES constants.

## Upstream Libraries Reused

- `Cslib.BitString`, `Cslib.BitString.equivBitVec`, `Cslib.BitString.halfSplitEquiv` (`CslibFrontier.Foundations.Data.BitString.*`)
- `Cslib.Crypto.LubyRackoff.feistelNetwork`, `Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm` (`CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff`)
- `Cslib.Crypto.Cipher`, `Cslib.Crypto.Cipher.Correct` (`CslibFrontier.Crypto.Computational.Encryption.Cipher`)
- `Cslib.Crypto.Cipher.ecb`, `Cslib.Crypto.Cipher.ecb_correct`, `Cslib.Crypto.ECB.advantage_twoBlockAdversary` (`CslibFrontier.Crypto.Primitives.BlockCipher.ECB`)
- `Cslib.Crypto.cbcEncryptBlocks`, `cbcDecryptBlocks`, `cfbEncryptBlocks`, `cfbDecryptBlocks`, `ofbEncryptBlocks`, `ofbDecryptBlocks`, `ctrEncryptBlocks`, `ctrDecryptBlocks`, `cbcBlockDecrypt_flipBit`, `cfbBlockDecrypt_flipBit`, `maskBlockDecrypt_flipBit` (`CslibFrontier.Crypto.Primitives.BlockCipher.Modes`)
- `Mathlib.Logic.Equiv.Defs`, `Mathlib.Data.Finset.Powerset`, `Mathlib.Data.Nat.Choose.Basic`

## Formalization Notes

All references below are to the staged compiled source `main.tex` (`arXiv:2301.05530`). In every case below, the worked numerical calculations in §5–§6 (`main.tex:747–1014`) follow the standard FIPS 46-3 DES specification cited by the paper, and every discrepancy in the printed tables is documented with a compiling theorem under standard Lean axioms in `Papers/arxiv_2301_05530/TableNotes.lean`:

1. **Table II (`Tab:Final Permutation`, `main.tex:651–666`)**: Entry `(6, 3)` (`main.tex:662`) is printed as `53` rather than `43`. As a consequence, the literal printed table duplicates bit `53` (at positions `(4, 5)` and `(6, 3)`), omits bit `43`, and fails to invert Table I (`IP`) on bit `43` — contradicting the §3.1 statement (`main.tex:623–624`) that `IP` and `IP⁻¹` are mutual inverses. Witnessed by `Papers.arxiv_2301_05530.printedTableII_not_injective`, `printedTableII_omits_bit43`, and `printedTableII_not_leftInverse_ip`. Our formalization uses the standard FIPS 46-3 `IP⁻¹` (`fpTable`, matching Table II everywhere except `(6, 3) = 43`, verified by `printedTableII_eq_fpTable_of_ne`), which is proved to be the exact two-sided inverse of Table I (`fpTable_ipTable`, `ipTable_fpTable`) and reproduces `C = 85E813540F0AB405`.
2. **Table III ("Expansion Permutation", `main.tex:690–704`)**: Printed with 8 columns (64 entries) instead of 6 columns (48 entries). Columns `1–6` agree identically with the §4.2 prose expansion rule (`main.tex:688`) and FIPS 46-3 `E` (`printedTableIII_first6Cols_eq_expandTable`, `expandTable_eq_proseRule`), while columns `7–8` repeat columns `7–8` of Table II and contain out-of-range indices `57..64 > 32` (`printedTableIII_has_outOfRange_entry`).
3. **Table IV ("Straight Permutation Table", `main.tex:728–742`)**: Printed as an 8×8 table (64 entries) instead of 4×8 (32 entries). Rows `1–4` agree identically with FIPS 46-3 `P` (`printedTableIV_first4Rows_eq_pBoxTable`), while rows `5–8` duplicate rows `5–8` of Table III and contain out-of-range indices `57..60 > 32` (`printedTableIV_has_outOfRange_entry`).
4. **Table V ("Permuted Choice-1", `main.tex:760–774`)**: Printed as an 8×8 table (64 entries) instead of 8×7 (56 entries). Columns `1–7` agree identically with FIPS 46-3 `PC-1` (`printedTableV_first7Cols_eq_pc1Table`), while column `8` duplicates earlier entries (`printedTableV_not_injective`).
5. **Table VI ("Permuted choice-2", `main.tex:861–875`)**: Printed as an 8×8 table (64 entries) instead of 8×6 (48 entries). Columns `1–6` agree identically with FIPS 46-3 `PC-2` (`printedTableVI_first6Cols_eq_pc2Table`), while columns `7–8` duplicate columns `7–8` of Table V (`printedTableVI_not_injective`).
6. **Table VII ("Permutation", `main.tex:966–980`)**: Printed as an 8×8 table whose left 4 columns match FIPS 46-3 `P` except row 7 col 2 (`main.tex:977`) is printed as `23` instead of `13` (duplicating `23` and omitting `13`: `printedTableVIILeft4_not_injective`, `printedTableVIILeft4_omits_bit13`), while columns `5–8` copy columns `5–8` of Table VI and contain out-of-range indices `33..55 > 32` (`printedTableVII_has_outOfRange_entry`).
7. **Unprinted FIPS 46-3 lookup tables and notation clarifications**: The eight 4×16 S-box tables `S₁..S₈` (§4.4, `main.tex:718–725`) and the 16-round key-schedule shift counts `[1,1,2,2,2,2,2,2,1,2,2,2,2,2,2,1]` (§6, `main.tex:786–819`) are referenced from the FIPS 46-3 standard without being printed in full in `main.tex`; using standard FIPS 46-3 tables reproduces every single bit of `K_+`, `C_0..C_16`, `D_0..D_16`, `K_1..K_16`, `S(B)`, `f(R_0, K_1)`, `R_1`, `L_16`, `R_16`, and `C` in `TestVector.lean`. In §6 equation `(\ref{eq1})` (`main.tex:917`), `L_n = R_n-1` is a missing-brace LaTeX typesetting typo for `L_n = R_{n-1}` (confirmed in prose at `main.tex:924`). In §7 (`main.tex:1024`), `10*` bit padding is formalized via standard ISO/IEC 9797-1 Method 2 padding (`padOneZero`), which always appends `1` followed by minimal `0` bits to reach a multiple of `blockSize` so that unpadding is unconditionally injective on all bit lists (`unpadOneZero_padOneZero`, `padOneZero_injective`).

## Verification

Built and verified with Lean `v4.36.0`:

```bash
lake build
lake exe module-system 'Papers.arxiv_2301_05530'
lake exe axioms --module 'Papers.arxiv_2301_05530'
lake exe runLinter --no-build
```
