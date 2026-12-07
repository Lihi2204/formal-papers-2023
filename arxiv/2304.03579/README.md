# A Lightweight Encryption Method for Privacy-Preserving in Process Mining

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mohsen Kazemian and Markus Helfert, *"A lightweight Encryption Method For Privacy-Preserving in Process Mining"* (`arXiv:2304.03579v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2304_03579`.

## Source & Attribution

- **Title**: *A lightweight Encryption Method For Privacy-Preserving in Process Mining*
- **Author(s)**: Mohsen Kazemian, Markus Helfert
- **Copyright**: Copyright © 2023 Mohsen Kazemian, Markus Helfert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.03579 (`arXiv:2304.03579v1`); DOI: https://doi.org/10.1109/DASC/PiCom/CBDCom/Cy59711.2023.10361442
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

Every mathematical definition, equation, algorithm, proof (`Proof 1`, `Proof 2`, `Proof 3`), structural property, and worked example in the compiled TeX source (`main.tex`, `arXiv:2304.03579v1`) is formalized under standard Lean axioms. The formalization builds directly on canonical upstream definitions and results from `Mathlib` (`Matrix.kronecker`, `Matrix.IsHadamard`, `Asymptotics.IsBigO`, `Asymptotics.IsLittleO`, `ZMod`, `Nat.totient`), `TauCeti` (`TauCeti.unitInterval.haarFun`, `TauCeti.unitInterval.dyadicCell`), and `CslibFrontier` (`Cslib.Crypto.Paillier`, `Cslib.Crypto.paillierDecrypt_mul`, `ZMod.one_add_natCast_pow`, `ZMod.val_one_add_natCast_mul`).

## Module Structure

| Module | Source sections | Main contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2304_03579.Haar` | §2 Def. 1 (Eqs. (1)–(6)), §4 (`H⁻¹ = Hᵀ`), §5.3.2 | Dyadic order decomposition, normalized/scaled/un-normalized Haar matrices, `TauCeti.unitInterval.haarFun` bridge, orthogonality, top-row `+1` property |
| `Papers.arxiv_2304_03579.WalshHadamard` | §2 Def. 2 (Eqs. (7)–(8)), §5.3.2 | Walsh-Hadamard Kronecker & block recursions, `Matrix.IsHadamard`, non-vanishing entries, top-row & left-col `+1`, cyclic-shift core analysis |
| `Papers.arxiv_2304_03579.HTE` | §3, §4 (Eqs. (10)–(11), Alg. 2), §5.1 (Tables 1–2) | Zero padding, timestamp & alphabetical encodings, HTE/WHE encryption & decryption, multi-org model, exact Tables 1–2 verifications |
| `Papers.arxiv_2304_03579.Paillier` | §2 Def. 3 (Eq. (9)), Alg. 1, §5.3.1 (Eq. (15), Proof 3) | General Paillier keygen/encrypt/decrypt correctness & additive homomorphism, `(3, 5, 22)` witness, `CslibFrontier` recalls, binomial additive-error expansion |
| `Papers.arxiv_2304_03579.Complexity` | §5.2 (Proof 1, Proof 2, Eqs. (12)–(14), Table 3, Fig. 2) | Exact Haar zero-count recurrence & closed forms, `Mul_N`/`Add_N`, `O(N^2)` & `o(N^2)` bounds, HTE vs WHE superiority (`l ≥ 2`), PHE complexity & Table 3 analysis |
| `Papers.arxiv_2304_03579` | All | Public re-export umbrella |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2304_03579` |
| :--- | :--- |
| Def. 1, Eq. (1) (`main.tex:110-112`) | `haarOrderDecomp`, `haarOrderDecomp_unique`, `haarOrderDecomp_nonunique_of_zero_le` |
| Def. 1, Eqs. (2)–(4) (`main.tex:114-126`) | `haarFunction`, `normHaarMatrix`, `haarFunction_eq_tauCeti_haarFun`, `normHaarMatrix_eq_smul_scaledHaarMatrix` |
| Def. 1, Eqs. (5)–(6) (`main.tex:129-144`) | `unnormHaarMatrix`, `scaledHaarMatrix`, `unnormHaarMatrix_eq_tauCeti_haarFun` |
| Def. 2, Eqs. (7)–(8) (`main.tex:152-170`) | `whBase`, `walshHadamardMatrix`, `walshHadamardMatrix_block_eq`, `walshHadamardMatrix_isHadamard`, `walshHadamardMatrix_entry_ne_zero` |
| Def. 3, Eq. (9) & Alg. 1 (`main.tex:172-206`) | `paillierL`, `PaillierKey`, `PaillierKey.encrypt`, `PaillierKey.decrypt`, `PaillierKey.decrypt_encrypt`, `PaillierKey.decrypt_mul_mod`, `paperPaillierKey`, `paillier_cslib_decrypt_encrypt`, `paillier_cslib_decrypt_addCiphertexts`, `paillier_cslib_finite_addHom` |
| §3 System Model (`main.tex:207-213`) | `orgColumnEncrypt`, `orgColumnDecrypt`, `orgColumnDecrypt_orgColumnEncrypt` |
| §4 HTE, Eqs. (10)–(11) & Alg. 2 (`main.tex:214-327`) | `zeroPad`, `unpad`, `timestampMinutes`, `alphabeticalCode`, `hteEncrypt`, `hteDecrypt`, `hteDecrypt_hteEncrypt`, `hteEncrypt_hteDecrypt`, `normHaarMatrix_mul_transpose`, `normHaarMatrix_transpose_mul`, `algorithm2Encrypt`, `algorithm2Decrypt`, `algorithm2Decrypt_algorithm2Encrypt` |
| §5.1 Tables 1–2 (`main.tex:250-302, 350-357`) | `table1_caseID_encrypt`, `table1_activity_encrypt`, `table1_heartRate_encrypt`, `table1_tom_encrypt`, `table1_john_entry1_eq_three`, `table2_cost_encrypt` |
| §5.2 Proof 1 & Table 3 PHE (`main.tex:339-341, 359-362`) | `lcm_eq_mul_div_gcd`, `binPowMod`, `binPowMod_eq`, `binPowMulCount_le`, `phe_total_mul_le_paper_order`, `table3_phe_mul_overcount`, `paillier_cslib_computableInPolyTime_ciphertext`, `paillier_cslib_isPPTOn_encrypt` |
| §5.2 Proof 2, Eqs. (12)–(14), Table 3, Fig. 2 (`main.tex:339-341, 364-383`) | `unnormHaarMatrix_zeroCount_one`, `unnormHaarMatrix_zeroCount_succ`, `scaledHaarMatrix_zeroCount_closed`, `hte_mul_count`, `hte_add_count`, `whe_zeroCount`, `whe_mul_and_add_count`, `hte_mul_lt_whe_mul`, `hte_add_lt_whe_add`, `table3_hte_whe_counts`, `hte_mul_isBigO_sq`, `hte_total_ops_isBigO_sq`, `hte_mul_isLittleO_sq` |
| §5.3.1 Eq. (15) & Proof 3 (`main.tex:386-400`) | `binomialErrorTerms`, `binomialInteriorTerms`, `add_pow_eq_add_binomialErrorTerms`, `add_pow_split_pos`, `phePerturbedRemainder`, `phe_perturbed_product_mod`, `phe_plaintext_error_propagation` |
| §5.3.2 WHE & HTE structure (`main.tex:401-403`) | `unnormHaarMatrix_top_row`, `scaledHaarMatrix_top_row`, `walshHadamardMatrix_top_row`, `walshHadamardMatrix_left_col`, `walshHadamardCore_two_cyclic_shift`, `walshHadamardCore_not_cyclic_shift_of_three_le` |

## Formalization Notes

Six subtle statement discrepancies and boundary conditions in `arXiv:2304.03579v1` (`main.tex`) were identified and resolved with compiling counterexamples and sharp repairs under standard Lean axioms:

1. **Haar order decomposition range (`main.tex:112`, Eq. (1))**: The text states `0 ≤ b ≤ 2 ^ a` and asserts uniqueness of `v = 2 ^ a + b - 1`. Allowing `b = 0` breaks uniqueness for every `l ≥ 2` since `(a = 0, b = 1)` and `(a = 1, b = 0)` both give `v = 1` (`Papers.arxiv_2304_03579.haarOrderDecomp_nonunique_of_zero_le`). Restricting to `1 ≤ b ≤ 2 ^ a` for `1 ≤ v < 2 ^ l` (with `v = 0` handled separately as `ħ_{00}`) yields exact uniqueness (`haarOrderDecomp_unique`).
2. **Haar matrix normalization and nonzero key requirement (`main.tex:114-144, 217-249`, Eqs. (2)–(6), (10)–(11))**: Three distinct scalings are denoted `H_{2^l}` across the paper: the orthonormal matrix `normHaarMatrix` of Eqs. (2)–(3) (which already includes `1 / √N` and satisfies `H * Hᵀ = 1`), the `{-1, 0, 1}` Kronecker matrix `unnormHaarMatrix` of Eq. (5) (which is not orthogonal for `l ≥ 2`, see `unnormHaarMatrix_not_orthogonal_two` and `hteUnnorm_fails_recovery`), and the `√N`-scaled matrix `scaledHaarMatrix = √N • normHaarMatrix` used in Eqs. (10)–(11) and Tables 1–2. Substituting `normHaarMatrix` into Eqs. (10)–(11) with the explicit `1 / √N` prefactors scales round-trip recovery by `1 / N` (`hteDoubleNorm_fails_recovery`), and key `ζ = 0` collapses all plaintexts to `0` (`hteEncrypt_zero_not_injective`). Using `scaledHaarMatrix` with matching nonzero key `ζ ≠ 0` reconciles Eqs. (10)–(11) with Tables 1–2 (`hteDecrypt_hteEncrypt`, `table1_caseID_encrypt`, `table1_tom_encrypt`), while preserving the identical zero pattern (`scaledHaarMatrix_eq_zero_iff_unnorm`). Additionally, in Table 1 (`main.tex:266-267`), the second coordinate of the exact ciphertext for `John = [10, 15, 8, 14]` with `ζ_1 = 2` is `3` rather than the printed `2` (`table1_john_entry1_eq_three`).
3. **Paillier distinct-prime requirement and Algorithm 1 termination guard (`main.tex:177, 197`, Def. 3 & Alg. 1)**: Equal primes `j = k = 3` satisfy `gcd(jk, (j - 1)(k - 1)) = 1`, yet `2 ^ (n * λ) mod n² = 28 ≠ 1` and Paillier decryption fails (`paillier_fails_equal_primes`); requiring distinct primes `j ≠ k` restores exact correctness (`PaillierKey.decrypt_encrypt`). In Algorithm 1 (`main.tex:197`), the `repeat ... until` termination test writes `gcd(L(g^λ mod n²), n) ≠ 1`, inverting the invertibility condition `gcd(L(g^λ mod n²), n) = 1` from `main.tex:178`; as shown by `algorithm1_until_condition_inverted` for `(j, k, g) = (3, 5, 46)`, when `gcd = 3 ≠ 1`, `L(g^λ mod n²) = 12` has no modular inverse modulo `15` and distinct plaintexts `0` and `5` collide to the same ciphertext `1`.
4. **PHE exponentiation multiplication count (`main.tex:339-341, 362`, Proof 1 & Table 3)**: While the big-`O` upper bound `O(∑ g^{x_i})` holds as a non-tight upper bound for `g ≥ 2` (`phe_total_mul_le_paper_order`), Table 3 counts `g^{x_i} - 1` multiplications to compute `g^{x_i}`, conflating the numerical value `g^{x_i}` with the number of multiplications. Naive repeated multiplication takes `x_i - 1 < g^{x_i} - 1` multiplications (`naivePowMulCount_lt_base_pow_sub_one`), square-and-multiply takes at most `2(⌊log₂ x_i⌋ + 1)` (`binPowMulCount_le`), and Paillier encryption is polynomial-time in the binary encoding (`paillier_cslib_computableInPolyTime_ciphertext`, `paillier_cslib_isPPTOn_encrypt`). On Table 3's `Case ID` vector (`main.tex:341`), the claimed count `2016` compares against `4` naive and `20` binary-exponentiation multiplications (`table3_phe_mul_overcount`).
5. **Binomial split boundary case in Proof 3 (`main.tex:395-397`)**: Writing `(a + a')^k = a^k + a'^k + ¨a` requires `k ≥ 1` (`add_pow_split_pos`) and fails at `k = 0` (`add_pow_split_zero_false`, since `1 ≠ 2`). Equation (15) itself holds for all exponents `k ≥ 0` via the full error-term split `(a + a')^k = a^k + binomialErrorTerms a a' k` (`add_pow_eq_add_binomialErrorTerms`, `phe_perturbed_product_mod`).
6. **Walsh-Hadamard cyclic-shift core property (`main.tex:402`, §5.3.2)**: Deleting row `0` and column `0` from the Sylvester Walsh-Hadamard matrix `H̄_{2^l}` yields rows that are cyclic shifts of one another for `l = 2` (`N = 4`, proved in `walshHadamardCore_two_cyclic_shift`), but fails for every `l ≥ 3` (`N ≥ 8`): core row `1` has two cyclically adjacent `+1` entries whereas core row `0` has none (`walshHadamardCore_not_cyclic_shift_of_three_le`).
