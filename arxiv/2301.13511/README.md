# Privacy-Preserving Online Sharing Charging Pile Scheme with Different Needs Matching (`arXiv:2301.13511`)

Lean 4 (`v4.36.0`) formalization of the cryptographic constructions, correctness proofs,
matching algorithm, and security/complexity properties in Zhiyu Huang, *Privacy-Preserving
Online Sharing Charging Pile Scheme with Different Needs Matching* (`arXiv:2301.13511`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
using `Mathlib`, `TauCeti`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Privacy-Preserving Online Sharing Charging Pile Scheme with Different Needs Matching*
- **Author(s)**: Zhiyu Huang
- **Copyright**: Copyright © 2023 Zhiyu Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.13511 (`arXiv:2301.13511`); DOI: https://doi.org/10.5121/csit.2023.130212
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, algebraic identities, decryption
correctness proofs, homomorphic ciphertext processing rules, demand/distance matching
conditions, greedy round-by-round matching invariants, secret-key return recovery, IND-CPA
security under Decisional Composite Residuosity (DCR), location non-identifiability properties,
and Table 2 operation-count / polynomial-time complexity bounds from Sections 2–4 of
`paper.md`. Empirical Python runtime benchmarks and plots in
Section 4.1 (Figures 2–3) are experimental measurements rather than mathematical claims and
are outside the scope of formal proof.

## Module Structure

All declarations live in `namespace Papers.arxiv_2301_13511` and are re-exported by
[Papers/arxiv_2301_13511.lean](Papers/arxiv_2301_13511/).

| Module | Contents |
| :--- | :--- |
| [Paillier.lean](Papers/arxiv_2301_13511/Paillier.lean) | General Paillier cryptosystem with arbitrary valid generator `g` and `λ = lcm (p - 1) (q - 1)` (Eqs. (1)–(2), (6)–(9), (17)–(18), (23)); parameter-optimized scheme `g = n + 1`, `κ = τ * λ` (Eqs. (3)–(5), (21)–(22), (24)); homomorphism preservation |
| [CRTDecryption.lean](Papers/arxiv_2301_13511/CRTDecryption.lean) | CRT-accelerated Paillier decryption (`L_p`, `L_q`, `h_p`, `h_q`, `m_p`, `m_q`, Garner's formula; Eqs. (10)–(18), (25)), pointwise equivalence with standard decryption, and formalization-note counterexamples |
| [Matching.lean](Papers/arxiv_2301_13511/Matching.lean) | EV buyer / charging pile seller model, Euclidean distance (repaired Eq. (19) with counterexample), 3-case demand analysis, matching index `W_ij` (Eq. (20)), greedy matching validity and round optimality, end-to-end encrypted protocol soundness, and Section 3.6 result-return correctness (Eqs. (21)–(23)) |
| [SecurityAndComplexity.lean](Papers/arxiv_2301_13511/SecurityAndComplexity.lean) | IND-CPA security under DCR and distributional homomorphism from `CslibFrontier`, continuous/discrete location non-identifiability vs. coordinate-difference exposure, Table 2 operation counts and polynomial-time complexity, and concrete joint non-vacuity witnesses |

## Upstream Reuse

The formalization directly builds on and recalls upstream declarations from `Mathlib`,
`TauCeti`, and `CslibFrontier`:

- `CslibFrontier.Foundations.Data.ZMod.SquareModulus`: `ZMod.one_add_natCast_pow`,
  `ZMod.val_one_add_natCast_mul`, `ZMod.natCast_mul_self_eq_zero`.
- `CslibFrontier.Crypto.Computational.Paillier.Algebra`: `Cslib.Crypto.Paillier.logOneAdd`,
  `oneAddUnit`, `oneAddPowHom`, `powSelfHom`, `bijective_coprod`,
  `logOneAdd_one_add_natCast_mul`, `logOneAdd_oneAddPowHom`.
- `CslibFrontier.Crypto.Computational.Paillier.Finite`: `Cslib.Crypto.paillierEncrypt`,
  `paillierDecrypt`, `eval_paillierEncrypt_mul_paillierEncrypt`,
  `paillierCPAAdvantage_le_dcrAdvantage`.
- `CslibFrontier.Crypto.Computational.Paillier` & `.Security`: `Cslib.Crypto.Paillier.keyGen`,
  `encrypt`, `decrypt`, `addCiphertexts`, `ciphertext`, `DCR.indcpaOn_paillier`,
  `isPPTOn_keyGen`, `isPPTOn_encrypt`, `computableInPolyTime_decrypt`,
  `computableInPolyTime_addCiphertexts`.
- `Mathlib.NumberTheory.ArithmeticFunction.Carmichael` & `Mathlib.Data.ZMod.Basic`:
  `ArithmeticFunction.carmichael`, `ArithmeticFunction.pow_carmichael`, `ZMod.chineseRemainder`.
- `TauCeti.Data.ZMod.ValMinAbs`: `TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt`.

## Source Statement Mapping

| Source section / equation (`paper.md`) | Lean declaration(s) in `Papers.arxiv_2301_13511` |
| :--- | :--- |
| §2.1 `KeyGen`, Eqs. (1)–(2) (`paper.md:53–65`) | `PaillierKey`, `PaillierKey.coprime_modulus_lambda`, `PaillierKey.encrypt`, `PaillierKey.decrypt`, `PaillierKey.decrypt_encrypt` |
| §2.2 Eq. (3) (`paper.md:74`) | `binomial_one_add_modulus_pow` |
| §2.2 Eqs. (4)–(5) (`paper.md:80,86`) | `optEncrypt`, `optDecryptNat`, `optDecryptNatAlt`, `optDecryptUnit_eq_decrypt` |
| §2.3 CRT isomorphism (`paper.md:92`) | `crtDirect_eq_chineseRemainder_symm`, `crt_naive_sum_counterexample` |
| §3.2–3.3 Eqs. (6)–(9) (`paper.md:122–135`) | `encryptBuyer`, `encryptSeller`, `proxyProcess`, `PaillierKey.decrypt_mul`, `PaillierKey.decrypt_div` |
| §3.4 Eqs. (10)–(16) (`paper.md:146–163`) | `PaillierKey.hp`, `PaillierKey.hq`, `PaillierKey.decryptModP`, `PaillierKey.decryptModQ`, `PaillierKey.isUnit_lp_g`, `PaillierKey.isUnit_lq_g`, `crtDirect`, `crtGarner`, `crtGarnerNat`, `PaillierKey.crtDecrypt`, `PaillierKey.crtDecrypt_eq_decrypt` |
| §3.4 Eqs. (17)–(18) (`paper.md:168–169`) | `PaillierKey.crtDecrypt_encrypt_mul`, `PaillierKey.crtDecrypt_encrypt_div`, `PaillierKey.valMinAbs_decrypt_encrypt_div` |
| §3.5 Eq. (19) & Demand Cases 1–3 (`paper.md:178–190`) | `euclideanDistance`, `distance_formula_typo_counterexample`, `demandSum_cases`, `demandSum_eq_zero_iff`, `demandSum_eq_one_iff`, `demandSum_eq_two_iff`, `IsEligible` |
| §3.5–3.6 Eq. (20) & Greedy Matching (`paper.md:195–220`) | `matchingIndex`, `selectBestSeller_some_spec`, `greedyMatch_valid`, `greedyMatch_card_le`, `greedyMatch_round_optimal`, `greedyMatch_length_eq_of_eligible_pool`, `cloudDecryptCRT_proxyProcess_eq`, `encrypted_eligibility_and_index_eq` |
| §3.6 Eqs. (21)–(23) Result Return (`paper.md:205–218`) | `result_return_decrypt_sk_and_counterparty` |
| §4.1 Table 2 Complexity (`paper.md:231–248`) | `proxyTotalOps_eq_sum`, `paillier_primitives_polyTime` |
| §4.2 Eq. (24) Optimized Correctness (`paper.md:269–276`) | `optDecryptNat_optEncrypt` |
| §4.2 Eq. (25) CRT Correctness (`paper.md:281–284`) | `crt_bezout_mod_mul`, `crtDirect_eq_crtGarner`, `PaillierKey.crtDecrypt_encrypt`, `PaillierKey.crtGarnerNat_decrypt_encrypt` |
| §2.1 & §4.3 Security Analysis (`paper.md:51,290–292`) | `paillier_cpa_advantage_le_dcr`, `paillier_indcpa_of_dcr`, `homomorphic_add_distribution`, `PaillierKey.encrypt_ne_of_randomness_ne`, `circle_of_distance_infinite`, `int_distance_at_least_four_locations`, `coord_differences_uniquely_determine_location` |
| Joint Non-Vacuity Witness | `key143General`, `key143Optimized`, `key323Optimized`, `witness_end_to_end_protocol` |

## Formalization Notes

The following statement clarifications and verified source discrepancies from
`paper.md` (`arXiv:2301.13511`) were identified and resolved
with public compiling proofs under standard Lean axioms:

1. **Parameter-optimized Paillier retains homomorphism (§1, Contribution 3, `paper.md:41`)**:
   The introduction remarks in prose that setting `g = n + 1` speeds up encryption *"although
   it loses homomorphism."* In fact, the scheme `c = (1 + m * n) * r ^ n mod n ^ 2` (Eq. (4))
   with decryption `L(c ^ κ mod n ^ 2)` (Eq. (5), `κ = τ * λ`, `τ * λ ≡ 1 [MOD n]`) preserves
   both additive and subtractive homomorphism on `(ZMod (n ^ 2))ˣ`, as proved in
   `Papers.arxiv_2301_13511.optDecrypt_mul_preserves_add` (and matching `CslibFrontier`'s
   `Cslib.Crypto.paillierDecrypt_mul`).
2. **Tacit parameter relation for `κ` (§2.2 Eq. (5), `paper.md:86`; §4.2 Eq. (24), `paper.md:273–276`)**:
   Equation (5) introduces `κ` without specifying its definition; Equation (24) expands
   `κ = τ * λ` and reduces `n * m * τ * λ mod n ^ 2 = n * m`. This step holds precisely when
   `τ * λ ≡ 1 [MOD n]` (which is always achievable since `KeyGen` implies `gcd(n, λ) = 1`,
   proved in `PaillierKey.coprime_modulus_lambda`) and `m < n`. Under those conditions, both
   parenthesizations `((c ^ κ % n ^ 2) - 1) / n` (`optDecryptNat`) and
   `((c ^ κ - 1) % n ^ 2) / n` (`optDecryptNatAlt`) recover `m` (`optDecryptNat_optEncrypt`).
3. **Naive remainder sum in CRT prose (§2.3, `paper.md:92`)**:
   Section 2.3 informally writes `a mod n = a mod p + a mod q` for coprime `p, q` with
   `n = p * q`. As an integer equality of remainders this does not hold (counterexample
   `Papers.arxiv_2301_13511.crt_naive_sum_counterexample`: for `p = 11, q = 13`,
   `1 % 143 = 1 ≠ 2 = 1 % 11 + 1 % 13`). The underlying algebraic isomorphism is
   `ZMod.chineseRemainder`, reconstructed via Equations (15)–(16).
4. **Integer vs. modular Bézout relation in CRT reconstruction (§3.4, `paper.md:159`; §4.2 Eq. (25), `paper.md:281–284`)**:
   Line 159 states `q⁻¹ (mod p) * q + p⁻¹ (mod q) * p = 1` and substitutes it into Equation (15)
   to derive Equation (16) / (25). With canonical positive modular inverses in `{1, ..., p - 1}`
   and `{1, ..., q - 1}`, the natural-number sum equals `1 + p * q > 1` rather than `1`
   (`Papers.arxiv_2301_13511.crt_bezout_nat_counterexample`). The relation holds modulo
   `p * q` (`crt_bezout_mod_mul`), which makes Equations (15), (16), and (25) exact identities
   in `ZMod (p * q)` (`crtDirect_eq_crtGarner`, `crtGarner_eq_chineseRemainder_symm`). Reducing
   the second coefficient modulo `q` (`crtGarnerNat`) further yields the exact canonical natural
   number in `[0, p * q)` (`PaillierKey.crtGarnerNat_decrypt_encrypt`).
5. **Typographical duplication in distance formula (§3.5 Eq. (19), `paper.md:178`)**:
   Equation (19) prints `d_{d_ij} = √(d_{x_ij} ^ 2 + d_{x_ij} ^ 2)` with `d_{x_ij}` repeated
   instead of `d_{y_ij}`. At `(dx, dy) = (0, 3)` this literal expression gives `0` instead of
   `3` (`Papers.arxiv_2301_13511.distance_formula_typo_counterexample`). The formalization
   uses the intended Euclidean distance `euclideanDistance dx dy = Real.sqrt (dx ^ 2 + dy ^ 2)`.
6. **Matching boundary inequalities and return-message typography (§3.5–3.6, `paper.md:181,190,208`)**:
   Lines 181 and 190 specify strict inequalities `d_{d_ij} < d_{i,max}` and `d_{r_ij} > 0`,
   which are formalized literally in `IsEligible`. In Section 3.6 (`paper.md:208`), the prose
   writes `C_{Loc_j}` for the ciphertext sent to seller `j` where buyer `i`'s encrypted
   location `C_{Loc_i}` is meant; both directions satisfy the same Paillier recovery theorem
   (`result_return_decrypt_sk_and_counterparty`).
7. **Distance-only privacy vs. coordinate-difference exposure (§4.3, `paper.md:290`)**:
   Section 4.3 notes that knowing a buyer's own position `(x_i, y_i)` and only the straight-line
   distance `d > 0` does not identify the seller's position; we formalize this in both `ℝ × ℝ`
   (`circle_of_distance_infinite`) and `ℤ × ℤ` (`int_distance_at_least_four_locations`).
   However, under Section 3.4–3.5 (Eqs. (18)–(19)), the cloud server decrypts the individual
   signed coordinate differences `d_{x_ij} = x_i - x_j` and `d_{y_ij} = y_i - y_j` before
   computing the Euclidean distance; if an attacker obtains both decrypted coordinate
   differences together with `(x_i, y_i)`, then `(x_j, y_j)` is uniquely determined
   (`Papers.arxiv_2301_13511.coord_differences_uniquely_determine_location`).
