# Quantum Forgery Attacks on COPA, AES-COPA and Marble Authenticated Encryption Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yinsong Xu, Wenjie Liu, and Wenbin Yu, *"Quantum forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms"* (`arXiv:2309.14368v1`, DOI `10.1007/s11128-021-03036-w`).

## Overview

This package formalizes the 128-bit finite field $\mathrm{GF}(2^{128}) = \mathbb{F}_2[X] / (X^{128} + X^7 + X^2 + X + 1)$, the generalized analysis of Simon's quantum algorithm with additional collisions directly on `Cslib.Quantum.simonAlg`, the COPA, AES-COPA (v.1 and v.2), and Marble (v1.0, v1.1, v1.2) authenticated encryption schemes, all quantum period-finding forgery attacks in Sections 3–5, the Section 6 / Table 3 efficiency comparison bounds, and concrete 128-bit joint non-vacuity witnesses on the AES-style shifted inverse cipher $x \mapsto (x + 1)^{-1}$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `native_decide`, and zero custom axioms.

## Source & Attribution

- **Title**: *Quantum forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms*
- **Author(s)**: Yinsong Xu, Wenjie Liu, Wenbin Yu
- **Copyright**: Copyright © 2023 Yinsong Xu, Wenjie Liu, Wenbin Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14368v1 (`arXiv:2309.14368v1`, deposited 2023 under CC BY 4.0, corresponding to the 2021 Springer *Quantum Information Processing* publication, DOI: https://doi.org/10.1007/s11128-021-03036-w)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- `CslibFrontier.Computability.QueryComplexity.Simon` (`SimonPromise`, `simonInput`, classical lower-bound query complexity)
- `CslibFrontier.Computability.QueryComplexity.Quantum.Simon` (`simonAlg`, `simonInit`, `run_simonAlg_apply`, `simon_separation`)
- `CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch` (`simonFound`, `le_measureProb_simonFound`, `simon_search_separation`)
- `CslibFrontier.Foundations.Data.BitString.Pad10Star` (`Cslib.BitString.pad10star`, `length_pad10star`)
- `Cslib.Foundations.Data.BitString`, `CslibFrontier.Foundations.Data.BitString.Basic`, `Parity.DotProduct`, `Sign`

## Module Layout

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2309_14368.GF128Poly` | Rabin's criterion proof of `irreducible_gf128Poly` for $X^{128} + X^7 + X^2 + X + 1 \in \mathbb{F}_2[X]$. |
| `Papers.arxiv_2309_14368.GF128` | Diamond-free `GF128` field, `gf128EquivBitString : GF128 ≃+ Cslib.BitString 128`, all paper constants (`c2`–`c54`), $10^*$ padding/unpadding, and 4-differential-uniformity of `invPerm`. |
| `Papers.arxiv_2309_14368.SimonCollision` | Generalized Simon's algorithm with additional collisions on `Cslib.Quantum.simonAlg`, Shi et al.'s `0.6454` threshold, `(n+1)`-bit embedding, and Section 6 / Table 3 bounds. |
| `Papers.arxiv_2309_14368.COPA` | COPA specification and all five Section 3 quantum forgery attacks plus the `main.tex:482` counterexample. |
| `Papers.arxiv_2309_14368.AESCOPA` | AES-COPA v.1 and v.2 specifications and all five Section 4 fractional-message quantum forgery attacks plus the `main.tex:601` counterexample. |
| `Papers.arxiv_2309_14368.Marble` | Marble v1.0/v1.1/v1.2 specifications, Eq. (24)–(25) quantum $L$-recovery, Lu's universal forgery, and Fuhr et al.'s 8-block AD forgery. |
| `Papers.arxiv_2309_14368.NonVacuity` | Concrete 128-bit joint non-vacuity witnesses for every headline attack on `E = invPerm 1` at $c = 4, n = 128$. |
| `Papers.arxiv_2309_14368` | Root umbrella module re-exporting all submodules. |

## Paper Claim-to-Theorem Mapping

| Paper Reference (`arXiv:2309.14368v1`) | Lean Declaration (`Papers.arxiv_2309_14368.*`) |
| --- | --- |
| Table 1: $\mathrm{GF}(2^{128}) = \mathbb{F}_2[X]/(X^{128}+X^7+X^2+X+1)$ | `irreducible_gf128Poly`, `GF128`, `instFieldGF128`, `gf128EquivBitString`, `card_gf128` |
| Section 2.2: Simon's algorithm & exponential quantum separation | `simon_exact_promise_and_separation`, `le_measureProb_simonFound_of_collisionBound` |
| Section 3.2, Case 1 ($d = 1$, no AD, Eqs. 1–3) | `copaNoADOneOracle_eq`, `copaNoADOneOracle_periodic`, `copaTag_noAD_one_forgery`, `copa_noAD_one_quantum_attack` |
| Section 3.2, Case 2 ($d \ge 2$, no AD, Eqs. 4–6) | `copaNoADTwoOracle_eq`, `copaNoADTwoOracle_periodic`, `copaTag_noAD_ge_two_forgery`, `copa_noAD_ge_two_quantum_attack` |
| Section 3.3, Case 1 ($a = d = 2$, full AD, Eqs. 7–9) | `copaADTwoFullOracle_eq`, `copaADTwoFullOracle_simonPromise`, `copaTag_ad_two_full_forgery`, `copa_ad_two_full_quantum_attack` |
| Section 3.3, Case 2 ($a = d = 2$, frac AD, Eqs. 10–11) | `copaADTwoFracOracle_eq`, `copaADTwoFracOracle_simonPromise`, `copaTag_ad_two_frac_forgery`, `copa_ad_two_frac_quantum_attack` |
| Section 3.3, Case 3 ($a, d > 2$, AD, Eqs. 12–13) | `copaADGeThreeOracle_eq`, `copaADGeThreeOracle_periodic`, `copaTag_ad_ge_three_forgery`, `copa_ad_ge_three_quantum_attack`, `copaTag_ad_ge_three_literal_typo_counterexample` |
| Section 4 / Table 2 left: AES-COPA v.1, Case 1 ($d = 2$, Eqs. 14–16) | `aesCopaV1PreTag_single_eq`, `aesCopaV1TwoOracle_periodic`, `aesCopaV1_two_forgery`, `aesCopaV1_two_quantum_attack` |
| Section 4.1, Case 2 ($d > 2$, Eqs. 17–19) | `aesCopaV1PreTag_pair_eq`, `aesCopaV1GeThreeOracle_periodic`, `aesCopaV1_ge_three_forgery`, `aesCopaV1_ge_three_quantum_attack` |
| Section 4.2 / Table 2 right: AES-COPA v.2, Case 1 ($d = 1$, Eqs. 20–21) | `aesCopaV2OneOracle_eq`, `aesCopaV2OneOracle_periodic`, `aesCopaV2_one_forgery`, `aesCopaV2_one_quantum_attack` |
| Section 4.2, Case 2 ($d = 2$, Eqs. 22–23) | `aesCopaV2TwoOracle_eq`, `aesCopaV2TwoOracle_periodic`, `aesCopaV2_two_forgery`, `aesCopaV2_two_quantum_attack` |
| Section 4.2, Case 3 ($d > 2$, `main.tex:601`) | `aesCopaV2GeThreeOracle_eq`, `aesCopaV2_ge_three_forgery`, `aesCopaV2_ge_three_quantum_attack`, `aesCopaV2_ge_three_literal_ref_counterexample` |
| Section 5: Marble v1.0/v1.1/v1.2 & Eq. (24) | `marble_v1_2_eq_v1_0_full`, `marble_s1_eq_sum` |
| Section 5: Quantum $L$-recovery (Eq. 25) & Lu's forgery (`main.tex:637`) | `marbleS1Oracle_eq`, `marbleS1Oracle_periodic`, `marble_recover_L`, `marble_lu_forgery`, `marble_lu_forgery_zero_tau`, `marble_quantum_attack_lu_forgery` |
| Section 5: Fuhr et al.'s 8-block AD forgery (`main.tex:639`) | `marbleStep_four_identical`, `marbleStep_eight_identical`, `marble_fuhr_ad_forgery_v1_1`, `marble_fuhr_ad_forgery_empty_AD`, `marble_fuhr_ad_forgery_all_versions` |
| Section 6 / Table 3: Shi et al. `0.6454` bound & query comparison | `le_measureProb_simonFound_shi_06454`, `shi_bound_c4_gt`, `shi_bound_c4_n128_beats_classical`, `quantum_queries_lt_classical` |
| 128-bit joint non-vacuity on `E = invPerm 1` ($c = 4, n = 128$) | `nonvacuity_copa_*`, `nonvacuity_aesCopaV1_*`, `nonvacuity_aesCopaV2_*`, `nonvacuity_marble_lu_and_fuhr` |

## Formalization Notes

During formalization of `arXiv:2309.14368v1`, two printed statements in `main.tex` were found to require minor corrections under the standing hypotheses; both are accompanied by compiling counterexamples on `E = invPerm 1` (`L = 1 ≠ 0`) and proved sharp repairs:

1. **Section 3.3, Case 3 (`main.tex:482`, `arXiv:2309.14368v1`)**: The printed forged message reads $M[2] \oplus 5L \| M[2] \oplus 5L \| \cdots \| M[d]$ (repeating $M[2]$ in the second block). As witnessed by `Papers.arxiv_2309_14368.copaTag_ad_ge_three_literal_typo_counterexample`, repeating $M[2]$ fails to preserve the COPA tag in general. The sharp repair swaps the first two message blocks as in Section 3.2 Case 2: $M[2] \oplus 5L \| M[1] \oplus 5L \| \cdots \| M[d]$ (`copaTag_ad_ge_three_forgery`, `copa_ad_ge_three_quantum_attack`).
2. **Section 4.2, Case 3 (`main.tex:601`, `arXiv:2309.14368v1`)**: For AES-COPA v.2 with $d > 2$ and fractional $M[d]$, the text notes that only the first two blocks $M[1] \| M[2]$ are needed (so whether the last block is full does not affect the attack), and then writes "The process of our quantum forgery attack is as same as Case 2 in Sect. 4.2." Applying Section 4.2 Case 2 literally swaps $M[1], M[2]$ with mask $17L$, which fails for $d \ge 3$ because $M[2]$ is a full non-final block masked by $6L$ rather than $18L$ (`Papers.arxiv_2309_14368.aesCopaV2_ge_three_literal_ref_counterexample`). The repaired attack applies Section 3.2 Case 2 with mask $5L$ (`aesCopaV2_ge_three_forgery`, `aesCopaV2_ge_three_quantum_attack`).

### Specification and Domain Clarifications

- **Exact $10^*$ unpadding domain**: In Section 3.3 Case 2 (`copaTag_ad_two_frac_forgery`) and Section 4.2 Cases 1–2 (`aesCopaV2_one_forgery`, `aesCopaV2_two_forgery`), removing trailing $10^*$ padding via `unpad10StarBlock` produces a nonempty fractional block of bit-length $1 \le |m'| < 128$ precisely when the shifted 128-bit block is neither $0$ nor `pad10StarBlock []` (`exists_nonempty_unpad10StarBlock`).
- **Period-finding oracle model in Section 5**: Following `main.tex:609` and Eq. (25) (`main.tex:621`), the Marble Simon oracle outputs the internal state $S_1$. The constant final term of Eq. (25) is $E_1(\sigma \oplus \tau \oplus 28L)$ (since $2^2 \cdot 7 = 28$, whereas `main.tex:622` writes $14L$ and omits fixed $\tau$); because that term is independent of $x$, the hidden period is identically $s = \sigma \oplus 6L$.
- **Marble AD final-block domain separation (`main.tex:194, 639`)**: In Marble `v1.1`, every AD block uses coefficient $3^2$, so appending an 8-block identical-masked chunk $B$ directly after any $A$ preserves $(C, T)$ verbatim (`marble_fuhr_ad_forgery_v1_1`). In Marble `v1.0` and `v1.2`, the final AD block uses $3^3$ (or $3^4$ when fractional in `v1.0`); appending $B$ works verbatim for empty AD (`marble_fuhr_ad_forgery_empty_AD`), and for arbitrary nonempty $A = A_{\mathrm{init}} \| A[a]$ after XOR-adjusting $A[a]$ by $2^{a-1}(c_{\mathrm{final}} \oplus 3^2)L$ (`marble_fuhr_ad_forgery_all_versions`).
- **Minor equation shorthand in `main.tex`**: Eq. (4) omits $L$ after $2^{d-1} 3^2$; Eq. (13) writes $14L$ where $d = 3$ has $2^2 \cdot 7L = 28L$; Eq. (19) suppresses fixed $V$ and $M[d]$ inside `XLS_d`; and `main.tex:637` sets $\tau = 0$ for empty AD. All formalized definitions retain every parameter explicitly.
