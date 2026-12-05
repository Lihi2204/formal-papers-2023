# Combining Decentralized IDentifiers with Proof of Membership to Enable Trust in IoT Networks

Lean 4 (`v4.36.0`) formalization of the cryptographic protocols, algebraic invariants, and
computational complexity bounds in Alessandro Pino, Davide Margaria, and Andrea Vesco,
*Combining Decentralized IDentifiers with Proof of Membership to Enable Trust in IoT Networks*
(`arXiv:2310.08163v1`), verified strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Combining Decentralized IDentifiers with Proof of Membership to Enable Trust in IoT Networks*
- **Author(s)**: Alessandro Pino, Davide Margaria, Andrea Vesco
- **Copyright**: © 2023 IEEE. Personal use of this material is permitted. Permission from IEEE must be obtained for all other uses, in any current or future media, including reprinting/republishing this material for advertising or promotional purposes, creating new collective works, for resale or redistribution to servers or lists, or reuse of any copyrighted component of this work in other works.
- **Source**: https://arxiv.org/abs/2310.08163 (`arXiv:2310.08163v1`); DOI: https://doi.org/10.1109/ITNAC59571.2023.10368540
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source preprint (`arXiv:2310.08163v1`, `main.tex`) is a
cryptographic protocol and performance-analysis paper written in prose without numbered
theorem environments. This formalization models and proves all formalizable mathematical
constructions, protocol invariants, security properties, and closed-form computational cost
formulas from Sections II–V (`main.tex:152–483`) inside `namespace Papers.arxiv_2310_08163`:

1. **Section II — Membership through Merkle Trees (`MerkleMembership.lean`)**: Full binary
   Merkle trees of depth `d` (`2^d` DID leaves), exact leaf/internal/hash counts
   (`2^d`, `2^d - 1`, `2·2^d - 1`), sibling authentication paths of length `d` (`d + 1`
   verification hashes), completeness, exact reproduction of the Fig. 3 four-DID example
   (`main.tex:190, 195`), constructive collision-extraction soundness, exact binding under
   injective hashing, fixed-length single-hash concatenation injectivity (`main.tex:171–172`),
   nonce-authenticated DID + membership verification, Trusted Party (TP)-free intra-tree key
   rotation (`main.tex:204`), root-list revocation (`main.tex:212`), and a concrete 4-leaf
   non-vacuity witness.
2. **Section III — BBS Group Signature `Join_SE` Protocol (`BbsJoinSe.lean`)**: Prime-order
   cyclic group `ZMod p`-exponentiation, multiplicative bilinear pairings
   `e : G₁ × G₂ → Gₜ`, modified public keys `gpk = (g₁, g₂, h, h₁, u, v, w)` and member secret
   keys `gsk_i = (A_i, x_i, y_i)`, the 6-step `Join_SE` Strong Exculpability protocol
   (`main.tex:260–283`) with completeness (`A_i' = A_i`), exact Step 4 characterization
   (`B_i = Y^{1/(γ + x_i)}`), BBS-with-SE key and bilinear pairing equations, perfect
   honest-verifier zero-knowledge simulation, exact reduction of TP share recovery to the
   Discrete Logarithm Problem (`main.tex:283`), algebraic revocation key-update invariance for
   non-revoked members (`main.tex:294–306`), formal edge-case analyses (see
   `## Formalization Notes`), and a concrete non-degenerate witness on
   `Multiplicative (ZMod 7)`.
3. **Sections IV–V — Performance Estimation & Comparative Analysis (`Performance.lean`)**:
   Exact rational (`ℚ`) cost model wired directly to `MerkleTree.buildHashCount` and
   `MerkleProof.verifyHashCount`, the HKDF + Merkle provisioning formula `h(4k + 1)` and
   verification formula `h(d + 1)`, the generalized Shamir's trick multi-scalar factor
   `(2^(ℓ+1) - 1) / (3 · 2^(ℓ-1))` (`main.tex:460`) with closed form, monotonicity, bounds
   `[1, 4/3)`, and strict acceleration (`< ℓ` for `ℓ ≥ 2`), exact rational evaluations
   reproducing Tables II and III at the Table I Raspberry Pi 4 timings, strict dominance of
   the Merkle scheme across all five phases at `k = 32` (`main.tex:479`), exact crossover
   thresholds (`k ≤ 574` provisioning, `k ≤ 4733` proof, `d ≤ 28816` verify), and the
   asymptotic linear-vs-constant trade-off (`main.tex:229, 477`).

*Out of scope:* Empirical Raspberry Pi 4 hardware timing measurements (`main.tex:351–362`,
Table I) are taken as explicit rational benchmark inputs (`rpi4Timings`), and the adapted BBS
`Sign`, `Verify`, and `Open` zero-knowledge proof constructions explicitly omitted by the
authors for conciseness (`main.tex:285`) are not invented.

## Modules & Source Mapping

| Source section (`main.tex`) | Module | Key Lean declarations (`Papers.arxiv_2310_08163.*`) |
| :--- | :--- | :--- |
| §II.A–B (`152–198`, Fig. 3) | `MerkleMembership.lean` | `MerkleTree`, `MerkleProof`, `MerkleProof.verify_authPath`, `merkleVerify_fourLeaves_did1`, `merkleVerify_soundness`, `merkleVerify_eq_root_iff_of_injective`, `singleHash_fixedLength_pairInjective` |
| §II.B–D (`179–213`) | `MerkleMembership.lean` | `TrustedRootList`, `MerkleAuthPayload`, `verifyMerkleAuth_honest`, `verifyMerkleAuth_keyRotation_noTpUpdate`, `verifyMerkleAuth_revocation`, `merkleMembership_nonvacuity` |
| §IV.A (`424–437`) | `MerkleMembership.lean` | `MerkleTree.leafCount_eq`, `MerkleTree.internalCount_eq`, `MerkleTree.buildHashCount_eq`, `MerkleProof.siblings_length`, `MerkleProof.verifyHashCount_eq` |
| §III.A (`258–284`) | `BbsJoinSe.lean` | `zpowMod`, `BilinearPairing`, `BbsSePublicKey`, `BbsSeSecretKey`, `JoinSeTranscript`, `joinSe_check_iff`, `joinSe_completeness`, `joinSe_key_equation`, `joinSe_pairing_equation`, `joinSe_pairing_equation_of_pk`, `joinSe_honest_verifier_zk_simulator`, `joinSe_dlp_reduction`, `joinSe_commit_injective_and_ne_one` |
| §III.B (`294–306`) | `BbsJoinSe.lean` | `joinSe_revocation_update_invariant`, `joinSe_revocation_update_fails_of_revoked`, `bbsJoinSe_nonvacuity` |
| §III.A edge cases (`268–283`) | `BbsJoinSe.lean` | `joinSe_singular_denominator_exists`, `joinSe_trivial_commit_passes_check`, `joinSe_malicious_tp_static_dh_oracle` |
| §IV.A–B (`366–464`, Tables I–III) | `Performance.lean` | `CryptoTimings`, `rpi4Timings`, `merkleProvisioningTime_eq`, `merkleProvisioningTime_eq_tree`, `merkleVerifyTime_eq_proof`, `shamirFactor_closed_form`, `shamirFactor_bounds`, `shamirFactor_strictMono`, `shamirFactor_lt_self`, `merkleProvisioningTime_rpi4_32`, `merkleVerifyTime_rpi4_32`, `bbsProvisioningTime_rpi4`, `bbsProofTime_rpi4`, `bbsVerifyTime_rpi4`, `bbsNetworkUpdateMaxTime_rpi4` |
| §V (`466–483`) | `Performance.lean` | `merkle_outperforms_bbs_all_phases_rpi4_32`, `merkle_provisioning_lt_bbs_iff_rpi4`, `merkle_proof_lt_bbs_iff_rpi4`, `merkle_verify_lt_bbs_iff_rpi4`, `merkle_provisioning_eventually_exceeds_constant` |

## Formalization Notes

During formal verification of `arXiv:2310.08163v1` (`main.tex`),
four mathematical clarifications were identified and recorded with compiling witnesses under
standard Lean axioms:

1. **Non-singularity condition `x_i ≠ -γ` in Step 2 of `Join_SE` (`main.tex:268–270`)**:
   Step 2 states that `γ ∈ ℤ_p^*` and the TP selects `x_i ∈ ℤ_p^*` to compute
   `A_i = (g₁ Y)^{1/(γ + x_i)}` and `H_i = h₁^{1/(γ + x_i)}`. Because `-γ ∈ ℤ_p^*` whenever
   `γ ∈ ℤ_p^*`, independent sampling permits `x_i = -γ`, for which `γ + x_i = 0` is not
   invertible in `ℤ_p` and the algebraic key equation `A_i^{γ + x_i} h₁^{y_i} = g₁` fails
   whenever `g₁ ≠ h₁^{y_i}`. Theorem
   `Papers.arxiv_2310_08163.joinSe_singular_denominator_exists` proves this edge case, and
   `joinSe_key_equation` / `joinSe_pairing_equation` include the explicit side condition
   `(γ : ZMod p) + (x : ZMod p) ≠ 0`.
2. **Degenerate commitment `Y = 1` in Step 4 of `Join_SE` (`main.tex:274`)**:
   Step 4 specifies that the TP checks `A_i' = A_i` without explicitly checking `Y ≠ 1`.
   Theorem `Papers.arxiv_2310_08163.joinSe_trivial_commit_passes_check` proves that
   `(Y, B_i) = (1, 1)` (corresponding to `y_i = 0 ∉ ℤ_p^*`) satisfies `A_i' = A_i`
   unconditionally and yields `A_i = g₁^{1/(γ + x_i)}`, which is completely known to the TP.
   Enforcing `Y ≠ 1` in Step 1/Step 4 prevents this degenerate acceptance.
3. **Honest-verifier vs. malicious-verifier zero-knowledge in Step 3 (`main.tex:272, 283`)**:
   Theorem `Papers.arxiv_2310_08163.joinSe_honest_verifier_zk_simulator` proves that `Join_SE`
   is perfectly honest-verifier zero-knowledge (the TP's view is identically reconstructed from
   `(g₁, h₁, Y, γ, x)` without `y_i`), yielding the exact DLP reduction
   `joinSe_dlp_reduction`. However, because Step 3 computes `B_i = H_i^{-y_i}` directly on an
   unauthenticated TP challenge `H_i`, theorem
   `Papers.arxiv_2310_08163.joinSe_malicious_tp_static_dh_oracle` observes that a malicious TP
   supplying an arbitrary element `H^* ∈ G₁` obtains `(H^*)^{-y_i}`.
4. **Shamir multi-scalar multiplier convention and Table III rounding (`main.tex:408–411, 460`)**:
   The expression `(2^(ℓ + 1) - 1) / (3 · 2^(ℓ - 1))` in `main.tex:460` enters Table III as
   the cost multiplier relative to a single operation (`ℓ ★ m = shamirFactor ℓ · m`, yielding
   an acceleration factor of `ℓ / shamirFactor ℓ` over `ℓ` separate operations). The exact
   rational values on Table I (`227212/3000`, `345812/3000`, `161/30` ms) match the reported
   Table III rounded values (`75.7`, `115.3`, `5.4` ms) within `0.05` ms
   (`bbsProofTime_rpi4`, `bbsVerifyTime_rpi4`, `bbsNetworkUpdateMaxTime_rpi4`).
