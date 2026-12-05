# PARseL: Towards a Verified Root-of-Trust over seL4

Lean 4 (`v4.36.0`) formalization of *PARseL: Towards a Verified Root-of-Trust over seL4* (`arXiv:2308.11921`).

## Source & Attribution

- **Title**: *PARseL: Towards a Verified Root-of-Trust over seL4*
- **Author(s)**: Ivan De Oliveira Nunes, Seoyeon Hwang, Sashidhar Jakkamsetti, Norrathep Rattanavipanon, Gene Tsudik
- **Copyright**: Copyright © 2023 Ivan De Oliveira Nunes, Seoyeon Hwang, Sashidhar Jakkamsetti, Norrathep Rattanavipanon, Gene Tsudik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.11921 (`arXiv:2308.11921`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

PARseL is a software-based Root-of-Trust (RoT) architecture built on top of the seL4 microkernel for Remote Attestation (RA) of isolated User Processes (`UP`s). The source paper (`main.tex`) specifies a 7-phase boot and runtime execution model, formally verifies the Signer Process (`SP`) in `F*`/`Low*` for functional correctness, memory safety, state invariance, and secret independence (Section 5.2), proves end-to-end attestation soundness and completeness across three adversarial cases (Section 6), and analyzes W^X static-measurement boundaries and unexpected `UP` termination (Section 7).

This formalization covers all formal definitions, program-verification properties, protocol invariants, security arguments, and boundary analyses from `main.tex` inside `namespace Papers.arxiv_2308_11921`, exported via `Papers/arxiv_2308_11921.lean`. In addition to the paper's symbolic Section 6 security argument, `ComputationalSecurity.lean` proves asymptotic probabilistic polynomial-time (PPT) cryptographic reductions for both the asymmetric (`EdDSA` / `SignatureScheme`) and symmetric (`HMAC` / `MACScheme`) modes of PARseL. Hardware/benchmark measurements (Section 5.3, Tables I–II) and C/assembly code-generation artifacts (`KaRaMeL`, `seL4` C bindings) are outside the mathematical scope of a Lean proof.

## Upstream Libraries Reused

This formalization builds directly on upstream `Cslib` and `CslibFrontier` carriers rather than re-implementing them:

- `Cslib.DataStructure.StateTransitionSpec`, `StateTransitionSpec.Client`, `StateTransitionSpec.Hoare`, `StateTransitionSpec.DemonicValid`, and `StateTransitionSpec.Total` (`CslibFrontier.DataStructure.StateTransition`) for the `Low*`/`seL4` IPC effect and Signer Process Hoare verification (`HyperStack.lean`, `RuntimeSP.lean`).
- `Cslib.LTS`, `LTS.TrInv`, `LTS.MTrInv`, `LTS.MTr`, and `LTS.OmegaExecution` (`Cslib.Foundations.Semantics.LTS.*`) for finite-trace and infinite-run (`ω`-execution) invariants of the Signer Process and the 7-phase PARseL system (`RuntimeSP.lean`, `SystemModel.lean`, `Security.lean`).
- `Cslib.Crypto.SignatureScheme`, `WordSignatureScheme`, `HashAndSign.scheme`, `SignatureScheme.EUFCMA.wordEUFCMA_of_hashFamily`, `HashAndSign.not_eufCMA_scheme_of_collision`, `MACScheme`, `HashFamily`, and `CollisionResistantOn.of_extract` (`CslibFrontier.Crypto.Computational.*`) for asymptotic PPT security reductions (`ComputationalSecurity.lean`).

## Module & Source Correspondence

| Source section / item (`main.tex`) | Lean module | Main Lean declarations (`Papers.arxiv_2308_11921.*`) |
| :--- | :--- | :--- |
| Sec 5.2 (`main.tex:797-895`), Fig. 6 (`fig:functional_correctness_sign_assertion`) | `ByteEncoding.lean` | `uint64ToBytesBE`, `uint64FromBytesBE`, `uintsToBytesBE`, `uintsFromBytesBE`, `uintsFromBytesBE_toBytesBE`, `uintsToBytesBE_fromBytesBE`, `attestPayload`, `attestPayload_injective`, `attestPayload_meas` |
| Sec 2.3 (`main.tex:417-454`), Sec 5.2 (`main.tex:776-820`), Fig. 5 (`fig:sel4_GetMR`) | `HyperStack.lean` | `Secrecy`, `MemLoc`, `CryptoOps`, `HyperStack`, `Modifies`, `StackEffect`, `LowEquiv`, `spMachineSpec`, `hoare_seL4_GetMR`, `hoare_seL4_SetMR`, `hoare_seL4_Recv`, `hoare_seL4_Reply`, `spStepObs_lowEquiv` |
| Sec 4.4 Eq. (1) (`eq:sign`, `main.tex:679-681`), Sec 5.2 (`main.tex:821-952`), Figs. 6–7 (`fig:invariance`) | `RuntimeSP.lean` | `spRuntimeClient`, `spRuntime_hoare`, `spRuntime_functional_correctness`, `spRuntime_state_invariance`, `spRuntime_memory_safety`, `spRuntime_buffers_disjoint`, `spRuntime_hoare_ed25519`, `spRuntime_hoare_hmac_sha256`, `spRuntime_secret_independence`, `spRuntime_timing_independence`, `spRuntimeLTS`, `spRuntimeLTS_omega_invariant` |
| Sec 4.3–4.4 (`main.tex:620-702`), Sec 7 (`main.tex:1060-1079`) | `SystemModel.lean` | `ParselDeviceState`, `ParselAction`, `parselLTS`, `ParselDeviceInv`, `parselDeviceInv_init`, `parselLTS_trInv`, `parselLTS_mtrInv`, `parselLTS_omega_inv`, `parsel_badge_injective`, `parsel_runtime_frozen_binaries`, `parsel_terminated_up_no_impersonation`, `wx_necessary_for_code_integrity` |
| Sec 6 (`sec:security_analysis`, `main.tex:1017-1058`): Security Definition & Cases (1)–(3) | `Security.lean` | `expectedDigest`, `vrfAccepts`, `AuthenticProcessOnDevice`, `security_case1_wrong_device`, `security_case2_wrong_software`, `security_case3_wrong_software_wrong_device`, `parsel_security_completeness`, `parsel_security_soundness`, `parsel_satisfies_security_definition`, `parsel_security_ed25519`, `parsel_security_hmac`, `parsel_security_nonvacuity_witness`, `case1_requires_unique_keys`, `case2_requires_collision_free_hash` |
| Sec 4.4 Eq. (1) & Sec 6 (`main.tex:507, 679-697, 870, 1017-1058`): Asymptotic PPT reductions | `ComputationalSecurity.lean` | `encAttestTriple`, `parselAttestHash`, `parselAttestHash_collisionResistant`, `parselAttestHash_hashFamily`, `parselAsymScheme`, `parselAsymScheme_sign_triple`, `parselAsymScheme_verify_triple`, `parselAsymScheme_eufCma`, `parselAsymScheme_broken_of_boot_collision`, `parselSymGame`, `succProbability_parselSymGame_le`, `parselSym_eufCma` |

## Formalization Notes

No mathematical inconsistencies were found in the compiled claims of `arXiv:2308.11921`. The following modeling choices make implicit system and cryptographic assumptions explicit:

1. **Symbolic vs. Computational Cryptographic Assumptions (Section 6)**:
   In `Security.lean`, the Section 6 proof is formalized faithfully to the paper's trace-based argument: unforgeability is expressed as a trace-soundness premise (every verifying token under `Vrf`'s key for `Prv` was produced by `Prv`'s `SP`), and hash collision-freeness is scoped to the attested payloads and measured binaries rather than asserting impossible global injectivity on unbounded `Binary → ByteBlock 32`. `parsel_security_nonvacuity_witness` demonstrates joint satisfiability of all hypotheses on a concrete 2-device, 2-process system with distinct keys and distinct binaries, while `case1_requires_unique_keys` and `case2_requires_collision_free_hash` establish hypothesis sharpness. To discharge the idealized unforgeability and collision-freeness assumptions asymptotically, `ComputationalSecurity.lean` proves full adaptive `EUFCMA` reductions for both asymmetric (`SignatureScheme` + `HashFamily`) and symmetric (`MACScheme` + `HashFamily`) PARseL against arbitrary oracle-PPT adversaries.
2. **Domain Separation in Two-Level Attestation Hashing (`ComputationalSecurity.lean`)**:
   In `parselAttestHash`, properly framed attestation triples `(chal, pk, bin)` are prefixed with `false` before the outer hash (`H s (false :: encAttestTriple (chal, pk, H s bin))`), while non-triple bit strings are prefixed with `true`, preventing cross-type collisions between inner boot measurements and outer runtime payloads so that `parselAttestHash` reduces directly to `CollisionResistant H`.
3. **Static Root-of-Trust Boundary (Section 7)**:
   `SystemModel.lean` models the `PSMT` W^X capability check explicitly during Phase 2 (`spawn`), preserving binary immutability (`parsel_runtime_frozen_binaries`) across all subsequent runtime steps while allowing `UP` data-memory writes and unexpected `UP` termination (`parsel_terminated_up_no_impersonation`). The converse `wx_necessary_for_code_integrity` shows that permitting a `writeCode` capability breaks code-measurement integrity even when the hash function is deterministic and boot-time measurement succeeded.
