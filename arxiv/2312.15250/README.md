# A Security Enhanced Authentication Protocol (`arXiv:2312.15250`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *A Security Enhanced Authentication Protocol* by Sai Sreekar
Vankayalapati, Srijanee Mookherji, and Vanga Odelu (`arXiv:2312.15250`), proving every protocol
specification, cryptanalytic attack, technical-correctness failure, and proposed security
enhancement from `main.tex` unconditionally under standard Lean
axioms.

## Source & Attribution

- **Title**: *A Security Enhanced Authentication Protocol*
- **Author(s)**: Sai Sreekar Vankayalapati, Srijanee Mookherji, Vanga Odelu
- **Copyright**: Copyright © 2023 Sai Sreekar Vankayalapati, Srijanee Mookherji, Vanga Odelu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.15250 (`arXiv:2312.15250v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

The formalization directly builds on canonical cryptographic and probabilistic carriers from
`Mathlib`, `Cslib`, and `CslibFrontier`:

- `Cslib.Crypto.Protocols.PerfectSecrecy.otp`, `otp_perfectlySecret`, and
  `otp_ciphertextDist_eq_uniform` (`Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad`) for
  One-Time Pad encryption over `BitVec ℓ`.
- `Cslib.Crypto.FuzzyExtractor`, `FuzzyExtractor.Correct`, `FuzzyExtractor.CorrectWithError`,
  `FuzzyExtractor.CorrectHamming`, `Cslib.Crypto.SecureSketch`, and
  `SecureSketch.sketchAndExtract` (`CslibFrontier.Crypto.Computational.FuzzyExtractor.Basic`)
  for fuzzy-extractor biometric authentication (Sections 4 and 6.1).
- `Cslib.Crypto.Game`, `Game.succProbability`, `Game.failProbability`, `Game.advantage`, and
  `Cslib.Probability.PMF.uniformOfFintype` for passive eavesdropper advantage (Section 3.2) and
  uniform random nonce replay probability (Sections 3.4 and 5.2).
- `hammingDist` (`Mathlib.InformationTheory.Hamming`), `BitVec`, and `FinEnum.card_bitVec`
  (`Mathlib.Data.FinEnum`).

## Modules

All declarations live in `namespace Papers.arxiv_2312_15250`:

- `Papers/arxiv_2312_15250/Defs.lean`: Table 1 cryptographic primitives (`ProtocolPrimitives`),
  injective bitstring concatenation (`wordToBits`, `concat2`, `concat3`, `concat4`, `bioToBits`),
  bitwise XOR cancellation laws (`xor_cancel_right_iff`, `xor_recover_iff_eq`), OTP perfect
  secrecy bridge (`protocolOtpPerfectSecrecy`), unseen-nonce freshness game
  (`randomNonceFreshGame`, exact success probability `1 - seen.card / 2 ^ ℓ`), timestamp
  freshness window (`isFreshTimestamp`), and a concrete 3-repetition code-offset fuzzy extractor
  (`repetitionSecureSketch`, `repetitionFuzzyExtractor`, `repetitionFuzzyExtractor_correctHamming`).
- `Papers/arxiv_2312_15250/Masud2021.lean`: Section 2 specification of Masud et al. (2021)
  (User Registration, Sensor Node Registration, 5-message Mutual Authentication & Key Agreement,
  and honest SN-side completeness) and Section 3 proofs of all four flaws: biometric hashing
  failure on noise, plaintext session-key exposure & correctness–secrecy dilemma with passive
  eavesdropper advantage `1 - 2 ^ (-ℓ)`, active temporary-identity modification desynchronization
  for both UD and SN (including the corrected-`C_u^*` variant of `main.tex:192`), and
  deterministic + probabilistic (`1 - |S| / 2 ^ ℓ`) replay attacks across `M_1`–`M_5`.
- `Papers/arxiv_2312_15250/Masud2022.lean`: Section 4 specification of Masud et al. (2022)
  (blockchain transactions, blocks, smart-contract ledger `G_1`/`G_2`, fuzzy-extractor login,
  gateway authentication tokens `J` and `h(K_{sn} ∥ R_{sn})`, and single shared session key `SK`
  completeness) and Section 5 proofs of temporary-identity modification desynchronization and
  nonce-substitution replay attacks.
- `Papers/arxiv_2312_15250/EnhancedProtocol.lean`: Section 6 enhancements — fuzzy-extractor
  biometric authentication (`enhanced_bio_auth_exact`, `enhanced_bio_auth_with_error`), hash-based
  verification of updated temporary identities (`verifyUpdatedTempId_rejects_modified`, isolated
  Section 6.2 zero-extra-hash equivalence `verifyUpdatedTempId_iff_eq_kStar`), timestamp
  freshness & authenticated replay/tampering resistance (`enhanced_freshness_rejects_stale_replay`,
  `enhanced_timestamp_tampering_yields_hash_collision`,
  `enhanced_nonce_timestamp_tampering_yields_hash_collision`, sharpness
  `unauthenticated_timestamp_bypassable` and `unauthenticated_nonce_in_tag_bypassable`), and
  end-to-end 5-message enhanced protocol completeness and security proofs (including within-window
  nonce-substitution rejection and active tag-forgery boundaries).
- `Papers/arxiv_2312_15250/Witnesses.lean`: unconditional, non-degenerate 8-bit / 24-bit
  intended-domain witnesses instantiating every attack, enhancement, biometric separation, and
  within-window nonce-binding separation.

## Source-to-Lean Correspondence

| Source Section (`main.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Table 1 (`main.tex:70-90`) | `ProtocolPrimitives`, `concat2`, `concat3`, `concat4`, `bioToBits`, `protocolOtpPerfectSecrecy` | PUF, XOR, injective concatenation, hash, OTP secrecy |
| §2.1–2.3 (`main.tex:92-175`) | `masud2021RegisterUser`, `masud2021RegisterSN`, `masud2021UdStep1`–`masud2021GwStep5`, `masud2021_sn_honest_complete` | Masud et al. (2021) 3-phase protocol and SN completeness |
| §3.1 (`main.tex:181-184`) | `masud2021_biometric_hash_rejects_noisy`, `witness_biometric_noise_separation` | Direct biometric hashing rejects noisy legitimate readings |
| §3.2 (`main.tex:185-192`) | `masud2021_challenge_recovery_iff`, `masud2021_session_key_plaintext_exposure`, `masud2021_ud_correctness_secrecy_dilemma`, `masud2021_plaintext_eavesdropper_advantage`, `masud2021_plaintext_eavesdropper_advantage_ge_half` | `C_u^* ⊕ K_u = C_u ↔ R_u ⊕ K_u = 0`, plaintext `R_u^* = SK_u`, eavesdropper advantage `1 - 2 ^ (-ℓ)` |
| §3.3 (`main.tex:194-224`) | `masud2021_ud_tempId_modification_attack`, `masud2021_corrected_cu_ud_tempId_modification_attack`, `masud2021_sn_tempId_modification_attack` | Unverified `β_u^{new}` and `β_{sn}^{new}` modification and next-session desynchronization |
| §3.4 (`main.tex:226-228`) | `masud2021_replay_m1_succeeds`–`masud2021_replay_m5_succeeds`, `masud2021_replay_m1_random_prob` | Replay via unseen nonce substitution; exact success probability `1 - |S| / 2 ^ ℓ` |
| §4 (`main.tex:230-271`) | `Masud2022Tx`, `Masud2022Block`, `Masud2022Ledger`, `masud2022PayloadG1`, `masud2022PayloadG2`, `masud2022_honest_shared_session_key` | Masud et al. (2022) blockchain, smart contracts, fuzzy extractor, single shared `SK` |
| §5.1 (`main.tex:279-280`) | `masud2022_ud_tempId_modification_attack`, `masud2022_sn_tempId_modification_attack` | Unverified `β_u^{new}` / `β_{sn}^{new}` modification desynchronization in Masud et al. (2022) |
| §5.2 (`main.tex:282-283`) | `masud2022_replay_m1_succeeds`, `masud2022_replay_ud_msg_succeeds`, `masud2022_replay_sn_msg_succeeds`, `masud2022_replay_m1_random_prob` | Nonce-substitution replay attacks on Masud et al. (2022) |
| §6.1 (`main.tex:292-311`) | `enhancedBioAuthGame`, `enhanced_bio_auth_exact`, `enhanced_bio_auth_with_error`, `repetitionFuzzyExtractor_correctHamming`, `enhanced_bio_auth_repetition_exact` | Fuzzy-extractor biometric login correctness (exact and `δ`-error) |
| §6.2 (`main.tex:313-318`) | `verifyUpdatedTempId`, `verifyUpdatedTempId_honest`, `verifyUpdatedTempId_rejects_modified`, `verifyUpdatedTempId_iff_eq_kStar`, `enhanced_ud_rejects_tempId_modification`, `enhanced_sn_rejects_tempId_modification` | Hash verification of `β_u^{new}` and `β_{sn}^{new}` (zero extra hashes in isolation) |
| §6.3 (`main.tex:320-323`) | `enhancedFreshnessCheck`, `authTagWithTimestamp`, `authTagWithNonceTimestamp`, `enhanced_freshness_rejects_stale_replay`, `enhanced_timestamp_tampering_yields_hash_collision`, `enhanced_nonce_timestamp_tampering_yields_hash_collision`, `unauthenticated_timestamp_bypassable`, `unauthenticated_nonce_in_tag_bypassable` | Timestamp freshness, stale & within-window nonce-replay resistance, collision & MAC bounds |
| §6 End-to-End (`main.tex:51,286-326`) | `enhanced_protocol_honest_complete`, `enhanced_ud_rejects_stale_replay`, `enhanced_ud_rejects_timestamp_tampering`, `enhanced_gw_rejects_within_window_nonce_replay_m1`, `enhanced_ud_rejects_within_window_nonce_replay`, `enhanced_sn_rejects_within_window_nonce_replay`, `enhanced_ud_rejects_unforged_replay`, `witness_enhanced_protocol_full_run`, `witness_within_window_nonce_replay_separation` | Complete 5-message enhanced protocol correctness and attack resistance |

## Formalization Notes

- **Explicit nonce-and-timestamp authentication in Section 6.3 (`main.tex:322`)**: Section 6.3
  suggests including the current timestamp instead of or alongside random nonces to prevent
  replay attacks (citing Das et al. [das2018]), without writing explicit message-level hash
  equations for the timestamp. As recorded by `unauthenticated_timestamp_bypassable` and
  `unauthenticated_nonce_in_tag_bypassable`, checking an unauthenticated timestamp window alone
  can be bypassed by overwriting `tMsg` with `tCurr`, and authenticating `(ctx, key, tMsg)`
  without the nonce still allows within-window nonce-substituted replays. `EnhancedProtocol.lean`
  therefore keeps `authTagWithTimestamp` for timestamp-only analysis while binding both nonce and
  timestamp into `authTagWithNonceTimestamp` across `EnhancedM1`–`EnhancedM5`. Under this
  binding, stale replays are unconditionally rejected, fixed-tag timestamp or within-window
  nonce-substitution tampering reduces to a `p.hash` collision
  (`enhanced_nonce_timestamp_tampering_yields_hash_collision`,
  `enhanced_gw_nonce_replay_m1_yields_hash_collision`), and preventing an active adversary from
  forging a fresh tag relies on keyed-hash/MAC unforgeability under the shared secret key
  (`enhanced_ud_rejects_unforged_replay`, `enhanced_gw_rejects_unforged_replay_m1`).
- **Hash-evaluation accounting (`main.tex:51,317,322`)**: In Section 6.2 alone,
  `verifyUpdatedTempId_iff_eq_kStar` shows that when `K_u^* = h(β_u ∥ K_u)` (resp.
  `K_{sn}^* = h(β_{sn} ∥ K_{sn})`), checking `β_u^{new} = K_u^*` requires zero extra hash calls.
  In the combined 5-message enhanced protocol, authenticating `(N_i, T_i)` in every message adds
  `auth1`, `auth3`, `auth5` and binds `(N_2, T_2)` into `kUStar` (resp. `(N_4, T_4)` into
  `kSNStar`) separately from `β_u^{new} = h(β_u ∥ K_u)`, incurring additional hash evaluations
  compared to Masud et al. (2021) in order to close the replay vulnerabilities across `M_1`–`M_5`.
- **Ledger and local-`δ` abstractions (`main.tex:254-267,300`)**: `Masud2022Ledger` models
  smart-contract verification via membership in `userContracts` / `snContracts` (leaving
  `blocks := []` and omitting `txHash` checks), and `enhancedUdStep1` verifies `δ = h(S_1' ∥ H_t)`
  locally at UD rather than transmitting `δ` to GW during registration, matching the 5-message
  flow while preserving all cryptanalytic results.
- **Minor notation clarifications in Section 2 (`main.tex:97,155`)**: Line 97 writes
  `R_{uadd} = (C_{u1}, C_{u2}, ... C_{un})` for the PUF responses to `C_{uadd}`, formalized as
  `addChallenges.map p.pufUD`; line 155 writes `N_u` for the nonce `N_3` sent in `M_3` on line
  138, formalized as `m3.nonce3`. Both the literal `C_u^* = C_u ⊕ R_u` equation (`main.tex:132`)
  and the `C_u^* = C_u ⊕ K_u` variant discussed at `main.tex:192` are formalized.
