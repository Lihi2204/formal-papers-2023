module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Sreekar Vankayalapati, Srijanee
   Mookherji, Vanga Odelu, "A Security Enhanced Authentication Protocol", arXiv:2312.15250,
   https://arxiv.org/abs/2312.15250. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15250.EnhancedProtocol
public import Papers.arxiv_2312_15250.Masud2021
public import Papers.arxiv_2312_15250.Masud2022

/-!
# Concrete Non-Degenerate Witnesses (`arXiv:2312.15250`)

This module provides unconditional, non-degenerate, intended-domain joint-hypothesis witnesses at
word width `ℓ = 8` (24-bit biometric templates `Fin 3 → BitVec 8`) demonstrating non-vacuity and
concrete separation for every attack and enhancement formalized across Sections 2–6 of
`arXiv:2312.15250`:

* `witness_biometric_noise_separation`: exhibits a 1-coordinate noisy biometric reading rejected
  by Masud et al. (2021)'s raw hash (`Section 3.1`) yet accepted with probability `1` by the
  Section 6.1 fuzzy extractor (`repetitionFuzzyExtractor 8`).
* `witness_masud2021_plaintext_leakage_and_dilemma`: exhibits concrete non-zero parameters for
  both branches of Section 3.2 (plaintext `SK_u` exposure with eavesdropper advantage `255 / 256`,
  and challenge-recovery failure when `R_u ≠ K_u`).
* `witness_masud2021_tempId_modification_and_fix`: exhibits active `β_u^{new}` / `β_{sn}^{new}`
  tampering breaking Masud et al. (2021) (`Section 3.3`) yet rejected by Section 6.2.
* `witness_replay_and_timestamp_fix`: exhibits nonce-substitution replay succeeding against
  Masud et al. (2021) with probability `127 / 128` (`Section 3.4`), while Section 6.3 rejects
  both stale replay and timestamp tampering.
* `witness_masud2022_honest_and_attacks`: exhibits honest shared-key establishment (`Section 4`),
  temporary-ID modification (`Section 5.1`), and replay (`Section 5.2`) on Masud et al. (2022).
* `witness_enhanced_protocol_full_run`: exhibits an end-to-end 5-message execution of the
  enhanced protocol on noisy biometrics with synchronized temporary IDs and masked `R_u^* ≠ SK_u`.
* `witness_within_window_nonce_replay_separation`: exhibits a within-window (`tMsg = 10`,
  `tCurr = 12`, `maxDelay = 5`) nonce substitution (`0x05#8 ↦ 0x99#8`) that bypasses a
  nonce-unauthenticated tag (`authTagWithTimestamp`) yet is rejected by `enhancedGwStep2` via
  `authTagWithNonceTimestamp`.
-/

public section

namespace Papers.arxiv_2312_15250

open Cslib Cslib.Crypto Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Non-degenerate 8-bit primitives and 24-bit biometric templates -/

/-- Non-degenerate 8-bit protocol primitives: distinct bijective PUFs `pufUD`, `pufSN` and a
polynomial-style rolling hash on `List Bool → BitVec 8`. -/
@[expose]
def concretePrimitives : ProtocolPrimitives 8 where
  pufUD x := x ^^^ 0xA5#8
  pufSN x := x ^^^ 0x5A#8
  hash xs :=
    let res :=
      xs.foldl (fun (st : ℕ × ℕ) b ↦ (st.1 + 1, if b then st.2 + st.1 + 1 else st.2)) (0, 0)
    BitVec.ofNat 8 res.2

/-- Concrete registered 24-bit biometric template `B_m : Fin 3 → BitVec 8`. -/
@[expose]
def concreteBioOrig : Fin 3 → BitVec 8
  | ⟨0, _⟩ => 0x12#8
  | ⟨1, _⟩ => 0x34#8
  | ⟨2, _⟩ => 0x56#8

/-- Concrete noisy 24-bit biometric template `B_m'` differing from `concreteBioOrig` in a single
bit of coordinate `1` (`hammingDist = 1`). -/
@[expose]
def concreteBioNoisy : Fin 3 → BitVec 8
  | ⟨0, _⟩ => 0x12#8
  | ⟨1, _⟩ => 0x35#8
  | ⟨2, _⟩ => 0x56#8

/-- The concrete biometric templates have exact Hamming distance `1`. -/
theorem concrete_bio_hammingDist_eq_one : hammingDist concreteBioOrig concreteBioNoisy = 1 := by
  decide

/-! ### Witness 1: Biometric noise separation (Sections 3.1 & 6.1) -/

/-- Unconditional concrete separation between Section 3.1 (raw biometric hashing) and Section 6.1
(fuzzy extractor): on a single-coordinate noisy biometric (`hammingDist = 1`), Masud et al.
(2021) rejects the legitimate user, whereas `repetitionFuzzyExtractor 8` accepts with
probability `1`. -/
theorem witness_biometric_noise_separation :
    hammingDist concreteBioOrig concreteBioNoisy = 1 ∧
    concretePrimitives.hashBio concreteBioNoisy 0x77#8 ≠
      concretePrimitives.hashBio concreteBioOrig 0x77#8 ∧
    (let ud :=
        (masud2021RegisterUser concretePrimitives 0x01#8 0x11#8 0x22#8 0x33#8 [0x44#8]
          concreteBioOrig 0x77#8).1;
      masud2021UdStep1 concretePrimitives ud concreteBioNoisy 0x77#8 0x88#8 = none) ∧
    enhancedBioAuthGame concretePrimitives (repetitionFuzzyExtractor 8)
      concreteBioOrig concreteBioNoisy 0x77#8 = PMF.pure true := by
  have hdist : hammingDist concreteBioOrig concreteBioNoisy = 1 :=
    concrete_bio_hammingDist_eq_one
  have hnocoll :
      concretePrimitives.hashBio concreteBioNoisy 0x77#8 ≠
        concretePrimitives.hashBio concreteBioOrig 0x77#8 := by
    decide
  refine ⟨hdist, hnocoll, ?_, ?_⟩
  · exact masud2021_biometric_hash_rejects_noisy concretePrimitives 0x01#8 0x11#8 0x22#8 0x33#8
      [0x44#8] concreteBioOrig concreteBioNoisy 0x77#8 0x88#8 hnocoll
  · exact enhanced_bio_auth_repetition_exact concretePrimitives (le_of_eq hdist) 0x77#8

/-! ### Witness 2: Plaintext session-key exposure and dilemma (Section 3.2) -/

/-- Unconditional concrete witness for Section 3.2 (`main.tex:185-192`):
1. When `K_u = P_{UD}(C_u) = 0xB4#8` (`R_u ⊕ K_u = 0`), UD recovers `C_u = 0x11#8` and transmits
   the non-zero session key `SK_u = 0xC9#8` in plaintext as `M_3.rUStar`, giving the passive
   eavesdropper exact advantage `255 / 256`.
2. When `K_u = 0x22#8 ≠ P_{UD}(C_u)`, UD fails to recover `C_u`. -/
theorem witness_masud2021_plaintext_leakage_and_dilemma :
    (let (ud, gwU) :=
        masud2021RegisterUser concretePrimitives 0x01#8 0x11#8 0x20#8 0xB4#8 []
          concreteBioOrig 0x77#8;
      ∃ m1 m2 gwU' seenGW' m3 ud',
        masud2021UdStep1 concretePrimitives ud concreteBioOrig 0x77#8 0x05#8 = some m1 ∧
        masud2021GwStep2 concretePrimitives gwU ∅ m1 0xC9#8 0x06#8 = some (m2, gwU', seenGW') ∧
        masud2021UdStep3 concretePrimitives ud m2 0x07#8 0x30#8 = some (m3, ud') ∧
        m2.cUStar ^^^ ud.secretKey = 0x11#8 ∧
        ud'.sessionKey = some 0xC9#8 ∧
        m3.rUStar = 0xC9#8) ∧
    (Game.advantage
      (masud2021PlaintextRealGame 8 (concretePrimitives.pufUD 0x11#8) 0xB4#8)
      (masud2021PlaintextIdealGame 8 (concretePrimitives.pufUD 0x11#8) 0xB4#8) : ℝ) =
      255 / 256 ∧
    (0x11#8 ^^^ concretePrimitives.pufUD 0x11#8) ^^^ 0x22#8 ≠ 0x11#8 := by
  have hrk : concretePrimitives.pufUD 0x11#8 ^^^ 0xB4#8 = 0#8 := by decide
  refine ⟨?_, ?_, by decide⟩
  · exact masud2021_session_key_plaintext_exposure concretePrimitives 0x01#8 0x11#8 0x20#8 0xB4#8
      0xC9#8 0x05#8 0x06#8 0x07#8 0x30#8 [] concreteBioOrig 0x77#8 ∅ (by simp) hrk
  · rw [masud2021_plaintext_eavesdropper_advantage hrk]
    norm_num

/-! ### Witness 3: Temporary-ID modification attack and Section 6.2 fix (Sections 3.3 & 6.2) -/

/-- Unconditional concrete witness contrasting Section 3.3 and Section 6.2:
replacing `β_u^{new}` with `β_u^{new} ⊕ 1` succeeds and desynchronizes Masud et al. (2021),
while `verifyUpdatedTempId` and `enhancedUdStep3` deterministically reject the same tampering. -/
theorem witness_masud2021_tempId_modification_and_fix :
    let betaBad := concretePrimitives.hash2 0x20#8 0x33#8 ^^^ 0x01#8
    (let (ud, gwU) :=
        masud2021RegisterUser concretePrimitives 0x01#8 0x11#8 0x20#8 0x33#8 []
          concreteBioOrig 0x77#8;
      ∃ m1 m2 gwU' seenGW' m3 ud' m1Next,
        masud2021UdStep1 concretePrimitives ud concreteBioOrig 0x77#8 0x05#8 = some m1 ∧
        masud2021GwStep2 concretePrimitives gwU ∅ m1 0xC9#8 0x06#8 = some (m2, gwU', seenGW') ∧
        masud2021UdStep3 concretePrimitives ud (modifyM2TempId m2 betaBad) 0x07#8 0x30#8 =
          some (m3, ud') ∧
        ud'.tempId = betaBad ∧
        ud'.tempId ≠ gwU'.tempId ∧
        masud2021UdStep1 concretePrimitives ud' concreteBioOrig 0x77#8 0x09#8 = some m1Next ∧
        masud2021GwStep2 concretePrimitives gwU' seenGW' m1Next 0xD1#8 0x0A#8 = none) ∧
    verifyUpdatedTempId concretePrimitives 0x20#8 0x33#8 betaBad = false := by
  have hmod :
      concretePrimitives.hash2 0x20#8 0x33#8 ^^^ 0x01#8 ≠
        concretePrimitives.hash2 0x20#8 0x33#8 := by
    decide
  refine ⟨?_, ?_⟩
  · exact masud2021_ud_tempId_modification_attack concretePrimitives 0x01#8 0x11#8 0x20#8 0x33#8
      0xC9#8 0x05#8 0x06#8 0x07#8 0x30#8 (concretePrimitives.hash2 0x20#8 0x33#8 ^^^ 0x01#8)
      0x09#8 0xD1#8 0x0A#8 [] concreteBioOrig 0x77#8 ∅ (by simp) hmod
  · exact verifyUpdatedTempId_rejects_modified concretePrimitives 0x20#8 0x33#8 _ hmod

/-! ### Witness 4: Nonce replay probability and Section 6.3 timestamp fix (Sections 3.4 & 6.3) -/

/-- Unconditional concrete witness contrasting Section 3.4 and Section 6.3 on a non-empty nonce
cache `seen = {0x01#8, 0x02#8}`:
1. Replaying a captured Masud et al. (2021) `M_1` with unseen nonce `0x03#8` succeeds, and
   uniform random nonce selection succeeds with exact probability `127 / 128`.
2. In Section 6.3, a stale replay (`tMsg = 10`, `maxDelay = 5`, `tCurr = 20`) is rejected even
   with unseen nonce `0x03#8`, and timestamp tampering (`10 ↦ 20`) fails tag authentication. -/
theorem witness_replay_and_timestamp_fix :
    let seen : Finset (BitVec 8) := {0x01#8, 0x02#8}
    let gwU :=
      (masud2021RegisterUser concretePrimitives 0x01#8 0x11#8 0x20#8 0x33#8 []
        concreteBioOrig 0x77#8).2
    let m1 : Masud2021M1 8 := ⟨0x20#8, 0x01#8⟩
    (masud2021GwStep2 concretePrimitives gwU seen (replayM1 m1 0x03#8) 0xC9#8 0x06#8).isSome =
      true ∧
    (Game.succProbability
      (masud2021RandomReplayM1Game concretePrimitives gwU seen m1 0xC9#8 0x06#8) : ℝ) =
      127 / 128 ∧
    enhancedFreshnessCheck seen 0x03#8 10 20 5 = false ∧
    authTagWithTimestamp concretePrimitives 0x20#8 0x33#8 10 ≠
      authTagWithTimestamp concretePrimitives 0x20#8 0x33#8 20 := by
  have hfresh : (0x03#8 : BitVec 8) ∉ ({0x01#8, 0x02#8} : Finset (BitVec 8)) := by decide
  have hcard : ({0x01#8, 0x02#8} : Finset (BitVec 8)).card = 2 := by decide
  have hnoColl :
      concretePrimitives.hash3 0x20#8 0x33#8 (BitVec.ofNat 8 20) ≠
        concretePrimitives.hash3 0x20#8 0x33#8 (BitVec.ofNat 8 10) := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact masud2021_replay_m1_succeeds concretePrimitives _ _ _ 0xC9#8 0x06#8 0x03#8 rfl hfresh
  · rw [masud2021_replay_m1_random_prob concretePrimitives _ _ _ 0xC9#8 0x06#8 rfl, hcard]
    norm_num
  · exact enhanced_freshness_rejects_stale_replay _ _ (by omega)
  · exact enhanced_auth_timestamp_rejects_tampering concretePrimitives 0x20#8 0x33#8 10 20 hnoColl

/-! ### Witness 5: Masud et al. (2022) honest execution and attacks (Sections 4 & 5) -/

/-- Unconditional concrete witness for Masud et al. (2022) (Sections 4–5): using
`repetitionFuzzyExtractor 8` on noisy biometric `concreteBioNoisy` (`hammingDist = 1`), honest
execution establishes the shared session key `0xE7#8` at both UD and SN, while Section 5.1
temporary-identity tampering desynchronizes UD and Section 5.2 uniform random nonce replay
succeeds with probability `127 / 128`. -/
theorem witness_masud2022_honest_and_attacks :
    ∃ (s1 : BitVec 8) (s2 : SketchHelper (Fin 3 → BitVec 8) (BitVec 8)),
      (let (ud, gwU, sn, gwSN, ledger) :=
          masud2022Register concretePrimitives s1 s2 0x77#8 0x01#8 0x11#8 0x20#8 0x33#8
            0x02#8 0x15#8 0x40#8 0x55#8 0xA0#8 0xB0#8;
        (∃ m1 udMsg gwU' seenGW' ud' snMsg gwSN' sn',
          masud2022UdLogin concretePrimitives ud s1 0x77#8 0x05#8 = some m1 ∧
          masud2022GwAuthUD concretePrimitives ledger gwU ∅ m1 0xA0#8 0xE7#8 0x06#8 =
            some (udMsg, gwU', seenGW') ∧
          masud2022UdFinish concretePrimitives ud udMsg = some ud' ∧
          masud2022GwAuthSN concretePrimitives ledger gwSN 0x40#8 0xB0#8 0xE7#8 0x08#8 =
            some (snMsg, gwSN') ∧
          masud2022SnFinish concretePrimitives sn snMsg = some sn' ∧
          ud'.sessionKey = some 0xE7#8 ∧
          sn'.sessionKey = some 0xE7#8) ∧
        (Game.succProbability
          (masud2022RandomReplayM1Game concretePrimitives ledger gwU {0x01#8, 0x02#8}
            ⟨0x20#8, 0x01#8⟩ 0xA0#8 0xE7#8 0x06#8) : ℝ) = 127 / 128) := by
  obtain ⟨⟨s1, s2⟩, hgen⟩ :=
    PMF.support_nonempty (ProbComp.eval ((repetitionFuzzyExtractor 8).gen concreteBioOrig))
  obtain ⟨s1', hrep⟩ :=
    PMF.support_nonempty (ProbComp.eval ((repetitionFuzzyExtractor 8).rep concreteBioNoisy s2))
  have hs1 : s1' = s1 :=
    repetitionFuzzyExtractor_correctHamming 8 concreteBioOrig concreteBioNoisy
      (le_of_eq concrete_bio_hammingDist_eq_one) s1 s2 hgen s1' hrep
  refine ⟨s1, s2, ?_, ?_⟩
  · have hhon := masud2022_honest_shared_session_key concretePrimitives
      (repetitionFuzzyExtractor 8) hammingDist 1 (repetitionFuzzyExtractor_correctHamming 8)
      concreteBioOrig concreteBioNoisy (le_of_eq concrete_bio_hammingDist_eq_one)
      0x77#8 0x01#8 0x11#8 0x20#8 0x33#8 0x02#8 0x15#8 0x40#8 0x55#8 0xA0#8 0xB0#8
      0xE7#8 0x05#8 0x06#8 0x08#8 ∅ (by simp) hgen hrep
    rw [hs1] at hhon
    obtain ⟨m1, udMsg, gwU', seenGW', ud', snMsg, gwSN', sn', h1, h2, h3, h4, h5, h6, h7, _⟩ := hhon
    exact ⟨m1, udMsg, gwU', seenGW', ud', snMsg, gwSN', sn', h1, h2, h3, h4, h5, h6, h7⟩
  · have hcard : ({0x01#8, 0x02#8} : Finset (BitVec 8)).card = 2 := by decide
    have hcontract :=
      masud2022Register_verifyUserContract concretePrimitives s1 s2 0x77#8 0x01#8 0x11#8 0x20#8
        0x33#8 0x02#8 0x15#8 0x40#8 0x55#8 0xA0#8 0xB0#8
    rw [masud2022_replay_m1_random_prob concretePrimitives _ _ _ _ 0xA0#8 0xE7#8 0x06#8
      rfl hcontract, hcard]
    norm_num

/-! ### Witness 6: End-to-end enhanced protocol run (Section 6) -/

/-- Unconditional concrete end-to-end witness for the enhanced 5-message protocol (Section 6) on
noisy biometrics (`hammingDist = 1`), non-matching `R_u ≠ K_u`, and bounded transmission delay
`maxDelay = 5`: all five steps succeed, UD and SN establish `0xC9#8` and `0xD3#8`, temporary
identities stay synchronized with GW, and `M_3.rUStar ≠ 0xC9#8` (no plaintext key leakage). -/
theorem witness_enhanced_protocol_full_run :
    ∃ s1 s2 s1',
      (s1, s2) ∈ (ProbComp.eval ((repetitionFuzzyExtractor 8).gen concreteBioOrig)).support ∧
      s1' ∈ (ProbComp.eval ((repetitionFuzzyExtractor 8).rep concreteBioNoisy s2)).support ∧
      (let (ud, gwU, sn, gwSN) :=
          enhancedRegister concretePrimitives s1 s2 0x77#8 0x01#8 0x11#8 0x20#8 0x33#8
            0x02#8 0x15#8 0x40#8 0x55#8;
        ∃ m1 m2 gwU' seen1 m3 ud' m4 gwSN' seen2 m5 sn' seen3,
          enhancedUdStep1 concretePrimitives ud s1' 0x77#8 0x05#8 10 = some m1 ∧
          enhancedGwStep2 concretePrimitives gwU ∅ m1 12 5 0xC9#8 0x06#8 13 =
            some (m2, gwU', seen1) ∧
          enhancedUdStep3 concretePrimitives ud m2 15 5 0x07#8 0x40#8 16 = some (m3, ud') ∧
          enhancedGwStep4 concretePrimitives gwU' gwSN seen1 m3 18 5 0xC9#8 0xD3#8 0x08#8 19 =
            some (m4, gwSN', seen2) ∧
          enhancedSnStep5 concretePrimitives sn m4 21 5 0x09#8 22 = some (m5, sn') ∧
          enhancedGwStep5 concretePrimitives gwSN' seen2 m5 24 5 0xD3#8 = some seen3 ∧
          ud'.sessionKey = some 0xC9#8 ∧
          sn'.sessionKey = some 0xD3#8 ∧
          ud'.tempId = gwU'.tempId ∧
          sn'.tempId = gwSN'.tempId ∧
          m3.rUStar ≠ 0xC9#8) := by
  obtain ⟨⟨s1, s2⟩, hgen⟩ :=
    PMF.support_nonempty (ProbComp.eval ((repetitionFuzzyExtractor 8).gen concreteBioOrig))
  obtain ⟨s1', hrep⟩ :=
    PMF.support_nonempty (ProbComp.eval ((repetitionFuzzyExtractor 8).rep concreteBioNoisy s2))
  refine ⟨s1, s2, s1', hgen, hrep, ?_⟩
  exact enhanced_protocol_honest_complete concretePrimitives (repetitionFuzzyExtractor 8)
    hammingDist 1 (repetitionFuzzyExtractor_correctHamming 8)
    concreteBioOrig concreteBioNoisy (le_of_eq concrete_bio_hammingDist_eq_one)
    0x77#8 0x01#8 0x11#8 0x20#8 0x33#8 0x02#8 0x15#8 0x40#8 0x55#8 0xC9#8 0xD3#8
    0x05#8 0x06#8 0x07#8 0x08#8 0x09#8
    10 12 13 15 16 18 19 21 22 24 5
    (by omega) (by omega) (by omega) (by omega) (by omega)
    ∅ (by simp) (by decide) (by decide) (by decide) hgen hrep

/-! ### Witness 7: Within-window nonce-substitution replay separation (Section 6.3) -/

/-- Unconditional concrete separation at `tMsg = 10`, `tCurr = 12`, `maxDelay = 5` (strictly
within the timestamp window): substituting unseen nonce `0x99#8` for `0x05#8` bypasses a
timestamp-only tag (`authTagWithTimestamp`), whereas `enhancedGwStep2` rejects `{ m1 with
nonce1 := 0x99#8 }` via `authTagWithNonceTimestamp`. -/
theorem witness_within_window_nonce_replay_separation :
    let seen : Finset (BitVec 8) := {0x05#8}
    let gwU : EnhancedGWUser 8 :=
      ⟨0x01#8, 0x20#8, 0x33#8, 0x11#8, concretePrimitives.pufUD 0x11#8, none⟩
    let tag := authTagWithNonceTimestamp concretePrimitives 0x20#8 0x33#8 0x05#8 10
    let m1 : EnhancedM1 8 := ⟨0x20#8, 0x05#8, 10, tag⟩
    enhancedFreshnessCheck seen 0x99#8 10 12 5 = true ∧
      authTagWithTimestamp concretePrimitives 0x20#8 0x33#8 10 =
        authTagWithTimestamp concretePrimitives 0x20#8 0x33#8 10 ∧
      enhancedGwStep2 concretePrimitives gwU seen { m1 with nonce1 := 0x99#8 } 12 5 0xC9#8
        0x06#8 13 = none := by
  have hnoColl :
      concretePrimitives.hash4 0x20#8 0x33#8 0x99#8 (BitVec.ofNat 8 10) ≠
        concretePrimitives.hash4 0x20#8 0x33#8 0x05#8 (BitVec.ofNat 8 10) := by
    decide
  refine ⟨?_, rfl, ?_⟩
  · exact (unauthenticated_nonce_in_tag_bypassable concretePrimitives 0x20#8 0x33#8 {0x05#8}
      0x99#8 (by decide) (by omega) (by omega)).1
  · exact enhanced_gw_rejects_within_window_nonce_replay_m1 concretePrimitives _ {0x05#8} _
      0x99#8 12 5 0xC9#8 0x06#8 13 rfl hnoColl

end Papers.arxiv_2312_15250
