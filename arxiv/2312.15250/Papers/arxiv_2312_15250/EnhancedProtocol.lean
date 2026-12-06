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

public import Papers.arxiv_2312_15250.Defs
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.LawfulXor.Equiv

/-!
# Proposed Enhancements and Security Proofs (`arXiv:2312.15250`, Section 6)

This module formalizes the three security and correctness enhancements proposed in Section 6
(`main.tex:286-326`) together with the complete enhanced 5-message authentication and key
agreement protocol:

1. **Handling Biometrics via Fuzzy Extractor (Section 6.1, `main.tex:292-311`)**: built directly
   on `Cslib.Crypto.FuzzyExtractor`, proving both exact zero-error login correctness
   (`enhanced_bio_auth_exact`) and `ε`-error correctness (`enhanced_bio_auth_with_error`) on
   noisy biometric readings `dis B_m B_m' ≤ t`.
2. **Updating Temporary Identities with Hash Verification (Section 6.2, `main.tex:313-318`)**:
   validating `β_u^{new} = h(β_u ∥ K_u)` at UD and `β_{sn}^{new} = h(β_{sn} ∥ K_{sn})` at SN
   before memory update, proving honest synchronization, unconditional rejection of any
   modified temporary identity, and zero extra hash calls in Section 6.2 in isolation when reusing
   `K_u^* = h(β_u ∥ K_u)` (whereas the combined protocol binds `(N, T)` into `kUStar`/`kSNStar`
   and adds `auth1`/`auth3`/`auth5`, incurring extra hash calls for full message authentication).
3. **Timestamp Freshness and Authenticated Replay Resistance (Section 6.3,
   `main.tex:320-323`)**: proving honest acceptance within transmission delay `maxDelay`,
   deterministic rejection of stale replays (`tMsg + maxDelay < tCurr`), rejection of verbatim
   replays, rejection of within-window nonce-substituted and fixed-tag timestamp replays unless
   a hash collision occurs (via `authTagWithNonceTimestamp`), active tag-forgery rejection under
   keyed-hash/MAC unforgeability, and sharpness showing why unauthenticated timestamps or tags
   omitting the nonce remain bypassable.
4. **End-to-End Enhanced Protocol**: proving honest completion on noisy biometrics without
   plaintext session-key leakage (`R_u^* ≠ SK_u` whenever `R_u ≠ K_u`), resistance to
   temporary-identity modification, stale replay, within-window nonce-substitution replay, and
   tampering attacks, while preserving the 5-message structure (`main.tex:51`).
-/

public section

namespace Papers.arxiv_2312_15250

open Cslib Cslib.Crypto Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Section 6.1: Handling Biometrics with a Fuzzy Extractor (`main.tex:292-311`) -/

/-- Section 6.1 (`main.tex:297-307`): probabilistic login check using `Cslib.Crypto.FuzzyExtractor`,
where registration runs `(S_1, S_2) ← Gen(B_m)` and sets `δ = h(S_1 ∥ H_t)`, and authentication
runs `S_1' ← Rep(B_m', S_2)` and checks `h(S_1' ∥ H_t) = δ`. -/
def enhancedBioAuthCheck {Bio Helper : Type} {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (fe : FuzzyExtractor Bio (BitVec ℓ) Helper) (bio bio' : Bio) (token : BitVec ℓ) :
    ProbComp Bool := do
  let (s1, s2) ← fe.gen bio
  let delta := p.hash2 s1 token
  let s1' ← fe.rep bio' s2
  let delta' := p.hash2 s1' token
  return decide (delta' = delta)

/-- The Section 6.1 biometric authentication experiment evaluated as a `Cslib.Crypto.Game`. -/
noncomputable def enhancedBioAuthGame {Bio Helper : Type} {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (fe : FuzzyExtractor Bio (BitVec ℓ) Helper) (bio bio' : Bio) (token : BitVec ℓ) : Game :=
  ProbComp.eval (enhancedBioAuthCheck p fe bio bio' token)

/-- Unfolding of `enhancedBioAuthGame` into `PMF` bind form. -/
theorem enhancedBioAuthGame_eq_bind {Bio Helper : Type} {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (fe : FuzzyExtractor Bio (BitVec ℓ) Helper) (bio bio' : Bio) (token : BitVec ℓ) :
    enhancedBioAuthGame p fe bio bio' token = (do
      let (s1, s2) ← ProbComp.eval (fe.gen bio)
      let s1' ← ProbComp.eval (fe.rep bio' s2)
      pure (decide (p.hash2 s1' token = p.hash2 s1 token))) := by
  simp only [enhancedBioAuthGame, enhancedBioAuthCheck, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1 with ⟨s1, s2⟩

/-- Section 6.1 exact correctness (`main.tex:295-311`): under a zero-error fuzzy extractor
`fe.Correct dis t`, any noisy biometric reading `bio'` within distance `dis bio bio' ≤ t`
passes authentication with probability `1` (`PMF.pure true`). -/
theorem enhanced_bio_auth_exact {Bio Helper : Type} {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (fe : FuzzyExtractor Bio (BitVec ℓ) Helper) (dis : Bio → Bio → ℕ) (t : ℕ)
    (hfe : fe.Correct dis t) {bio bio' : Bio} (hdis : dis bio bio' ≤ t) (token : BitVec ℓ) :
    enhancedBioAuthGame p fe bio bio' token = PMF.pure true := by
  rw [enhancedBioAuthGame_eq_bind]
  calc (ProbComp.eval (fe.gen bio)).bind (fun rp ↦
        (ProbComp.eval (fe.rep bio' rp.2)).bind fun s1' ↦
          PMF.pure (decide (p.hash2 s1' token = p.hash2 rp.1 token)))
      = (ProbComp.eval (fe.gen bio)).bind fun _ ↦ PMF.pure true :=
        bind_congr_on_support _ _ _ fun ⟨s1, s2⟩ hs12 ↦ by
          calc (ProbComp.eval (fe.rep bio' s2)).bind (fun s1' ↦
                PMF.pure (decide (p.hash2 s1' token = p.hash2 s1 token)))
              = (ProbComp.eval (fe.rep bio' s2)).bind fun _ ↦ PMF.pure true :=
                bind_congr_on_support _ _ _ fun s1' hs1' ↦ by
                  simp [hfe bio bio' hdis s1 s2 hs12 s1' hs1']
            _ = PMF.pure true := PMF.bind_const _ _
    _ = PMF.pure true := PMF.bind_const _ _

/-- The authentication failure probability of `enhancedBioAuthGame` is bounded above by the
fuzzy-extractor reproduction failure probability: whenever `Rep(B_m', S_2) = S_1`, the hashed
tokens `h(S_1' ∥ H_t)` and `h(S_1 ∥ H_t)` automatically match. -/
theorem enhanced_bio_failProbability_le {Bio Helper : Type} {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (fe : FuzzyExtractor Bio (BitVec ℓ) Helper) (bio bio' : Bio) (token : BitVec ℓ) :
    Game.failProbability (enhancedBioAuthGame p fe bio bio' token) ≤
      Game.failProbability (fe.reproduceGame bio bio') := by
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  rw [enhancedBioAuthGame_eq_bind, FuzzyExtractor.reproduceGame_eq_bind]
  refine bind_apply_mono_on_support _ false fun ⟨s1, s2⟩ _ ↦
    bind_apply_mono_on_support _ false fun s1' _ ↦ ?_
  by_cases hs : s1' = s1
  · simp [hs]
  · rw [decide_eq_false hs]
    change (PMF.pure (decide (p.hash2 s1' token = p.hash2 s1 token))) false ≤
      (PMF.pure false) false
    rw [PMF.pure_apply_self]
    exact PMF.coe_le_one _ _

/-- Section 6.1 error-bounded correctness (`main.tex:295-311`): under `fe.CorrectWithError dis t δ`,
any noisy biometric reading with `dis bio bio' ≤ t` passes login verification with probability
at least `1 - δ`. -/
theorem enhanced_bio_auth_with_error {Bio Helper : Type} {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (fe : FuzzyExtractor Bio (BitVec ℓ) Helper) (dis : Bio → Bio → ℕ) (t : ℕ) (δ : ℝ≥0)
    (hfe : fe.CorrectWithError dis t δ) {bio bio' : Bio} (hdis : dis bio bio' ≤ t)
    (token : BitVec ℓ) :
    1 - δ ≤ Game.succProbability (enhancedBioAuthGame p fe bio bio' token) := by
  refine tsub_le_iff_right.mpr
    ((Game.succProbability_add_failProbability
      (enhancedBioAuthGame p fe bio bio' token)).symm.trans_le ?_)
  gcongr
  exact (enhanced_bio_failProbability_le p fe bio bio' token).trans (hfe bio bio' hdis)

/-- Section 6.1 Hamming-metric specialization for `repetitionFuzzyExtractor ℓ`: any biometric
reading `bio'` at Hamming distance at most `1` from `bio` authenticates with probability `1`. -/
theorem enhanced_bio_auth_repetition_exact {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    {bio bio' : Fin 3 → BitVec ℓ} (hdis : hammingDist bio bio' ≤ 1) (token : BitVec ℓ) :
    enhancedBioAuthGame p (repetitionFuzzyExtractor ℓ) bio bio' token = PMF.pure true :=
  enhanced_bio_auth_exact p (repetitionFuzzyExtractor ℓ) hammingDist 1
    (repetitionFuzzyExtractor_correctHamming ℓ) hdis token

/-! ### Section 6.2: Validating Updated Temporary Identities (`main.tex:313-318`) -/

/-- Section 6.2 validation predicate (`main.tex:317`): before storing a received temporary
identity `betaRecv`, UD (resp. SN) verifies `betaRecv = h(betaOld ∥ secretKey)`. -/
@[expose]
def verifyUpdatedTempId {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (betaOld secretKey betaRecv : BitVec ℓ) : Bool :=
  decide (betaRecv = p.hash2 betaOld secretKey)

/-- Honest temporary identity `β^{new} = h(β ∥ K)` passes Section 6.2 validation. -/
@[simp]
theorem verifyUpdatedTempId_honest {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (betaOld secretKey : BitVec ℓ) :
    verifyUpdatedTempId p betaOld secretKey (p.hash2 betaOld secretKey) = true := by
  change decide (p.hash2 betaOld secretKey = p.hash2 betaOld secretKey) = true
  exact decide_eq_true rfl

/-- Section 6.2 modification resistance (`main.tex:317-318`): any modified temporary identity
`betaMod ≠ h(β ∥ K)` is deterministically rejected before storage. -/
theorem verifyUpdatedTempId_rejects_modified {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (betaOld secretKey betaMod : BitVec ℓ) (hmod : betaMod ≠ p.hash2 betaOld secretKey) :
    verifyUpdatedTempId p betaOld secretKey betaMod = false := by
  change decide (betaMod = p.hash2 betaOld secretKey) = false
  exact decide_eq_false hmod

/-- Performance-preservation equivalence for Section 6.2 in isolation (`main.tex:51,317`): once a
device has verified `kStar = h(β ∥ K)`, checking `betaRecv = kStar` is logically equivalent to
`verifyUpdatedTempId p β K betaRecv = true` with zero extra hash evaluations. (In the combined
5-message protocol where `kUStar`/`kSNStar` also bind `(N, T)`, `verifyUpdatedTempId` evaluates
`h(β ∥ K)` separately.) -/
theorem verifyUpdatedTempId_iff_eq_kStar {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    {betaOld secretKey kStar betaRecv : BitVec ℓ} (hk : kStar = p.hash2 betaOld secretKey) :
    verifyUpdatedTempId p betaOld secretKey betaRecv = true ↔ betaRecv = kStar := by
  change decide (betaRecv = p.hash2 betaOld secretKey) = true ↔ betaRecv = kStar
  rw [hk, decide_eq_true_eq]

/-! ### Section 6.3: Timestamp Freshness and Authenticated Replay Resistance
(`main.tex:320-323`) -/

/-- Combined nonce-and-timestamp freshness check (`main.tex:322`): requires both that `n` has not
been seen before and that `tMsg` lies within the freshness window `[tCurr - maxDelay, tCurr]`. -/
@[expose]
def enhancedFreshnessCheck {ℓ : ℕ} (seen : Finset (BitVec ℓ)) (n : BitVec ℓ)
    (tMsg tCurr maxDelay : ℕ) : Bool :=
  isFreshNonce seen n && isFreshTimestamp tMsg tCurr maxDelay

/-- Keyed hash digest binding a message timestamp `tMsg` to context `ctx` and secret key `key`
for timestamp-only authentication (following Das et al. [das2018], cited at `main.tex:322`). -/
@[expose]
def authTagWithTimestamp {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (ctx key : BitVec ℓ)
    (tMsg : ℕ) : BitVec ℓ :=
  p.hash3 ctx key (BitVec.ofNat ℓ tMsg)

/-- Keyed hash digest binding both message nonce `nonce` and timestamp `tMsg` to context `ctx`
and secret key `key`, used when random nonces are transmitted alongside timestamps (Section 6.3,
`main.tex:322`). -/
@[expose]
def authTagWithNonceTimestamp {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ctx key nonce : BitVec ℓ) (tMsg : ℕ) : BitVec ℓ :=
  p.hash4 ctx key nonce (BitVec.ofNat ℓ tMsg)

/-- Honest delivery within `maxDelay` with an unseen nonce passes `enhancedFreshnessCheck`. -/
theorem enhanced_freshness_honest {ℓ : ℕ} (seen : Finset (BitVec ℓ)) (n : BitVec ℓ)
    {tMsg tCurr maxDelay : ℕ} (hn : n ∉ seen) (hle : tMsg ≤ tCurr)
    (hdelay : tCurr - tMsg ≤ maxDelay) :
    enhancedFreshnessCheck seen n tMsg tCurr maxDelay = true := by
  simp [enhancedFreshnessCheck, hn, hle, hdelay]

/-- Section 6.3 stale replay resistance (`main.tex:322`): any replayed message whose timestamp
is older than `maxDelay` (`tMsg + maxDelay < tCurr`) is deterministically rejected, even if the
nonce cache `seen` is empty or the nonce was replaced. -/
theorem enhanced_freshness_rejects_stale_replay {ℓ : ℕ} (seen : Finset (BitVec ℓ)) (n : BitVec ℓ)
    {tMsg tCurr maxDelay : ℕ} (hstale : tMsg + maxDelay < tCurr) :
    enhancedFreshnessCheck seen n tMsg tCurr maxDelay = false := by
  simp [enhancedFreshnessCheck, isFreshTimestamp_eq_false_of_stale hstale]

/-- Within-window verbatim replay resistance: any already-observed nonce `n ∈ seen` is rejected
even if its timestamp has not yet expired. -/
theorem enhanced_freshness_rejects_repeated_nonce {ℓ : ℕ} (seen : Finset (BitVec ℓ))
    (n : BitVec ℓ) (tMsg tCurr maxDelay : ℕ) (hseen : n ∈ seen) :
    enhancedFreshnessCheck seen n tMsg tCurr maxDelay = false := by
  simp [enhancedFreshnessCheck, hseen]

/-- Section 6.3 fixed-tag timestamp tampering resistance (`main.tex:322`): substituting a
different timestamp `tMod` (with `BitVec.ofNat ℓ tMod ≠ BitVec.ofNat ℓ tOrig`) while keeping a
captured `authTagWithTimestamp` tag fixed fails verification unless the two distinct hash inputs
collide under `p.hash`. (Rejecting an adversary who replaces the tag requires keyed-hash/MAC
unforgeability under secret key `key`.) -/
theorem enhanced_auth_timestamp_rejects_tampering {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ctx key : BitVec ℓ) (tOrig tMod : ℕ)
    (hnoColl : p.hash3 ctx key (BitVec.ofNat ℓ tMod) ≠ p.hash3 ctx key (BitVec.ofNat ℓ tOrig)) :
    authTagWithTimestamp p ctx key tOrig ≠ authTagWithTimestamp p ctx key tMod := by
  change p.hash3 ctx key (BitVec.ofNat ℓ tOrig) ≠ p.hash3 ctx key (BitVec.ofNat ℓ tMod)
  exact hnoColl.symm

/-- Collision-resistance reduction for Section 6.3 (fixed-tag timestamp-only mode): if an
adversary refreshes an expired timestamp `tOrig` to `tMod` (`BitVec.ofNat ℓ tMod ≠ BitVec.ofNat ℓ
tOrig`) without modifying `authTagWithTimestamp`, then `(concat3 ctx key (ofNat tOrig), concat3
ctx key (ofNat tMod))` is a genuine hash collision (`m₁ ≠ m₂ ∧ p.hash m₁ = p.hash m₂`) for
`p.hash`. -/
theorem enhanced_timestamp_tampering_yields_hash_collision {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ctx key : BitVec ℓ) (tOrig tMod : ℕ)
    (hne : BitVec.ofNat ℓ tMod ≠ BitVec.ofNat ℓ tOrig)
    (hforge : authTagWithTimestamp p ctx key tOrig = authTagWithTimestamp p ctx key tMod) :
    let m₁ := concat3 ctx key (BitVec.ofNat ℓ tOrig)
    let m₂ := concat3 ctx key (BitVec.ofNat ℓ tMod)
    m₁ ≠ m₂ ∧ p.hash m₁ = p.hash m₂ := by
  refine ⟨?_, hforge⟩
  intro heq
  have ⟨_, _, ht⟩ := concat3_injective heq
  exact hne ht.symm

/-- Fixed-tag nonce-and-timestamp tampering resistance (`main.tex:322`): modifying either the
nonce `nOrig ↦ nMod` or the timestamp `tOrig ↦ tMod` under a fixed `authTagWithNonceTimestamp`
fails tag verification unless `p.hash4` collides. (Preventing an adversary from forging a fresh
tag requires keyed-hash/MAC unforgeability under `key`.) -/
theorem enhanced_auth_nonce_timestamp_rejects_tampering {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ctx key nOrig nMod : BitVec ℓ) (tOrig tMod : ℕ)
    (hnoColl :
      p.hash4 ctx key nMod (BitVec.ofNat ℓ tMod) ≠
        p.hash4 ctx key nOrig (BitVec.ofNat ℓ tOrig)) :
    authTagWithNonceTimestamp p ctx key nOrig tOrig ≠
      authTagWithNonceTimestamp p ctx key nMod tMod := by
  change p.hash4 ctx key nOrig (BitVec.ofNat ℓ tOrig) ≠ p.hash4 ctx key nMod (BitVec.ofNat ℓ tMod)
  exact hnoColl.symm

/-- Collision-resistance reduction for `authTagWithNonceTimestamp`: if an adversary alters either
the nonce (`nMod ≠ nOrig`) or the timestamp (`BitVec.ofNat ℓ tMod ≠ BitVec.ofNat ℓ tOrig`) while
keeping `authTagWithNonceTimestamp` fixed, the two `concat4` inputs are distinct and collide
under `p.hash`. -/
theorem enhanced_nonce_timestamp_tampering_yields_hash_collision {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ctx key nOrig nMod : BitVec ℓ) (tOrig tMod : ℕ)
    (hne : nMod ≠ nOrig ∨ BitVec.ofNat ℓ tMod ≠ BitVec.ofNat ℓ tOrig)
    (hforge :
      authTagWithNonceTimestamp p ctx key nOrig tOrig =
        authTagWithNonceTimestamp p ctx key nMod tMod) :
    let m₁ := concat4 ctx key nOrig (BitVec.ofNat ℓ tOrig)
    let m₂ := concat4 ctx key nMod (BitVec.ofNat ℓ tMod)
    m₁ ≠ m₂ ∧ p.hash m₁ = p.hash m₂ := by
  refine ⟨?_, hforge⟩
  intro heq
  have ⟨_, _, hn, ht⟩ := concat4_injective heq
  rcases hne with hneN | hneT
  · exact hneN hn.symm
  · exact hneT ht.symm

/-- Sharpness theorem for Section 6.3: an unauthenticated timestamp check (`isFreshTimestamp`
alone, without binding the timestamp into a keyed hash) can always be bypassed by an active
adversary who overwrites `tMsg` with the receiver's current time `tCurr`. -/
theorem unauthenticated_timestamp_bypassable (tCurr maxDelay : ℕ) :
    isFreshTimestamp tCurr tCurr maxDelay = true :=
  isFreshTimestamp_of_delay_le le_rfl (by omega)

/-- Sharpness theorem for nonce binding in Section 6.3: if a protocol carries nonces alongside
timestamps within window `maxDelay` (`tMsg ≤ tCurr ∧ tCurr - tMsg ≤ maxDelay`) yet computes its
tag via `authTagWithTimestamp` (omitting the message nonce), then substituting any unseen nonce
`n' ∉ seen` passes both `enhancedFreshnessCheck` and tag verification. -/
theorem unauthenticated_nonce_in_tag_bypassable {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ctx key : BitVec ℓ) (seen : Finset (BitVec ℓ)) (n' : BitVec ℓ)
    {tMsg tCurr maxDelay : ℕ} (hn' : n' ∉ seen) (hle : tMsg ≤ tCurr)
    (hdelay : tCurr - tMsg ≤ maxDelay) :
    enhancedFreshnessCheck seen n' tMsg tCurr maxDelay = true ∧
      authTagWithTimestamp p ctx key tMsg = authTagWithTimestamp p ctx key tMsg :=
  ⟨enhanced_freshness_honest seen n' hn' hle hdelay, rfl⟩


/-! ### Complete Enhanced 5-Message Authentication and Key Agreement Protocol -/

/-- Persistent UD memory in the enhanced protocol (combining Sections 6.1–6.3). -/
@[ext]
structure EnhancedUD (ℓ : ℕ) (Helper : Type) where
  /-- Fuzzy-extractor helper string `S_2`. -/
  helper : Helper
  /-- Stored verification digest `δ = h(S_1 ∥ H_t)`. -/
  bioDigest : BitVec ℓ
  /-- Current temporary identity `β_u`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_u`. -/
  secretKey : BitVec ℓ
  /-- Established session key `SK_u`, if any. -/
  sessionKey : Option (BitVec ℓ)
  /-- Observed nonces cached for within-window replay prevention. -/
  seenNonces : Finset (BitVec ℓ)

/-- Gateway user record in the enhanced protocol. -/
@[ext]
structure EnhancedGWUser (ℓ : ℕ) where
  /-- Real identity `ID_u`. -/
  realId : BitVec ℓ
  /-- Current temporary identity `β_u`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_u`. -/
  secretKey : BitVec ℓ
  /-- Active PUF challenge `C_u`. -/
  challenge : BitVec ℓ
  /-- Registered PUF response `R_u = P(C_u)`. -/
  response : BitVec ℓ
  /-- Assigned session key `SK_u`, if any. -/
  sessionKey : Option (BitVec ℓ)

/-- Persistent SN memory in the enhanced protocol. -/
@[ext]
structure EnhancedSN (ℓ : ℕ) where
  /-- Current temporary identity `β_{sn}`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_{sn}`. -/
  secretKey : BitVec ℓ
  /-- Registered PUF response `R_{sn} = P(C_{sn})`. -/
  response : BitVec ℓ
  /-- Established session key `SK_{sn}`, if any. -/
  sessionKey : Option (BitVec ℓ)
  /-- Observed nonces cached for within-window replay prevention. -/
  seenNonces : Finset (BitVec ℓ)

/-- Gateway sensor-node record in the enhanced protocol. -/
@[ext]
structure EnhancedGWSN (ℓ : ℕ) where
  /-- Real identity `ID_{sn}`. -/
  realId : BitVec ℓ
  /-- Current temporary identity `β_{sn}`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_{sn}`. -/
  secretKey : BitVec ℓ
  /-- Active PUF challenge `C_{sn}`. -/
  challenge : BitVec ℓ
  /-- Registered PUF response `R_{sn} = P(C_{sn})`. -/
  response : BitVec ℓ
  /-- Assigned session key `SK_{sn}`, if any. -/
  sessionKey : Option (BitVec ℓ)

/-- Enhanced message `M_1 = ⟨β_u, N_1, T_1, auth_1⟩` from UD to GW. -/
@[ext]
structure EnhancedM1 (ℓ : ℕ) where
  /-- User temporary identity `β_u`. -/
  betaU : BitVec ℓ
  /-- Fresh nonce `N_1`. -/
  nonce1 : BitVec ℓ
  /-- Sender timestamp `T_1`. -/
  timestamp1 : ℕ
  /-- Keyed nonce-and-timestamp authentication tag `h(β_u ∥ K_u ∥ N_1 ∥ T_1)`. -/
  auth1 : BitVec ℓ

/-- Enhanced message `M_2 = ⟨N_2, T_2, K_u^*, C_u^*, SK_u^*, β_u^{new}⟩` from GW to UD. -/
@[ext]
structure EnhancedM2 (ℓ : ℕ) where
  /-- Gateway nonce `N_2`. -/
  nonce2 : BitVec ℓ
  /-- Gateway timestamp `T_2`. -/
  timestamp2 : ℕ
  /-- Nonce-and-timestamp-bound gateway authenticator `h(β_u ∥ K_u ∥ N_2 ∥ T_2)`. -/
  kUStar : BitVec ℓ
  /-- Corrected masked challenge `C_u^* = C_u ⊕ K_u`. -/
  cUStar : BitVec ℓ
  /-- Masked session key `SK_u^* = SK_u ⊕ h(C_u ∥ R_u)`. -/
  skUStar : BitVec ℓ
  /-- New user temporary identity `β_u^{new} = h(β_u ∥ K_u)`. -/
  betaUNew : BitVec ℓ

/-- Enhanced message `M_3 = ⟨R_u^*, N_3, T_3, auth_3, β_{sn}⟩` from UD to GW. -/
@[ext]
structure EnhancedM3 (ℓ : ℕ) where
  /-- Confirmation value `R_u^* = R_u ⊕ K_u ⊕ SK_u`. -/
  rUStar : BitVec ℓ
  /-- User device nonce `N_3`. -/
  nonce3 : BitVec ℓ
  /-- User device timestamp `T_3`. -/
  timestamp3 : ℕ
  /-- Nonce-and-timestamp-bound authenticator `h(R_u^* ∥ K_u ∥ N_3 ∥ T_3)`. -/
  auth3 : BitVec ℓ
  /-- Requested sensor node temporary identity `β_{sn}`. -/
  betaSN : BitVec ℓ

/-- Enhanced message `M_4 = ⟨N_4, T_4, β_u, K_{sn}^*, C_{sn}^*, SK_{sn}^*, β_{sn}^{new}⟩`
from GW to SN. -/
@[ext]
structure EnhancedM4 (ℓ : ℕ) where
  /-- Gateway nonce `N_4`. -/
  nonce4 : BitVec ℓ
  /-- Gateway timestamp `T_4`. -/
  timestamp4 : ℕ
  /-- User temporary identity `β_u`. -/
  betaU : BitVec ℓ
  /-- Nonce-and-timestamp-bound gateway authenticator `h(β_{sn} ∥ K_{sn} ∥ N_4 ∥ T_4)`. -/
  kSNStar : BitVec ℓ
  /-- Masked challenge `C_{sn}^* = C_{sn} ⊕ K_{sn}`. -/
  cSNStar : BitVec ℓ
  /-- Masked session key `SK_{sn}^* = SK_{sn} ⊕ h(C_{sn} ∥ R_{sn})`. -/
  skSNStar : BitVec ℓ
  /-- New sensor node temporary identity `β_{sn}^{new} = h(β_{sn} ∥ K_{sn})`. -/
  betaSNNew : BitVec ℓ

/-- Enhanced message `M_5 = ⟨N_5, T_5, R_{sn}^*, auth_5⟩` from SN to GW. -/
@[ext]
structure EnhancedM5 (ℓ : ℕ) where
  /-- Sensor node nonce `N_5`. -/
  nonce5 : BitVec ℓ
  /-- Sensor node timestamp `T_5`. -/
  timestamp5 : ℕ
  /-- Confirmation value `R_{sn}^* = R_{sn} ⊕ SK_{sn} ⊕ K_{sn}`. -/
  rSNStar : BitVec ℓ
  /-- Nonce-and-timestamp-bound authenticator `h(R_{sn}^* ∥ K_{sn} ∥ N_5 ∥ T_5)`. -/
  auth5 : BitVec ℓ

/-- Registration helper for the enhanced protocol given fuzzy-extractor output `(S_1, S_2)`. -/
@[expose]
def enhancedRegister {ℓ : ℕ} {Helper : Type} (p : ProtocolPrimitives ℓ)
    (s1 : BitVec ℓ) (s2 : Helper) (token idU cU betaU kU idSN cSN betaSN kSN : BitVec ℓ) :
    EnhancedUD ℓ Helper × EnhancedGWUser ℓ × EnhancedSN ℓ × EnhancedGWSN ℓ :=
  let rU := p.pufUD cU
  let rSN := p.pufSN cSN
  (⟨s2, p.hash2 s1 token, betaU, kU, none, ∅⟩,
   ⟨idU, betaU, kU, cU, rU, none⟩,
   ⟨betaSN, kSN, rSN, none, ∅⟩,
   ⟨idSN, betaSN, kSN, cSN, rSN, none⟩)

/-- Enhanced Step 1: UD checks fuzzy-extractor digest `h(S_1' ∥ H_t) = δ` and sends nonce-and-
timestamp-authenticated `M_1`. -/
@[expose]
def enhancedUdStep1 {ℓ : ℕ} {Helper : Type} (p : ProtocolPrimitives ℓ)
    (ud : EnhancedUD ℓ Helper) (s1' token n1 : BitVec ℓ) (t1 : ℕ) :
    Option (EnhancedM1 ℓ) :=
  if p.hash2 s1' token = ud.bioDigest then
    let tag := authTagWithNonceTimestamp p ud.tempId ud.secretKey n1 t1
    some ⟨ud.tempId, n1, t1, tag⟩
  else
    none

/-- Enhanced Step 2: GW checks `β_u`, timestamp+nonce freshness, and `auth1`, then emits `M_2`
with corrected `C_u^* = C_u ⊕ K_u`, `(N_2, T_2)`-bound `K_u^*`, and `β_u^{new} = h(β_u ∥ K_u)`. -/
@[expose]
def enhancedGwStep2 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (gwU : EnhancedGWUser ℓ)
    (seenGW : Finset (BitVec ℓ)) (m1 : EnhancedM1 ℓ) (tCurr maxDelay : ℕ)
    (skU n2 : BitVec ℓ) (t2 : ℕ) :
    Option (EnhancedM2 ℓ × EnhancedGWUser ℓ × Finset (BitVec ℓ)) :=
  if m1.betaU = gwU.tempId ∧
      enhancedFreshnessCheck seenGW m1.nonce1 m1.timestamp1 tCurr maxDelay = true ∧
      m1.auth1 = authTagWithNonceTimestamp p gwU.tempId gwU.secretKey m1.nonce1 m1.timestamp1 then
    let kUStar := authTagWithNonceTimestamp p gwU.tempId gwU.secretKey n2 t2
    let cUStar := gwU.challenge ^^^ gwU.secretKey
    let skUStar := skU ^^^ p.hash2 gwU.challenge gwU.response
    let betaUNew := p.hash2 gwU.tempId gwU.secretKey
    let gwU' := { gwU with tempId := betaUNew, sessionKey := some skU }
    some (⟨n2, t2, kUStar, cUStar, skUStar, betaUNew⟩, gwU', insert m1.nonce1 seenGW)
  else
    none

/-- Enhanced Step 3: UD checks timestamp+nonce freshness, checks `(N_2, T_2)`-bound `K_u^*`,
**validates `m2.betaUNew = h(β_u ∥ K_u)` before updating `tempId`**, recovers `C_u, R_u, SK_u`,
and sends nonce-and-timestamp-authenticated `M_3`. -/
@[expose]
def enhancedUdStep3 {ℓ : ℕ} {Helper : Type} (p : ProtocolPrimitives ℓ)
    (ud : EnhancedUD ℓ Helper) (m2 : EnhancedM2 ℓ) (tCurr maxDelay : ℕ)
    (n3 betaSN : BitVec ℓ) (t3 : ℕ) :
    Option (EnhancedM3 ℓ × EnhancedUD ℓ Helper) :=
  if enhancedFreshnessCheck ud.seenNonces m2.nonce2 m2.timestamp2 tCurr maxDelay = true ∧
      m2.kUStar =
        authTagWithNonceTimestamp p ud.tempId ud.secretKey m2.nonce2 m2.timestamp2 ∧
      verifyUpdatedTempId p ud.tempId ud.secretKey m2.betaUNew = true then
    let cU := m2.cUStar ^^^ ud.secretKey
    let rU := p.pufUD cU
    let skU := m2.skUStar ^^^ p.hash2 cU rU
    let rUStar := (rU ^^^ ud.secretKey) ^^^ skU
    let auth3 := authTagWithNonceTimestamp p rUStar ud.secretKey n3 t3
    let ud' :=
      { ud with
        tempId := m2.betaUNew
        sessionKey := some skU
        seenNonces := insert m2.nonce2 ud.seenNonces }
    some (⟨rUStar, n3, t3, auth3, betaSN⟩, ud')
  else
    none

/-- Enhanced Step 4: GW checks timestamp+nonce freshness, `auth3`, `R_u^*`, and `β_{sn}`, then
emits nonce-and-timestamp-authenticated `M_4`. -/
@[expose]
def enhancedGwStep4 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (gwU : EnhancedGWUser ℓ)
    (gwSN : EnhancedGWSN ℓ) (seenGW : Finset (BitVec ℓ)) (m3 : EnhancedM3 ℓ)
    (tCurr maxDelay : ℕ) (skU skSN n4 : BitVec ℓ) (t4 : ℕ) :
    Option (EnhancedM4 ℓ × EnhancedGWSN ℓ × Finset (BitVec ℓ)) :=
  if enhancedFreshnessCheck seenGW m3.nonce3 m3.timestamp3 tCurr maxDelay = true ∧
      m3.rUStar = (gwU.response ^^^ gwU.secretKey) ^^^ skU ∧
      m3.auth3 =
        authTagWithNonceTimestamp p m3.rUStar gwU.secretKey m3.nonce3 m3.timestamp3 ∧
      m3.betaSN = gwSN.tempId then
    let kSNStar := authTagWithNonceTimestamp p gwSN.tempId gwSN.secretKey n4 t4
    let cSNStar := gwSN.challenge ^^^ gwSN.secretKey
    let skSNStar := skSN ^^^ p.hash2 gwSN.challenge gwSN.response
    let betaSNNew := p.hash2 gwSN.tempId gwSN.secretKey
    let gwSN' := { gwSN with tempId := betaSNNew, sessionKey := some skSN }
    some (⟨n4, t4, gwU.tempId, kSNStar, cSNStar, skSNStar, betaSNNew⟩, gwSN',
      insert m3.nonce3 seenGW)
  else
    none

/-- Enhanced Step 5 (SN side): SN checks timestamp+nonce freshness, `(N_4, T_4)`-bound `K_{sn}^*`,
**validates `m4.betaSNNew = h(β_{sn} ∥ K_{sn})` before updating `tempId`**, decrypts `SK_{sn}`, and
sends nonce-and-timestamp-authenticated `M_5`. -/
@[expose]
def enhancedSnStep5 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (sn : EnhancedSN ℓ)
    (m4 : EnhancedM4 ℓ) (tCurr maxDelay : ℕ) (n5 : BitVec ℓ) (t5 : ℕ) :
    Option (EnhancedM5 ℓ × EnhancedSN ℓ) :=
  if enhancedFreshnessCheck sn.seenNonces m4.nonce4 m4.timestamp4 tCurr maxDelay = true ∧
      m4.kSNStar =
        authTagWithNonceTimestamp p sn.tempId sn.secretKey m4.nonce4 m4.timestamp4 ∧
      verifyUpdatedTempId p sn.tempId sn.secretKey m4.betaSNNew = true then
    let cSN := m4.cSNStar ^^^ sn.secretKey
    let rSN := p.pufSN cSN
    let skSN := m4.skSNStar ^^^ p.hash2 cSN rSN
    let rSNStar := (rSN ^^^ skSN) ^^^ sn.secretKey
    let auth5 := authTagWithNonceTimestamp p rSNStar sn.secretKey n5 t5
    let sn' :=
      { sn with
        tempId := m4.betaSNNew
        sessionKey := some skSN
        seenNonces := insert m4.nonce4 sn.seenNonces }
    some (⟨n5, t5, rSNStar, auth5⟩, sn')
  else
    none

/-- Enhanced Step 5 (GW closing check): GW verifies timestamp+nonce freshness, `auth5`, and
`R_{sn}^* = R_{sn} ⊕ SK_{sn} ⊕ K_{sn}`. -/
@[expose]
def enhancedGwStep5 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (gwSN : EnhancedGWSN ℓ)
    (seenGW : Finset (BitVec ℓ)) (m5 : EnhancedM5 ℓ) (tCurr maxDelay : ℕ) (skSN : BitVec ℓ) :
    Option (Finset (BitVec ℓ)) :=
  if enhancedFreshnessCheck seenGW m5.nonce5 m5.timestamp5 tCurr maxDelay = true ∧
      m5.rSNStar = (gwSN.response ^^^ skSN) ^^^ gwSN.secretKey ∧
      m5.auth5 =
        authTagWithNonceTimestamp p m5.rSNStar gwSN.secretKey m5.nonce5 m5.timestamp5 then
    some (insert m5.nonce5 seenGW)
  else
    none

/-- End-to-end honest completeness of the enhanced protocol (Section 6, `main.tex:286-323`):
under a zero-error fuzzy extractor `fe.Correct dis t` and noisy biometric `dis bio bio' ≤ t`,
timely message delivery (`≤ maxDelay`), and unseen nonces, all five steps succeed, UD and SN
recover `SK_u` and `SK_{sn}`, both temporary identities stay synchronized with GW (enabling a
subsequent session), and `M_3.rUStar ≠ SK_u` whenever `R_u ≠ K_u` (no plaintext key leak). -/
theorem enhanced_protocol_honest_complete {Bio Helper : Type} {ℓ : ℕ}
    (p : ProtocolPrimitives ℓ) (fe : FuzzyExtractor Bio (BitVec ℓ) Helper)
    (dis : Bio → Bio → ℕ) (t : ℕ) (hfe : fe.Correct dis t)
    (bio bio' : Bio) (hdis : dis bio bio' ≤ t)
    (token idU cU betaU kU idSN cSN betaSN kSN skU skSN n1 n2 n3 n4 n5 : BitVec ℓ)
    (t1 t1R t2 t2R t3 t3R t4 t4R t5 t5R maxDelay : ℕ)
    (ht1 : t1 ≤ t1R ∧ t1R - t1 ≤ maxDelay) (ht2 : t2 ≤ t2R ∧ t2R - t2 ≤ maxDelay)
    (ht3 : t3 ≤ t3R ∧ t3R - t3 ≤ maxDelay) (ht4 : t4 ≤ t4R ∧ t4R - t4 ≤ maxDelay)
    (ht5 : t5 ≤ t5R ∧ t5R - t5 ≤ maxDelay)
    (seenGW : Finset (BitVec ℓ))
    (hn1 : n1 ∉ seenGW) (hn3 : n3 ∉ insert n1 seenGW)
    (hn5 : n5 ∉ insert n3 (insert n1 seenGW))
    (hrk : p.pufUD cU ≠ kU)
    {s1 : BitVec ℓ} {s2 : Helper} (hgen : (s1, s2) ∈ (ProbComp.eval (fe.gen bio)).support)
    {s1' : BitVec ℓ} (hrep : s1' ∈ (ProbComp.eval (fe.rep bio' s2)).support) :
    let (ud, gwU, sn, gwSN) := enhancedRegister p s1 s2 token idU cU betaU kU idSN cSN betaSN kSN
    ∃ m1 m2 gwU' seen1 m3 ud' m4 gwSN' seen2 m5 sn' seen3,
      enhancedUdStep1 p ud s1' token n1 t1 = some m1 ∧
      enhancedGwStep2 p gwU seenGW m1 t1R maxDelay skU n2 t2 = some (m2, gwU', seen1) ∧
      enhancedUdStep3 p ud m2 t2R maxDelay n3 betaSN t3 = some (m3, ud') ∧
      enhancedGwStep4 p gwU' gwSN seen1 m3 t3R maxDelay skU skSN n4 t4 =
        some (m4, gwSN', seen2) ∧
      enhancedSnStep5 p sn m4 t4R maxDelay n5 t5 = some (m5, sn') ∧
      enhancedGwStep5 p gwSN' seen2 m5 t5R maxDelay skSN = some seen3 ∧
      ud'.sessionKey = some skU ∧
      sn'.sessionKey = some skSN ∧
      ud'.tempId = gwU'.tempId ∧
      sn'.tempId = gwSN'.tempId ∧
      m3.rUStar ≠ skU := by
  have hs1 : s1' = s1 := hfe bio bio' hdis s1 s2 hgen s1' hrep
  have hne : (p.pufUD cU ^^^ kU) ^^^ skU ≠ skU := xor_mask_ne_of_ne (sk := skU) hrk
  have hf1 : enhancedFreshnessCheck seenGW n1 t1 t1R maxDelay = true :=
    enhanced_freshness_honest seenGW n1 hn1 ht1.1 ht1.2
  have hf2 : enhancedFreshnessCheck ∅ n2 t2 t2R maxDelay = true :=
    enhanced_freshness_honest ∅ n2 (by simp) ht2.1 ht2.2
  have hf3 : enhancedFreshnessCheck (insert n1 seenGW) n3 t3 t3R maxDelay = true :=
    enhanced_freshness_honest (insert n1 seenGW) n3 hn3 ht3.1 ht3.2
  have hf4 : enhancedFreshnessCheck ∅ n4 t4 t4R maxDelay = true :=
    enhanced_freshness_honest ∅ n4 (by simp) ht4.1 ht4.2
  have hf5 : enhancedFreshnessCheck (insert n3 (insert n1 seenGW)) n5 t5 t5R maxDelay = true :=
    enhanced_freshness_honest (insert n3 (insert n1 seenGW)) n5 hn5 ht5.1 ht5.2
  simp [enhancedRegister, enhancedUdStep1, enhancedGwStep2, enhancedUdStep3, enhancedGwStep4,
    enhancedSnStep5, enhancedGwStep5, hf1, hf2, hf3, hf4, hf5, hs1, hne]

/-- Section 6.2 security on UD (`main.tex:316-318`): if an active adversary modifies `β_u^{new}`
in `EnhancedM2` to any `betaUNew' ≠ h(β_u ∥ K_u)`, `enhancedUdStep3` deterministically rejects
(`none`), preventing temporary-identity desynchronization. -/
theorem enhanced_ud_rejects_tempId_modification {ℓ : ℕ} {Helper : Type}
    (p : ProtocolPrimitives ℓ) (ud : EnhancedUD ℓ Helper) (m2 : EnhancedM2 ℓ)
    (tCurr maxDelay : ℕ) (n3 betaSN betaUNew' : BitVec ℓ) (t3 : ℕ)
    (hmod : betaUNew' ≠ p.hash2 ud.tempId ud.secretKey) :
    enhancedUdStep3 p ud { m2 with betaUNew := betaUNew' } tCurr maxDelay n3 betaSN t3 = none := by
  simp [enhancedUdStep3, verifyUpdatedTempId_rejects_modified p ud.tempId ud.secretKey betaUNew'
    hmod]

/-- Section 6.2 security on SN (`main.tex:316-318`): if an active adversary modifies `β_{sn}^{new}`
in `EnhancedM4` to any `betaSNNew' ≠ h(β_{sn} ∥ K_{sn})`, `enhancedSnStep5` deterministically
rejects (`none`), preventing sensor-node desynchronization. -/
theorem enhanced_sn_rejects_tempId_modification {ℓ : ℕ}
    (p : ProtocolPrimitives ℓ) (sn : EnhancedSN ℓ) (m4 : EnhancedM4 ℓ)
    (tCurr maxDelay : ℕ) (n5 betaSNNew' : BitVec ℓ) (t5 : ℕ)
    (hmod : betaSNNew' ≠ p.hash2 sn.tempId sn.secretKey) :
    enhancedSnStep5 p sn { m4 with betaSNNew := betaSNNew' } tCurr maxDelay n5 t5 = none := by
  simp [enhancedSnStep5, verifyUpdatedTempId_rejects_modified p sn.tempId sn.secretKey betaSNNew'
    hmod]

/-- Section 6.3 security on `M_2` (`main.tex:322`): replaying a captured `EnhancedM2` after its
timestamp expires (`m2.timestamp2 + maxDelay < tCurr`) is rejected by `enhancedUdStep3`, even
if the adversary replaces `nonce2` with an unseen nonce `n2'`. -/
theorem enhanced_ud_rejects_stale_replay {ℓ : ℕ} {Helper : Type}
    (p : ProtocolPrimitives ℓ) (ud : EnhancedUD ℓ Helper) (m2 : EnhancedM2 ℓ)
    (n2' : BitVec ℓ) (tCurr maxDelay : ℕ) (n3 betaSN : BitVec ℓ) (t3 : ℕ)
    (hstale : m2.timestamp2 + maxDelay < tCurr) :
    enhancedUdStep3 p ud { m2 with nonce2 := n2' } tCurr maxDelay n3 betaSN t3 = none := by
  show enhancedUdStep3 p ud { m2 with nonce2 := n2' } tCurr maxDelay n3 betaSN t3 = none
  simp [enhancedUdStep3, enhanced_freshness_rejects_stale_replay ud.seenNonces n2' hstale]

/-- Section 6.3 fixed-tag security on `M_2` against timestamp/nonce tampering (`main.tex:322`):
if an adversary replaces `(m2.nonce2, m2.timestamp2)` with `(n2', tMod)` while keeping `m2.kUStar`
fixed without finding a hash collision in `p.hash4`, `enhancedUdStep3` rejects the tampered
message. -/
theorem enhanced_ud_rejects_timestamp_tampering {ℓ : ℕ} {Helper : Type}
    (p : ProtocolPrimitives ℓ) (ud : EnhancedUD ℓ Helper) (m2 : EnhancedM2 ℓ)
    (n2' : BitVec ℓ) (tMod tCurr maxDelay : ℕ) (n3 betaSN : BitVec ℓ) (t3 : ℕ)
    (horig :
      m2.kUStar =
        authTagWithNonceTimestamp p ud.tempId ud.secretKey m2.nonce2 m2.timestamp2)
    (hnoColl :
      p.hash4 ud.tempId ud.secretKey n2' (BitVec.ofNat ℓ tMod) ≠
        p.hash4 ud.tempId ud.secretKey m2.nonce2 (BitVec.ofNat ℓ m2.timestamp2)) :
    enhancedUdStep3 p ud { m2 with nonce2 := n2', timestamp2 := tMod } tCurr maxDelay n3 betaSN
      t3 = none := by
  have hne :
      m2.kUStar ≠ authTagWithNonceTimestamp p ud.tempId ud.secretKey n2' tMod := by
    rw [horig]
    exact enhanced_auth_nonce_timestamp_rejects_tampering p ud.tempId ud.secretKey m2.nonce2 n2'
      m2.timestamp2 tMod hnoColl
  simp [enhancedUdStep3, hne]

/-- Within-window nonce-substitution replay resistance on `M_1` (Section 6.3, `main.tex:322`):
even within the valid timestamp window, replaying a captured `EnhancedM1` with a substituted nonce
`n1' ≠ m1.nonce1` while keeping `m1.auth1` fixed is rejected by `enhancedGwStep2` unless
`p.hash4` exhibits a collision on `(gwU.tempId, gwU.secretKey, ·, ofNat m1.timestamp1)`. -/
theorem enhanced_gw_rejects_within_window_nonce_replay_m1 {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (gwU : EnhancedGWUser ℓ) (seenGW : Finset (BitVec ℓ)) (m1 : EnhancedM1 ℓ)
    (n1' : BitVec ℓ) (tCurr maxDelay : ℕ) (skU n2 : BitVec ℓ) (t2 : ℕ)
    (horig :
      m1.auth1 =
        authTagWithNonceTimestamp p gwU.tempId gwU.secretKey m1.nonce1 m1.timestamp1)
    (hnoColl :
      p.hash4 gwU.tempId gwU.secretKey n1' (BitVec.ofNat ℓ m1.timestamp1) ≠
        p.hash4 gwU.tempId gwU.secretKey m1.nonce1 (BitVec.ofNat ℓ m1.timestamp1)) :
    enhancedGwStep2 p gwU seenGW { m1 with nonce1 := n1' } tCurr maxDelay skU n2 t2 = none := by
  have hne :
      m1.auth1 ≠ authTagWithNonceTimestamp p gwU.tempId gwU.secretKey n1' m1.timestamp1 := by
    rw [horig]
    exact enhanced_auth_nonce_timestamp_rejects_tampering p gwU.tempId gwU.secretKey m1.nonce1 n1'
      m1.timestamp1 m1.timestamp1 hnoColl
  simp [enhancedGwStep2, hne]

/-- Collision-resistance reduction for within-window nonce substitution on `M_1`: if GW accepts a
replayed `EnhancedM1` with `n1' ≠ m1.nonce1` and unmodified `m1.auth1`, then `(concat4 ...,
concat4 ...)` is a genuine `p.hash` collision. -/
theorem enhanced_gw_nonce_replay_m1_yields_hash_collision {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (gwU : EnhancedGWUser ℓ) (seenGW : Finset (BitVec ℓ)) (m1 : EnhancedM1 ℓ)
    (n1' : BitVec ℓ) (tCurr maxDelay : ℕ) (skU n2 : BitVec ℓ) (t2 : ℕ)
    (horig :
      m1.auth1 =
        authTagWithNonceTimestamp p gwU.tempId gwU.secretKey m1.nonce1 m1.timestamp1)
    (hne : n1' ≠ m1.nonce1)
    (hacc :
      (enhancedGwStep2 p gwU seenGW { m1 with nonce1 := n1' } tCurr maxDelay skU n2 t2).isSome =
        true) :
    let x₁ := concat4 gwU.tempId gwU.secretKey m1.nonce1 (BitVec.ofNat ℓ m1.timestamp1)
    let x₂ := concat4 gwU.tempId gwU.secretKey n1' (BitVec.ofNat ℓ m1.timestamp1)
    x₁ ≠ x₂ ∧ p.hash x₁ = p.hash x₂ := by
  by_contra hno
  have hcoll :
      p.hash4 gwU.tempId gwU.secretKey n1' (BitVec.ofNat ℓ m1.timestamp1) ≠
        p.hash4 gwU.tempId gwU.secretKey m1.nonce1 (BitVec.ofNat ℓ m1.timestamp1) := by
    intro heq
    apply hno
    exact enhanced_nonce_timestamp_tampering_yields_hash_collision p gwU.tempId gwU.secretKey
      m1.nonce1 n1' m1.timestamp1 m1.timestamp1 (Or.inl hne) heq.symm
  have hnone :=
    enhanced_gw_rejects_within_window_nonce_replay_m1 p gwU seenGW m1 n1' tCurr maxDelay skU n2 t2
      horig hcoll
  simp [hnone] at hacc

/-- Within-window nonce-substitution replay resistance on `M_2` (Section 6.3, `main.tex:322`):
replaying a captured `EnhancedM2` within `maxDelay` with a substituted nonce `n2' ≠ m2.nonce2` is
rejected by `enhancedUdStep3` unless `p.hash4` collides. -/
theorem enhanced_ud_rejects_within_window_nonce_replay {ℓ : ℕ} {Helper : Type}
    (p : ProtocolPrimitives ℓ) (ud : EnhancedUD ℓ Helper) (m2 : EnhancedM2 ℓ)
    (n2' : BitVec ℓ) (tCurr maxDelay : ℕ) (n3 betaSN : BitVec ℓ) (t3 : ℕ)
    (horig :
      m2.kUStar =
        authTagWithNonceTimestamp p ud.tempId ud.secretKey m2.nonce2 m2.timestamp2)
    (hnoColl :
      p.hash4 ud.tempId ud.secretKey n2' (BitVec.ofNat ℓ m2.timestamp2) ≠
        p.hash4 ud.tempId ud.secretKey m2.nonce2 (BitVec.ofNat ℓ m2.timestamp2)) :
    enhancedUdStep3 p ud { m2 with nonce2 := n2' } tCurr maxDelay n3 betaSN t3 = none :=
  enhanced_ud_rejects_timestamp_tampering p ud m2 n2' m2.timestamp2 tCurr maxDelay n3 betaSN t3
    horig hnoColl

/-- Within-window nonce-substitution replay resistance on `M_4` (Section 6.3, `main.tex:322`):
replaying a captured `EnhancedM4` within `maxDelay` with a substituted nonce `n4' ≠ m4.nonce4` is
rejected by `enhancedSnStep5` unless `p.hash4` collides. -/
theorem enhanced_sn_rejects_within_window_nonce_replay {ℓ : ℕ}
    (p : ProtocolPrimitives ℓ) (sn : EnhancedSN ℓ) (m4 : EnhancedM4 ℓ)
    (n4' : BitVec ℓ) (tCurr maxDelay : ℕ) (n5 : BitVec ℓ) (t5 : ℕ)
    (horig :
      m4.kSNStar =
        authTagWithNonceTimestamp p sn.tempId sn.secretKey m4.nonce4 m4.timestamp4)
    (hnoColl :
      p.hash4 sn.tempId sn.secretKey n4' (BitVec.ofNat ℓ m4.timestamp4) ≠
        p.hash4 sn.tempId sn.secretKey m4.nonce4 (BitVec.ofNat ℓ m4.timestamp4)) :
    enhancedSnStep5 p sn { m4 with nonce4 := n4' } tCurr maxDelay n5 t5 = none := by
  have hne :
      m4.kSNStar ≠
        authTagWithNonceTimestamp p sn.tempId sn.secretKey n4' m4.timestamp4 := by
    rw [horig]
    exact enhanced_auth_nonce_timestamp_rejects_tampering p sn.tempId sn.secretKey m4.nonce4 n4'
      m4.timestamp4 m4.timestamp4 hnoColl
  simp [enhancedSnStep5, hne]

/-- Active tag-forgery boundary on `M_2` (Section 6.3, `main.tex:322`): an active adversary
replacing `(nonce2, timestamp2, kUStar)` with arbitrary `(n2', tMod, kUStar')` is rejected by
`enhancedUdStep3` unless `kUStar'` is a valid forged keyed-hash/MAC tag under `ud.secretKey`. -/
theorem enhanced_ud_rejects_unforged_replay {ℓ : ℕ} {Helper : Type}
    (p : ProtocolPrimitives ℓ) (ud : EnhancedUD ℓ Helper) (m2 : EnhancedM2 ℓ)
    (n2' kUStar' : BitVec ℓ) (tMod tCurr maxDelay : ℕ) (n3 betaSN : BitVec ℓ) (t3 : ℕ)
    (hunforged :
      kUStar' ≠ authTagWithNonceTimestamp p ud.tempId ud.secretKey n2' tMod) :
    enhancedUdStep3 p ud
      { m2 with nonce2 := n2', timestamp2 := tMod, kUStar := kUStar' }
      tCurr maxDelay n3 betaSN t3 = none := by
  show enhancedUdStep3 p ud
    { m2 with nonce2 := n2', timestamp2 := tMod, kUStar := kUStar' } tCurr maxDelay n3 betaSN t3 =
    none
  simp [enhancedUdStep3, hunforged]

/-- Active tag-forgery boundary on `M_1` (Section 6.3, `main.tex:322`): an active adversary
replacing `(nonce1, timestamp1, auth1)` with arbitrary `(n1', tMod, auth1')` is rejected by
`enhancedGwStep2` unless `auth1'` is a valid forged keyed-hash/MAC tag under `gwU.secretKey`. -/
theorem enhanced_gw_rejects_unforged_replay_m1 {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (gwU : EnhancedGWUser ℓ) (seenGW : Finset (BitVec ℓ)) (m1 : EnhancedM1 ℓ)
    (n1' auth1' : BitVec ℓ) (tMod tCurr maxDelay : ℕ) (skU n2 : BitVec ℓ) (t2 : ℕ)
    (hunforged :
      auth1' ≠ authTagWithNonceTimestamp p gwU.tempId gwU.secretKey n1' tMod) :
    enhancedGwStep2 p gwU seenGW
      { m1 with nonce1 := n1', timestamp1 := tMod, auth1 := auth1' }
      tCurr maxDelay skU n2 t2 = none := by
  show enhancedGwStep2 p gwU seenGW
    { m1 with nonce1 := n1', timestamp1 := tMod, auth1 := auth1' } tCurr maxDelay skU n2 t2 = none
  simp [enhancedGwStep2, hunforged]

/-- Section 6.3 security on `M_4` (`main.tex:322`): replaying a captured `EnhancedM4` after
`m4.timestamp4 + maxDelay < tCurr` is rejected by `enhancedSnStep5` regardless of nonce
substitution. -/
theorem enhanced_sn_rejects_stale_replay {ℓ : ℕ}
    (p : ProtocolPrimitives ℓ) (sn : EnhancedSN ℓ) (m4 : EnhancedM4 ℓ)
    (n4' : BitVec ℓ) (tCurr maxDelay : ℕ) (n5 : BitVec ℓ) (t5 : ℕ)
    (hstale : m4.timestamp4 + maxDelay < tCurr) :
    enhancedSnStep5 p sn { m4 with nonce4 := n4' } tCurr maxDelay n5 t5 = none := by
  show enhancedSnStep5 p sn { m4 with nonce4 := n4' } tCurr maxDelay n5 t5 = none
  simp [enhancedSnStep5, enhanced_freshness_rejects_stale_replay sn.seenNonces n4' hstale]

/-- Section 6.3 security on `M_1` (`main.tex:322`): replaying a captured `EnhancedM1` after
`m1.timestamp1 + maxDelay < tCurr` is rejected by `enhancedGwStep2` regardless of nonce
substitution. -/
theorem enhanced_gw_rejects_stale_replay_m1 {ℓ : ℕ}
    (p : ProtocolPrimitives ℓ) (gwU : EnhancedGWUser ℓ) (seenGW : Finset (BitVec ℓ))
    (m1 : EnhancedM1 ℓ) (n1' : BitVec ℓ) (tCurr maxDelay : ℕ) (skU n2 : BitVec ℓ) (t2 : ℕ)
    (hstale : m1.timestamp1 + maxDelay < tCurr) :
    enhancedGwStep2 p gwU seenGW { m1 with nonce1 := n1' } tCurr maxDelay skU n2 t2 = none := by
  show enhancedGwStep2 p gwU seenGW { m1 with nonce1 := n1' } tCurr maxDelay skU n2 t2 = none
  simp [enhancedGwStep2, enhanced_freshness_rejects_stale_replay seenGW n1' hstale]

end Papers.arxiv_2312_15250
