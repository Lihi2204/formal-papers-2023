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
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.LawfulXor.Equiv

/-!
# Masud et al. (2021) Protocol Specification and Cryptanalysis (`arXiv:2312.15250`, Sections 2–3)

This module formalizes the three phases of Masud et al.'s authentication and key agreement
protocol (`main.tex` Section 2, `main.tex:67-175`) and proves all four technical-correctness
and security flaws established in Section 3 (`main.tex:177-228`):

1. **Hashing a Biometric** (Section 3.1, , `main.tex:181-184`): any noisy biometric
   reading `bio' ≠ bio` without a hash collision causes login verification to reject a legitimate
   user.
2. **User's Session Key Available as Plain Text** (Section 3.2, ,
   `main.tex:185-192`): because GW sends `C_u^* = C_u ⊕ R_u` while UD computes
   `C_u = C_u^* ⊕ K_u`, UD recovers `C_u` if and only if `R_u ⊕ K_u = 0`, in which case the
   publicly transmitted `R_u^* = (R_u ⊕ K_u) ⊕ SK_u` equals `SK_u` verbatim, giving a passive
   eavesdropper distinguishing advantage `1 - 2 ^ (-ℓ)`.
3. **Updated Temporary Identities Not Being Verified** (Section 3.3, ,
   `main.tex:194-224`): active modification of `β_u^{new}` in `M_2` or `β_{sn}^{new}` in `M_4`
   passes device verification undetected and desynchronizes future sessions (even if the
   `C_u^*` formula is corrected as discussed at `main.tex:192`).
4. **Nonce Validation Problem Resulting in Replay Attack** (Section 3.4, `main.tex:226-228`):
   unseen-nonce validation without cryptographic nonce binding lets an adversary replay any of
   `M_1`–`M_5` by substituting any unseen nonce `N' ∉ seen`, succeeding with exact probability
   `1 - seen.card / 2 ^ ℓ` under uniform random nonce selection.
-/

public section

namespace Papers.arxiv_2312_15250

open Cslib.Crypto Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Phase 1 & 2: User and Sensor Node Registration (Sections 2.1–2.2, `main.tex:92-111`) -/

/-- Persistent memory of the User Device (UD) in Masud et al. (2021) (`main.tex:99,145`). -/
@[ext]
structure Masud2021UD (ℓ : ℕ) where
  /-- Stored biometric-and-token digest `X = h(B_m ∥ H_t)`. -/
  bioHash : BitVec ℓ
  /-- Current temporary identity `β_u`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_u`. -/
  secretKey : BitVec ℓ
  /-- Most recently established session key `SK_u`, if any. -/
  sessionKey : Option (BitVec ℓ)
  /-- Previously observed nonces cached for freshness checks. -/
  seenNonces : Finset (BitVec ℓ)

/-- Gateway (GW) record for a registered user in Masud et al. (2021) (`main.tex:92-101,134`). -/
@[ext]
structure Masud2021GWUser (ℓ : ℕ) where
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
  /-- Additional challenges `C_{uadd}` for DoS/desynchronization recovery. -/
  addChallenges : List (BitVec ℓ)
  /-- Corresponding PUF responses `R_{uadd}`. -/
  addResponses : List (BitVec ℓ)
  /-- Most recently assigned session key `SK_u`, if any. -/
  sessionKey : Option (BitVec ℓ)

/-- Persistent memory of the Sensor Node (SN) in Masud et al. (2021) (`main.tex:109-110,169`). -/
@[ext]
structure Masud2021SN (ℓ : ℕ) where
  /-- Current temporary identity `β_{sn}`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_{sn}`. -/
  secretKey : BitVec ℓ
  /-- Stored PUF response `R_{sn} = P(C_{sn})`. -/
  response : BitVec ℓ
  /-- Most recently established session key `SK_{sn}`, if any. -/
  sessionKey : Option (BitVec ℓ)
  /-- Previously observed nonces cached for freshness checks. -/
  seenNonces : Finset (BitVec ℓ)

/-- Gateway (GW) record for a registered sensor node in Masud et al. (2021)
(`main.tex:103-111`). -/
@[ext]
structure Masud2021GWSN (ℓ : ℕ) where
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
  /-- Additional challenges `C_{snadd}`. -/
  addChallenges : List (BitVec ℓ)
  /-- Corresponding PUF responses `R_{snadd}`. -/
  addResponses : List (BitVec ℓ)
  /-- Most recently assigned session key `SK_{sn}`, if any. -/
  sessionKey : Option (BitVec ℓ)

/-- Section 2.1 (, `main.tex:92-101`): User Registration Phase over a secure
channel, producing initialized UD and GW user records. -/
@[expose]
def masud2021RegisterUser {m ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (idU challenge betaU kU : BitVec ℓ) (addChallenges : List (BitVec ℓ))
    (bio : Fin m → BitVec ℓ) (token : BitVec ℓ) :
    Masud2021UD ℓ × Masud2021GWUser ℓ :=
  let rU := p.pufUD challenge
  let rUAdd := addChallenges.map p.pufUD
  let x := p.hashBio bio token
  (⟨x, betaU, kU, none, ∅⟩, ⟨idU, betaU, kU, challenge, rU, addChallenges, rUAdd, none⟩)

/-- Section 2.2 (, `main.tex:103-111`): Sensor Node Registration Phase over a
secure channel, producing initialized SN and GW sensor-node records. -/
@[expose]
def masud2021RegisterSN {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (idSN challenge betaSN kSN : BitVec ℓ) (addChallenges : List (BitVec ℓ)) :
    Masud2021SN ℓ × Masud2021GWSN ℓ :=
  let rSN := p.pufSN challenge
  let rSNAdd := addChallenges.map p.pufSN
  (⟨betaSN, kSN, rSN, none, ∅⟩, ⟨idSN, betaSN, kSN, challenge, rSN, addChallenges, rSNAdd, none⟩)

/-! ### Phase 3: Mutual Authentication and Key Agreement (Section 2.3, `main.tex:113-175`) -/

/-- Message `M_1 = ⟨β_u, N_1⟩` sent from UD to GW (`main.tex:119`). -/
@[ext]
structure Masud2021M1 (ℓ : ℕ) where
  /-- User temporary identity `β_u`. -/
  betaU : BitVec ℓ
  /-- Fresh nonce `N_1`. -/
  nonce1 : BitVec ℓ

/-- Message `M_2 = ⟨N_2, K_u^*, C_u^*, SK_u^*, β_u^{new}⟩` sent from GW to UD (`main.tex:126`). -/
@[ext]
structure Masud2021M2 (ℓ : ℕ) where
  /-- Gateway nonce `N_2`. -/
  nonce2 : BitVec ℓ
  /-- Authentication hash `K_u^* = h(β_u ∥ K_u)`. -/
  kUStar : BitVec ℓ
  /-- Masked challenge `C_u^*`. -/
  cUStar : BitVec ℓ
  /-- Masked session key `SK_u^* = SK_u ⊕ h(C_u ∥ R_u)`. -/
  skUStar : BitVec ℓ
  /-- New user temporary identity `β_u^{new} = h(β_u ∥ K_u)`. -/
  betaUNew : BitVec ℓ

/-- Message `M_3 = ⟨R_u^*, N_3, β_{sn}⟩` sent from UD to GW (`main.tex:138`). -/
@[ext]
structure Masud2021M3 (ℓ : ℕ) where
  /-- Confirmation value `R_u^* = R_u ⊕ K_u ⊕ SK_u`. -/
  rUStar : BitVec ℓ
  /-- User device nonce `N_3`. -/
  nonce3 : BitVec ℓ
  /-- Target sensor node temporary identity `β_{sn}`. -/
  betaSN : BitVec ℓ

/-- Message `M_4 = ⟨N_4, β_u, K_{sn}^*, C_{sn}^*, SK_{sn}^*, β_{sn}^{new}⟩` sent from GW to SN
(`main.tex:151`). -/
@[ext]
structure Masud2021M4 (ℓ : ℕ) where
  /-- Gateway nonce `N_4`. -/
  nonce4 : BitVec ℓ
  /-- User temporary identity `β_u`. -/
  betaU : BitVec ℓ
  /-- Authentication hash `K_{sn}^* = h(β_{sn} ∥ K_{sn})`. -/
  kSNStar : BitVec ℓ
  /-- Masked challenge `C_{sn}^* = C_{sn} ⊕ K_{sn}`. -/
  cSNStar : BitVec ℓ
  /-- Masked session key `SK_{sn}^* = SK_{sn} ⊕ h(C_{sn} ∥ R_{sn})`. -/
  skSNStar : BitVec ℓ
  /-- New sensor node temporary identity `β_{sn}^{new} = h(β_{sn} ∥ K_{sn})`. -/
  betaSNNew : BitVec ℓ

/-- Message `M_5 = ⟨N_5, R_{sn}^*⟩` sent from SN to GW (`main.tex:162`). -/
@[ext]
structure Masud2021M5 (ℓ : ℕ) where
  /-- Sensor node nonce `N_5`. -/
  nonce5 : BitVec ℓ
  /-- Confirmation value `R_{sn}^* = R_{sn} ⊕ SK_{sn} ⊕ K_{sn}`. -/
  rSNStar : BitVec ℓ

/-- Step 1 (`main.tex:119-124`): UD checks `h(B_m' ∥ H_t) = X` and sends `M_1 = ⟨β_u, N_1⟩`. -/
@[expose]
def masud2021UdStep1 {m ℓ : ℕ} (p : ProtocolPrimitives ℓ) (ud : Masud2021UD ℓ)
    (bio : Fin m → BitVec ℓ) (token n1 : BitVec ℓ) : Option (Masud2021M1 ℓ) :=
  if p.hashBio bio token = ud.bioHash then
    some ⟨ud.tempId, n1⟩
  else
    none

/-- Step 2 (`main.tex:126-136`): GW matches `β_u`, validates `N_1`, computes
`K_u^* = h(β_u ∥ K_u)`, `SK_u^* = SK_u ⊕ h(C_u ∥ R_u)`, literal `C_u^* = C_u ⊕ R_u`
(`main.tex:132`), and `β_u^{new} = h(β_u ∥ K_u)`, updates its stored `(SK_u, β_u^{new})`, and
returns `M_2`. -/
@[expose]
def masud2021GwStep2 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (gwU : Masud2021GWUser ℓ)
    (seenGW : Finset (BitVec ℓ)) (m1 : Masud2021M1 ℓ) (skU n2 : BitVec ℓ) :
    Option (Masud2021M2 ℓ × Masud2021GWUser ℓ × Finset (BitVec ℓ)) :=
  if m1.betaU = gwU.tempId ∧ isFreshNonce seenGW m1.nonce1 = true then
    let kUStar := p.hash2 gwU.tempId gwU.secretKey
    let skUStar := skU ^^^ p.hash2 gwU.challenge gwU.response
    let cUStar := gwU.challenge ^^^ gwU.response
    let betaUNew := p.hash2 gwU.tempId gwU.secretKey
    let gwU' := { gwU with tempId := betaUNew, sessionKey := some skU }
    some (⟨n2, kUStar, cUStar, skUStar, betaUNew⟩, gwU', insert m1.nonce1 seenGW)
  else
    none

/-- Variant of Step 2 assuming the `C_u^* = C_u ⊕ K_u` typo correction discussed at
`main.tex:192`. -/
@[expose]
def masud2021GwStep2CorrectedCu {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (gwU : Masud2021GWUser ℓ)
    (seenGW : Finset (BitVec ℓ)) (m1 : Masud2021M1 ℓ) (skU n2 : BitVec ℓ) :
    Option (Masud2021M2 ℓ × Masud2021GWUser ℓ × Finset (BitVec ℓ)) :=
  if m1.betaU = gwU.tempId ∧ isFreshNonce seenGW m1.nonce1 = true then
    let kUStar := p.hash2 gwU.tempId gwU.secretKey
    let skUStar := skU ^^^ p.hash2 gwU.challenge gwU.response
    let cUStar := gwU.challenge ^^^ gwU.secretKey
    let betaUNew := p.hash2 gwU.tempId gwU.secretKey
    let gwU' := { gwU with tempId := betaUNew, sessionKey := some skU }
    some (⟨n2, kUStar, cUStar, skUStar, betaUNew⟩, gwU', insert m1.nonce1 seenGW)
  else
    none

/-- Step 3 (`main.tex:138-148`): UD validates `N_2` and `K_u^* = h(β_u ∥ K_u)`, derives
`C_u = C_u^* ⊕ K_u` (`main.tex:143`), evaluates `R_u = P(C_u)`, decrypts
`SK_u = SK_u^* ⊕ h(C_u ∥ R_u)`, stores `SK_u` and `m2.betaUNew` **without verification**, and
emits `M_3 = ⟨R_u ⊕ K_u ⊕ SK_u, N_3, β_{sn}⟩`. -/
@[expose]
def masud2021UdStep3 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (ud : Masud2021UD ℓ)
    (m2 : Masud2021M2 ℓ) (n3 betaSN : BitVec ℓ) :
    Option (Masud2021M3 ℓ × Masud2021UD ℓ) :=
  if isFreshNonce ud.seenNonces m2.nonce2 = true ∧
      m2.kUStar = p.hash2 ud.tempId ud.secretKey then
    let cUDerived := m2.cUStar ^^^ ud.secretKey
    let rUDerived := p.pufUD cUDerived
    let skUDerived := m2.skUStar ^^^ p.hash2 cUDerived rUDerived
    let rUStar := (rUDerived ^^^ ud.secretKey) ^^^ skUDerived
    let ud' :=
      { ud with
        tempId := m2.betaUNew
        sessionKey := some skUDerived
        seenNonces := insert m2.nonce2 ud.seenNonces }
    some (⟨rUStar, n3, betaSN⟩, ud')
  else
    none

/-- Step 4 (`main.tex:151-160`): GW validates `N_3`, verifies `R_u^* = R_u ⊕ K_u ⊕ SK_u`, looks up
`β_{sn}`, computes `K_{sn}^*`, `C_{sn}^* = C_{sn} ⊕ K_{sn}`, `SK_{sn}^*`, and
`β_{sn}^{new} = h(β_{sn} ∥ K_{sn})`, and returns `M_4`. -/
@[expose]
def masud2021GwStep4 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (gwU : Masud2021GWUser ℓ)
    (gwSN : Masud2021GWSN ℓ) (seenGW : Finset (BitVec ℓ)) (m3 : Masud2021M3 ℓ)
    (skU skSN n4 : BitVec ℓ) :
    Option (Masud2021M4 ℓ × Masud2021GWSN ℓ × Finset (BitVec ℓ)) :=
  if isFreshNonce seenGW m3.nonce3 = true ∧
      m3.rUStar = (gwU.response ^^^ gwU.secretKey) ^^^ skU ∧
      m3.betaSN = gwSN.tempId then
    let kSNStar := p.hash2 gwSN.tempId gwSN.secretKey
    let cSNStar := gwSN.challenge ^^^ gwSN.secretKey
    let skSNStar := skSN ^^^ p.hash2 gwSN.challenge gwSN.response
    let betaSNNew := p.hash2 gwSN.tempId gwSN.secretKey
    let gwSN' := { gwSN with tempId := betaSNNew, sessionKey := some skSN }
    some (⟨n4, gwU.tempId, kSNStar, cSNStar, skSNStar, betaSNNew⟩, gwSN', insert m3.nonce3 seenGW)
  else
    none

/-- Step 5, SN side (`main.tex:162-170`): SN verifies `K_{sn}^* = h(β_{sn} ∥ K_{sn})` and `N_4`,
recovers `C_{sn} = C_{sn}^* ⊕ K_{sn}`, computes `R_{sn} = P(C_{sn})` and
`SK_{sn} = SK_{sn}^* ⊕ h(C_{sn} ∥ R_{sn})`, stores `SK_{sn}` and `m4.betaSNNew` **without
verification**, and sends `M_5 = ⟨N_5, R_{sn} ⊕ SK_{sn} ⊕ K_{sn}⟩`. -/
@[expose]
def masud2021SnStep5 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (sn : Masud2021SN ℓ)
    (m4 : Masud2021M4 ℓ) (n5 : BitVec ℓ) :
    Option (Masud2021M5 ℓ × Masud2021SN ℓ) :=
  if m4.kSNStar = p.hash2 sn.tempId sn.secretKey ∧
      isFreshNonce sn.seenNonces m4.nonce4 = true then
    let cSNDerived := m4.cSNStar ^^^ sn.secretKey
    let rSNDerived := p.pufSN cSNDerived
    let skSNDerived := m4.skSNStar ^^^ p.hash2 cSNDerived rSNDerived
    let rSNStar := (rSNDerived ^^^ skSNDerived) ^^^ sn.secretKey
    let sn' :=
      { sn with
        tempId := m4.betaSNNew
        sessionKey := some skSNDerived
        seenNonces := insert m4.nonce4 sn.seenNonces }
    some (⟨n5, rSNStar⟩, sn')
  else
    none

/-- Step 5, GW closing check (`main.tex:171`): GW validates `N_5` and
`R_{sn}^* = R_{sn} ⊕ SK_{sn} ⊕ K_{sn}`. -/
@[expose]
def masud2021GwStep5 {ℓ : ℕ} (gwSN : Masud2021GWSN ℓ) (seenGW : Finset (BitVec ℓ))
    (m5 : Masud2021M5 ℓ) (skSN : BitVec ℓ) : Option (Finset (BitVec ℓ)) :=
  if isFreshNonce seenGW m5.nonce5 = true ∧
      m5.rSNStar = (gwSN.response ^^^ skSN) ^^^ gwSN.secretKey then
    some (insert m5.nonce5 seenGW)
  else
    none

/-- Honest sensor-node side completeness in Masud et al. (2021) (`main.tex:151-173`):
since Step 4 masks `C_{sn}^* = C_{sn} ⊕ K_{sn}`, SN unconditionally recovers `C_{sn}`, `R_{sn}`,
and `SK_{sn}`, updates to `β_{sn}^{new}`, and passes GW's Step 5 verification. -/
theorem masud2021_sn_honest_complete {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (idSN challenge betaSN kSN skSN n4 n5 : BitVec ℓ) (addChallenges : List (BitVec ℓ))
    (gwU : Masud2021GWUser ℓ) (seenGW : Finset (BitVec ℓ)) (m3 : Masud2021M3 ℓ) (skU : BitVec ℓ)
    (hn3 : m3.nonce3 ∉ seenGW) (hrU : m3.rUStar = (gwU.response ^^^ gwU.secretKey) ^^^ skU)
    (hbeta : m3.betaSN = betaSN) (hn5 : n5 ∉ insert m3.nonce3 seenGW) :
    let (sn, gwSN) := masud2021RegisterSN p idSN challenge betaSN kSN addChallenges
    ∃ m4 gwSN' seenGW' m5 sn' seenGW'',
      masud2021GwStep4 p gwU gwSN seenGW m3 skU skSN n4 = some (m4, gwSN', seenGW') ∧
      masud2021SnStep5 p sn m4 n5 = some (m5, sn') ∧
      masud2021GwStep5 gwSN' seenGW' m5 skSN = some seenGW'' ∧
      sn'.sessionKey = some skSN ∧
      sn'.tempId = gwSN'.tempId := by
  simp [masud2021RegisterSN, masud2021GwStep4, masud2021SnStep5, masud2021GwStep5, hn3, hrU, hbeta,
    hn5]

/-! ### Section 3.1: Hashing a Biometric (, `main.tex:181-184`) -/

/-- Section 3.1 (, `main.tex:181-184`): Because Masud et al. (2021) directly hashes
`X = h(B_m ∥ H_t)` during registration and re-hashes `h(B_m' ∥ H_t)` at login, any slightly
perturbed biometric reading `bio'` that does not collide with `bio` under `p.hashBio · token`
is rejected by `masud2021UdStep1`, preventing a legitimate user from proceeding. -/
theorem masud2021_biometric_hash_rejects_noisy {m ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (idU challenge betaU kU : BitVec ℓ) (addChallenges : List (BitVec ℓ))
    (bio bio' : Fin m → BitVec ℓ) (token n1 : BitVec ℓ)
    (hnoColl : p.hashBio bio' token ≠ p.hashBio bio token) :
    let ud := (masud2021RegisterUser p idU challenge betaU kU addChallenges bio token).1
    masud2021UdStep1 p ud bio' token n1 = none := by
  simp [masud2021RegisterUser, masud2021UdStep1, hnoColl]

/-! ### Section 3.2: User's Session Key is Available as Plain Text (,
`main.tex:185-192`) -/

/-- Section 3.2, items 1–2 (`main.tex:187-188`): with GW sending `C_u^* = C_u ⊕ R_u` and UD
deriving `C_u' = C_u^* ⊕ K_u`, UD recovers the true challenge `C_u` if and only if
`R_u ⊕ K_u = 0`. -/
theorem masud2021_challenge_recovery_iff {ℓ : ℕ} (cU rU kU : BitVec ℓ) :
    (cU ^^^ rU) ^^^ kU = cU ↔ rU ^^^ kU = 0#ℓ :=
  xor_cancel_right_iff cU rU kU

/-- Section 3.2, items 1–4 (`main.tex:186-191`): whenever `R_u ⊕ K_u = 0` (the unique condition
under which UD recovers `C_u = C_u^* ⊕ K_u` from `M_2`), Step 3 decrypts `SK_u` correctly and
transmits `R_u^* = SK_u` in **plaintext** inside the public message `M_3`. -/
theorem masud2021_session_key_plaintext_exposure {m ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (idU challenge betaU kU skU n1 n2 n3 betaSN : BitVec ℓ) (addChallenges : List (BitVec ℓ))
    (bio : Fin m → BitVec ℓ) (token : BitVec ℓ) (seenGW : Finset (BitVec ℓ))
    (hn1 : n1 ∉ seenGW) (hrk : p.pufUD challenge ^^^ kU = 0#ℓ) :
    let (ud, gwU) := masud2021RegisterUser p idU challenge betaU kU addChallenges bio token
    ∃ m1 m2 gwU' seenGW' m3 ud',
      masud2021UdStep1 p ud bio token n1 = some m1 ∧
      masud2021GwStep2 p gwU seenGW m1 skU n2 = some (m2, gwU', seenGW') ∧
      masud2021UdStep3 p ud m2 n3 betaSN = some (m3, ud') ∧
      m2.cUStar ^^^ ud.secretKey = challenge ∧
      ud'.sessionKey = some skU ∧
      m3.rUStar = skU := by
  have hcu : (challenge ^^^ p.pufUD challenge) ^^^ kU = challenge :=
    (xor_cancel_right_iff challenge (p.pufUD challenge) kU).mpr hrk
  simp [masud2021RegisterUser, masud2021UdStep1, masud2021GwStep2, masud2021UdStep3, hn1, hcu,
    hrk]

/-- Section 3.2 correctness–confidentiality dilemma (`main.tex:185-191`): for every choice of
parameters `(C_u, R_u, K_u, SK_u)`, EITHER UD fails to recover the challenge `C_u` from `M_2`, OR
the public confirmation field `R_u^* = (R_u ⊕ K_u) ⊕ SK_u` equals `SK_u` in plaintext. -/
theorem masud2021_ud_correctness_secrecy_dilemma {ℓ : ℕ} (cU rU kU skU : BitVec ℓ) :
    (cU ^^^ rU) ^^^ kU ≠ cU ∨ (rU ^^^ kU) ^^^ skU = skU := by
  by_cases h : rU ^^^ kU = 0#ℓ
  · exact Or.inr (xor_mask_collapse h)
  · exact Or.inl (mt (xor_cancel_right_iff cU rU kU).mp h)

/-- Passive eavesdropper distinguishing real vs. independent uniform session key from `M_3.rUStar`
in Section 3.2 (`main.tex:190`): given observed `rUStar` and candidate `sk`, returns
`decide (sk = rUStar)`. -/
@[expose]
def masud2021PlaintextEavesdropper {ℓ : ℕ} (rUStar candidate : BitVec ℓ) : Bool :=
  decide (candidate = rUStar)

/-- Real game for the Section 3.2 passive eavesdropper when `rU ^^^ kU = 0#ℓ` and `SK_u` is
sampled uniformly from `BitVec ℓ`: the eavesdropper sees `rUStar = (rU ^^^ kU) ^^^ sk` and tests
it against the real key `sk`. -/
noncomputable def masud2021PlaintextRealGame (ℓ : ℕ) (rU kU : BitVec ℓ) : Game :=
  (uniformOfFintype (BitVec ℓ)).map fun sk ↦
    masud2021PlaintextEavesdropper ((rU ^^^ kU) ^^^ sk) sk

/-- Ideal game for the Section 3.2 passive eavesdropper: `skReal` determines `rUStar`, while the
eavesdropper is challenged with an independent uniform key `skIdeal`. -/
noncomputable def masud2021PlaintextIdealGame (ℓ : ℕ) (rU kU : BitVec ℓ) : Game :=
  (uniformOfFintype (BitVec ℓ)).bind fun skReal ↦
    (uniformOfFintype (BitVec ℓ)).map fun skIdeal ↦
      masud2021PlaintextEavesdropper ((rU ^^^ kU) ^^^ skReal) skIdeal

/-- When `rU ^^^ kU = 0#ℓ`, the passive eavesdropper succeeds with probability `1` in the real
game (`main.tex:190`). -/
theorem masud2021PlaintextRealGame_eq_pure_true {ℓ : ℕ} {rU kU : BitVec ℓ}
    (hrk : rU ^^^ kU = 0#ℓ) :
    masud2021PlaintextRealGame ℓ rU kU = PMF.pure true := by
  unfold masud2021PlaintextRealGame masud2021PlaintextEavesdropper
  have hfn :
      (fun sk : BitVec ℓ ↦ decide (sk = (rU ^^^ kU) ^^^ sk)) = Function.const (BitVec ℓ) true := by
    funext sk
    simp [Function.const, xor_mask_collapse hrk]
  rw [hfn, PMF.map_const]

/-- In the ideal game with an independent uniform key, the eavesdropper outputs `true` with exact
probability `(2 ^ ℓ)⁻¹`. -/
theorem masud2021PlaintextIdealGame_true {ℓ : ℕ} (rU kU : BitVec ℓ) :
    masud2021PlaintextIdealGame ℓ rU kU true = (2 ^ ℓ : ℝ≥0∞)⁻¹ := by
  unfold masud2021PlaintextIdealGame masud2021PlaintextEavesdropper
  have hinner : ∀ skReal : BitVec ℓ,
      ((uniformOfFintype (BitVec ℓ)).map fun skIdeal ↦
        decide (skIdeal = (rU ^^^ kU) ^^^ skReal)) true = (2 ^ ℓ : ℝ≥0∞)⁻¹ := by
    intro skReal
    rw [PMF.map_apply, tsum_fintype]
    trans (uniformOfFintype (BitVec ℓ) ((rU ^^^ kU) ^^^ skReal))
    · trans (∑ a : BitVec ℓ,
          if a = (rU ^^^ kU) ^^^ skReal then uniformOfFintype (BitVec ℓ) a else 0)
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : a = (rU ^^^ kU) ^^^ skReal <;> simp [ha]
      · simp
    · rw [uniformOfFintype_apply, fintypeCard_bitVec, Nat.cast_pow, Nat.cast_ofNat]
  rw [PMF.bind_apply]
  simp_rw [hinner]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Section 3.2 quantitative eavesdropper break (`main.tex:190`): when `rU ^^^ kU = 0#ℓ`, the
passive eavesdropper achieves exact distinguishing advantage `1 - 1 / 2 ^ ℓ` (which is at least
`1 / 2` for every `ℓ ≥ 1`), breaking session-key confidentiality. -/
theorem masud2021_plaintext_eavesdropper_advantage {ℓ : ℕ} {rU kU : BitVec ℓ}
    (hrk : rU ^^^ kU = 0#ℓ) :
    (Game.advantage (masud2021PlaintextRealGame ℓ rU kU)
      (masud2021PlaintextIdealGame ℓ rU kU) : ℝ) = 1 - (2 ^ ℓ : ℝ)⁻¹ := by
  rw [masud2021PlaintextRealGame_eq_pure_true hrk, Game.coe_advantage_pure_true_left,
    masud2021PlaintextIdealGame_true, ENNReal.toReal_inv]
  simp

/-- For every non-empty key length `ℓ ≥ 1`, the Section 3.2 passive eavesdropper achieves
non-negligible distinguishing advantage at least `1 / 2`. -/
theorem masud2021_plaintext_eavesdropper_advantage_ge_half {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {rU kU : BitVec ℓ} (hrk : rU ^^^ kU = 0#ℓ) :
    (1 / 2 : ℝ) ≤ Game.advantage (masud2021PlaintextRealGame ℓ rU kU)
      (masud2021PlaintextIdealGame ℓ rU kU) := by
  rw [masud2021_plaintext_eavesdropper_advantage hrk]
  have h2 : (2 : ℝ) ≤ (2 ^ ℓ : ℝ) := by
    have hnat : 2 ≤ 2 ^ ℓ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    exact_mod_cast hnat
  have hinv : (2 ^ ℓ : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
  linarith

/-! ### Section 3.3: Updated Temporary Identities Not Being Verified (,
`main.tex:194-224`) -/

/-- Active adversary modification of `β_u^{new}` inside `M_2` (`main.tex:201`). -/
@[expose]
def modifyM2TempId {ℓ : ℕ} (m2 : Masud2021M2 ℓ) (betaUNew' : BitVec ℓ) : Masud2021M2 ℓ :=
  { m2 with betaUNew := betaUNew' }

/-- Active adversary modification of `β_{sn}^{new}` inside `M_4` (`main.tex:213`). -/
@[expose]
def modifyM4TempId {ℓ : ℕ} (m4 : Masud2021M4 ℓ) (betaSNNew' : BitVec ℓ) : Masud2021M4 ℓ :=
  { m4 with betaSNNew := betaSNNew' }

/-- Section 3.3, Attack 1 (`main.tex:199-209`): When an active adversary replaces `β_u^{new}` in
`M_2` with any `β_u^{new'} ≠ h(β_u ∥ K_u)`, UD still accepts `M_2'` in Step 3 and stores
`β_u^{new'}` unverified; in the next session, UD's `M_1'` fails GW's temporary-identity lookup,
causing service disruption. -/
theorem masud2021_ud_tempId_modification_attack {m ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (idU challenge betaU kU skU n1 n2 n3 betaSN betaUNew' n1Next skUNext n2Next : BitVec ℓ)
    (addChallenges : List (BitVec ℓ)) (bio : Fin m → BitVec ℓ) (token : BitVec ℓ)
    (seenGW : Finset (BitVec ℓ)) (hn1 : n1 ∉ seenGW)
    (hmod : betaUNew' ≠ p.hash2 betaU kU) :
    let (ud, gwU) := masud2021RegisterUser p idU challenge betaU kU addChallenges bio token
    ∃ m1 m2 gwU' seenGW' m3 ud' m1Next,
      masud2021UdStep1 p ud bio token n1 = some m1 ∧
      masud2021GwStep2 p gwU seenGW m1 skU n2 = some (m2, gwU', seenGW') ∧
      masud2021UdStep3 p ud (modifyM2TempId m2 betaUNew') n3 betaSN = some (m3, ud') ∧
      ud'.tempId = betaUNew' ∧
      ud'.tempId ≠ gwU'.tempId ∧
      masud2021UdStep1 p ud' bio token n1Next = some m1Next ∧
      masud2021GwStep2 p gwU' seenGW' m1Next skUNext n2Next = none := by
  simp [masud2021RegisterUser, masud2021UdStep1, masud2021GwStep2, masud2021UdStep3,
    modifyM2TempId, hn1, hmod]

/-- Section 3.2 closing remark (`main.tex:192`) + Section 3.3 Attack 1: even if Step 2 is
corrected to `C_u^* = C_u ⊕ K_u`, UD recovers `C_u` and `SK_u`, yet the `β_u^{new}` modification
attack still passes Step 3 undetected and desynchronizes the next session. -/
theorem masud2021_corrected_cu_ud_tempId_modification_attack {m ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (idU challenge betaU kU skU n1 n2 n3 betaSN betaUNew' n1Next skUNext n2Next : BitVec ℓ)
    (addChallenges : List (BitVec ℓ)) (bio : Fin m → BitVec ℓ) (token : BitVec ℓ)
    (seenGW : Finset (BitVec ℓ)) (hn1 : n1 ∉ seenGW)
    (hmod : betaUNew' ≠ p.hash2 betaU kU) :
    let (ud, gwU) := masud2021RegisterUser p idU challenge betaU kU addChallenges bio token
    ∃ m1 m2 gwU' seenGW' m3 ud' m1Next,
      masud2021UdStep1 p ud bio token n1 = some m1 ∧
      masud2021GwStep2CorrectedCu p gwU seenGW m1 skU n2 = some (m2, gwU', seenGW') ∧
      masud2021UdStep3 p ud (modifyM2TempId m2 betaUNew') n3 betaSN = some (m3, ud') ∧
      ud'.sessionKey = some skU ∧
      ud'.tempId = betaUNew' ∧
      ud'.tempId ≠ gwU'.tempId ∧
      masud2021UdStep1 p ud' bio token n1Next = some m1Next ∧
      masud2021GwStep2CorrectedCu p gwU' seenGW' m1Next skUNext n2Next = none := by
  simp [masud2021RegisterUser, masud2021UdStep1, masud2021GwStep2CorrectedCu, masud2021UdStep3,
    modifyM2TempId, hn1, hmod]

/-- Section 3.3, Attack 2 (`main.tex:211-220`): When an active adversary replaces `β_{sn}^{new}`
in `M_4` with any `β_{sn}^{new'} ≠ h(β_{sn} ∥ K_{sn})`, SN still accepts `M_4'` in Step 5 and
stores `β_{sn}^{new'}` unverified; in a subsequent session, when UD requests the public identity
`β_{sn}^{new'}` in `M_3`, GW rejects it due to mismatch with `gwSN'.tempId`. -/
theorem masud2021_sn_tempId_modification_attack {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (idSN challenge betaSN kSN skSN n4 n5 betaSNNew' skUNext skSNNext n3Next n4Next : BitVec ℓ)
    (addChallenges : List (BitVec ℓ)) (gwU : Masud2021GWUser ℓ) (seenGW : Finset (BitVec ℓ))
    (m3 : Masud2021M3 ℓ) (skU : BitVec ℓ)
    (hn3 : m3.nonce3 ∉ seenGW) (hrU : m3.rUStar = (gwU.response ^^^ gwU.secretKey) ^^^ skU)
    (hbeta : m3.betaSN = betaSN) (hmod : betaSNNew' ≠ p.hash2 betaSN kSN) :
    let (sn, gwSN) := masud2021RegisterSN p idSN challenge betaSN kSN addChallenges
    ∃ m4 gwSN' seenGW' m5 sn',
      masud2021GwStep4 p gwU gwSN seenGW m3 skU skSN n4 = some (m4, gwSN', seenGW') ∧
      masud2021SnStep5 p sn (modifyM4TempId m4 betaSNNew') n5 = some (m5, sn') ∧
      sn'.tempId = betaSNNew' ∧
      sn'.tempId ≠ gwSN'.tempId ∧
      masud2021GwStep4 p gwU gwSN' seenGW'
        ⟨(gwU.response ^^^ gwU.secretKey) ^^^ skUNext, n3Next, sn'.tempId⟩
        skUNext skSNNext n4Next = none := by
  simp [masud2021RegisterSN, masud2021GwStep4, masud2021SnStep5, modifyM4TempId, hn3, hrU, hbeta,
    hmod]

/-! ### Section 3.4: Nonce Validation Problem Resulting in Replay Attack (`main.tex:226-228`) -/

/-- Replay adversary replacing the unbound nonce in a captured `M_1` with `n1'`. -/
@[expose]
def replayM1 {ℓ : ℕ} (m1 : Masud2021M1 ℓ) (n1' : BitVec ℓ) : Masud2021M1 ℓ :=
  { m1 with nonce1 := n1' }

/-- Replay adversary replacing the unbound nonce in a captured `M_2` with `n2'`. -/
@[expose]
def replayM2 {ℓ : ℕ} (m2 : Masud2021M2 ℓ) (n2' : BitVec ℓ) : Masud2021M2 ℓ :=
  { m2 with nonce2 := n2' }

/-- Replay adversary replacing the unbound nonce in a captured `M_3` with `n3'`. -/
@[expose]
def replayM3 {ℓ : ℕ} (m3 : Masud2021M3 ℓ) (n3' : BitVec ℓ) : Masud2021M3 ℓ :=
  { m3 with nonce3 := n3' }

/-- Replay adversary replacing the unbound nonce in a captured `M_4` with `n4'`. -/
@[expose]
def replayM4 {ℓ : ℕ} (m4 : Masud2021M4 ℓ) (n4' : BitVec ℓ) : Masud2021M4 ℓ :=
  { m4 with nonce4 := n4' }

/-- Replay adversary replacing the unbound nonce in a captured `M_5` with `n5'`. -/
@[expose]
def replayM5 {ℓ : ℕ} (m5 : Masud2021M5 ℓ) (n5' : BitVec ℓ) : Masud2021M5 ℓ :=
  { m5 with nonce5 := n5' }

/-- Section 3.4 (`main.tex:226-228`): Because `N_1` is not cryptographically bound in `M_1`,
replaying a previously captured `M_1` with any unseen nonce `n1' ∉ seenGW` is accepted by GW. -/
theorem masud2021_replay_m1_succeeds {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (gwU : Masud2021GWUser ℓ) (seenGW : Finset (BitVec ℓ)) (m1 : Masud2021M1 ℓ)
    (skU n2 n1' : BitVec ℓ) (hbeta : m1.betaU = gwU.tempId) (hfresh : n1' ∉ seenGW) :
    (masud2021GwStep2 p gwU seenGW (replayM1 m1 n1') skU n2).isSome = true := by
  show (masud2021GwStep2 p gwU seenGW (replayM1 m1 n1') skU n2).isSome = true
  simp [masud2021GwStep2, replayM1, hbeta, hfresh]

/-- Section 3.4 (`main.tex:226-228`): Because `N_2` is not bound into `K_u^* = h(β_u ∥ K_u)`,
replaying a captured `M_2` with any unseen nonce `n2' ∉ ud.seenNonces` passes UD's Step 3
validation. -/
theorem masud2021_replay_m2_succeeds {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ud : Masud2021UD ℓ) (m2 : Masud2021M2 ℓ) (n3 betaSN n2' : BitVec ℓ)
    (hk : m2.kUStar = p.hash2 ud.tempId ud.secretKey) (hfresh : n2' ∉ ud.seenNonces) :
    (masud2021UdStep3 p ud (replayM2 m2 n2') n3 betaSN).isSome = true := by
  show (masud2021UdStep3 p ud (replayM2 m2 n2') n3 betaSN).isSome = true
  simp [masud2021UdStep3, replayM2, hk, hfresh]

/-- Section 3.4 (`main.tex:226-228`): Because `N_3` is not bound into `R_u^*`, replaying a
captured `M_3` with any unseen nonce `n3' ∉ seenGW` passes GW's Step 4 validation. -/
theorem masud2021_replay_m3_succeeds {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (gwU : Masud2021GWUser ℓ) (gwSN : Masud2021GWSN ℓ) (seenGW : Finset (BitVec ℓ))
    (m3 : Masud2021M3 ℓ) (skU skSN n4 n3' : BitVec ℓ)
    (hrU : m3.rUStar = (gwU.response ^^^ gwU.secretKey) ^^^ skU)
    (hbeta : m3.betaSN = gwSN.tempId) (hfresh : n3' ∉ seenGW) :
    (masud2021GwStep4 p gwU gwSN seenGW (replayM3 m3 n3') skU skSN n4).isSome = true := by
  show (masud2021GwStep4 p gwU gwSN seenGW (replayM3 m3 n3') skU skSN n4).isSome = true
  simp [masud2021GwStep4, replayM3, hrU, hbeta, hfresh]

/-- Section 3.4 (`main.tex:226-228`): Because `N_4` is not bound into `K_{sn}^*`, replaying a
captured `M_4` with any unseen nonce `n4' ∉ sn.seenNonces` passes SN's Step 5 validation. -/
theorem masud2021_replay_m4_succeeds {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (sn : Masud2021SN ℓ) (m4 : Masud2021M4 ℓ) (n5 n4' : BitVec ℓ)
    (hk : m4.kSNStar = p.hash2 sn.tempId sn.secretKey) (hfresh : n4' ∉ sn.seenNonces) :
    (masud2021SnStep5 p sn (replayM4 m4 n4') n5).isSome = true := by
  show (masud2021SnStep5 p sn (replayM4 m4 n4') n5).isSome = true
  simp [masud2021SnStep5, replayM4, hk, hfresh]

/-- Section 3.4 (`main.tex:226-228`): Because `N_5` is not bound into `R_{sn}^*`, replaying a
captured `M_5` with any unseen nonce `n5' ∉ seenGW` passes GW's final Step 5 validation. -/
theorem masud2021_replay_m5_succeeds {ℓ : ℕ} (gwSN : Masud2021GWSN ℓ)
    (seenGW : Finset (BitVec ℓ)) (m5 : Masud2021M5 ℓ) (skSN n5' : BitVec ℓ)
    (hrSN : m5.rSNStar = (gwSN.response ^^^ skSN) ^^^ gwSN.secretKey)
    (hfresh : n5' ∉ seenGW) :
    (masud2021GwStep5 gwSN seenGW (replayM5 m5 n5') skSN).isSome = true := by
  show (masud2021GwStep5 gwSN seenGW (replayM5 m5 n5') skSN).isSome = true
  simp [masud2021GwStep5, replayM5, hrSN, hfresh]

/-- Probabilistic replay game for Section 3.4 (`main.tex:227`): an adversary captures a valid
`M_1` and samples a uniformly random `ℓ`-bit nonce `n1'`, replaying `replayM1 m1 n1'` to GW. -/
noncomputable def masud2021RandomReplayM1Game {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (gwU : Masud2021GWUser ℓ) (seenGW : Finset (BitVec ℓ)) (m1 : Masud2021M1 ℓ)
    (skU n2 : BitVec ℓ) : Game :=
  (uniformOfFintype (BitVec ℓ)).map fun n1' ↦
    (masud2021GwStep2 p gwU seenGW (replayM1 m1 n1') skU n2).isSome

/-- Section 3.4 quantitative replay success probability (`main.tex:227`): even when GW stores a
cache `seenGW` of all prior nonces, replaying a valid `M_1` with a uniformly sampled random nonce
succeeds with exact probability `1 - seenGW.card / 2 ^ ℓ`. -/
theorem masud2021_replay_m1_random_prob {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (gwU : Masud2021GWUser ℓ) (seenGW : Finset (BitVec ℓ)) (m1 : Masud2021M1 ℓ)
    (skU n2 : BitVec ℓ) (hbeta : m1.betaU = gwU.tempId) :
    (Game.succProbability (masud2021RandomReplayM1Game p gwU seenGW m1 skU n2) : ℝ) =
      1 - (seenGW.card : ℝ) / (2 ^ ℓ : ℝ) := by
  have hgame :
      masud2021RandomReplayM1Game p gwU seenGW m1 skU n2 = randomNonceFreshGame ℓ seenGW := by
    unfold masud2021RandomReplayM1Game
    refine randomNonceFreshGame_eq_of_map seenGW fun n1' ↦ ?_
    by_cases hn : n1' ∈ seenGW <;> simp [masud2021GwStep2, replayM1, hbeta, hn]
  rw [hgame, succProbability_randomNonceFreshGame_eq_one_sub]

end Papers.arxiv_2312_15250
