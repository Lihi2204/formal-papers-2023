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
# Masud et al. (2022) Blockchain Protocol Specification and Cryptanalysis (`arXiv:2312.15250`,
Sections 4–5)

This module formalizes the blockchain-assisted healthcare authentication and key agreement
protocol of Masud et al. (2022) summarized in Section 4 (,
`main.tex:230-271`) and proves both security vulnerabilities identified in Section 5
(, `main.tex:272-285`):

1. **Protocol 2 Specification (Section 4)**: blockchain transactions and blocks, smart-contract
   verification using `G_1 = h(S_1 ∥ ID_u) ∥ h(R_u)` and `G_2 = h(ID_{sn} ∥ R_{sn})`, fuzzy
   extractor (`Cslib.Crypto.FuzzyExtractor`) for biometric login, gateway authenticity tokens
   `J = h(R_u ∥ K_u)` and `h(K_{sn} ∥ R_{sn})`, and distribution of a **single** shared session
   key `SK` to both UD and SN.
2. **Updated Temporary Identities Not Being Verified (Section 5.1, `main.tex:279-280`)**: active
   modification of `β_u^{new}` or `β_{sn}^{new}` goes undetected by UD/SN and desynchronizes
   future sessions.
3. **Nonce Validation Problem Resulting in Replay Attack (Section 5.2, `main.tex:282-283`)**:
   validating nonce freshness purely via unseen-nonce checks allows replay attacks with any
   unseen nonce `N' ∉ seen`, succeeding with exact probability `1 - seen.card / 2 ^ ℓ` under
   uniform random nonce selection.
-/

public section

namespace Papers.arxiv_2312_15250

open Cslib Cslib.Crypto Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Blockchain structures and smart-contract ledger (Section 4, `main.tex:252-267`) -/

/-- A blockchain transaction in Masud et al. (2022) (`main.tex:254`). -/
@[ext]
structure Masud2022Tx (ℓ : ℕ) where
  /-- Transaction fee. -/
  fee : ℕ
  /-- Transaction hash digest. -/
  txHash : BitVec ℓ
  /-- Transaction timestamp. -/
  timestamp : ℕ
  /-- Serialized input payload. -/
  inputData : List Bool
  /-- Transaction nonce. -/
  nonce : BitVec ℓ

/-- A block in the decentralized blockchain of Masud et al. (2022) (`main.tex:254`). -/
@[ext]
structure Masud2022Block (ℓ : ℕ) where
  /-- Block nonce. -/
  nonce : BitVec ℓ
  /-- Hash of the parent block. -/
  parentHash : BitVec ℓ
  /-- Hash of the current block. -/
  currentHash : BitVec ℓ
  /-- Block timestamp. -/
  timestamp : ℕ
  /-- Transactions contained in the block. -/
  transactions : List (Masud2022Tx ℓ)

/-- Smart-contract verification ledger recording registered user and sensor-node contract
commitments `(contractAddr, payload)` (`main.tex:256,264-266`). -/
@[ext]
structure Masud2022Ledger (ℓ : ℕ) where
  /-- Chain of blocks stored on the ledger. -/
  blocks : List (Masud2022Block ℓ)
  /-- Registered user smart-contract commitments `(contractAddr, G_1)`. -/
  userContracts : Finset (BitVec ℓ × List Bool)
  /-- Registered sensor-node smart-contract commitments `(contractAddr, G_2)`. -/
  snContracts : Finset (BitVec ℓ × BitVec ℓ)

/-- Smart-contract payload `G_1 = h(S_1 ∥ ID_u) ∥ h(R_u)` sent by GW to the blockchain after
user–GW authentication (`main.tex:264`). -/
@[expose]
def masud2022PayloadG1 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (s1 idU rU : BitVec ℓ) : List Bool :=
  concat2 (p.hash2 s1 idU) (p.hash (wordToBits rU))

/-- Smart-contract payload `G_2 = h(ID_{sn} ∥ R_{sn})` sent by GW to the blockchain after
GW–SN authentication (`main.tex:266`). -/
@[expose]
def masud2022PayloadG2 {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (idSN rSN : BitVec ℓ) : BitVec ℓ :=
  p.hash2 idSN rSN

/-- Blockchain verification of the user smart contract `(contractAddr, txHash, G_1)`
(`main.tex:264`). -/
@[expose]
def masud2022VerifyUserContract {ℓ : ℕ} (ledger : Masud2022Ledger ℓ)
    (contractAddr : BitVec ℓ) (g1 : List Bool) : Bool :=
  decide ((contractAddr, g1) ∈ ledger.userContracts)

/-- Blockchain verification of the sensor-node smart contract `(contractAddr, txHash, G_2)`
(`main.tex:266`). -/
@[expose]
def masud2022VerifySNContract {ℓ : ℕ} (ledger : Masud2022Ledger ℓ)
    (contractAddr g2 : BitVec ℓ) : Bool :=
  decide ((contractAddr, g2) ∈ ledger.snContracts)

/-! ### Party states and protocol messages (Section 4, `main.tex:256-270`) -/

/-- Persistent memory of UD in Masud et al. (2022), storing fuzzy-extractor helper string `S_2`
and biometric verification digest `h(S_1 ∥ H_t)` (`main.tex:258`). -/
@[ext]
structure Masud2022UD (ℓ : ℕ) (Helper : Type) where
  /-- Fuzzy-extractor helper string `S_2`. -/
  helper : Helper
  /-- Stored verification digest `h(S_1 ∥ H_t)`. -/
  bioDigest : BitVec ℓ
  /-- Current temporary identity `β_u`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_u`. -/
  secretKey : BitVec ℓ
  /-- Shared session key `SK` established with GW and SN, if any. -/
  sessionKey : Option (BitVec ℓ)
  /-- Cached previously observed nonces. -/
  seenNonces : Finset (BitVec ℓ)

/-- Gateway user record in Masud et al. (2022), including fuzzy-extractor key `S_1` for smart
contract commitment `G_1` (`main.tex:256-268`). -/
@[ext]
structure Masud2022GWUser (ℓ : ℕ) where
  /-- Real identity `ID_u`. -/
  realId : BitVec ℓ
  /-- Extracted biometric key `S_1`. -/
  bioKey : BitVec ℓ
  /-- Current temporary identity `β_u`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_u`. -/
  secretKey : BitVec ℓ
  /-- Active PUF challenge `C_u`. -/
  challenge : BitVec ℓ
  /-- Registered PUF response `R_u = P(C_u)`. -/
  response : BitVec ℓ
  /-- Shared session key `SK`, if any. -/
  sessionKey : Option (BitVec ℓ)

/-- Persistent memory of SN in Masud et al. (2022) (`main.tex:266-268`). -/
@[ext]
structure Masud2022SN (ℓ : ℕ) where
  /-- Current temporary identity `β_{sn}`. -/
  tempId : BitVec ℓ
  /-- Shared random secret key `K_{sn}`. -/
  secretKey : BitVec ℓ
  /-- Registered PUF response `R_{sn} = P(C_{sn})`. -/
  response : BitVec ℓ
  /-- Shared session key `SK`, if any. -/
  sessionKey : Option (BitVec ℓ)
  /-- Cached previously observed nonces. -/
  seenNonces : Finset (BitVec ℓ)

/-- Gateway sensor-node record in Masud et al. (2022) (`main.tex:266-268`). -/
@[ext]
structure Masud2022GWSN (ℓ : ℕ) where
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
  /-- Shared session key `SK`, if any. -/
  sessionKey : Option (BitVec ℓ)

/-- Login request `M_1 = ⟨β_u, N_1⟩` in Masud et al. (2022). -/
@[ext]
structure Masud2022M1 (ℓ : ℕ) where
  /-- User temporary identity `β_u`. -/
  betaU : BitVec ℓ
  /-- Fresh nonce `N_1`. -/
  nonce1 : BitVec ℓ

/-- Gateway-to-UD authentication and key-distribution message in Masud et al. (2022), carrying
the gateway authenticity token `J = h(R_u ∥ K_u)` (`main.tex:262`), masked challenge and shared
session key, and unverified new temporary identity `β_u^{new}` (`main.tex:268`). -/
@[ext]
structure Masud2022UDMsg (ℓ : ℕ) where
  /-- Gateway nonce `N_2`. -/
  nonce2 : BitVec ℓ
  /-- Gateway authentication token `J = h(R_u ∥ K_u)` (`main.tex:262`). -/
  gwAuthJ : BitVec ℓ
  /-- Masked challenge `C_u^* = C_u ⊕ K_u`. -/
  cUStar : BitVec ℓ
  /-- Masked shared session key `SK_u^* = SK ⊕ h(C_u ∥ R_u)`. -/
  skStar : BitVec ℓ
  /-- New user temporary identity `β_u^{new} = h(β_u ∥ K_u)`. -/
  betaUNew : BitVec ℓ

/-- Gateway-to-SN authentication and key-distribution message in Masud et al. (2022), carrying
the gateway authenticity token `h(K_{sn} ∥ R_{sn})` (`main.tex:266`), masked challenge and
shared session key, and unverified new temporary identity `β_{sn}^{new}` (`main.tex:268`). -/
@[ext]
structure Masud2022SNMsg (ℓ : ℕ) where
  /-- Gateway nonce `N_4`. -/
  nonce4 : BitVec ℓ
  /-- Gateway authentication token `h(K_{sn} ∥ R_{sn})` (`main.tex:266`). -/
  gwAuthSN : BitVec ℓ
  /-- Masked challenge `C_{sn}^* = C_{sn} ⊕ K_{sn}`. -/
  cSNStar : BitVec ℓ
  /-- Masked shared session key `SK_{sn}^* = SK ⊕ h(C_{sn} ∥ R_{sn})`. -/
  skStar : BitVec ℓ
  /-- New sensor-node temporary identity `β_{sn}^{new} = h(β_{sn} ∥ K_{sn})`. -/
  betaSNNew : BitVec ℓ

/-- Registration helper initializing Masud et al. (2022) UD, GW-User, SN, GW-SN, and ledger
smart-contract commitments for an extracted `(S_1, S_2)` pair (`main.tex:256-266`). -/
@[expose]
def masud2022Register {ℓ : ℕ} {Helper : Type} (p : ProtocolPrimitives ℓ)
    (s1 : BitVec ℓ) (s2 : Helper) (token idU cU betaU kU idSN cSN betaSN kSN : BitVec ℓ)
    (addrU addrSN : BitVec ℓ) :
    Masud2022UD ℓ Helper × Masud2022GWUser ℓ × Masud2022SN ℓ × Masud2022GWSN ℓ ×
      Masud2022Ledger ℓ :=
  let rU := p.pufUD cU
  let rSN := p.pufSN cSN
  let g1 := masud2022PayloadG1 p s1 idU rU
  let g2 := masud2022PayloadG2 p idSN rSN
  let ud : Masud2022UD ℓ Helper := ⟨s2, p.hash2 s1 token, betaU, kU, none, ∅⟩
  let gwU : Masud2022GWUser ℓ := ⟨idU, s1, betaU, kU, cU, rU, none⟩
  let sn : Masud2022SN ℓ := ⟨betaSN, kSN, rSN, none, ∅⟩
  let gwSN : Masud2022GWSN ℓ := ⟨idSN, betaSN, kSN, cSN, rSN, none⟩
  let ledger : Masud2022Ledger ℓ := ⟨[], {(addrU, g1)}, {(addrSN, g2)}⟩
  (ud, gwU, sn, gwSN, ledger)

/-- After `masud2022Register`, the registered user smart contract `(addrU, G_1)` passes
blockchain verification. -/
theorem masud2022Register_verifyUserContract {ℓ : ℕ} {Helper : Type} (p : ProtocolPrimitives ℓ)
    (s1 : BitVec ℓ) (s2 : Helper) (token idU cU betaU kU idSN cSN betaSN kSN : BitVec ℓ)
    (addrU addrSN : BitVec ℓ) :
    let (_, gwU, _, _, ledger) :=
      masud2022Register p s1 s2 token idU cU betaU kU idSN cSN betaSN kSN addrU addrSN
    masud2022VerifyUserContract ledger addrU
      (masud2022PayloadG1 p gwU.bioKey gwU.realId gwU.response) = true := by
  simp [masud2022Register, masud2022VerifyUserContract]

/-- UD biometric login check in Masud et al. (2022) given replicated key `s1'` (`main.tex:258`). -/
@[expose]
def masud2022UdLogin {ℓ : ℕ} {Helper : Type} (p : ProtocolPrimitives ℓ)
    (ud : Masud2022UD ℓ Helper) (s1' token n1 : BitVec ℓ) : Option (Masud2022M1 ℓ) :=
  if p.hash2 s1' token = ud.bioDigest then
    some ⟨ud.tempId, n1⟩
  else
    none

/-- GW Step for UD in Masud et al. (2022): verifies `β_u`, unseen nonce `N_1`, and user smart
contract `G_1 = h(S_1 ∥ ID_u) ∥ h(R_u)` (`main.tex:262-264`), computes `J = h(R_u ∥ K_u)` and
`β_u^{new} = h(β_u ∥ K_u)`, and encrypts the shared session key `SK` (`main.tex:268`). -/
@[expose]
def masud2022GwAuthUD {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (ledger : Masud2022Ledger ℓ)
    (gwU : Masud2022GWUser ℓ) (seenGW : Finset (BitVec ℓ)) (m1 : Masud2022M1 ℓ)
    (addrU sk n2 : BitVec ℓ) :
    Option (Masud2022UDMsg ℓ × Masud2022GWUser ℓ × Finset (BitVec ℓ)) :=
  let g1 := masud2022PayloadG1 p gwU.bioKey gwU.realId gwU.response
  if m1.betaU = gwU.tempId ∧ isFreshNonce seenGW m1.nonce1 = true ∧
      masud2022VerifyUserContract ledger addrU g1 = true then
    let j := p.hash2 gwU.response gwU.secretKey
    let cUStar := gwU.challenge ^^^ gwU.secretKey
    let skStar := sk ^^^ p.hash2 gwU.challenge gwU.response
    let betaUNew := p.hash2 gwU.tempId gwU.secretKey
    let gwU' := { gwU with tempId := betaUNew, sessionKey := some sk }
    some (⟨n2, j, cUStar, skStar, betaUNew⟩, gwU', insert m1.nonce1 seenGW)
  else
    none

/-- UD receives `Masud2022UDMsg`: checks nonce freshness, derives `C_u = C_u^* ⊕ K_u` and
`R_u = P(C_u)`, verifies gateway authenticity `J = h(R_u ∥ K_u)` (`main.tex:262`), decrypts
shared session key `SK`, and stores `msg.betaUNew` **without verification**
(`main.tex:268,280`). -/
@[expose]
def masud2022UdFinish {ℓ : ℕ} {Helper : Type} (p : ProtocolPrimitives ℓ)
    (ud : Masud2022UD ℓ Helper) (msg : Masud2022UDMsg ℓ) :
    Option (Masud2022UD ℓ Helper) :=
  let cU := msg.cUStar ^^^ ud.secretKey
  let rU := p.pufUD cU
  if isFreshNonce ud.seenNonces msg.nonce2 = true ∧
      msg.gwAuthJ = p.hash2 rU ud.secretKey then
    let sk := msg.skStar ^^^ p.hash2 cU rU
    some
      { ud with
        tempId := msg.betaUNew
        sessionKey := some sk
        seenNonces := insert msg.nonce2 ud.seenNonces }
  else
    none

/-- GW Step for SN in Masud et al. (2022): verifies `β_{sn}` lookup and sensor smart contract
`G_2 = h(ID_{sn} ∥ R_{sn})` (`main.tex:266`), computes gateway token `h(K_{sn} ∥ R_{sn})` and
`β_{sn}^{new} = h(β_{sn} ∥ K_{sn})`, and distributes the **same** shared session key `SK`
(`main.tex:268`). -/
@[expose]
def masud2022GwAuthSN {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (ledger : Masud2022Ledger ℓ)
    (gwSN : Masud2022GWSN ℓ) (reqBetaSN addrSN sk n4 : BitVec ℓ) :
    Option (Masud2022SNMsg ℓ × Masud2022GWSN ℓ) :=
  let g2 := masud2022PayloadG2 p gwSN.realId gwSN.response
  if reqBetaSN = gwSN.tempId ∧ masud2022VerifySNContract ledger addrSN g2 = true then
    let authSN := p.hash2 gwSN.secretKey gwSN.response
    let cSNStar := gwSN.challenge ^^^ gwSN.secretKey
    let skStar := sk ^^^ p.hash2 gwSN.challenge gwSN.response
    let betaSNNew := p.hash2 gwSN.tempId gwSN.secretKey
    let gwSN' := { gwSN with tempId := betaSNNew, sessionKey := some sk }
    some (⟨n4, authSN, cSNStar, skStar, betaSNNew⟩, gwSN')
  else
    none

/-- SN receives `Masud2022SNMsg`: checks nonce freshness, derives `C_{sn}` and `R_{sn}`, verifies
gateway token `h(K_{sn} ∥ R_{sn})` (`main.tex:266`), decrypts the shared session key `SK`, and
stores `msg.betaSNNew` **without verification** (`main.tex:268,280`). -/
@[expose]
def masud2022SnFinish {ℓ : ℕ} (p : ProtocolPrimitives ℓ) (sn : Masud2022SN ℓ)
    (msg : Masud2022SNMsg ℓ) : Option (Masud2022SN ℓ) :=
  let cSN := msg.cSNStar ^^^ sn.secretKey
  let rSN := p.pufSN cSN
  if isFreshNonce sn.seenNonces msg.nonce4 = true ∧
      msg.gwAuthSN = p.hash2 sn.secretKey rSN then
    let sk := msg.skStar ^^^ p.hash2 cSN rSN
    some
      { sn with
        tempId := msg.betaSNNew
        sessionKey := some sk
        seenNonces := insert msg.nonce4 sn.seenNonces }
  else
    none

/-- Section 4 honest completeness (`main.tex:258-270`): under a zero-error fuzzy extractor
`fe.Correct dis t` and noisy biometric `dis bio bio' ≤ t`, every `(S_1, S_2) ← Gen(bio)` and
`S_1' ← Rep(bio', S_2)` completes authentication over the blockchain ledger and establishes the
**exact same** shared session key `SK` at both UD and SN. -/
theorem masud2022_honest_shared_session_key {Bio Helper : Type} {ℓ : ℕ}
    (p : ProtocolPrimitives ℓ) (fe : FuzzyExtractor Bio (BitVec ℓ) Helper)
    (dis : Bio → Bio → ℕ) (t : ℕ) (hfe : fe.Correct dis t)
    (bio bio' : Bio) (hdis : dis bio bio' ≤ t)
    (token idU cU betaU kU idSN cSN betaSN kSN addrU addrSN sk n1 n2 n4 : BitVec ℓ)
    (seenGW : Finset (BitVec ℓ)) (hn1 : n1 ∉ seenGW)
    {s1 : BitVec ℓ} {s2 : Helper} (hgen : (s1, s2) ∈ (ProbComp.eval (fe.gen bio)).support)
    {s1' : BitVec ℓ} (hrep : s1' ∈ (ProbComp.eval (fe.rep bio' s2)).support) :
    let (ud, gwU, sn, gwSN, ledger) :=
      masud2022Register p s1 s2 token idU cU betaU kU idSN cSN betaSN kSN addrU addrSN
    ∃ m1 udMsg gwU' seenGW' ud' snMsg gwSN' sn',
      masud2022UdLogin p ud s1' token n1 = some m1 ∧
      masud2022GwAuthUD p ledger gwU seenGW m1 addrU sk n2 = some (udMsg, gwU', seenGW') ∧
      masud2022UdFinish p ud udMsg = some ud' ∧
      masud2022GwAuthSN p ledger gwSN betaSN addrSN sk n4 = some (snMsg, gwSN') ∧
      masud2022SnFinish p sn snMsg = some sn' ∧
      ud'.sessionKey = some sk ∧
      sn'.sessionKey = some sk ∧
      ud'.sessionKey = sn'.sessionKey ∧
      ud'.tempId = gwU'.tempId ∧
      sn'.tempId = gwSN'.tempId := by
  have hs1 : s1' = s1 := hfe bio bio' hdis s1 s2 hgen s1' hrep
  simp [masud2022Register, masud2022UdLogin, masud2022GwAuthUD, masud2022VerifyUserContract,
    masud2022UdFinish, masud2022GwAuthSN, masud2022VerifySNContract, masud2022SnFinish, hs1, hn1]

/-! ### Section 5.1: Updated Temporary Identities Not Being Verified (`main.tex:279-280`) -/

/-- Active adversary modifying `β_u^{new}` in Masud et al. (2022)'s GW→UD message. -/
@[expose]
def modifyMasud2022UDTempId {ℓ : ℕ} (msg : Masud2022UDMsg ℓ) (betaUNew' : BitVec ℓ) :
    Masud2022UDMsg ℓ :=
  { msg with betaUNew := betaUNew' }

/-- Active adversary modifying `β_{sn}^{new}` in Masud et al. (2022)'s GW→SN message. -/
@[expose]
def modifyMasud2022SNTempId {ℓ : ℕ} (msg : Masud2022SNMsg ℓ) (betaSNNew' : BitVec ℓ) :
    Masud2022SNMsg ℓ :=
  { msg with betaSNNew := betaSNNew' }

/-- Section 5.1, UD modification attack (`main.tex:279-280`): modifying `β_u^{new}` to any
`β_u^{new'} ≠ h(β_u ∥ K_u)` passes `masud2022UdFinish` undetected, overwrites UD's stored
temporary identity, and causes the subsequent session's GW lookup to fail. -/
theorem masud2022_ud_tempId_modification_attack {ℓ : ℕ} {Helper : Type}
    (p : ProtocolPrimitives ℓ) (s1 : BitVec ℓ) (s2 : Helper)
    (token idU cU betaU kU idSN cSN betaSN kSN addrU addrSN sk n1 n2 : BitVec ℓ)
    (betaUNew' n1Next skNext n2Next : BitVec ℓ) (seenGW : Finset (BitVec ℓ))
    (hn1 : n1 ∉ seenGW) (hmod : betaUNew' ≠ p.hash2 betaU kU) :
    let (ud, gwU, _, _, ledger) :=
      masud2022Register p s1 s2 token idU cU betaU kU idSN cSN betaSN kSN addrU addrSN
    ∃ m1 udMsg gwU' seenGW' ud' m1Next,
      masud2022UdLogin p ud s1 token n1 = some m1 ∧
      masud2022GwAuthUD p ledger gwU seenGW m1 addrU sk n2 = some (udMsg, gwU', seenGW') ∧
      masud2022UdFinish p ud (modifyMasud2022UDTempId udMsg betaUNew') = some ud' ∧
      ud'.tempId = betaUNew' ∧
      ud'.tempId ≠ gwU'.tempId ∧
      masud2022UdLogin p ud' s1 token n1Next = some m1Next ∧
      masud2022GwAuthUD p ledger gwU' seenGW' m1Next addrU skNext n2Next = none := by
  simp [masud2022Register, masud2022UdLogin, masud2022GwAuthUD, masud2022VerifyUserContract,
    masud2022UdFinish, modifyMasud2022UDTempId, hn1, hmod]

/-- Section 5.1, SN modification attack (`main.tex:279-280`): modifying `β_{sn}^{new}` to any
`β_{sn}^{new'} ≠ h(β_{sn} ∥ K_{sn})` passes `masud2022SnFinish` undetected, overwrites SN's
stored temporary identity, and causes future sessions referencing `sn'.tempId` to fail at GW. -/
theorem masud2022_sn_tempId_modification_attack {ℓ : ℕ} {Helper : Type}
    (p : ProtocolPrimitives ℓ) (s1 : BitVec ℓ) (s2 : Helper)
    (token idU cU betaU kU idSN cSN betaSN kSN addrU addrSN sk n4 : BitVec ℓ)
    (betaSNNew' skNext n4Next : BitVec ℓ) (hmod : betaSNNew' ≠ p.hash2 betaSN kSN) :
    let (_, _, sn, gwSN, ledger) :=
      masud2022Register p s1 s2 token idU cU betaU kU idSN cSN betaSN kSN addrU addrSN
    ∃ snMsg gwSN' sn',
      masud2022GwAuthSN p ledger gwSN betaSN addrSN sk n4 = some (snMsg, gwSN') ∧
      masud2022SnFinish p sn (modifyMasud2022SNTempId snMsg betaSNNew') = some sn' ∧
      sn'.tempId = betaSNNew' ∧
      sn'.tempId ≠ gwSN'.tempId ∧
      masud2022GwAuthSN p ledger gwSN' sn'.tempId addrSN skNext n4Next = none := by
  simp [masud2022Register, masud2022GwAuthSN, masud2022VerifySNContract, masud2022SnFinish,
    modifyMasud2022SNTempId, hmod]

/-! ### Section 5.2: Nonce Validation Problem Resulting in Replay Attack (`main.tex:282-283`) -/

/-- Replay adversary replacing the unbound nonce in Masud et al. (2022) `M_1`. -/
@[expose]
def replayMasud2022M1 {ℓ : ℕ} (m1 : Masud2022M1 ℓ) (n1' : BitVec ℓ) : Masud2022M1 ℓ :=
  { m1 with nonce1 := n1' }

/-- Replay adversary replacing the unbound nonce in Masud et al. (2022) `Masud2022UDMsg`. -/
@[expose]
def replayMasud2022UDMsg {ℓ : ℕ} (msg : Masud2022UDMsg ℓ) (n2' : BitVec ℓ) :
    Masud2022UDMsg ℓ :=
  { msg with nonce2 := n2' }

/-- Replay adversary replacing the unbound nonce in Masud et al. (2022) `Masud2022SNMsg`. -/
@[expose]
def replayMasud2022SNMsg {ℓ : ℕ} (msg : Masud2022SNMsg ℓ) (n4' : BitVec ℓ) :
    Masud2022SNMsg ℓ :=
  { msg with nonce4 := n4' }

/-- Section 5.2 (`main.tex:282-283`): replaying a captured Masud et al. (2022) `M_1` with any
unseen nonce `n1' ∉ seenGW` is accepted by GW. -/
theorem masud2022_replay_m1_succeeds {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ledger : Masud2022Ledger ℓ) (gwU : Masud2022GWUser ℓ) (seenGW : Finset (BitVec ℓ))
    (m1 : Masud2022M1 ℓ) (addrU sk n2 n1' : BitVec ℓ)
    (hbeta : m1.betaU = gwU.tempId)
    (hcontract :
      masud2022VerifyUserContract ledger addrU
        (masud2022PayloadG1 p gwU.bioKey gwU.realId gwU.response) = true)
    (hfresh : n1' ∉ seenGW) :
    (masud2022GwAuthUD p ledger gwU seenGW (replayMasud2022M1 m1 n1') addrU sk n2).isSome =
      true := by
  show (masud2022GwAuthUD p ledger gwU seenGW (replayMasud2022M1 m1 n1') addrU sk n2).isSome = true
  simp [masud2022GwAuthUD, replayMasud2022M1, hbeta, hcontract, hfresh]

/-- Section 5.2 (`main.tex:282-283`): because `N_2` is not bound into `J = h(R_u ∥ K_u)`,
replaying a captured `Masud2022UDMsg` with any unseen nonce `n2' ∉ ud.seenNonces` passes UD's
verification. -/
theorem masud2022_replay_ud_msg_succeeds {ℓ : ℕ} {Helper : Type} (p : ProtocolPrimitives ℓ)
    (ud : Masud2022UD ℓ Helper) (msg : Masud2022UDMsg ℓ) (n2' : BitVec ℓ)
    (hj : msg.gwAuthJ = p.hash2 (p.pufUD (msg.cUStar ^^^ ud.secretKey)) ud.secretKey)
    (hfresh : n2' ∉ ud.seenNonces) :
    (masud2022UdFinish p ud (replayMasud2022UDMsg msg n2')).isSome = true := by
  show (masud2022UdFinish p ud (replayMasud2022UDMsg msg n2')).isSome = true
  simp [masud2022UdFinish, replayMasud2022UDMsg, hj, hfresh]

/-- Section 5.2 (`main.tex:282-283`): because `N_4` is not bound into `h(K_{sn} ∥ R_{sn})`,
replaying a captured `Masud2022SNMsg` with any unseen nonce `n4' ∉ sn.seenNonces` passes SN's
verification. -/
theorem masud2022_replay_sn_msg_succeeds {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (sn : Masud2022SN ℓ) (msg : Masud2022SNMsg ℓ) (n4' : BitVec ℓ)
    (hauth : msg.gwAuthSN = p.hash2 sn.secretKey (p.pufSN (msg.cSNStar ^^^ sn.secretKey)))
    (hfresh : n4' ∉ sn.seenNonces) :
    (masud2022SnFinish p sn (replayMasud2022SNMsg msg n4')).isSome = true := by
  show (masud2022SnFinish p sn (replayMasud2022SNMsg msg n4')).isSome = true
  simp [masud2022SnFinish, replayMasud2022SNMsg, hauth, hfresh]

/-- Probabilistic replay game for Section 5.2 (`main.tex:282-283`): replaying a captured
Masud et al. (2022) `M_1` with a uniformly sampled `ℓ`-bit nonce `n1'`. -/
noncomputable def masud2022RandomReplayM1Game {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ledger : Masud2022Ledger ℓ) (gwU : Masud2022GWUser ℓ) (seenGW : Finset (BitVec ℓ))
    (m1 : Masud2022M1 ℓ) (addrU sk n2 : BitVec ℓ) : Game :=
  (uniformOfFintype (BitVec ℓ)).map fun n1' ↦
    (masud2022GwAuthUD p ledger gwU seenGW (replayMasud2022M1 m1 n1') addrU sk n2).isSome

/-- Section 5.2 quantitative replay probability (`main.tex:282-283`): uniform random nonce
substitution succeeds against GW with exact probability `1 - seenGW.card / 2 ^ ℓ`. -/
theorem masud2022_replay_m1_random_prob {ℓ : ℕ} (p : ProtocolPrimitives ℓ)
    (ledger : Masud2022Ledger ℓ) (gwU : Masud2022GWUser ℓ) (seenGW : Finset (BitVec ℓ))
    (m1 : Masud2022M1 ℓ) (addrU sk n2 : BitVec ℓ)
    (hbeta : m1.betaU = gwU.tempId)
    (hcontract :
      masud2022VerifyUserContract ledger addrU
        (masud2022PayloadG1 p gwU.bioKey gwU.realId gwU.response) = true) :
    (Game.succProbability
      (masud2022RandomReplayM1Game p ledger gwU seenGW m1 addrU sk n2) : ℝ) =
      1 - (seenGW.card : ℝ) / (2 ^ ℓ : ℝ) := by
  have hgame :
      masud2022RandomReplayM1Game p ledger gwU seenGW m1 addrU sk n2 =
        randomNonceFreshGame ℓ seenGW := by
    unfold masud2022RandomReplayM1Game
    refine randomNonceFreshGame_eq_of_map seenGW fun n1' ↦ ?_
    by_cases hn : n1' ∈ seenGW <;>
      simp [masud2022GwAuthUD, replayMasud2022M1, hbeta, hcontract, hn]
  rw [hgame, succProbability_randomNonceFreshGame_eq_one_sub]

end Papers.arxiv_2312_15250
