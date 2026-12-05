module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Salleras, "Citadel: Self-Sovereign
   Identities on Dusk Network", arXiv:2301.09378, https://arxiv.org/abs/2301.09378. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09378.Phoenix

/-!
# Section 4.3.1: The Citadel Self-Sovereign Identity Protocol (`arXiv:2301.09378`)

This module formalizes Protocol 1 (, `main.tex:533-579`), the license
ownership arithmetic circuit (Figure 3, , `main.tex:588-608,
619-633`), and the operational guarantees (end-to-end completeness, wallet recovery from static
keys, and proof delegation) of Xavier Salleras, *Citadel: Self-Sovereign Identities on Dusk
Network* (`arXiv:2301.09378`).

## Main definitions

* `SingleSchnorrSig`, `DoubleSchnorrSig`, `signSingleDet`, `signDoubleDet`: deterministic
  nonce-parameterized single-key and double-key Schnorr signatures matching Section 2.4.
* `SessionCookie`, `LicenseRequestPayload`, `LicensePayload`, `ServiceRequest`,
  `OnChainLicenseTx`, `LicenseCircuitPublic`, `LicenseCircuitInput`: data types for all messages
  and public/private circuit wires of Protocol 1.
* `LicenseCircuitValid`: the license ownership, Merkle validity, commitment consistency, and
  nullifier derivation constraints verified by Dusk validators in Step 5 (`main.tex:563-564,
  598-606, 619-633`).
* `sendNoteLicenseReq`, `getNoteLicenseReq`, `sendNoteLicense`, `getNoteLicense`,
  `callNullifyLicense`, `validateNullifyLicense`, `getNoteSessionCookie`, `reqService`,
  `grantService`: all 8 steps of Protocol 1 (, `main.tex:542-578`).

## Main results

* `citadel_step1_step2_decrypt`, `citadel_step3_step4_decrypt`, `citadel_step5_circuit_valid`,
  `citadel_step5_step6_cookie`: per-step correctness of Protocol 1.
* `citadel_protocol_complete`: end-to-end completeness of Steps 1–8 of Protocol 1.
* `citadel_wallet_recovery`: a fresh wallet holding only the static secret key `(a, b)` scans
  and recovers any on-chain license NFT without stored per-license state (`main.tex:608`).
* `citadel_proof_delegation`: a third-party proof helper given `sigTx` and `npk'_user` (without
  `nsk_user`) assembles a valid `LicenseCircuitInput` (`main.tex:608`).
-/

public section

namespace Papers.arxiv_2301_09378

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol

/-! ### Schnorr signature records and deterministic signing helpers -/

/-- A single-key Schnorr signature `(R, u)` (`main.tex:283`). -/
@[ext] structure SingleSchnorrSig (t : ℕ) (G : Type*) where
  /-- Commitment point `R = r • G`. -/
  R : G
  /-- Response scalar `u = r - c * sk`. -/
  u : ZMod t

/-- A double-key Schnorr signature `(R, R', u)` (`main.tex:299`). -/
@[ext] structure DoubleSchnorrSig (t : ℕ) (G : Type*) where
  /-- First commitment point `R = r • G`. -/
  R : G
  /-- Second commitment point `R' = r • G'`. -/
  R' : G
  /-- Response scalar `u = r - c * sk`. -/
  u : ZMod t

/-- Nonce-explicit single-key Schnorr signing `sign_single_key` (`main.tex:281-283`). -/
@[expose] def signSingleDet {t : ℕ} {G M Chal : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (ι : Chal ↪ ZMod t) (H_sig : M → G → Chal)
    (sk : ZMod t) (msg : M) (r : ZMod t) : SingleSchnorrSig t G :=
  let R := r • g
  let c := H_sig msg R
  ⟨R, r - ι c * sk⟩

/-- Nonce-explicit double-key Schnorr signing `sign_double_key` (`main.tex:297-299`). -/
@[expose] def signDoubleDet {t : ℕ} {G M Chal : Type*} [AddCommGroup G] [Module (ZMod t) G]
    (g g' : G) (ι : Chal ↪ ZMod t) (H_sig : M → (G × G) → Chal)
    (sk : ZMod t) (msg : M) (r : ZMod t) : DoubleSchnorrSig t G :=
  let R := r • g
  let R' := r • g'
  let c := H_sig msg (R, R')
  ⟨R, R', r - ι c * sk⟩

/-- Single-key Schnorr deterministic signing satisfies `singleSchnorrSigma.Accepts`. -/
theorem signSingleDet_accepts {t : ℕ} [NeZero t] {G M Chal : Type} [AddCommGroup G]
    [Module (ZMod t) G] [DecidableEq G] (g : G) (ι : Chal ↪ ZMod t) (H_sig : M → G → Chal)
    (sk : ZMod t) (msg : M) (r : ZMod t) :
    let sig := signSingleDet g ι H_sig sk msg r
    (singleSchnorrSigma ι g).Accepts (sk • g) sig.R (H_sig msg sig.R) sig.u := by
  rw [singleSchnorr_accepts_iff]
  simp only [signSingleDet, sub_smul, mul_smul, sub_add_cancel]

/-- Double-key Schnorr deterministic signing satisfies `doubleSchnorrSigma.Accepts`. -/
theorem signDoubleDet_accepts {t : ℕ} [NeZero t] {G M Chal : Type} [AddCommGroup G]
    [Module (ZMod t) G] [DecidableEq G] (g g' : G) (ι : Chal ↪ ZMod t)
    (H_sig : M → (G × G) → Chal) (sk : ZMod t) (msg : M) (r : ZMod t) :
    let sig := signDoubleDet g g' ι H_sig sk msg r
    (doubleSchnorrSigma ι g g').Accepts (sk • g, sk • g') (sig.R, sig.R')
      (H_sig msg (sig.R, sig.R')) sig.u := by
  rw [doubleSchnorr_accepts_iff]
  simp only [signDoubleDet, sub_smul, mul_smul, sub_add_cancel, and_self]

/-! ### Protocol 1 data structures (`main.tex:533-579`) -/

/-- Session cookie `sc = (s_0, s_1, s_2) ∈ F_t³` chosen by the user in Step 5 (`main.tex:561`). -/
@[ext] structure SessionCookie (t : ℕ) where
  /-- Blinding scalar `s_0` for `com_0^{hash} = H_P(pk_SP, s_0)`. -/
  s0 : ZMod t
  /-- Blinding scalar `s_1` for `com_1 = Com_ck(attr; s_1)`. -/
  s1 : ZMod t
  /-- Blinding scalar `s_2` for `com_2 = Com_ck(c; s_2)`. -/
  s2 : ZMod t

/-- License request NFT payload `(npk_user, R_user, k_user)` sent in Step 1 (`main.tex:546`). -/
@[ext] structure LicenseRequestPayload (G SymKey : Type*) where
  /-- User's one-time note public key `npk_user`. -/
  npkUser : G
  /-- User's ephemeral Diffie–Hellman point `R_user`. -/
  RUser : G
  /-- Symmetric key `k_user = H_P(npk_user, nsk_user)` used by SP to encrypt the license. -/
  kUser : SymKey

/-- License NFT payload `(sig_lic, attr)` sent by SP in Step 3 (`main.tex:554`). -/
@[ext] structure LicensePayload (t : ℕ) (G : Type*) where
  /-- SP's single-key Schnorr signature on `(npk_user, attr)`. -/
  sigLic : SingleSchnorrSig t G
  /-- Scalar attribute encoding the license rights. -/
  attr : ZMod t

/-- Off-chain service request `(tx_hash, pk_SP, attr, c, sc)` sent in Step 7 (`main.tex:569`). -/
@[ext] structure ServiceRequest (t : ℕ) (G TxHash : Type*) where
  /-- Transaction hash identifying the on-chain license nullification transaction. -/
  txHash : TxHash
  /-- Service Provider's signing public key `pk_SP`. -/
  pkSP : G
  /-- Revealed license attribute `attr`. -/
  attr : ZMod t
  /-- Challenge value `c` (e.g. `0` for single-use or event date for conditional reuse). -/
  challenge : ZMod t
  /-- Session cookie `sc = (s_0, s_1, s_2)` opening the on-chain commitments. -/
  cookie : SessionCookie t

/-- Public on-chain outputs of a Citadel license nullification transaction (`main.tex:564, 575`). -/
@[ext] structure OnChainLicenseTx (G HashOut TxHash : Type*) where
  /-- Hash of the transaction. -/
  txHash : TxHash
  /-- Hash commitment `com_0^{hash} = H_P(pk_SP, s_0)` hiding the SP. -/
  com0Hash : HashOut
  /-- Pedersen commitment `com_1 = Com_ck(attr; s_1)` hiding the license attribute. -/
  com1 : G
  /-- Pedersen commitment `com_2 = Com_ck(c; s_2)` hiding the challenge. -/
  com2 : G
  /-- Deterministic license nullifier `nullifier_lic = H_P(npk'_user, c)`. -/
  licenseNullifier : HashOut

/-- Public statement of the Citadel license ownership circuit (Figure 3,
`main.tex:594, 619-633`). -/
@[ext] structure LicenseCircuitPublic (G HashOut TxHash : Type*) where
  /-- Merkle root of Dusk's note tree `N`. -/
  noteTreeRoot : HashOut
  /-- Public transaction commitments and license nullifier. -/
  tx : OnChainLicenseTx G HashOut TxHash

/-- Private witness of the Citadel license ownership circuit (`main.tex:598-606, 619-633`). -/
@[ext] structure LicenseCircuitInput (t k h : ℕ) (G HashOut CLic : Type*) where
  /-- Service Provider signing public key `pk_SP`. -/
  pkSP : G
  /-- License attribute `attr`. -/
  attr : ZMod t
  /-- Public/committed challenge `c`. -/
  challenge : ZMod t
  /-- Session cookie `(s_0, s_1, s_2)`. -/
  cookie : SessionCookie t
  /-- User's one-time license note public key `npk_user`. -/
  npkUser : G
  /-- User's nullification public key `npk'_user = nsk_user • G'`. -/
  npkPrimeUser : G
  /-- SP's single-key Schnorr signature `sig_lic` on `(npk_user, attr)`. -/
  sigLic : SingleSchnorrSig t G
  /-- User's double-key Schnorr signature `sig_tx` on `tx_hash`. -/
  sigTx : DoubleSchnorrSig t G
  /-- The on-chain license NFT note. -/
  licenseNote : NFTNote t G (LicensePayload t G) CLic
  /-- Merkle membership proof for `H_licNote(licenseNote)` in Dusk's note tree. -/
  merkleProof : KaryMerkleProof k h HashOut

/-- **Citadel License Ownership Circuit Relation** (Figure 3, `main.tex:575, 598-606, 619-633`):
captures all constraints enforced by the ZKP appended in Step 5 (`call_nullify_license`):
1. `sig_lic` verifies `(npk_user, attr)` under `pk_SP` (single-key Schnorr),
2. `sig_tx` verifies `tx_hash` under `(npk_user, npk'_user)` (double-key Schnorr),
3. `licenseNote` is an NFT note assigned to `npk_user`,
4. `licenseNote` is included in Dusk's note Merkle tree with root `noteTreeRoot`,
5. `com_0^{hash} = H_sp(pk_SP, s_0)`,
6. `com_1 = Com_ck(attr; s_1)`,
7. `com_2 = Com_ck(c; s_2)`,
8. `nullifier_lic = H_null(npk'_user, c)`. -/
@[expose] def LicenseCircuitValid {t k h : ℕ} [NeZero t]
    {G HashOut CLic TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    (hk : 0 < k) (g g' : G) (ι : Chal ↪ ZMod t)
    (H_tree : (Fin k → HashOut) → HashOut)
    (H_licNote : NFTNote t G (LicensePayload t G) CLic → HashOut)
    (H_sp : G → ZMod t → HashOut)
    (H_null : G → ZMod t → HashOut)
    (H_licSig : (G × ZMod t) → G → Chal)
    (H_txSig : TxHash → (G × G) → Chal)
    (pub : LicenseCircuitPublic G HashOut TxHash)
    (wit : LicenseCircuitInput t k h G HashOut CLic) : Prop :=
  (singleSchnorrSigma ι g).Accepts wit.pkSP wit.sigLic.R
      (H_licSig (wit.npkUser, wit.attr) wit.sigLic.R) wit.sigLic.u ∧
  (doubleSchnorrSigma ι g g').Accepts (wit.npkUser, wit.npkPrimeUser)
      (wit.sigTx.R, wit.sigTx.R')
      (H_txSig pub.tx.txHash (wit.sigTx.R, wit.sigTx.R')) wit.sigTx.u ∧
  wit.licenseNote.npk = wit.npkUser ∧
  wit.licenseNote.noteType.isNFT = true ∧
  karyMerkleVerify hk H_tree pub.noteTreeRoot (H_licNote wit.licenseNote) wit.merkleProof = true ∧
  pub.tx.com0Hash = H_sp wit.pkSP wit.cookie.s0 ∧
  pub.tx.com1 = pedersenCom g g' wit.attr wit.cookie.s1 ∧
  pub.tx.com2 = pedersenCom g g' wit.challenge wit.cookie.s2 ∧
  pub.tx.licenseNullifier = H_null wit.npkPrimeUser wit.challenge

/-! ### Protocol 1: All 8 steps of Citadel (, `main.tex:542-578`) -/

/-- **Step 1 (`send_note_license_req`, `main.tex:543-548`)**: the user derives a fresh one-time
note keypair `(npk_user, R_user)` and `nsk_user`, computes `k_user = H_key(npk_user, nsk_user)`,
derives `(npk_SP, R_SP, k_DH)` from `pk_SP`, and mints an obfuscated request NFT note to SP. -/
@[expose] def sendNoteLicenseReq {t : ℕ} {G SymKey CReq : Type*}
    [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (H_B : G → ZMod t) (H_key : G → ZMod t → SymKey)
    (symReq : NonceSymEnc G (LicenseRequestPayload G SymKey) (ZMod t) CReq)
    (skUser : StaticSecretKey t) (pkSP : StaticPublicKey G)
    (rUser rSP nonceReq : ZMod t) :
    NFTNote t G (LicenseRequestPayload G SymKey) CReq × NotePublicKey G × ZMod t × SymKey :=
  let pkUser := deriveStaticPublicKey g skUser
  let notePKUser := deriveNotePublicKey g H_B pkUser rUser
  let nskUser := deriveNoteSecretKey H_B skUser notePKUser.R
  let kUser := H_key notePKUser.npk nskUser
  let notePKSP := deriveNotePublicKey g H_B pkSP rSP
  let kDHSP := deriveDHKey rSP pkSP.A
  let payload : LicenseRequestPayload G SymKey := ⟨notePKUser.npk, notePKUser.R, kUser⟩
  let reqNote := mintNFT symReq true notePKSP.npk notePKSP.R payload kDHSP nonceReq
  (reqNote, notePKUser, nskUser, kUser)

/-- **Step 2 (`get_note_license_req`, `main.tex:550-552`)**: SP recovers `k̃_DH = a_SP • R_SP`,
decrypts the license request NFT note, chooses attribute `attr`, and computes the single-key
Schnorr license signature `sig_lic = sign_single_key(sk_SP_sign, (npk_user, attr))`. -/
@[expose] def getNoteLicenseReq {t : ℕ} {G SymKey CReq Chal : Type*}
    [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (ι : Chal ↪ ZMod t) (H_licSig : (G × ZMod t) → G → Chal)
    (symReq : NonceSymEnc G (LicenseRequestPayload G SymKey) (ZMod t) CReq)
    (viewKeySP skSPSign : ZMod t) (attr rSig : ZMod t)
    (reqNote : NFTNote t G (LicenseRequestPayload G SymKey) CReq) :
    Option (LicenseRequestPayload G SymKey × LicensePayload t G) :=
  let kDH := recoverDHKey viewKeySP reqNote.R
  match openNFTNote symReq kDH reqNote with
  | none => none
  | some req =>
    let sigLic := signSingleDet g ι H_licSig skSPSign (req.npkUser, attr) rSig
    some (req, ⟨sigLic, attr⟩)

/-- **Step 3 (`send_note_license`, `main.tex:554`)**: SP mints an obfuscated license NFT note
containing `(sig_lic, attr)` addressed to `(npk_user, R_user)` and encrypted with `k_user`. -/
@[expose] def sendNoteLicense {t : ℕ} {G SymKey CLic : Type*}
    (symLic : NonceSymEnc SymKey (LicensePayload t G) (ZMod t) CLic)
    (req : LicenseRequestPayload G SymKey) (licPayload : LicensePayload t G)
    (nonceLic : ZMod t) : NFTNote t G (LicensePayload t G) CLic :=
  mintNFT symLic true req.npkUser req.RUser licPayload req.kUser nonceLic

/-- **Step 4 (`get_note_license`, `main.tex:556`)**: user decrypts the received license NFT
note using `k_user`. -/
@[expose] def getNoteLicense {t : ℕ} {G SymKey CLic : Type*}
    (symLic : NonceSymEnc SymKey (LicensePayload t G) (ZMod t) CLic)
    (kUser : SymKey) (licNote : NFTNote t G (LicensePayload t G) CLic) :
    Option (LicensePayload t G) :=
  openNFTNote symLic kUser licNote

/-- **Step 5a (`call_nullify_license` — user side, `main.tex:558-563`)**: given a session cookie
`sc = (s_0, s_1, s_2)`, the user mints a session-cookie NFT note to SP, computes the public
commitments `(com_0^{hash}, com_1, com_2)` and `nullifier_lic`, signs `txHash` with double-key
Schnorr using `nsk_user`, and returns the session-cookie note, public statement, and circuit
witness. -/
@[expose] def callNullifyLicense {t k h : ℕ} {G HashOut CLic CCookie TxHash Chal : Type*}
    [AddCommGroup G] [Module (ZMod t) G]
    (g g' : G) (H_B : G → ZMod t) (ι : Chal ↪ ZMod t)
    (H_sp : G → ZMod t → HashOut)
    (H_null : G → ZMod t → HashOut)
    (H_txSig : TxHash → (G × G) → Chal)
    (symCookie : NonceSymEnc G (SessionCookie t) (ZMod t) CCookie)
    (pkSP : StaticPublicKey G) (pkSPSign : G)
    (npkUser : G) (nskUser : ZMod t)
    (licNote : NFTNote t G (LicensePayload t G) CLic) (licPayload : LicensePayload t G)
    (noteTreeRoot : HashOut) (merkleProof : KaryMerkleProof k h HashOut)
    (txHash : TxHash) (challenge : ZMod t) (cookie : SessionCookie t)
    (rCookie nonceCookie rTxSig : ZMod t) :
    NFTNote t G (SessionCookie t) CCookie ×
      LicenseCircuitPublic G HashOut TxHash ×
      LicenseCircuitInput t k h G HashOut CLic :=
  let notePKSP := deriveNotePublicKey g H_B pkSP rCookie
  let kDHCookie := deriveDHKey rCookie pkSP.A
  let cookieNote := mintNFT symCookie true notePKSP.npk notePKSP.R cookie kDHCookie nonceCookie
  let npkPrimeUser := deriveNullifierKey g' nskUser
  let sigTx := signDoubleDet g g' ι H_txSig nskUser txHash rTxSig
  let onChainTx : OnChainLicenseTx G HashOut TxHash :=
    { txHash := txHash
      com0Hash := H_sp pkSPSign cookie.s0
      com1 := pedersenCom g g' licPayload.attr cookie.s1
      com2 := pedersenCom g g' challenge cookie.s2
      licenseNullifier := H_null npkPrimeUser challenge }
  let pub : LicenseCircuitPublic G HashOut TxHash := ⟨noteTreeRoot, onChainTx⟩
  let wit : LicenseCircuitInput t k h G HashOut CLic :=
    { pkSP := pkSPSign
      attr := licPayload.attr
      challenge := challenge
      cookie := cookie
      npkUser := npkUser
      npkPrimeUser := npkPrimeUser
      sigLic := licPayload.sigLic
      sigTx := sigTx
      licenseNote := licNote
      merkleProof := merkleProof }
  (cookieNote, pub, wit)

/-- **Step 5b (Validator nullifier-set transition, `main.tex:564, 631`)**: checks `is_seen`
against `previousNullifiers`; if unseen (and the circuit proof is valid), appends
`licenseNullifier` to the nullifier set. -/
@[expose] def validateNullifyLicense {HashOut : Type*} [DecidableEq HashOut]
    (seenNullifiers : Finset HashOut) (nullifier : HashOut) : Option (Finset HashOut) :=
  if nullifier ∈ seenNullifiers then none else some (insert nullifier seenNullifiers)

/-- `validateNullifyLicense` rejects a previously seen nullifier. -/
theorem validateNullifyLicense_of_mem {HashOut : Type*} [DecidableEq HashOut]
    {seen : Finset HashOut} {nf : HashOut} (h : nf ∈ seen) :
    validateNullifyLicense seen nf = none := by
  simp only [validateNullifyLicense, h, ↓reduceIte]

/-- `validateNullifyLicense` accepts an unseen nullifier and inserts it into the seen set. -/
theorem validateNullifyLicense_of_notMem {HashOut : Type*} [DecidableEq HashOut]
    {seen : Finset HashOut} {nf : HashOut} (h : nf ∉ seen) :
    validateNullifyLicense seen nf = some (insert nf seen) := by
  simp only [validateNullifyLicense, h, ↓reduceIte]

/-- Characterization of accepted validator nullifier transitions. -/
theorem validateNullifyLicense_eq_some_iff {HashOut : Type*} [DecidableEq HashOut]
    {seen seen' : Finset HashOut} {nf : HashOut} :
    validateNullifyLicense seen nf = some seen' ↔ nf ∉ seen ∧ seen' = insert nf seen := by
  by_cases h : nf ∈ seen
  · simp only [validateNullifyLicense, h, ↓reduceIte, not_true_eq_false, false_and, iff_false]
    intro hc
    cases hc
  · simp only [validateNullifyLicense, h, ↓reduceIte, Option.some.injEq, not_false_eq_true,
      true_and, eq_comm]

/-- **Step 6 (`get_note_session_cookie`, `main.tex:567`)**: SP recovers `k̃_DH = a_SP • R` and
decrypts the session-cookie NFT note to obtain `sc = (s_0, s_1, s_2)`. -/
@[expose] def getNoteSessionCookie {t : ℕ} {G CCookie : Type*}
    [AddCommGroup G] [Module (ZMod t) G]
    (symCookie : NonceSymEnc G (SessionCookie t) (ZMod t) CCookie)
    (viewKeySP : ZMod t) (cookieNote : NFTNote t G (SessionCookie t) CCookie) :
    Option (SessionCookie t) :=
  openNFTNote symCookie (recoverDHKey viewKeySP cookieNote.R) cookieNote

/-- **Step 7 (`req_service`, `main.tex:569`)**: user assembles the off-chain service request
`(tx_hash, pk_SP, attr, c, sc)`. -/
@[expose] def reqService {t : ℕ} {G TxHash : Type*}
    (txHash : TxHash) (pkSP : G) (attr challenge : ZMod t) (cookie : SessionCookie t) :
    ServiceRequest t G TxHash :=
  ⟨txHash, pkSP, attr, challenge, cookie⟩

/-- **Step 8 (`grant_service`, `main.tex:571-576`)**: SP grants service if and only if
(1) `(attr, pk_SP, c)` satisfies SP's service policy,
(2) `tx_hash` matches the on-chain transaction, and
(3) the openings `(pk_SP, s_0)`, `(attr, s_1)`, `(c, s_2)` match `com_0^{hash}`, `com_1`,
and `com_2`. -/
@[expose] def grantService {t : ℕ} {G HashOut TxHash : Type*}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G] [DecidableEq HashOut]
    [DecidableEq TxHash]
    (g g' : G) (H_sp : G → ZMod t → HashOut)
    (policy : ZMod t → G → ZMod t → Bool)
    (onChainTx : OnChainLicenseTx G HashOut TxHash)
    (req : ServiceRequest t G TxHash) : Bool :=
  decide (req.txHash = onChainTx.txHash) &&
  policy req.attr req.pkSP req.challenge &&
  decide (H_sp req.pkSP req.cookie.s0 = onChainTx.com0Hash) &&
  decide (pedersenCom g g' req.attr req.cookie.s1 = onChainTx.com1) &&
  decide (pedersenCom g g' req.challenge req.cookie.s2 = onChainTx.com2)

/-- An accepted `grantService` request opens `com0Hash` to `(req.pkSP, req.cookie.s0)`. -/
theorem grantService_com0_eq {t : ℕ} {G HashOut TxHash : Type*}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G] [DecidableEq HashOut]
    [DecidableEq TxHash] {g g' : G} {H_sp : G → ZMod t → HashOut}
    {policy : ZMod t → G → ZMod t → Bool} {tx : OnChainLicenseTx G HashOut TxHash}
    {req : ServiceRequest t G TxHash}
    (h : grantService g g' H_sp policy tx req = true) :
    H_sp req.pkSP req.cookie.s0 = tx.com0Hash := by
  simp only [grantService, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- An accepted `grantService` request opens `com1` to `(req.attr, req.cookie.s1)`. -/
theorem grantService_com1_eq {t : ℕ} {G HashOut TxHash : Type*}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G] [DecidableEq HashOut]
    [DecidableEq TxHash] {g g' : G} {H_sp : G → ZMod t → HashOut}
    {policy : ZMod t → G → ZMod t → Bool} {tx : OnChainLicenseTx G HashOut TxHash}
    {req : ServiceRequest t G TxHash}
    (h : grantService g g' H_sp policy tx req = true) :
    pedersenCom g g' req.attr req.cookie.s1 = tx.com1 := by
  simp only [grantService, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- An accepted `grantService` request opens `com2` to `(req.challenge, req.cookie.s2)`. -/
theorem grantService_com2_eq {t : ℕ} {G HashOut TxHash : Type*}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G] [DecidableEq HashOut]
    [DecidableEq TxHash] {g g' : G} {H_sp : G → ZMod t → HashOut}
    {policy : ZMod t → G → ZMod t → Bool} {tx : OnChainLicenseTx G HashOut TxHash}
    {req : ServiceRequest t G TxHash}
    (h : grantService g g' H_sp policy tx req = true) :
    pedersenCom g g' req.challenge req.cookie.s2 = tx.com2 := by
  simp only [grantService, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-! ### Completeness, wallet recovery, and proof delegation theorems -/

/-- **Steps 1–2 correctness**: SP decrypts the Step 1 request NFT to the user's exact
`(npk_user, R_user, k_user)` and produces an accepting single-key Schnorr license signature. -/
theorem citadel_step1_step2_decrypt {t : ℕ} [NeZero t] {G SymKey CReq Chal : Type}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G]
    (g : G) (H_B : G → ZMod t) (H_key : G → ZMod t → SymKey)
    (ι : Chal ↪ ZMod t) (H_licSig : (G × ZMod t) → G → Chal)
    (symReq : NonceSymEnc G (LicenseRequestPayload G SymKey) (ZMod t) CReq)
    (skUser skSP : StaticSecretKey t) (skSPSign : ZMod t)
    (rUser rSP nonceReq attr rSig : ZMod t) :
    let step1 := sendNoteLicenseReq g H_B H_key symReq skUser
      (deriveStaticPublicKey g skSP) rUser rSP nonceReq
    let step2 := getNoteLicenseReq g ι H_licSig symReq skSP.a skSPSign attr rSig step1.1
    ∃ reqPayload licPayload,
      step2 = some (reqPayload, licPayload) ∧
      reqPayload.npkUser = step1.2.1.npk ∧
      reqPayload.RUser = step1.2.1.R ∧
      reqPayload.kUser = step1.2.2.2 ∧
      licPayload.attr = attr ∧
      (singleSchnorrSigma ι g).Accepts (skSPSign • g) licPayload.sigLic.R
        (H_licSig (reqPayload.npkUser, licPayload.attr) licPayload.sigLic.R)
        licPayload.sigLic.u := by
  dsimp only [sendNoteLicenseReq, getNoteLicenseReq]
  rw [mintNFT_R, deriveNotePublicKey_R, deriveStaticPublicKey_A, dh_key_symmetry,
    openNFTNote_mintNFT]
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact signSingleDet_accepts g ι H_licSig skSPSign _ rSig

/-- **Steps 3–4 correctness**: the user decrypts the Step 3 license NFT note with `k_user`
and recovers the exact `(sig_lic, attr)` issued by SP. -/
theorem citadel_step3_step4_decrypt {t : ℕ} {G SymKey CLic : Type*}
    (symLic : NonceSymEnc SymKey (LicensePayload t G) (ZMod t) CLic)
    (req : LicenseRequestPayload G SymKey) (licPayload : LicensePayload t G)
    (nonceLic : ZMod t) :
    getNoteLicense symLic req.kUser (sendNoteLicense symLic req licPayload nonceLic) =
      some licPayload :=
  openNFTNote_mintNFT symLic true req.npkUser req.RUser licPayload req.kUser nonceLic

/-- **Steps 5–6 session-cookie recovery**: SP decrypts the Step 5 session-cookie NFT note
using SP's view key `skSP.a` and recovers the user's exact `SessionCookie`. -/
theorem citadel_step5_step6_cookie {t k h : ℕ} {G HashOut CLic CCookie TxHash Chal : Type*}
    [AddCommGroup G] [Module (ZMod t) G]
    (g g' : G) (H_B : G → ZMod t) (ι : Chal ↪ ZMod t)
    (H_sp : G → ZMod t → HashOut)
    (H_null : G → ZMod t → HashOut)
    (H_txSig : TxHash → (G × G) → Chal)
    (symCookie : NonceSymEnc G (SessionCookie t) (ZMod t) CCookie)
    (skSP : StaticSecretKey t) (pkSPSign : G)
    (npkUser : G) (nskUser : ZMod t)
    (licNote : NFTNote t G (LicensePayload t G) CLic) (licPayload : LicensePayload t G)
    (noteTreeRoot : HashOut) (merkleProof : KaryMerkleProof k h HashOut)
    (txHash : TxHash) (challenge : ZMod t) (cookie : SessionCookie t)
    (rCookie nonceCookie rTxSig : ZMod t) :
    let step5 := callNullifyLicense g g' H_B ι H_sp H_null H_txSig symCookie
      (deriveStaticPublicKey g skSP) pkSPSign npkUser nskUser licNote licPayload
      noteTreeRoot merkleProof txHash challenge cookie rCookie nonceCookie rTxSig
    getNoteSessionCookie symCookie skSP.a step5.1 = some cookie := by
  dsimp only [callNullifyLicense, getNoteSessionCookie]
  rw [mintNFT_R, deriveNotePublicKey_R, deriveStaticPublicKey_A, dh_key_symmetry]
  exact openNFTNote_mintNFT symCookie true _ _ cookie _ nonceCookie

/-- **End-to-End Completeness of Citadel Protocol 1** (, `main.tex:533-579`):
when a user and SP execute Steps 1–8 honestly, the issued license NFT is placed in Dusk's note
Merkle tree `T` at position `pos`, the resulting license nullifier has not yet been seen, and
`(attr, pk_SP_sign, challenge)` satisfies SP's policy, then:
1. the Step 5 circuit witness satisfies all constraints of `LicenseCircuitValid`,
2. Dusk validators accept the nullification and record `licenseNullifier` in the updated set,
3. SP recovers the exact session cookie `cookie`, and
4. `grantService` accepts (`= true`). -/
theorem citadel_protocol_complete {t k h : ℕ} [NeZero t]
    {G SymKey HashOut CReq CLic CCookie TxHash Chal : Type}
    [AddCommGroup G] [Module (ZMod t) G] [DecidableEq G] [DecidableEq HashOut]
    [DecidableEq TxHash]
    (hk : 0 < k) (g g' : G) (H_B : G → ZMod t) (H_key : G → ZMod t → SymKey)
    (ι : Chal ↪ ZMod t)
    (H_tree : (Fin k → HashOut) → HashOut)
    (H_licNote : NFTNote t G (LicensePayload t G) CLic → HashOut)
    (H_sp : G → ZMod t → HashOut)
    (H_null : G → ZMod t → HashOut)
    (H_licSig : (G × ZMod t) → G → Chal)
    (H_txSig : TxHash → (G × G) → Chal)
    (symReq : NonceSymEnc G (LicenseRequestPayload G SymKey) (ZMod t) CReq)
    (symLic : NonceSymEnc SymKey (LicensePayload t G) (ZMod t) CLic)
    (symCookie : NonceSymEnc G (SessionCookie t) (ZMod t) CCookie)
    (policy : ZMod t → G → ZMod t → Bool)
    (skUser skSP : StaticSecretKey t) (skSPSign : ZMod t)
    (rUser rSP nonceReq attr rSig nonceLic : ZMod t)
    (txHash : TxHash) (challenge : ZMod t) (cookie : SessionCookie t)
    (rCookie nonceCookie rTxSig : ZMod t)
    (T : KaryMerkleTree k HashOut h) (pos : KaryPosition k h)
    (seenNullifiers : Finset HashOut)
    (hpolicy : policy attr (skSPSign • g) challenge = true)
    (hleaf :
      let step1 := sendNoteLicenseReq g H_B H_key symReq skUser
        (deriveStaticPublicKey g skSP) rUser rSP nonceReq
      let reqPayload : LicenseRequestPayload G SymKey :=
        ⟨step1.2.1.npk, step1.2.1.R, step1.2.2.2⟩
      let licPayload : LicensePayload t G :=
        ⟨signSingleDet g ι H_licSig skSPSign (reqPayload.npkUser, attr) rSig, attr⟩
      karyMerkleLeaf T pos = H_licNote (sendNoteLicense symLic reqPayload licPayload nonceLic))
    (hunseen :
      let step1 := sendNoteLicenseReq g H_B H_key symReq skUser
        (deriveStaticPublicKey g skSP) rUser rSP nonceReq
      H_null (deriveNullifierKey g' step1.2.2.1) challenge ∉ seenNullifiers) :
    let step1 := sendNoteLicenseReq g H_B H_key symReq skUser
      (deriveStaticPublicKey g skSP) rUser rSP nonceReq
    let reqPayload : LicenseRequestPayload G SymKey :=
      ⟨step1.2.1.npk, step1.2.1.R, step1.2.2.2⟩
    let licPayload : LicensePayload t G :=
      ⟨signSingleDet g ι H_licSig skSPSign (reqPayload.npkUser, attr) rSig, attr⟩
    let licNote := sendNoteLicense symLic reqPayload licPayload nonceLic
    let step5 := callNullifyLicense g g' H_B ι H_sp H_null H_txSig symCookie
      (deriveStaticPublicKey g skSP) (skSPSign • g) step1.2.1.npk step1.2.2.1
      licNote licPayload (karyMerkleRoot H_tree T) (karyMerkleProve H_tree T pos)
      txHash challenge cookie rCookie nonceCookie rTxSig
    let req := reqService txHash (skSPSign • g) attr challenge cookie
    LicenseCircuitValid hk g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig
        step5.2.1 step5.2.2 ∧
      validateNullifyLicense seenNullifiers step5.2.1.tx.licenseNullifier =
        some (insert step5.2.1.tx.licenseNullifier seenNullifiers) ∧
      getNoteSessionCookie symCookie skSP.a step5.1 = some cookie ∧
      grantService g g' H_sp policy step5.2.1.tx req = true := by
  dsimp only
  have hnsk : (sendNoteLicenseReq g H_B H_key symReq skUser
      (deriveStaticPublicKey g skSP) rUser rSP nonceReq).2.2.1 • g =
      (sendNoteLicenseReq g H_B H_key symReq skUser
        (deriveStaticPublicKey g skSP) rUser rSP nonceReq).2.1.npk :=
    noteSecretKey_smul_eq g H_B skUser rUser
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · exact signSingleDet_accepts g ι H_licSig skSPSign _ rSig
    · have hacc := signDoubleDet_accepts g g' ι H_txSig
        (sendNoteLicenseReq g H_B H_key symReq skUser
          (deriveStaticPublicKey g skSP) rUser rSP nonceReq).2.2.1 txHash rTxSig
      have hnpk' : (sendNoteLicenseReq g H_B H_key symReq skUser
          (deriveStaticPublicKey g skSP) rUser rSP nonceReq).2.2.1 • g' =
          deriveNullifierKey g' (sendNoteLicenseReq g H_B H_key symReq skUser
            (deriveStaticPublicKey g skSP) rUser rSP nonceReq).2.2.1 :=
        (doubleKeyRel_noteKeys g g' H_B skUser rUser).2
      simpa only [callNullifyLicense, hnsk, hnpk'] using hacc
    · simp only [callNullifyLicense, sendNoteLicense, mintNFT_npk]
    · exact (mintNFT_isNFT symLic true _ _ _ _ nonceLic).1
    · simp only [callNullifyLicense]
      rw [← hleaf]
      exact karyMerkleVerify_prove hk H_tree T pos
  · dsimp only at hunseen
    exact validateNullifyLicense_of_notMem hunseen
  · exact citadel_step5_step6_cookie g g' H_B ι H_sp H_null H_txSig symCookie skSP (skSPSign • g)
      _ _ _ _ _ _ txHash challenge cookie rCookie nonceCookie rTxSig
  · simp [callNullifyLicense, reqService, grantService, hpolicy]

/-- **Wallet Recovery from Static Secret Key** (`main.tex:608`): knowing ONLY the static secret
key `skUser = (a, b)` (without any stored per-license state), a user scanning Dusk's ledger
identifies a license NFT note sent in Step 3 via `identifyNote`, recomputes `nsk_user` and
`k_user = H_key(npk, nsk)`, and decrypts the exact license `(sig_lic, attr)`. -/
theorem citadel_wallet_recovery {t : ℕ} {G SymKey CLic : Type*}
    [AddCommGroup G] [Module (ZMod t) G]
    (g : G) (H_B : G → ZMod t) (H_key : G → ZMod t → SymKey)
    (symLic : NonceSymEnc SymKey (LicensePayload t G) (ZMod t) CLic)
    (skUser : StaticSecretKey t) (rUser nonceLic : ZMod t) (licPayload : LicensePayload t G) :
    let pkUser := deriveStaticPublicKey g skUser
    let notePKUser := deriveNotePublicKey g H_B pkUser rUser
    let nskOrig := deriveNoteSecretKey H_B skUser notePKUser.R
    let kOrig := H_key notePKUser.npk nskOrig
    let licNote := sendNoteLicense symLic ⟨notePKUser.npk, notePKUser.R, kOrig⟩ licPayload nonceLic
    identifyNote g H_B skUser.a pkUser.B ⟨licNote.npk, licNote.R⟩ ∧
      getNoteLicense symLic (H_key licNote.npk (deriveNoteSecretKey H_B skUser licNote.R))
        licNote = some licPayload := by
  refine ⟨?_, ?_⟩
  · simpa only [sendNoteLicense, mintNFT_npk, mintNFT_R] using
      identifyNote_deriveNotePublicKey g H_B skUser rUser
  · simpa only [getNoteLicense, sendNoteLicense, mintNFT_npk, mintNFT_R] using
      openNFTNote_mintNFT symLic true _ _ licPayload _ nonceLic

/-- **Proof Delegation** (`main.tex:608`): a proof helper given only the public inputs,
`sig_tx`, `npk'_user`, `sig_lic`, `attr`, `cookie`, and `merkleProof` — without `nsk_user` —
verifiably satisfies `LicenseCircuitValid` whenever the user's pre-signed `sig_tx` and
`sig_lic` are valid and the license note is in the Merkle tree. -/
theorem citadel_proof_delegation {t k h : ℕ} [NeZero t]
    {G HashOut CLic TxHash Chal : Type} [AddCommGroup G] [Module (ZMod t) G]
    [DecidableEq G] [DecidableEq HashOut]
    (hk : 0 < k) (g g' : G) (ι : Chal ↪ ZMod t)
    (H_tree : (Fin k → HashOut) → HashOut)
    (H_licNote : NFTNote t G (LicensePayload t G) CLic → HashOut)
    (H_sp : G → ZMod t → HashOut)
    (H_null : G → ZMod t → HashOut)
    (H_licSig : (G × ZMod t) → G → Chal)
    (H_txSig : TxHash → (G × G) → Chal)
    (pkSP npkUser npkPrimeUser : G) (attr challenge : ZMod t) (cookie : SessionCookie t)
    (sigLic : SingleSchnorrSig t G) (sigTx : DoubleSchnorrSig t G)
    (licNote : NFTNote t G (LicensePayload t G) CLic)
    (noteTreeRoot : HashOut) (merkleProof : KaryMerkleProof k h HashOut) (txHash : TxHash)
    (hsigLic : (singleSchnorrSigma ι g).Accepts pkSP sigLic.R
      (H_licSig (npkUser, attr) sigLic.R) sigLic.u)
    (hsigTx : (doubleSchnorrSigma ι g g').Accepts (npkUser, npkPrimeUser) (sigTx.R, sigTx.R')
      (H_txSig txHash (sigTx.R, sigTx.R')) sigTx.u)
    (hnpk : licNote.npk = npkUser)
    (hnft : licNote.noteType.isNFT = true)
    (hmerkle : karyMerkleVerify hk H_tree noteTreeRoot (H_licNote licNote) merkleProof = true) :
    let pub : LicenseCircuitPublic G HashOut TxHash :=
      ⟨noteTreeRoot, ⟨txHash, H_sp pkSP cookie.s0, pedersenCom g g' attr cookie.s1,
        pedersenCom g g' challenge cookie.s2, H_null npkPrimeUser challenge⟩⟩
    let wit : LicenseCircuitInput t k h G HashOut CLic :=
      ⟨pkSP, attr, challenge, cookie, npkUser, npkPrimeUser, sigLic, sigTx, licNote, merkleProof⟩
    LicenseCircuitValid hk g g' ι H_tree H_licNote H_sp H_null H_licSig H_txSig pub wit :=
  ⟨hsigLic, hsigTx, hnpk, hnft, hmerkle, rfl, rfl, rfl, rfl⟩

end Papers.arxiv_2301_09378
