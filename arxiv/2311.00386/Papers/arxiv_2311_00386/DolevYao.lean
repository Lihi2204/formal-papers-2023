module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Perugini, Andrea Vesco, "On the
   Integration of Self-Sovereign Identity with TLS 1.3 Handshake to Build Trust in IoT Systems",
   arXiv:2311.00386, https://arxiv.org/abs/2311.00386, DOI:
   https://doi.org/10.1016/j.iot.2024.101103. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2311_00386.WireFormat

/-!
# Dolev-Yao Symbolic Security Analysis of SSI-TLS 1.3 (`Cslib.LTS`)

Formalizes the Dolev-Yao symbolic security analysis of Section 6 of `arXiv:2311.00386`
(`main.tex:319-333`), including:

- Ephemeral Diffie-Hellman + HKDF session key derivation, symmetric encryption of post-`ServerHello`
  messages, and Perfect Forward Secrecy under arbitrary long-term key compromise (`main.tex:324`).
- Server and client entity authentication (non-impersonation) for both VC and DID modes under an
  authenticated DLT resolution channel, with cross-role reflection immunity derived from
  `WireFormat.didVerifyContent_injective` (`main.tex:292, 325-326, 331-332`).
- Integrity and authentication of the `ssi_parameters` extension in `ClientHello` (via `Finished`
  and, when mutual, client `DIDVerify`) and in `SSIRequest` (via server `DIDVerify` and `Finished`)
  (`main.tex:327-328`).
- A **constructive man-in-the-middle impersonation attack** when DID resolution is performed in
  clear (`main.tex:330`), and a direct proof that authenticating the DLT channel eliminates the
  attack (`main.tex:331-332`).

## Main definitions

- `Papers.arxiv_2311_00386.DYTerm`: symbolic cryptographic term algebra (ephemeral DH shares,
  symmetric DH shared secrets, HKDF session keys, signing keys, public keys, pairs, hashes,
  signatures, symmetric ciphertexts, MACs, DID Documents, and VC bodies).
- `Papers.arxiv_2311_00386.DYKnows`: inductive Dolev-Yao attacker deduction closure
  (`main.tex:322`).
- `Papers.arxiv_2311_00386.LedgerRegistry`, `Papers.arxiv_2311_00386.NetworkLog`,
  `Papers.arxiv_2311_00386.ProtocolAction`, and `Papers.arxiv_2311_00386.dolevYaoLTS`:
  network-level protocol LTS in `Cslib.LTS` parameterized by `dltAuth : Bool` (in-clear vs.
  authenticated DLT resolution).

## Main results

- `Papers.arxiv_2311_00386.perfect_forward_secrecy`: session-key and post-`ServerHello`
  confidentiality under arbitrary long-term key compromise (`main.tex:324`).
- `Papers.arxiv_2311_00386.server_authentication_vc_authenticated_dlt` and
  `Papers.arxiv_2311_00386.server_authentication_did_authenticated_dlt`: server non-impersonation
  under authenticated DLT resolution (`main.tex:325-326, 331`).
- `Papers.arxiv_2311_00386.client_authentication_authenticated_dlt`: mutual client
  non-impersonation immune to cross-role reflection (`main.tex:292, 325-328, 331`).
- `Papers.arxiv_2311_00386.ssi_parameters_integrity_of_finished`: `Finished`-MAC integrity of
  `ClientHello` and `SSIRequest` `ssi_parameters`, including unilateral handshakes
  (`main.tex:327-328`).
- `Papers.arxiv_2311_00386.mitm_attack_inclear_did_resolution`: constructive MITM impersonation
  trace when `dltAuth = false` without compromising server or issuer keys (`main.tex:330`).
- `Papers.arxiv_2311_00386.authenticated_dlt_blocks_mitm`: impossibility of the impersonation
  attack once `dltAuth = true` (`main.tex:331-332`).
-/

public section

namespace Papers.arxiv_2311_00386

open Cslib Cslib.Crypto

/-- Principal / DID identifier in the symbolic Dolev-Yao model. -/
abbrev PrincipalId := ℕ

/-- Fresh nonce / application-secret identifier. -/
abbrev NonceId := ℕ

/-- Ephemeral Diffie-Hellman secret exponent identifier. -/
abbrev DHExponent := ℕ

/-- Long-term asymmetric signing key identifier (`sk_id`). -/
abbrev SigningKeyId := ℕ

/-- Symbolic cryptographic term algebra for the Dolev-Yao analysis of SSI-TLS 1.3
(`main.tex:153, 195-197, 292, 322-332`). -/
inductive DYTerm where
  /-- Public principal or DID identifier. -/
  | principal (p : PrincipalId)
  /-- Nonce or confidential application payload. -/
  | nonce (n : NonceId)
  /-- Public byte string (context tags, claims, etc.). -/
  | bytes (bs : List Byte)
  /-- Wire `ssi_parameters` extension carried in `ClientHello` or `SSIRequest`. -/
  | ssiExt (ext : SSIParameters)
  /-- Ephemeral Diffie-Hellman secret exponent `x`. -/
  | dhSec (e : DHExponent)
  /-- Ephemeral Diffie-Hellman public share `g^x`. -/
  | dhPub (e : DHExponent)
  /-- Canonicalized Diffie-Hellman shared secret `g^{xy}` (stored as `min x y`, `max x y`). -/
  | dhShared (e₁ e₂ : DHExponent)
  /-- HKDF-derived session key from DH shared secret and transcript (`main.tex:153`). -/
  | hkdf (secret transcript : DYTerm)
  /-- Long-term identity private signing key `sk_id`. -/
  | sigKey (sk : SigningKeyId)
  /-- Long-term identity public verification key `pk_id`. -/
  | pubKey (sk : SigningKeyId)
  /-- Ordered pair of terms. -/
  | pair (a b : DYTerm)
  /-- Collision-resistant cryptographic hash (transcript hash). -/
  | hash (t : DYTerm)
  /-- Digital signature `Sign_{sk}(msg)`. -/
  | sign (sk : SigningKeyId) (msg : DYTerm)
  /-- Authenticated symmetric ciphertext `{pt}_{key}` (post-`ServerHello` encryption). -/
  | senc (key pt : DYTerm)
  /-- MAC / `Finished` authentication tag `MAC_{key}(msg)`. -/
  | mac (key msg : DYTerm)
  /-- DID Document binding a DID `did` to public key `pk` (`main.tex:67-83, 330`). -/
  | didDoc (did : PrincipalId) (pk : DYTerm)
  /-- Unsigned Verifiable Credential body (`issuer`, `credentialSubject.id`, claims). -/
  | vcBody (issuer subject : PrincipalId) (claims : List Byte)
  deriving DecidableEq

/-- Canonical symmetric Diffie-Hellman shared secret `g^{e₁ e₂} = g^{e₂ e₁}`. -/
def mkDHShared (e₁ e₂ : DHExponent) : DYTerm :=
  .dhShared (min e₁ e₂) (max e₁ e₂)

/-- Commutativity of Diffie-Hellman shared secret derivation (`g^{xy} = g^{yx}`). -/
theorem mkDHShared_comm (e₁ e₂ : DHExponent) : mkDHShared e₁ e₂ = mkDHShared e₂ e₁ := by
  simp [mkDHShared, min_comm, max_comm]

/-- Encode an optional `ssi_parameters` extension as a `DYTerm`. -/
def optExtTerm : Option SSIParameters → DYTerm
  | none => .bytes []
  | some ext => .ssiExt ext

/-- Distinct optional `ssi_parameters` values encode to distinct `DYTerm`s. -/
theorem optExtTerm_injective : Function.Injective optExtTerm := by
  intro a b h
  cases a <;> cases b <;> simp_all [optExtTerm]

/-- Symbolic representation of the domain-separated `DIDVerify` signing input
`0x20^64 || ctx || 0x00 || transcriptHash` from `WireFormat.lean` (`main.tex:292`). -/
def didVerifyTerm (ctx : VerifyContext) (transcriptHash : DYTerm) : DYTerm :=
  .pair (.bytes (didVerifyContent ctx [])) transcriptHash

/-- Full injectivity of `didVerifyTerm`, directly derived from
`WireFormat.didVerifyContent_injective` (`main.tex:292`). In particular, server and client
`DIDVerify` signatures can never collide (cross-role reflection prevention). -/
theorem didVerifyTerm_injective {ctx₁ ctx₂ : VerifyContext} {h₁ h₂ : DYTerm}
    (heq : didVerifyTerm ctx₁ h₁ = didVerifyTerm ctx₂ h₂) :
    ctx₁ = ctx₂ ∧ h₁ = h₂ := by
  simp only [didVerifyTerm, DYTerm.pair.injEq, DYTerm.bytes.injEq] at heq
  exact ⟨(didVerifyContent_injective heq.1).1, heq.2⟩

/-- Verifiable Credential term consisting of its body paired with the Issuer's signature
(`main.tex:110-140`). -/
def vcTerm (issuer subject : PrincipalId) (claims : List Byte) (skIssuer : SigningKeyId) :
    DYTerm :=
  .pair (.vcBody issuer subject claims) (.sign skIssuer (.vcBody issuer subject claims))

/-- Handshake hello transcript combining `ClientHello`'s `ssi_parameters` and both ephemeral DH
public shares (`main.tex:152-153, 324, 327`). -/
def helloTranscript (cExt : Option SSIParameters) (gx gy : DHExponent) : DYTerm :=
  .pair (optExtTerm cExt) (.pair (.dhPub gx) (.dhPub gy))

/-- HKDF handshake session key derived from the ephemeral DH shared secret and hello transcript
(`main.tex:153, 324`). -/
def sessionKeyTerm (cExt : Option SSIParameters) (gx gy : DHExponent) : DYTerm :=
  .hkdf (mkDHShared gx gy) (helloTranscript cExt gx gy)

/-- Server authentication transcript covering `ClientHello` (with `ssi_parameters`), `ServerHello`,
optional `SSIRequest` `ssi_parameters`, and server identity message (`VC` or `DID`)
(`main.tex:195, 290, 327-328`). -/
def serverAuthTranscript (cExt : Option SSIParameters) (gx gy : DHExponent)
    (sReq : Option SSIParameters) (srvIdMsg : DYTerm) : DYTerm :=
  .pair (helloTranscript cExt gx gy) (.pair (optExtTerm sReq) srvIdMsg)

/-- Client authentication transcript extending the server transcript with server `DIDVerify`,
server `Finished`, and client identity message (`main.tex:195-197, 290, 327`). -/
def clientAuthTranscript (srvTr srvSig srvFin cliIdMsg : DYTerm) : DYTerm :=
  .pair srvTr (.pair srvSig (.pair srvFin cliIdMsg))

/-- Encrypted post-`ServerHello` flight sent by the server (`SSIRequest`, `VC`/`DID`,
`DIDVerify`, `Finished`, and application secret). -/
def serverEncFlight (cExt sReq : Option SSIParameters) (gx gy : DHExponent)
    (idMsg : DYTerm) (appSecret : NonceId) (skS : SigningKeyId) : DYTerm :=
  let trHash := DYTerm.hash (serverAuthTranscript cExt gx gy sReq idMsg)
  let sessKey := sessionKeyTerm cExt gx gy
  let srvSig := DYTerm.sign skS (didVerifyTerm .serverDIDVerify trHash)
  let srvFin := DYTerm.mac sessKey trHash
  .senc sessKey
    (.pair (optExtTerm sReq) (.pair idMsg (.pair srvSig (.pair srvFin (.nonce appSecret)))))

/-- Encrypted post-`ServerHello` client authentication flight (`VC`/`DID`, client `DIDVerify`,
and client `Finished`). -/
def clientEncFlight (cExt sReq : Option SSIParameters) (gx gy : DHExponent)
    (srvIdMsg srvSig srvFin cliIdMsg : DYTerm) (skC : SigningKeyId) : DYTerm :=
  let srvTr := serverAuthTranscript cExt gx gy sReq srvIdMsg
  let cliTrHash := DYTerm.hash (clientAuthTranscript srvTr srvSig srvFin cliIdMsg)
  let sessKey := sessionKeyTerm cExt gx gy
  let cliSig := DYTerm.sign skC (didVerifyTerm .clientDIDVerify cliTrHash)
  let cliFin := DYTerm.mac sessKey cliTrHash
  .senc sessKey (.pair cliIdMsg (.pair cliSig cliFin))

/-- Injectivity of `helloTranscript`: equal hello transcripts share identical `ClientHello`
`ssi_parameters` and DH shares. -/
theorem helloTranscript_injective {c₁ c₂ : Option SSIParameters} {gx₁ gy₁ gx₂ gy₂ : DHExponent}
    (h : helloTranscript c₁ gx₁ gy₁ = helloTranscript c₂ gx₂ gy₂) :
    c₁ = c₂ ∧ gx₁ = gx₂ ∧ gy₁ = gy₂ := by
  simp only [helloTranscript, DYTerm.pair.injEq, DYTerm.dhPub.injEq] at h
  exact ⟨optExtTerm_injective h.1, h.2.1, h.2.2⟩

/-- Injectivity of `serverAuthTranscript`: equal transcripts commit uniquely to `ClientHello`
`ssi_parameters`, ephemeral DH shares, `SSIRequest` `ssi_parameters`, and identity payload. -/
theorem serverAuthTranscript_injective {c₁ c₂ s₁ s₂ : Option SSIParameters}
    {gx₁ gy₁ gx₂ gy₂ : DHExponent} {m₁ m₂ : DYTerm}
    (h : serverAuthTranscript c₁ gx₁ gy₁ s₁ m₁ = serverAuthTranscript c₂ gx₂ gy₂ s₂ m₂) :
    c₁ = c₂ ∧ gx₁ = gx₂ ∧ gy₁ = gy₂ ∧ s₁ = s₂ ∧ m₁ = m₂ := by
  simp only [serverAuthTranscript, DYTerm.pair.injEq] at h
  obtain ⟨hc, hgx, hgy⟩ := helloTranscript_injective h.1
  exact ⟨hc, hgx, hgy, optExtTerm_injective h.2.1, h.2.2⟩

/-- **Dolev-Yao Attacker Deduction Closure (`main.tex:322`)**: all terms derivable by a network
attacker who can intercept, replay, compose/decompose, hash, perform DH/HKDF/MAC/signature
operations using known keys, and encrypt/decrypt with known symmetric keys. -/
inductive DYKnows (K : Set DYTerm) : DYTerm → Prop where
  | base {t} : t ∈ K → DYKnows K t
  | principal (p : PrincipalId) : DYKnows K (.principal p)
  | bytes (bs : List Byte) : DYKnows K (.bytes bs)
  | ssiExt (ext : SSIParameters) : DYKnows K (.ssiExt ext)
  | vcBody (i s : PrincipalId) (c : List Byte) : DYKnows K (.vcBody i s c)
  | pair {a b} : DYKnows K a → DYKnows K b → DYKnows K (.pair a b)
  | fst {a b} : DYKnows K (.pair a b) → DYKnows K a
  | snd {a b} : DYKnows K (.pair a b) → DYKnows K b
  | hash {t} : DYKnows K t → DYKnows K (.hash t)
  | dhPub {e} : DYKnows K (.dhSec e) → DYKnows K (.dhPub e)
  | dhSharedLeft {e₁ e₂} :
      DYKnows K (.dhSec e₁) → DYKnows K (.dhPub e₂) → DYKnows K (mkDHShared e₁ e₂)
  | dhSharedRight {e₁ e₂} :
      DYKnows K (.dhPub e₁) → DYKnows K (.dhSec e₂) → DYKnows K (mkDHShared e₁ e₂)
  | hkdf {s h} : DYKnows K s → DYKnows K h → DYKnows K (.hkdf s h)
  | pubKey {sk} : DYKnows K (.sigKey sk) → DYKnows K (.pubKey sk)
  | sign {sk m} : DYKnows K (.sigKey sk) → DYKnows K m → DYKnows K (.sign sk m)
  | senc {k pt} : DYKnows K k → DYKnows K pt → DYKnows K (.senc k pt)
  | sdec {k pt} : DYKnows K (.senc k pt) → DYKnows K k → DYKnows K pt
  | mac {k m} : DYKnows K k → DYKnows K m → DYKnows K (.mac k m)
  | didDoc {d pk} : DYKnows K (.principal d) → DYKnows K pk → DYKnows K (.didDoc d pk)

/-- Monotonicity of Dolev-Yao deduction with respect to observed network knowledge. -/
theorem dyKnows_mono {K₁ K₂ : Set DYTerm} (hsub : K₁ ⊆ K₂) {t : DYTerm}
    (hk : DYKnows K₁ t) : DYKnows K₂ t := by
  induction hk with
  | base h => exact .base (hsub h)
  | principal p => exact .principal p
  | bytes bs => exact .bytes bs
  | ssiExt ext => exact .ssiExt ext
  | vcBody i s c => exact .vcBody i s c
  | pair _ _ iha ihb => exact .pair iha ihb
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | hash _ ih => exact .hash ih
  | dhPub _ ih => exact .dhPub ih
  | dhSharedLeft _ _ ih₁ ih₂ => exact .dhSharedLeft ih₁ ih₂
  | dhSharedRight _ _ ih₁ ih₂ => exact .dhSharedRight ih₁ ih₂
  | hkdf _ _ ihs ihh => exact .hkdf ihs ihh
  | pubKey _ ih => exact .pubKey ih
  | sign _ _ ihk ihm => exact .sign ihk ihm
  | senc _ _ ihk ihp => exact .senc ihk ihp
  | sdec _ _ ihc ihk => exact .sdec ihc ihk
  | mac _ _ ihk ihm => exact .mac ihk ihm
  | didDoc _ _ ihd ihp => exact .didDoc ihd ihp

/-! ### Paulson-Style Structural Invariants over `DYKnows` -/

/-- Structural confidentiality invariant for session ephemeral secrets `(x, y)` and confidential
post-`ServerHello` nonces `secretNonces`: holds for every term that does not expose `dhSec x`,
`dhSec y`, `mkDHShared x y`, `hkdf (mkDHShared x y) _`, or `secretNonces` outside ciphertexts or
MACs keyed by `hkdf (mkDHShared x y) _`. Every long-term signing key `sigKey sk` trivially
satisfies `SessionSafe` (yielding Perfect Forward Secrecy). -/
def DYTerm.SessionSafe (x y : DHExponent) (secretNonces : Set NonceId) : DYTerm → Prop
  | .nonce n => n ∉ secretNonces
  | .dhSec e => e ≠ x ∧ e ≠ y
  | .dhShared e₁ e₂ => ¬(e₁ = min x y ∧ e₂ = max x y)
  | .hkdf s h =>
      s ≠ mkDHShared x y ∧ s.SessionSafe x y secretNonces ∧ h.SessionSafe x y secretNonces
  | .pair a b => a.SessionSafe x y secretNonces ∧ b.SessionSafe x y secretNonces
  | .hash t => t.SessionSafe x y secretNonces
  | .sign _ m => m.SessionSafe x y secretNonces
  | .senc k pt =>
      (∃ h, k = .hkdf (mkDHShared x y) h) ∨
      (k.SessionSafe x y secretNonces ∧ pt.SessionSafe x y secretNonces)
  | .mac k m =>
      (∃ h, k = .hkdf (mkDHShared x y) h) ∨
      (k.SessionSafe x y secretNonces ∧ m.SessionSafe x y secretNonces)
  | .didDoc _ pk => pk.SessionSafe x y secretNonces
  | _ => True

private theorem eq_min_max_imp_mem {e₁ e₂ x y : ℕ}
    (h1 : min e₁ e₂ = min x y) (h2 : max e₁ e₂ = max x y) :
    (e₁ = x ∨ e₁ = y) ∧ (e₂ = x ∨ e₂ = y) := by
  omega

/-- Every Dolev-Yao derivable term preserves `SessionSafe` whenever every observed term in `K`
satisfies `SessionSafe`. -/
theorem dyKnows_sessionSafe {x y : DHExponent} {secretNonces : Set NonceId} {K : Set DYTerm}
    (hK : ∀ t ∈ K, t.SessionSafe x y secretNonces) {t : DYTerm} (hk : DYKnows K t) :
    t.SessionSafe x y secretNonces := by
  induction hk with
  | base h => exact hK _ h
  | principal _ => trivial
  | bytes _ => trivial
  | ssiExt _ => trivial
  | vcBody _ _ _ => trivial
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | hash _ ih => exact ih
  | dhPub _ _ => trivial
  | dhSharedLeft _ _ ih₁ _ =>
    intro ⟨hmin, hmax⟩
    have hmem := (eq_min_max_imp_mem hmin hmax).1
    rcases hmem with rfl | rfl
    · exact ih₁.1 rfl
    · exact ih₁.2 rfl
  | dhSharedRight _ _ _ ih₂ =>
    intro ⟨hmin, hmax⟩
    have hmem := (eq_min_max_imp_mem hmin hmax).2
    rcases hmem with rfl | rfl
    · exact ih₂.1 rfl
    · exact ih₂.2 rfl
  | hkdf _ _ ihs ihh =>
    refine ⟨?_, ihs, ihh⟩
    intro heq
    rw [heq] at ihs
    exact ihs ⟨rfl, rfl⟩
  | pubKey _ _ => trivial
  | sign _ _ _ ihm => exact ihm
  | senc _ _ ihk ihp => exact Or.inr ⟨ihk, ihp⟩
  | sdec _ _ ihc ihk =>
    rcases ihc with ⟨h, rfl⟩ | ⟨_, hpt⟩
    · exact absurd rfl ihk.1
    · exact hpt
  | mac _ _ ihk ihm => exact Or.inr ⟨ihk, ihm⟩
  | didDoc _ _ _ ihp => exact ihp

/-- Structural signature-unforgeability invariant: neither `sigKey sk` nor any signature
`sign sk m` with `m ∉ allowed` occurs anywhere as a subterm. -/
def DYTerm.NoForeignSig (sk : SigningKeyId) (allowed : Set DYTerm) : DYTerm → Prop
  | .sigKey k => k ≠ sk
  | .sign k m => (k = sk → m ∈ allowed) ∧ m.NoForeignSig sk allowed
  | .pair a b => a.NoForeignSig sk allowed ∧ b.NoForeignSig sk allowed
  | .hash t => t.NoForeignSig sk allowed
  | .hkdf s h => s.NoForeignSig sk allowed ∧ h.NoForeignSig sk allowed
  | .senc k pt => k.NoForeignSig sk allowed ∧ pt.NoForeignSig sk allowed
  | .mac k m => k.NoForeignSig sk allowed ∧ m.NoForeignSig sk allowed
  | .didDoc _ pk => pk.NoForeignSig sk allowed
  | _ => True

/-- Every Dolev-Yao derivable term preserves `NoForeignSig`: an attacker without `sk` cannot
forge any signature `sign sk m` outside `allowed`. -/
theorem dyKnows_noForeignSig {sk : SigningKeyId} {allowed : Set DYTerm} {K : Set DYTerm}
    (hK : ∀ t ∈ K, t.NoForeignSig sk allowed) {t : DYTerm} (hk : DYKnows K t) :
    t.NoForeignSig sk allowed := by
  induction hk with
  | base h => exact hK _ h
  | principal _ => trivial
  | bytes _ => trivial
  | ssiExt _ => trivial
  | vcBody _ _ _ => trivial
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | hash _ ih => exact ih
  | dhPub _ _ => trivial
  | dhSharedLeft _ _ _ _ => trivial
  | dhSharedRight _ _ _ _ => trivial
  | hkdf _ _ ihs ihh => exact ⟨ihs, ihh⟩
  | pubKey _ _ => trivial
  | sign _ _ ihk ihm => exact ⟨fun heq => absurd heq ihk, ihm⟩
  | senc _ _ ihk ihp => exact ⟨ihk, ihp⟩
  | sdec _ _ ihc _ => exact ihc.2
  | mac _ _ ihk ihm => exact ⟨ihk, ihm⟩
  | didDoc _ _ _ ihp => exact ihp

/-- Structural MAC-unforgeability invariant for `Finished` tags keyed by
`hkdf (mkDHShared x y) h`. -/
def DYTerm.NoForeignMac (x y : DHExponent) (allowed : Set (DYTerm × DYTerm)) : DYTerm → Prop
  | .mac k m =>
      (∀ h, k = .hkdf (mkDHShared x y) h → (h, m) ∈ allowed) ∧
      k.NoForeignMac x y allowed ∧ m.NoForeignMac x y allowed
  | .pair a b => a.NoForeignMac x y allowed ∧ b.NoForeignMac x y allowed
  | .hash t => t.NoForeignMac x y allowed
  | .hkdf s h => s.NoForeignMac x y allowed ∧ h.NoForeignMac x y allowed
  | .sign _ m => m.NoForeignMac x y allowed
  | .senc k pt => k.NoForeignMac x y allowed ∧ pt.NoForeignMac x y allowed
  | .didDoc _ pk => pk.NoForeignMac x y allowed
  | _ => True

/-- Every Dolev-Yao derivable term preserves `NoForeignMac` whenever the session secrets `(x, y)`
satisfy `SessionSafe`. -/
theorem dyKnows_noForeignMac {x y : DHExponent} {allowed : Set (DYTerm × DYTerm)} {K : Set DYTerm}
    (hsafe : ∀ t ∈ K, t.SessionSafe x y ∅)
    (hmac : ∀ t ∈ K, t.NoForeignMac x y allowed)
    {t : DYTerm} (hk : DYKnows K t) :
    t.NoForeignMac x y allowed := by
  induction hk with
  | base h => exact hmac _ h
  | principal _ => trivial
  | bytes _ => trivial
  | ssiExt _ => trivial
  | vcBody _ _ _ => trivial
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | hash _ ih => exact ih
  | dhPub _ _ => trivial
  | dhSharedLeft _ _ _ _ => trivial
  | dhSharedRight _ _ _ _ => trivial
  | hkdf _ _ ihs ihh => exact ⟨ihs, ihh⟩
  | pubKey _ _ => trivial
  | sign _ _ _ ihm => exact ihm
  | senc _ _ ihk ihp => exact ⟨ihk, ihp⟩
  | sdec _ _ ihc _ => exact ihc.2
  | mac hkk _ ihk ihm =>
    refine ⟨?_, ihk, ihm⟩
    intro h heq
    have hkSafe := dyKnows_sessionSafe hsafe hkk
    rw [heq] at hkSafe
    exact absurd rfl hkSafe.1
  | didDoc _ _ _ ihp => exact ihp

/-! ### Network Protocol LTS (`dolevYaoLTS`) -/

/-- Distributed Ledger Root-of-Trust registry (`main.tex:63, 88-89, 197, 305`). -/
structure LedgerRegistry where
  /-- Immutable ledger mapping from registered DID to its authentication key pair identifier. -/
  didKey : PrincipalId → Option SigningKeyId
  /-- Set of trusted VC Issuers (`main.tex:197`). -/
  trustedIssuers : Set PrincipalId
  /-- Set of trusted DIDs for DID authentication mode (`main.tex:305, 307`). -/
  trustedDIDs : Set PrincipalId

/-- Distinct DIDs registered on the ledger hold distinct identity key pairs (`main.tex:45, 88`). -/
def LedgerRegistry.UniqueKeyBinding (L : LedgerRegistry) : Prop :=
  ∀ d₁ d₂ sk, L.didKey d₁ = some sk → L.didKey d₂ = some sk → d₁ = d₂

/-- Recorded network traffic, compromise history, honest protocol signatures/MACs, DID resolutions,
and completed authentications. -/
structure NetworkLog where
  /-- All symbolic messages observed on the network. -/
  traffic : Set DYTerm
  /-- Long-term identity signing keys compromised by the attacker. -/
  compromisedKeys : Set SigningKeyId
  /-- Ephemeral Diffie-Hellman exponents compromised by the attacker. -/
  compromisedDH : Set DHExponent
  /-- Verifiable Credentials genuinely issued by honest issuers `(issuer, subject, claims)`. -/
  issuedVCs : Set (PrincipalId × PrincipalId × List Byte)
  /-- Honest server `DIDVerify` events `(serverDID, clientExt, serverReqExt, transcriptHash)`. -/
  serverSigned : Set (PrincipalId × Option SSIParameters × Option SSIParameters × DYTerm)
  /-- Honest client `DIDVerify` events `(clientDID, clientExt, serverReqExt, transcriptHash)`. -/
  clientSigned : Set (PrincipalId × Option SSIParameters × Option SSIParameters × DYTerm)
  /-- Honest `Finished` MAC events `(gx, gy, clientExt, serverReqExt, macPayload)`. -/
  finishedMacs :
    Set (DHExponent × DHExponent × Option SSIParameters × Option SSIParameters × DYTerm)
  /-- Confidential post-`ServerHello` application nonces sent inside session `(gx, gy)`. -/
  protectedNonces : Set (DHExponent × DHExponent × NonceId)
  /-- DID Documents `(did, pk)` returned by the DID resolution process. -/
  resolvedDocs : Set (PrincipalId × DYTerm)
  /-- Honest client acceptances of server authentication
  `(client, serverDID, mode, clientExt, serverReqExt, transcriptHash)`. -/
  serverAccepted :
    Set (PrincipalId × PrincipalId × IdentityAuthKind × Option SSIParameters ×
         Option SSIParameters × DYTerm)
  /-- Honest server acceptances of client authentication
  `(server, clientDID, mode, clientExt, serverReqExt, cliTranscriptHash)`. -/
  clientAccepted :
    Set (PrincipalId × PrincipalId × IdentityAuthKind × Option SSIParameters ×
         Option SSIParameters × DYTerm)

/-- Initial empty network state before any protocol messages or compromises occur. -/
def initialNetworkLog : NetworkLog where
  traffic := ∅
  compromisedKeys := ∅
  compromisedDH := ∅
  issuedVCs := ∅
  serverSigned := ∅
  clientSigned := ∅
  finishedMacs := ∅
  protectedNonces := ∅
  resolvedDocs := ∅
  serverAccepted := ∅
  clientAccepted := ∅

/-- State update produced when honest server `srv` sends its post-`ServerHello` SSI flight. -/
def serverRespondLog (log : NetworkLog) (srv : PrincipalId) (gx gy : DHExponent)
    (cExt sReq : Option SSIParameters) (idMsg : DYTerm) (appSecret : NonceId)
    (skS : SigningKeyId) : NetworkLog :=
  let trHash := DYTerm.hash (serverAuthTranscript cExt gx gy sReq idMsg)
  { log with
    traffic := log.traffic ∪ {.dhPub gy, serverEncFlight cExt sReq gx gy idMsg appSecret skS}
    serverSigned := log.serverSigned ∪ {(srv, cExt, sReq, trHash)}
    finishedMacs := log.finishedMacs ∪ {(gx, gy, cExt, sReq, trHash)}
    protectedNonces := log.protectedNonces ∪ {(gx, gy, appSecret)} }

/-- State update produced when honest client `cli` sends its encrypted SSI authentication flight. -/
def clientSendAuthLog (log : NetworkLog) (cli : PrincipalId) (gx gy : DHExponent)
    (cExt sReq : Option SSIParameters) (srvIdMsg srvSig srvFin cliIdMsg : DYTerm)
    (skC : SigningKeyId) : NetworkLog :=
  let cliTrHash := DYTerm.hash (clientAuthTranscript
    (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg)
  { log with
    traffic := log.traffic ∪
      {clientEncFlight cExt sReq gx gy srvIdMsg srvSig srvFin cliIdMsg skC}
    clientSigned := log.clientSigned ∪ {(cli, cExt, sReq, cliTrHash)}
    finishedMacs := log.finishedMacs ∪ {(gx, gy, cExt, sReq, cliTrHash)} }

/-- Protocol and Dolev-Yao adversary actions labelling transitions in `dolevYaoLTS`. -/
inductive ProtocolAction where
  | issueVC (issuer subject : PrincipalId) (claims : List Byte)
  | clientHello (client : PrincipalId) (gx : DHExponent) (cExt : Option SSIParameters)
  | serverRespondSSI (server : PrincipalId) (gx gy : DHExponent)
      (cExt sReq : Option SSIParameters) (idMsg : DYTerm) (appSecret : NonceId)
  | clientSendSSIAuth (client : PrincipalId) (gx gy : DHExponent)
      (cExt sReq : Option SSIParameters) (srvIdMsg srvSig srvFin cliIdMsg : DYTerm)
  | resolveDIDAuthenticated (did : PrincipalId)
  | resolveDIDInClear (did : PrincipalId) (pk : DYTerm)
  | clientVerifyServerVC (client issuer server : PrincipalId) (claims : List Byte)
      (gx gy : DHExponent) (cExt sReq : Option SSIParameters) (skResolved : SigningKeyId)
  | clientVerifyServerDID (client server : PrincipalId) (gx gy : DHExponent)
      (cExt sReq : Option SSIParameters) (skResolved : SigningKeyId)
  | serverVerifyClientSSI (server client : PrincipalId) (mode : IdentityAuthKind)
      (gx gy : DHExponent) (cExt sReq : Option SSIParameters)
      (srvIdMsg srvSig srvFin cliIdMsg : DYTerm) (skResolved : SigningKeyId)
  | compromiseLongTermKey (sk : SigningKeyId)
  | compromiseEphemeralDH (e : DHExponent)
  | attackerInject (m : DYTerm)

/-- One-step transition relation of the SSI-TLS 1.3 protocol under a Dolev-Yao network attacker
(`main.tex:319-333`). When `dltAuth = true`, DID resolution authenticates the DLT node
(X.509-TLS or HMAC, `main.tex:331-332`); when `dltAuth = false`, DID resolution runs in clear
(`main.tex:330`). -/
inductive ProtocolStep (dltAuth : Bool) (L : LedgerRegistry) :
    NetworkLog → ProtocolAction → NetworkLog → Prop where
  | issueVC (log : NetworkLog) (iss subj : PrincipalId) (claims : List Byte) (skI : SigningKeyId)
      (hkey : L.didKey iss = some skI) :
      ProtocolStep dltAuth L log (.issueVC iss subj claims)
        { log with
          traffic := log.traffic ∪ {vcTerm iss subj claims skI}
          issuedVCs := log.issuedVCs ∪ {(iss, subj, claims)} }
  | clientHello (log : NetworkLog) (cli : PrincipalId) (gx : DHExponent)
      (cExt : Option SSIParameters) :
      ProtocolStep dltAuth L log (.clientHello cli gx cExt)
        { log with traffic := log.traffic ∪ {.pair (optExtTerm cExt) (.dhPub gx)} }
  | serverRespondSSI (log : NetworkLog) (srv : PrincipalId) (gx gy : DHExponent)
      (cExt sReq : Option SSIParameters) (idMsg : DYTerm) (appSecret : NonceId)
      (skS : SigningKeyId)
      (hkey : L.didKey srv = some skS)
      (hid : DYKnows log.traffic idMsg)
      (hfresh : ∀ e₁ e₂, (e₁, e₂, appSecret) ∉ log.protectedNonces) :
      ProtocolStep dltAuth L log (.serverRespondSSI srv gx gy cExt sReq idMsg appSecret)
        (serverRespondLog log srv gx gy cExt sReq idMsg appSecret skS)
  | clientSendSSIAuth (log : NetworkLog) (cli : PrincipalId) (gx gy : DHExponent)
      (cExt sReq : Option SSIParameters) (srvIdMsg srvSig srvFin cliIdMsg : DYTerm)
      (skC : SigningKeyId)
      (hkey : L.didKey cli = some skC)
      (hsrv : DYKnows log.traffic srvIdMsg)
      (hsig : DYKnows log.traffic srvSig)
      (hfin : DYKnows log.traffic srvFin)
      (hcli : DYKnows log.traffic cliIdMsg) :
      ProtocolStep dltAuth L log
        (.clientSendSSIAuth cli gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg)
        (clientSendAuthLog log cli gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg skC)
  | resolveDIDAuthenticated (log : NetworkLog) (did : PrincipalId) (sk : SigningKeyId)
      (hkey : L.didKey did = some sk) :
      ProtocolStep dltAuth L log (.resolveDIDAuthenticated did)
        { log with
          traffic := log.traffic ∪ {.didDoc did (.pubKey sk)}
          resolvedDocs := log.resolvedDocs ∪ {(did, .pubKey sk)} }
  | resolveDIDInClear (log : NetworkLog) (did : PrincipalId) (pk : DYTerm)
      (hclear : dltAuth = false)
      (hdoc : DYKnows log.traffic (.didDoc did pk)) :
      ProtocolStep dltAuth L log (.resolveDIDInClear did pk)
        { log with resolvedDocs := log.resolvedDocs ∪ {(did, pk)} }
  | clientVerifyServerVC (log : NetworkLog) (cli iss srv : PrincipalId) (claims : List Byte)
      (gx gy : DHExponent) (cExt sReq : Option SSIParameters)
      (skI skResolved : SigningKeyId)
      (hissTrusted : iss ∈ L.trustedIssuers)
      (hissKey : L.didKey iss = some skI)
      (hvc : DYKnows log.traffic (vcTerm iss srv claims skI))
      (hres : (srv, .pubKey skResolved) ∈ log.resolvedDocs)
      (hdig : DYKnows log.traffic
        (.sign skResolved (didVerifyTerm .serverDIDVerify
          (.hash (serverAuthTranscript cExt gx gy sReq (vcTerm iss srv claims skI))))))
      (hfin : DYKnows log.traffic
        (.mac (sessionKeyTerm cExt gx gy)
          (.hash (serverAuthTranscript cExt gx gy sReq (vcTerm iss srv claims skI))))) :
      ProtocolStep dltAuth L log
        (.clientVerifyServerVC cli iss srv claims gx gy cExt sReq skResolved)
        { log with
          serverAccepted := log.serverAccepted ∪
            {(cli, srv, .vc, cExt, sReq,
              .hash (serverAuthTranscript cExt gx gy sReq (vcTerm iss srv claims skI)))} }
  | clientVerifyServerDID (log : NetworkLog) (cli srv : PrincipalId) (gx gy : DHExponent)
      (cExt sReq : Option SSIParameters) (skResolved : SigningKeyId)
      (htrusted : srv ∈ L.trustedDIDs)
      (hres : (srv, .pubKey skResolved) ∈ log.resolvedDocs)
      (hdig : DYKnows log.traffic
        (.sign skResolved (didVerifyTerm .serverDIDVerify
          (.hash (serverAuthTranscript cExt gx gy sReq (.principal srv))))))
      (hfin : DYKnows log.traffic
        (.mac (sessionKeyTerm cExt gx gy)
          (.hash (serverAuthTranscript cExt gx gy sReq (.principal srv))))) :
      ProtocolStep dltAuth L log (.clientVerifyServerDID cli srv gx gy cExt sReq skResolved)
        { log with
          serverAccepted := log.serverAccepted ∪
            {(cli, srv, .did, cExt, sReq,
              .hash (serverAuthTranscript cExt gx gy sReq (.principal srv)))} }
  | serverVerifyClientSSI (log : NetworkLog) (srv cli : PrincipalId) (mode : IdentityAuthKind)
      (gx gy : DHExponent) (cExt sReq : Option SSIParameters)
      (srvIdMsg srvSig srvFin cliIdMsg : DYTerm) (skResolved : SigningKeyId)
      (hssi : mode = .vc ∨ mode = .did)
      (hres : (cli, .pubKey skResolved) ∈ log.resolvedDocs)
      (hdig : DYKnows log.traffic
        (.sign skResolved (didVerifyTerm .clientDIDVerify
          (.hash (clientAuthTranscript
            (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg)))))
      (hfin : DYKnows log.traffic
        (.mac (sessionKeyTerm cExt gx gy)
          (.hash (clientAuthTranscript
            (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg)))) :
      ProtocolStep dltAuth L log
        (.serverVerifyClientSSI srv cli mode gx gy cExt sReq
          srvIdMsg srvSig srvFin cliIdMsg skResolved)
        { log with
          clientAccepted := log.clientAccepted ∪
            {(srv, cli, mode, cExt, sReq,
              .hash (clientAuthTranscript
                (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg))} }
  | compromiseLongTermKey (log : NetworkLog) (sk : SigningKeyId) :
      ProtocolStep dltAuth L log (.compromiseLongTermKey sk)
        { log with
          traffic := log.traffic ∪ {.sigKey sk}
          compromisedKeys := log.compromisedKeys ∪ {sk} }
  | compromiseEphemeralDH (log : NetworkLog) (e : DHExponent) :
      ProtocolStep dltAuth L log (.compromiseEphemeralDH e)
        { log with
          traffic := log.traffic ∪ {.dhSec e}
          compromisedDH := log.compromisedDH ∪ {e} }
  | attackerInject (log : NetworkLog) (m : DYTerm) (hm : DYKnows log.traffic m) :
      ProtocolStep dltAuth L log (.attackerInject m)
        { log with traffic := log.traffic ∪ {m} }

/-- The canonical `Cslib.LTS` modelling the SSI-TLS 1.3 protocol under a Dolev-Yao network
adversary (`main.tex:319-333`). -/
def dolevYaoLTS (dltAuth : Bool) (L : LedgerRegistry) : LTS NetworkLog ProtocolAction where
  Tr := ProtocolStep dltAuth L

/-! ### Security Proofs via `Cslib.LTS.mtrInv_of_trInv` -/

private def pfsInv (x y : DHExponent) (S : Set NonceId) (log : NetworkLog) : Prop :=
  x ∉ log.compromisedDH →
  y ∉ log.compromisedDH →
  (∀ n ∈ S, ∀ e₁ e₂, (e₁, e₂, n) ∈ log.protectedNonces →
    min e₁ e₂ = min x y ∧ max e₁ e₂ = max x y) →
  ∀ t ∈ log.traffic, t.SessionSafe x y S

private theorem pfsInv_step (dltAuth : Bool) (L : LedgerRegistry)
    (x y : DHExponent) (S : Set NonceId) :
    (dolevYaoLTS dltAuth L).TrInv (pfsInv x y S) := by
  intro log act log' htr hinv hx' hy' hprot' t ht
  change ProtocolStep dltAuth L log act log' at htr
  cases htr with
  | issueVC _ _ _ _ _ =>
    rcases ht with h | rfl
    · exact hinv hx' hy' hprot' t h
    · exact ⟨trivial, trivial⟩
  | clientHello _ _ cExt =>
    rcases ht with h | rfl
    · exact hinv hx' hy' hprot' t h
    · exact ⟨by cases cExt <;> trivial, trivial⟩
  | serverRespondSSI srv gx gy cExt sReq idMsg appSecret skS _ hid _ =>
    have hprot : ∀ n ∈ S, ∀ e₁ e₂, (e₁, e₂, n) ∈ log.protectedNonces →
        min e₁ e₂ = min x y ∧ max e₁ e₂ = max x y :=
      fun n hn e₁ e₂ hm => hprot' n hn e₁ e₂ (Or.inl hm)
    have hsafeLog : ∀ u ∈ log.traffic, u.SessionSafe x y S := hinv hx' hy' hprot
    rcases ht with h | (rfl | rfl)
    · exact hsafeLog t h
    · trivial
    · by_cases hxy : min gx gy = min x y ∧ max gx gy = max x y
      · left
        exact ⟨helloTranscript cExt gx gy, by simp [sessionKeyTerm, mkDHShared, hxy.1, hxy.2]⟩
      · right
        have hidSafe := dyKnows_sessionSafe hsafeLog hid
        have hcExtS : (optExtTerm cExt).SessionSafe x y S := by cases cExt <;> trivial
        have hsReqS : (optExtTerm sReq).SessionSafe x y S := by cases sReq <;> trivial
        have htrSafe : (DYTerm.hash (serverAuthTranscript cExt gx gy sReq idMsg)).SessionSafe
            x y S := ⟨⟨hcExtS, trivial, trivial⟩, hsReqS, hidSafe⟩
        have hskSafe : (sessionKeyTerm cExt gx gy).SessionSafe x y S := by
          refine ⟨?_, hxy, ⟨hcExtS, trivial, trivial⟩⟩
          intro heq
          simp only [mkDHShared, DYTerm.dhShared.injEq] at heq
          exact hxy heq
        have happNotMem : appSecret ∉ S := fun hmem =>
          hxy (hprot' appSecret hmem gx gy (Or.inr rfl))
        exact ⟨hskSafe, hsReqS, hidSafe, ⟨trivial, htrSafe⟩,
          Or.inr ⟨hskSafe, htrSafe⟩, happNotMem⟩
  | clientSendSSIAuth cli gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg skC _
      hsrv hsig hfin hcli =>
    have hsafeLog := hinv hx' hy' hprot'
    rcases ht with h | rfl
    · exact hsafeLog t h
    · by_cases hxy : min gx gy = min x y ∧ max gx gy = max x y
      · left
        refine ⟨helloTranscript cExt gx gy, ?_⟩
        simp [sessionKeyTerm, mkDHShared, hxy.1, hxy.2]
      · right
        have hcExtS : (optExtTerm cExt).SessionSafe x y S := by cases cExt <;> trivial
        have hsReqS : (optExtTerm sReq).SessionSafe x y S := by cases sReq <;> trivial
        have hskSafe : (sessionKeyTerm cExt gx gy).SessionSafe x y S := by
          refine ⟨?_, hxy, ⟨hcExtS, trivial, trivial⟩⟩
          intro heq
          simp only [mkDHShared, DYTerm.dhShared.injEq] at heq
          exact hxy heq
        have hsrvSafe := dyKnows_sessionSafe hsafeLog hsrv
        have hsigSafe := dyKnows_sessionSafe hsafeLog hsig
        have hfinSafe := dyKnows_sessionSafe hsafeLog hfin
        have hcliSafe := dyKnows_sessionSafe hsafeLog hcli
        have htrSafe : (DYTerm.hash (clientAuthTranscript
            (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg)).SessionSafe
            x y S := ⟨⟨⟨hcExtS, trivial, trivial⟩, hsReqS, hsrvSafe⟩, hsigSafe, hfinSafe, hcliSafe⟩
        exact ⟨hskSafe, hcliSafe, ⟨trivial, htrSafe⟩, Or.inr ⟨hskSafe, htrSafe⟩⟩
  | resolveDIDAuthenticated _ _ _ =>
    rcases ht with h | rfl
    · exact hinv hx' hy' hprot' t h
    · trivial
  | compromiseLongTermKey _ =>
    rcases ht with h | rfl
    · exact hinv hx' hy' hprot' t h
    · trivial
  | compromiseEphemeralDH e =>
    have hx : x ∉ log.compromisedDH := fun hm => hx' (Or.inl hm)
    have hy : y ∉ log.compromisedDH := fun hm => hy' (Or.inl hm)
    rcases ht with h | rfl
    · exact hinv hx hy hprot' t h
    · exact ⟨fun heq => hx' (Or.inr heq.symm), fun heq => hy' (Or.inr heq.symm)⟩
  | attackerInject _ hm =>
    rcases ht with h | rfl
    · exact hinv hx' hy' hprot' t h
    · exact dyKnows_sessionSafe (hinv hx' hy' hprot') hm
  | _ => exact hinv hx' hy' hprot' t ht

/-- **Theorem 6.1 — Perfect Forward Secrecy and Post-`ServerHello` Confidentiality
(`main.tex:324`)**: In any reachable Dolev-Yao trace — even after arbitrary compromises of
long-term identity signing keys `sk_id` — if a session's ephemeral DH exponents `(x, y)` remain
uncompromised and `appSecret` is used only inside that session's encrypted channel, then the
attacker cannot derive the DH shared secret `g^{xy}`, any HKDF session key `HKDF(g^{xy}, h)`,
or the encrypted payload `appSecret`. -/
theorem perfect_forward_secrecy (dltAuth : Bool) (L : LedgerRegistry)
    (μs : List ProtocolAction) (log : NetworkLog)
    (hm : (dolevYaoLTS dltAuth L).MTr initialNetworkLog μs log)
    (x y : DHExponent) (appSecret : NonceId)
    (hx : x ∉ log.compromisedDH) (hy : y ∉ log.compromisedDH)
    (hprot : ∀ e₁ e₂, (e₁, e₂, appSecret) ∈ log.protectedNonces →
      min e₁ e₂ = min x y ∧ max e₁ e₂ = max x y) :
    ¬DYKnows log.traffic (mkDHShared x y) ∧
    (∀ h, ¬DYKnows log.traffic (.hkdf (mkDHShared x y) h)) ∧
    ¬DYKnows log.traffic (.nonce appSecret) := by
  have hinit : pfsInv x y {appSecret} initialNetworkLog := fun _ _ _ _ h => False.elim h
  have hsafe := LTS.mtrInv_of_trInv (pfsInv_step dltAuth L x y {appSecret}) _ _ _ hm hinit
    hx hy (fun n hn => by rw [Set.mem_singleton_iff.mp hn]; exact hprot)
  refine ⟨?_, ?_, ?_⟩
  · intro hkd
    exact (dyKnows_sessionSafe hsafe hkd) ⟨rfl, rfl⟩
  · intro h hkk
    exact (dyKnows_sessionSafe hsafe hkk).1 rfl
  · intro hkn
    exact (dyKnows_sessionSafe hsafe hkn) rfl

/-- Set of messages legitimately signed by an honest principal owning `sk` in `log`. -/
def honestSignedMessages (L : LedgerRegistry) (sk : SigningKeyId) (log : NetworkLog) : Set DYTerm :=
  { m | (∃ iss subj claims, L.didKey iss = some sk ∧ (iss, subj, claims) ∈ log.issuedVCs ∧
          m = .vcBody iss subj claims) ∨
        (∃ srv cExt sReq trHash, L.didKey srv = some sk ∧
          (srv, cExt, sReq, trHash) ∈ log.serverSigned ∧
          m = didVerifyTerm .serverDIDVerify trHash) ∨
        (∃ cli cExt sReq trHash, L.didKey cli = some sk ∧
          (cli, cExt, sReq, trHash) ∈ log.clientSigned ∧
          m = didVerifyTerm .clientDIDVerify trHash) }

private theorem honestSignedMessages_mono {L : LedgerRegistry} {sk : SigningKeyId}
    {log log' : NetworkLog}
    (hvc : log.issuedVCs ⊆ log'.issuedVCs)
    (hsrv : log.serverSigned ⊆ log'.serverSigned)
    (hcli : log.clientSigned ⊆ log'.clientSigned) :
    honestSignedMessages L sk log ⊆ honestSignedMessages L sk log' := by
  intro m hm
  rcases hm with ⟨i, s, c, hk, hmem, rfl⟩ | ⟨s, ce, sr, th, hk, hmem, rfl⟩ |
      ⟨c, ce, sr, th, hk, hmem, rfl⟩
  · exact Or.inl ⟨i, s, c, hk, hvc hmem, rfl⟩
  · exact Or.inr (Or.inl ⟨s, ce, sr, th, hk, hsrv hmem, rfl⟩)
  · exact Or.inr (Or.inr ⟨c, ce, sr, th, hk, hcli hmem, rfl⟩)

private theorem noForeignSig_mono {sk : SigningKeyId} {A B : Set DYTerm} (hsub : A ⊆ B)
    {t : DYTerm} (h : t.NoForeignSig sk A) : t.NoForeignSig sk B := by
  induction t with
  | sigKey k => exact h
  | sign k m ih => exact ⟨fun hk => hsub (h.1 hk), ih h.2⟩
  | pair a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | hash t ih => exact ih h
  | hkdf s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | senc k p ihk ihp => exact ⟨ihk h.1, ihp h.2⟩
  | mac k m ihk ihm => exact ⟨ihk h.1, ihm h.2⟩
  | didDoc _ p ih => exact ih h
  | _ => trivial

private def sigAuthInv (L : LedgerRegistry) (sk : SigningKeyId) (log : NetworkLog) : Prop :=
  sk ∉ log.compromisedKeys →
  ∀ t ∈ log.traffic, t.NoForeignSig sk (honestSignedMessages L sk log)

private theorem sigAuthInv_step (dltAuth : Bool) (L : LedgerRegistry) (sk : SigningKeyId) :
    (dolevYaoLTS dltAuth L).TrInv (sigAuthInv L sk) := by
  intro log act log' htr hinv hnotComp t ht
  change ProtocolStep dltAuth L log act log' at htr
  cases htr with
  | issueVC iss subj claims skI hkey =>
    have hsub := honestSignedMessages_mono (L := L) (sk := sk) (log := log)
      (log' := { log with
        traffic := log.traffic ∪ {vcTerm iss subj claims skI}
        issuedVCs := log.issuedVCs ∪ {(iss, subj, claims)} })
      (fun _ h => Or.inl h) (fun _ h => h) (fun _ h => h)
    rcases ht with h | rfl
    · exact noForeignSig_mono hsub (hinv hnotComp t h)
    · refine ⟨trivial, fun heq => ?_, trivial⟩
      subst heq
      exact Or.inl ⟨iss, subj, claims, hkey, Or.inr rfl, rfl⟩
  | clientHello _ _ cExt =>
    rcases ht with h | rfl
    · exact hinv hnotComp t h
    · exact ⟨by cases cExt <;> trivial, trivial⟩
  | serverRespondSSI srv gx gy cExt sReq idMsg appSecret skS hkey hid _ =>
    let A := honestSignedMessages L sk
      (serverRespondLog log srv gx gy cExt sReq idMsg appSecret skS)
    have hsub : honestSignedMessages L sk log ⊆ A :=
      honestSignedMessages_mono (fun _ h => h) (fun _ h => Or.inl h) (fun _ h => h)
    have hlog := hinv hnotComp
    rcases ht with h | (rfl | rfl)
    · exact noForeignSig_mono hsub (hlog t h)
    · trivial
    · have hidNF := noForeignSig_mono hsub (dyKnows_noForeignSig hlog hid)
      have hcExtNF : (optExtTerm cExt).NoForeignSig sk A := by cases cExt <;> trivial
      have hsReqNF : (optExtTerm sReq).NoForeignSig sk A := by cases sReq <;> trivial
      have hskNF : (sessionKeyTerm cExt gx gy).NoForeignSig sk A :=
        ⟨trivial, hcExtNF, trivial, trivial⟩
      have htrNF : (DYTerm.hash (serverAuthTranscript cExt gx gy sReq idMsg)).NoForeignSig sk A :=
        ⟨⟨hcExtNF, trivial, trivial⟩, hsReqNF, hidNF⟩
      refine ⟨hskNF, hsReqNF, hidNF, ⟨?_, trivial, htrNF⟩, ⟨hskNF, htrNF⟩, trivial⟩
      intro heq
      subst heq
      exact Or.inr (Or.inl ⟨srv, cExt, sReq,
        .hash (serverAuthTranscript cExt gx gy sReq idMsg), hkey, Or.inr rfl, rfl⟩)
  | clientSendSSIAuth cli gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg skC hkey
      hsrv hsig hfin hcli =>
    let A := honestSignedMessages L sk
      (clientSendAuthLog log cli gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg skC)
    have hsub : honestSignedMessages L sk log ⊆ A :=
      honestSignedMessages_mono (fun _ h => h) (fun _ h => h) (fun _ h => Or.inl h)
    have hlog := hinv hnotComp
    rcases ht with h | rfl
    · exact noForeignSig_mono hsub (hlog t h)
    · have hsrvNF := noForeignSig_mono hsub (dyKnows_noForeignSig hlog hsrv)
      have hsigNF := noForeignSig_mono hsub (dyKnows_noForeignSig hlog hsig)
      have hfinNF := noForeignSig_mono hsub (dyKnows_noForeignSig hlog hfin)
      have hcliNF := noForeignSig_mono hsub (dyKnows_noForeignSig hlog hcli)
      have hcExtNF : (optExtTerm cExt).NoForeignSig sk A := by cases cExt <;> trivial
      have hsReqNF : (optExtTerm sReq).NoForeignSig sk A := by cases sReq <;> trivial
      have hskNF : (sessionKeyTerm cExt gx gy).NoForeignSig sk A :=
        ⟨trivial, hcExtNF, trivial, trivial⟩
      have htrNF : (DYTerm.hash (clientAuthTranscript
          (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg)).NoForeignSig
          sk A :=
        ⟨⟨⟨hcExtNF, trivial, trivial⟩, hsReqNF, hsrvNF⟩, hsigNF, hfinNF, hcliNF⟩
      refine ⟨hskNF, hcliNF, ⟨?_, trivial, htrNF⟩, ⟨hskNF, htrNF⟩⟩
      intro heq
      subst heq
      exact Or.inr (Or.inr ⟨cli, cExt, sReq, .hash (clientAuthTranscript
        (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg),
        hkey, Or.inr rfl, rfl⟩)
  | resolveDIDAuthenticated _ _ _ =>
    rcases ht with h | rfl
    · exact hinv hnotComp t h
    · trivial
  | compromiseLongTermKey _ =>
    have hnot : sk ∉ log.compromisedKeys := fun hm => hnotComp (Or.inl hm)
    rcases ht with h | rfl
    · exact hinv hnot t h
    · exact fun heq => hnotComp (Or.inr heq.symm)
  | compromiseEphemeralDH _ =>
    rcases ht with h | rfl
    · exact hinv hnotComp t h
    · trivial
  | attackerInject _ hm =>
    rcases ht with h | rfl
    · exact hinv hnotComp t h
    · exact dyKnows_noForeignSig (hinv hnotComp) hm
  | _ => exact hinv hnotComp t ht

/-- Under an authenticated DLT channel (`dltAuth = true`), every resolved DID Document matches the
immutable ledger record. -/
def AuthenticResolutionInv (L : LedgerRegistry) (log : NetworkLog) : Prop :=
  ∀ did pk, (did, pk) ∈ log.resolvedDocs → ∃ sk, L.didKey did = some sk ∧ pk = .pubKey sk

private theorem authenticResolutionInv_step (L : LedgerRegistry) :
    (dolevYaoLTS true L).TrInv (AuthenticResolutionInv L) := by
  intro log act log' htr hinv did pk hmem
  change ProtocolStep true L log act log' at htr
  cases htr with
  | resolveDIDAuthenticated d sk hkey =>
    rcases hmem with h | heq
    · exact hinv did pk h
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨sk, hkey, rfl⟩
  | resolveDIDInClear _ _ hclear _ => cases hclear
  | _ => exact hinv did pk hmem

/-- Every reachable state with `dltAuth = true` preserves authentic DID resolution. -/
theorem authentic_resolution_of_dltAuth (L : LedgerRegistry) (μs : List ProtocolAction)
    (log : NetworkLog) (hm : (dolevYaoLTS true L).MTr initialNetworkLog μs log) :
    AuthenticResolutionInv L log :=
  LTS.mtrInv_of_trInv (authenticResolutionInv_step L) _ _ _ hm (fun _ _ h => False.elim h)

private def serverAuthAgreementInv (L : LedgerRegistry) (log : NetworkLog) : Prop :=
  AuthenticResolutionInv L log ∧
  (∀ sk, sigAuthInv L sk log) ∧
  (∀ srv cExt sReq trHash, (srv, cExt, sReq, trHash) ∈ log.serverSigned →
    ∃ gx gy idMsg, trHash = .hash (serverAuthTranscript cExt gx gy sReq idMsg)) ∧
  (∀ cli srv mode cExt sReq trHash,
    (cli, srv, mode, cExt, sReq, trHash) ∈ log.serverAccepted →
    ∀ skS, L.didKey srv = some skS → skS ∉ log.compromisedKeys →
      (srv, cExt, sReq, trHash) ∈ log.serverSigned)

private theorem serverAuth_of_dig {L : LedgerRegistry} {log : NetworkLog}
    (huniq : L.UniqueKeyBinding)
    (hresInv : AuthenticResolutionInv L log)
    (hsigInv : ∀ sk, sigAuthInv L sk log)
    (htrInv : ∀ srv cExt sReq trHash, (srv, cExt, sReq, trHash) ∈ log.serverSigned →
      ∃ gx gy idMsg, trHash = .hash (serverAuthTranscript cExt gx gy sReq idMsg))
    {srv : PrincipalId} {gx gy : DHExponent} {cExt sReq : Option SSIParameters}
    {idMsg : DYTerm} {skResolved skS : SigningKeyId}
    (hres : (srv, .pubKey skResolved) ∈ log.resolvedDocs)
    (hdig : DYKnows log.traffic
      (.sign skResolved (didVerifyTerm .serverDIDVerify
        (.hash (serverAuthTranscript cExt gx gy sReq idMsg)))))
    (hk : L.didKey srv = some skS) (hnc : skS ∉ log.compromisedKeys) :
    (srv, cExt, sReq, .hash (serverAuthTranscript cExt gx gy sReq idMsg)) ∈ log.serverSigned := by
  obtain ⟨skAuth, hauthKey, hpkEq⟩ := hresInv srv (.pubKey skResolved) hres
  have hsk1 : skAuth = skS := Option.some.inj (hauthKey.symm.trans hk)
  have hsk2 : skResolved = skAuth := DYTerm.pubKey.inj hpkEq
  subst hsk1
  subst hsk2
  have hnf := dyKnows_noForeignSig (hsigInv skResolved hnc) hdig
  rcases hnf.1 rfl with ⟨_, _, _, _, _, heqMsg⟩ |
      ⟨srv', cExt', sReq', trHash', hk', hmem', heqMsg⟩ |
      ⟨_, _, _, _, _, _, heqMsg⟩
  · simp [didVerifyTerm] at heqMsg
  · have hsEq : srv' = srv := huniq srv' srv skResolved hk' hk
    have htrEq : trHash' = .hash (serverAuthTranscript cExt gx gy sReq idMsg) :=
      (didVerifyTerm_injective heqMsg).2.symm
    obtain ⟨gx', gy', id', htr'⟩ := htrInv srv' cExt' sReq' trHash' hmem'
    have htrEq2 : serverAuthTranscript cExt' gx' gy' sReq' id' =
        serverAuthTranscript cExt gx gy sReq idMsg :=
      DYTerm.hash.inj (htr'.symm.trans htrEq)
    obtain ⟨hcEq, _, _, hsReqEq, _⟩ := serverAuthTranscript_injective htrEq2
    subst hsEq; subst hcEq; subst hsReqEq; subst htrEq
    exact hmem'
  · exact absurd (didVerifyTerm_injective heqMsg).1 (by decide)

private theorem serverAuthAgreementInv_step (L : LedgerRegistry) (huniq : L.UniqueKeyBinding) :
    (dolevYaoLTS true L).TrInv (serverAuthAgreementInv L) := by
  intro log act log' htr ⟨hresInv, hsigInv, htrInv, haccInv⟩
  have hres' := authenticResolutionInv_step L log act log' htr hresInv
  have hsig' : ∀ sk, sigAuthInv L sk log' := fun sk => sigAuthInv_step true L sk log act log' htr
    (hsigInv sk)
  change ProtocolStep true L log act log' at htr
  cases htr with
  | serverRespondSSI srv gx gy cExt sReq idMsg appSecret skS _ _ _ =>
    refine ⟨hres', hsig', ?_, ?_⟩
    · intro s ce sr th hmem
      rcases hmem with h | heq
      · exact htrInv s ce sr th h
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨gx, gy, idMsg, rfl⟩
    · intro c s m ce sr th hm skS' hk hnc
      exact Or.inl (haccInv c s m ce sr th hm skS' hk hnc)
  | clientVerifyServerVC cli iss srv claims gx gy cExt sReq skI skResolved
      _ _ _ hres hdig _ =>
    refine ⟨hres', hsig', htrInv, ?_⟩
    intro c s m ce sr th hmem skS hk hnc
    rcases hmem with h | heq
    · exact haccInv c s m ce sr th h skS hk hnc
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact serverAuth_of_dig huniq hresInv hsigInv htrInv hres hdig hk hnc
  | clientVerifyServerDID cli srv gx gy cExt sReq skResolved _ hres hdig _ =>
    refine ⟨hres', hsig', htrInv, ?_⟩
    intro c s m ce sr th hmem skS hk hnc
    rcases hmem with h | heq
    · exact haccInv c s m ce sr th h skS hk hnc
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact serverAuth_of_dig huniq hresInv hsigInv htrInv hres hdig hk hnc
  | compromiseLongTermKey _ =>
    refine ⟨hres', hsig', htrInv, ?_⟩
    intro c s m ce sr th hm skS hk hnc
    exact haccInv c s m ce sr th hm skS hk (fun h => hnc (Or.inl h))
  | _ => exact ⟨hres', hsig', htrInv, haccInv⟩

/-- **Theorem 6.2 — Server Entity Authentication & Non-Impersonation under Authenticated DLT
(VC & DID modes, `main.tex:307, 325-326, 328, 331`)**: With an authenticated DLT channel
(`dltAuth = true`) and unique ledger key binding, whenever an honest client accepts server
authentication for `srv` (in either VC or DID mode) with transcript `trHash` and extensions
`(cExt, sReq)` and `srv`'s long-term key `skS` is uncompromised, the honest server `srv` must
have genuinely signed that exact transcript (authenticating both `srv` and the `ssi_parameters`
in `ClientHello` and `SSIRequest`). -/
theorem server_authentication_authenticated_dlt (L : LedgerRegistry)
    (huniq : L.UniqueKeyBinding) (μs : List ProtocolAction) (log : NetworkLog)
    (hm : (dolevYaoLTS true L).MTr initialNetworkLog μs log)
    {cli srv : PrincipalId} {mode : IdentityAuthKind}
    {cExt sReq : Option SSIParameters} {trHash : DYTerm} {skS : SigningKeyId}
    (hacc : (cli, srv, mode, cExt, sReq, trHash) ∈ log.serverAccepted)
    (hkey : L.didKey srv = some skS) (hnc : skS ∉ log.compromisedKeys) :
    (srv, cExt, sReq, trHash) ∈ log.serverSigned := by
  have hinit : serverAuthAgreementInv L initialNetworkLog :=
    ⟨fun _ _ h => False.elim h, fun _ _ _ h => False.elim h,
     fun _ _ _ _ h => False.elim h, fun _ _ _ _ _ _ h => False.elim h⟩
  exact (LTS.mtrInv_of_trInv (serverAuthAgreementInv_step L huniq) _ _ _ hm hinit).2.2.2
    cli srv mode cExt sReq trHash hacc skS hkey hnc

/-- Corollary of Theorem 6.2 specialized to VC authentication mode (`main.tex:197, 325-326`). -/
theorem server_authentication_vc_authenticated_dlt (L : LedgerRegistry)
    (huniq : L.UniqueKeyBinding) (μs : List ProtocolAction) (log : NetworkLog)
    (hm : (dolevYaoLTS true L).MTr initialNetworkLog μs log)
    {cli srv : PrincipalId} {cExt sReq : Option SSIParameters} {trHash : DYTerm}
    {skS : SigningKeyId}
    (hacc : (cli, srv, .vc, cExt, sReq, trHash) ∈ log.serverAccepted)
    (hkey : L.didKey srv = some skS) (hnc : skS ∉ log.compromisedKeys) :
    (srv, cExt, sReq, trHash) ∈ log.serverSigned :=
  server_authentication_authenticated_dlt L huniq μs log hm hacc hkey hnc

/-- Corollary of Theorem 6.2 specialized to DID authentication mode (`main.tex:307, 325-326`). -/
theorem server_authentication_did_authenticated_dlt (L : LedgerRegistry)
    (huniq : L.UniqueKeyBinding) (μs : List ProtocolAction) (log : NetworkLog)
    (hm : (dolevYaoLTS true L).MTr initialNetworkLog μs log)
    {cli srv : PrincipalId} {cExt sReq : Option SSIParameters} {trHash : DYTerm}
    {skS : SigningKeyId}
    (hacc : (cli, srv, .did, cExt, sReq, trHash) ∈ log.serverAccepted)
    (hkey : L.didKey srv = some skS) (hnc : skS ∉ log.compromisedKeys) :
    (srv, cExt, sReq, trHash) ∈ log.serverSigned :=
  server_authentication_authenticated_dlt L huniq μs log hm hacc hkey hnc

private def clientAuthAgreementInv (L : LedgerRegistry) (log : NetworkLog) : Prop :=
  AuthenticResolutionInv L log ∧
  (∀ sk, sigAuthInv L sk log) ∧
  (∀ cli cExt sReq cliTrHash, (cli, cExt, sReq, cliTrHash) ∈ log.clientSigned →
    ∃ gx gy srvIdMsg srvSig srvFin cliIdMsg,
      cliTrHash = .hash (clientAuthTranscript
        (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg)) ∧
  (∀ srv cli mode cExt sReq cliTrHash,
    (srv, cli, mode, cExt, sReq, cliTrHash) ∈ log.clientAccepted →
    ∀ skC, L.didKey cli = some skC → skC ∉ log.compromisedKeys →
      (cli, cExt, sReq, cliTrHash) ∈ log.clientSigned)

private theorem clientAuthAgreementInv_step (L : LedgerRegistry) (huniq : L.UniqueKeyBinding) :
    (dolevYaoLTS true L).TrInv (clientAuthAgreementInv L) := by
  intro log act log' htr ⟨hresInv, hsigInv, htrInv, haccInv⟩
  have hres' := authenticResolutionInv_step L log act log' htr hresInv
  have hsig' : ∀ sk, sigAuthInv L sk log' := fun sk => sigAuthInv_step true L sk log act log' htr
    (hsigInv sk)
  change ProtocolStep true L log act log' at htr
  cases htr with
  | clientSendSSIAuth cli gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg skC _ _ _ _ _ =>
    refine ⟨hres', hsig', ?_, ?_⟩
    · intro c ce sr th hmem
      rcases hmem with h | heq
      · exact htrInv c ce sr th h
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨gx, gy, srvIdMsg, srvSig, srvFin, cliIdMsg, rfl⟩
    · intro s c m ce sr th hm skC' hk hnc
      exact Or.inl (haccInv s c m ce sr th hm skC' hk hnc)
  | serverVerifyClientSSI srv cli mode gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg
      skResolved _ hres hdig _ =>
    refine ⟨hres', hsig', htrInv, ?_⟩
    intro s c m ce sr th hmem skC hk hnc
    rcases hmem with h | heq
    · exact haccInv s c m ce sr th h skC hk hnc
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨skAuth, hauthKey, hpkEq⟩ := hresInv c (.pubKey skResolved) hres
      have hsk1 : skAuth = skC := Option.some.inj (hauthKey.symm.trans hk)
      have hsk2 : skResolved = skAuth := DYTerm.pubKey.inj hpkEq
      subst hsk1
      subst hsk2
      have hnf := dyKnows_noForeignSig (hsigInv skResolved hnc) hdig
      rcases hnf.1 rfl with ⟨_, _, _, _, _, heqMsg⟩ |
          ⟨_, _, _, _, _, _, heqMsg⟩ |
          ⟨cli', cExt', sReq', trHash', hk', hmem', heqMsg⟩
      · simp [didVerifyTerm] at heqMsg
      · exact absurd (didVerifyTerm_injective heqMsg).1 (by decide)
      · have hcEq : cli' = c := huniq cli' c skResolved hk' hk
        have htrEq : trHash' = .hash (clientAuthTranscript
            (serverAuthTranscript ce gx gy sr srvIdMsg) srvSig srvFin cliIdMsg) :=
          (didVerifyTerm_injective heqMsg).2.symm
        obtain ⟨gx', gy', si', ss', sf', ci', htr'⟩ := htrInv cli' cExt' sReq' trHash' hmem'
        have hcliTrEq : clientAuthTranscript
            (serverAuthTranscript cExt' gx' gy' sReq' si') ss' sf' ci' =
            clientAuthTranscript
            (serverAuthTranscript ce gx gy sr srvIdMsg) srvSig srvFin cliIdMsg :=
          DYTerm.hash.inj (htr'.symm.trans htrEq)
        simp only [clientAuthTranscript, DYTerm.pair.injEq] at hcliTrEq
        obtain ⟨hceEq, _, _, hsrEq, _⟩ := serverAuthTranscript_injective hcliTrEq.1
        subst hcEq; subst hceEq; subst hsrEq; subst htrEq
        exact hmem'
  | compromiseLongTermKey _ =>
    refine ⟨hres', hsig', htrInv, ?_⟩
    intro s c m ce sr th hm skC hk hnc
    exact haccInv s c m ce sr th hm skC hk (fun h => hnc (Or.inl h))
  | _ => exact ⟨hres', hsig', htrInv, haccInv⟩

/-- **Theorem 6.3 — Mutual Client Authentication & Cross-Role Reflection Immunity
(`main.tex:292, 325-328, 331`)**: With `dltAuth = true` and unique ledger key binding, whenever
an honest server accepts client SSI authentication for `cli` with uncompromised `skC`, the honest
client `cli` must have genuinely signed that exact transcript with `.clientDIDVerify` (preventing
impersonation and cross-role reflection of server `DIDVerify` signatures, and authenticating
`ClientHello`'s `ssi_parameters`). -/
theorem client_authentication_authenticated_dlt (L : LedgerRegistry)
    (huniq : L.UniqueKeyBinding) (μs : List ProtocolAction) (log : NetworkLog)
    (hm : (dolevYaoLTS true L).MTr initialNetworkLog μs log)
    {srv cli : PrincipalId} {mode : IdentityAuthKind}
    {cExt sReq : Option SSIParameters} {cliTrHash : DYTerm} {skC : SigningKeyId}
    (hacc : (srv, cli, mode, cExt, sReq, cliTrHash) ∈ log.clientAccepted)
    (hkey : L.didKey cli = some skC) (hnc : skC ∉ log.compromisedKeys) :
    (cli, cExt, sReq, cliTrHash) ∈ log.clientSigned := by
  have hinit : clientAuthAgreementInv L initialNetworkLog :=
    ⟨fun _ _ h => False.elim h, fun _ _ _ h => False.elim h,
     fun _ _ _ _ h => False.elim h, fun _ _ _ _ _ _ h => False.elim h⟩
  exact (LTS.mtrInv_of_trInv (clientAuthAgreementInv_step L huniq) _ _ _ hm hinit).2.2.2
    srv cli mode cExt sReq cliTrHash hacc skC hkey hnc

/-! ### `Finished` MAC Integrity of `ssi_parameters` (Unilateral & Mutual) -/

/-- Set of `(helloTr, payload)` pairs legitimately MACed under session `(x, y)` in `log`. -/
def honestFinishedPairs (x y : DHExponent) (log : NetworkLog) : Set (DYTerm × DYTerm) :=
  { p | ∃ gx gy cExt sReq payload,
      min gx gy = min x y ∧ max gx gy = max x y ∧
      (gx, gy, cExt, sReq, payload) ∈ log.finishedMacs ∧
      p = (helloTranscript cExt gx gy, payload) }

private theorem noForeignMac_mono {x y : DHExponent} {A B : Set (DYTerm × DYTerm)} (hsub : A ⊆ B)
    {t : DYTerm} (h : t.NoForeignMac x y A) : t.NoForeignMac x y B := by
  induction t with
  | mac k m ihk ihm => exact ⟨fun h' heq => hsub (h.1 h' heq), ihk h.2.1, ihm h.2.2⟩
  | pair a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | hash t ih => exact ih h
  | hkdf s t ihs iht => exact ⟨ihs h.1, iht h.2⟩
  | sign _ m ih => exact ih h
  | senc k p ihk ihp => exact ⟨ihk h.1, ihp h.2⟩
  | didDoc _ p ih => exact ih h
  | _ => trivial

private def finishedIntegrityInv (x y : DHExponent) (log : NetworkLog) : Prop :=
  pfsInv x y ∅ log ∧
  (x ∉ log.compromisedDH →
   y ∉ log.compromisedDH →
   ∀ t ∈ log.traffic, t.NoForeignMac x y (honestFinishedPairs x y log))

private theorem honestFinishedPairs_mono {x y : DHExponent} {log log' : NetworkLog}
    (hsub : log.finishedMacs ⊆ log'.finishedMacs) :
    honestFinishedPairs x y log ⊆ honestFinishedPairs x y log' := by
  intro p ⟨gx, gy, cExt, sReq, payload, hmin, hmax, hmem, hp⟩
  exact ⟨gx, gy, cExt, sReq, payload, hmin, hmax, hsub hmem, hp⟩

private theorem finishedIntegrityInv_step (dltAuth : Bool) (L : LedgerRegistry)
    (x y : DHExponent) :
    (dolevYaoLTS dltAuth L).TrInv (finishedIntegrityInv x y) := by
  intro log act log' htr ⟨hpfs, hmac⟩
  refine ⟨pfsInv_step dltAuth L x y ∅ log act log' htr hpfs, ?_⟩
  intro hx' hy' t ht
  change ProtocolStep dltAuth L log act log' at htr
  cases htr with
  | issueVC _ _ _ _ _ =>
    rcases ht with h | rfl
    · exact hmac hx' hy' t h
    · exact ⟨trivial, trivial⟩
  | clientHello _ _ cExt =>
    rcases ht with h | rfl
    · exact hmac hx' hy' t h
    · exact ⟨by cases cExt <;> trivial, trivial⟩
  | serverRespondSSI srv gx gy cExt sReq idMsg appSecret skS _ hid _ =>
    let A := honestFinishedPairs x y (serverRespondLog log srv gx gy cExt sReq idMsg appSecret skS)
    have hsub : honestFinishedPairs x y log ⊆ A := honestFinishedPairs_mono (fun _ h => Or.inl h)
    have hsafeLog := hpfs hx' hy' (fun _ h => False.elim h)
    have hmacLog := hmac hx' hy'
    rcases ht with h | (rfl | rfl)
    · exact noForeignMac_mono hsub (hmacLog t h)
    · trivial
    · have hidNM := noForeignMac_mono hsub (dyKnows_noForeignMac hsafeLog hmacLog hid)
      have hcExtNM : (optExtTerm cExt).NoForeignMac x y A := by cases cExt <;> trivial
      have hsReqNM : (optExtTerm sReq).NoForeignMac x y A := by cases sReq <;> trivial
      have hskNM : (sessionKeyTerm cExt gx gy).NoForeignMac x y A :=
        ⟨trivial, hcExtNM, trivial, trivial⟩
      have htrNM : (DYTerm.hash (serverAuthTranscript cExt gx gy sReq idMsg)).NoForeignMac
          x y A := ⟨⟨hcExtNM, trivial, trivial⟩, hsReqNM, hidNM⟩
      refine ⟨hskNM, hsReqNM, hidNM, ⟨trivial, htrNM⟩, ⟨?_, hskNM, htrNM⟩, trivial⟩
      intro h heq
      simp only [sessionKeyTerm, mkDHShared, DYTerm.hkdf.injEq, DYTerm.dhShared.injEq] at heq
      rcases heq with ⟨⟨hmin, hmax⟩, rfl⟩
      exact ⟨gx, gy, cExt, sReq, .hash (serverAuthTranscript cExt gx gy sReq idMsg),
        hmin, hmax, Or.inr rfl, rfl⟩
  | clientSendSSIAuth cli gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg skC _
      hsrv hsig hfin hcli =>
    let A := honestFinishedPairs x y
      (clientSendAuthLog log cli gx gy cExt sReq srvIdMsg srvSig srvFin cliIdMsg skC)
    have hsub : honestFinishedPairs x y log ⊆ A := honestFinishedPairs_mono (fun _ h => Or.inl h)
    have hsafeLog := hpfs hx' hy' (fun _ h => False.elim h)
    have hmacLog := hmac hx' hy'
    rcases ht with h | rfl
    · exact noForeignMac_mono hsub (hmacLog t h)
    · have hsrvNM := noForeignMac_mono hsub (dyKnows_noForeignMac hsafeLog hmacLog hsrv)
      have hsigNM := noForeignMac_mono hsub (dyKnows_noForeignMac hsafeLog hmacLog hsig)
      have hfinNM := noForeignMac_mono hsub (dyKnows_noForeignMac hsafeLog hmacLog hfin)
      have hcliNM := noForeignMac_mono hsub (dyKnows_noForeignMac hsafeLog hmacLog hcli)
      have hcExtNM : (optExtTerm cExt).NoForeignMac x y A := by cases cExt <;> trivial
      have hsReqNM : (optExtTerm sReq).NoForeignMac x y A := by cases sReq <;> trivial
      have hskNM : (sessionKeyTerm cExt gx gy).NoForeignMac x y A :=
        ⟨trivial, hcExtNM, trivial, trivial⟩
      have htrNM : (DYTerm.hash (clientAuthTranscript
          (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg)).NoForeignMac
          x y A := ⟨⟨⟨hcExtNM, trivial, trivial⟩, hsReqNM, hsrvNM⟩, hsigNM, hfinNM, hcliNM⟩
      refine ⟨hskNM, hcliNM, ⟨trivial, htrNM⟩, ⟨?_, hskNM, htrNM⟩⟩
      intro h heq
      simp only [sessionKeyTerm, mkDHShared, DYTerm.hkdf.injEq, DYTerm.dhShared.injEq] at heq
      rcases heq with ⟨⟨hmin, hmax⟩, rfl⟩
      exact ⟨gx, gy, cExt, sReq, .hash (clientAuthTranscript
        (serverAuthTranscript cExt gx gy sReq srvIdMsg) srvSig srvFin cliIdMsg),
        hmin, hmax, Or.inr rfl, rfl⟩
  | resolveDIDAuthenticated _ _ _ =>
    rcases ht with h | rfl
    · exact hmac hx' hy' t h
    · trivial
  | compromiseLongTermKey _ =>
    rcases ht with h | rfl
    · exact hmac hx' hy' t h
    · trivial
  | compromiseEphemeralDH _ =>
    have hx : x ∉ log.compromisedDH := fun hm => hx' (Or.inl hm)
    have hy : y ∉ log.compromisedDH := fun hm => hy' (Or.inl hm)
    rcases ht with h | rfl
    · exact hmac hx hy t h
    · trivial
  | attackerInject _ hm =>
    have hsafeLog := hpfs hx' hy' (fun _ h => False.elim h)
    rcases ht with h | rfl
    · exact hmac hx' hy' t h
    · exact dyKnows_noForeignMac hsafeLog (hmac hx' hy') hm
  | _ => exact hmac hx' hy' t ht

/-- **Theorem 6.4 — `ssi_parameters` Integrity via `Finished` (`main.tex:327-328`)**:
Even in unilateral handshakes (where the client does not authenticate), if ephemeral DH exponents
`(gx, gy)` are uncompromised and the network yields a valid `Finished` MAC keyed by
`sessionKeyTerm cExt gx gy` over `payload`, then an honest session partner must have computed
`Finished` using that exact `ClientHello` `ssi_parameters` value `cExt` (and the exact same
`payload`). -/
theorem ssi_parameters_integrity_of_finished (dltAuth : Bool) (L : LedgerRegistry)
    (μs : List ProtocolAction) (log : NetworkLog)
    (hm : (dolevYaoLTS dltAuth L).MTr initialNetworkLog μs log)
    {gx gy : DHExponent} {cExt : Option SSIParameters} {payload : DYTerm}
    (hx : gx ∉ log.compromisedDH) (hy : gy ∉ log.compromisedDH)
    (hfin : DYKnows log.traffic (.mac (sessionKeyTerm cExt gx gy) payload)) :
    ∃ sReq, (gx, gy, cExt, sReq, payload) ∈ log.finishedMacs := by
  have hinit : finishedIntegrityInv gx gy initialNetworkLog :=
    ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩
  have hinv := LTS.mtrInv_of_trInv (finishedIntegrityInv_step dltAuth L gx gy) _ _ _ hm hinit
  have hsafe := hinv.1 hx hy (fun _ h => False.elim h)
  have hmac := hinv.2 hx hy
  have hnf := dyKnows_noForeignMac hsafe hmac hfin
  obtain ⟨gx', gy', cExt', sReq', payload', _, _, hmem, hp⟩ :=
    hnf.1 (helloTranscript cExt gx gy) rfl
  rcases Prod.mk.inj hp with ⟨hp1, hp2⟩
  obtain ⟨hcEq, hgxEq, hgyEq⟩ := helloTranscript_injective hp1
  subst hcEq; subst hgxEq; subst hgyEq; subst hp2
  exact ⟨sReq', hmem⟩

/-! ### Constructive Man-in-the-Middle Attack on In-Clear DID Resolution & Its Mitigation -/

private theorem dyStep {dltAuth : Bool} {L : LedgerRegistry}
    {s₁ s₂ s₃ : NetworkLog} {a : ProtocolAction} {as : List ProtocolAction}
    (h1 : ProtocolStep dltAuth L s₁ a s₂)
    (h2 : (dolevYaoLTS dltAuth L).MTr s₂ as s₃) :
    (dolevYaoLTS dltAuth L).MTr s₁ (a :: as) s₃ :=
  LTS.MTr.stepL h1 h2

/-- **Theorem 6.5 — Constructive Man-in-the-Middle Impersonation Attack under In-Clear DID
Resolution (`main.tex:330`)**: When DID resolution is performed in clear (`dltAuth = false`), a
Dolev-Yao attacker who possesses its own key pair `skAdv` (`skAdv ≠ skS`, `skAdv ≠ skI`) can
impersonate an honest server `srv` in a VC-mode handshake without compromising `srv`'s long-term
key `skS` or the trusted Issuer's key `skI`, and without `srv` ever executing the handshake:
the attacker forwards `srv`'s valid VC, injects a forged DID Document binding `srv` to
`pubKey skAdv` into the in-clear resolver, and signs a valid `DIDVerify` with `skAdv`, causing
honest client `cli` to accept authentication as `srv`. -/
theorem mitm_attack_inclear_did_resolution (L : LedgerRegistry)
    (cli iss srv : PrincipalId) (claims : List Byte)
    (gx gyAdv : DHExponent) (cExt : Option SSIParameters)
    (skI skS skAdv : SigningKeyId)
    (hissTrusted : iss ∈ L.trustedIssuers)
    (hissKey : L.didKey iss = some skI)
    (hadvNeS : skAdv ≠ skS) (hadvNeI : skAdv ≠ skI) :
    let vc := vcTerm iss srv claims skI
    let trHash := DYTerm.hash (serverAuthTranscript cExt gx gyAdv none vc)
    ∃ μs log,
      (dolevYaoLTS false L).MTr initialNetworkLog μs log ∧
      skS ∉ log.compromisedKeys ∧
      skI ∉ log.compromisedKeys ∧
      log.serverSigned = ∅ ∧
      (cli, srv, .vc, cExt, none, trHash) ∈ log.serverAccepted := by
  intro vc trHash
  let l0 : NetworkLog := initialNetworkLog
  let l1 : NetworkLog :=
    { l0 with
      traffic := l0.traffic ∪ {vc}
      issuedVCs := l0.issuedVCs ∪ {(iss, srv, claims)} }
  let l2 : NetworkLog :=
    { l1 with
      traffic := l1.traffic ∪ {.sigKey skAdv}
      compromisedKeys := l1.compromisedKeys ∪ {skAdv} }
  let l3 : NetworkLog :=
    { l2 with
      traffic := l2.traffic ∪ {.dhSec gyAdv}
      compromisedDH := l2.compromisedDH ∪ {gyAdv} }
  let l4 : NetworkLog :=
    { l3 with traffic := l3.traffic ∪ {.pair (optExtTerm cExt) (.dhPub gx)} }
  let l5 : NetworkLog :=
    { l4 with resolvedDocs := l4.resolvedDocs ∪ {(srv, .pubKey skAdv)} }
  let l6 : NetworkLog :=
    { l5 with serverAccepted := l5.serverAccepted ∪ {(cli, srv, .vc, cExt, none, trHash)} }
  have h1 : ProtocolStep false L l0 (.issueVC iss srv claims) l1 :=
    ProtocolStep.issueVC l0 iss srv claims skI hissKey
  have h2 : ProtocolStep false L l1 (.compromiseLongTermKey skAdv) l2 :=
    ProtocolStep.compromiseLongTermKey l1 skAdv
  have h3 : ProtocolStep false L l2 (.compromiseEphemeralDH gyAdv) l3 :=
    ProtocolStep.compromiseEphemeralDH l2 gyAdv
  have h4 : ProtocolStep false L l3 (.clientHello cli gx cExt) l4 :=
    ProtocolStep.clientHello l3 cli gx cExt
  have hkSkAdv : DYKnows l4.traffic (.sigKey skAdv) := .base (Or.inl (Or.inl (Or.inr rfl)))
  have hkDoc : DYKnows l4.traffic (.didDoc srv (.pubKey skAdv)) :=
    .didDoc (.principal srv) (.pubKey hkSkAdv)
  have h5 : ProtocolStep false L l4 (.resolveDIDInClear srv (.pubKey skAdv)) l5 :=
    ProtocolStep.resolveDIDInClear l4 srv (.pubKey skAdv) rfl hkDoc
  have hkVC : DYKnows l5.traffic vc := .base (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
  have hkGyAdv : DYKnows l5.traffic (.dhSec gyAdv) := .base (Or.inl (Or.inr rfl))
  have hkGxPub : DYKnows l5.traffic (.dhPub gx) := .snd (.base (Or.inr rfl))
  have hkOptExt : ∀ o : Option SSIParameters, DYKnows l5.traffic (optExtTerm o) := fun o => by
    cases o with
    | none => exact .bytes []
    | some e => exact .ssiExt e
  have hkHello : DYKnows l5.traffic (helloTranscript cExt gx gyAdv) :=
    .pair (hkOptExt cExt) (.pair hkGxPub (.dhPub hkGyAdv))
  have hkSessKey : DYKnows l5.traffic (sessionKeyTerm cExt gx gyAdv) :=
    .hkdf (.dhSharedRight hkGxPub hkGyAdv) hkHello
  have hkTrHash : DYKnows l5.traffic trHash :=
    .hash (.pair hkHello (.pair (hkOptExt none) hkVC))
  have hkDig : DYKnows l5.traffic (.sign skAdv (didVerifyTerm .serverDIDVerify trHash)) :=
    .sign hkSkAdv (.pair (.bytes (didVerifyContent .serverDIDVerify [])) hkTrHash)
  have hkFin : DYKnows l5.traffic (.mac (sessionKeyTerm cExt gx gyAdv) trHash) :=
    .mac hkSessKey hkTrHash
  have h6 : ProtocolStep false L l5
      (.clientVerifyServerVC cli iss srv claims gx gyAdv cExt none skAdv) l6 :=
    ProtocolStep.clientVerifyServerVC l5 cli iss srv claims gx gyAdv cExt none skI skAdv
      hissTrusted hissKey hkVC (Or.inr rfl) hkDig hkFin
  refine ⟨[.issueVC iss srv claims, .compromiseLongTermKey skAdv, .compromiseEphemeralDH gyAdv,
    .clientHello cli gx cExt, .resolveDIDInClear srv (.pubKey skAdv),
    .clientVerifyServerVC cli iss srv claims gx gyAdv cExt none skAdv], l6, ?_, ?_, ?_, rfl, ?_⟩
  · exact dyStep h1 (dyStep h2 (dyStep h3 (dyStep h4 (dyStep h5 (dyStep h6 LTS.MTr.refl)))))
  · intro hmem
    rcases hmem with h | heq
    · exact False.elim h
    · exact hadvNeS (Set.mem_singleton_iff.mp heq).symm
  · intro hmem
    rcases hmem with h | heq
    · exact False.elim h
    · exact hadvNeI (Set.mem_singleton_iff.mp heq).symm
  · exact Or.inr rfl

/-- **Theorem 6.6 — Authenticated DLT Channel Blocks the MITM Attack (`main.tex:331-332`)**:
Once DID resolution runs over an authenticated channel (`dltAuth = true`, e.g. X.509-TLS or HMAC
to the DLT node), the impersonation state achieved in `mitm_attack_inclear_did_resolution` is
unreachable for any uncompromised server key `skS`. -/
theorem authenticated_dlt_blocks_mitm (L : LedgerRegistry) (huniq : L.UniqueKeyBinding)
    (cli srv : PrincipalId) (mode : IdentityAuthKind)
    (cExt sReq : Option SSIParameters) (trHash : DYTerm) (skS : SigningKeyId)
    (hkey : L.didKey srv = some skS) :
    ¬∃ μs log,
      (dolevYaoLTS true L).MTr initialNetworkLog μs log ∧
      skS ∉ log.compromisedKeys ∧
      (srv, cExt, sReq, trHash) ∉ log.serverSigned ∧
      (cli, srv, mode, cExt, sReq, trHash) ∈ log.serverAccepted := by
  rintro ⟨μs, log, hm, hnc, hns, hacc⟩
  exact hns (server_authentication_authenticated_dlt L huniq μs log hm hacc hkey hnc)

/-- Non-degenerate joint-hypothesis witness inhabiting the Dolev-Yao ledger, an authenticated
VC handshake under `dltAuth = true`, Perfect Forward Secrecy after compromising both Issuer and
Server long-term signing keys, and the constructive MITM attack under `dltAuth = false`. -/
theorem dolevYao_security_nonvacuous_witness :
    ∃ (L : LedgerRegistry),
      L.UniqueKeyBinding ∧
      (∃ μs log,
        (dolevYaoLTS true L).MTr initialNetworkLog μs log ∧
        10 ∈ log.compromisedKeys ∧
        11 ∈ log.compromisedKeys ∧
        ¬DYKnows log.traffic (mkDHShared 100 200) ∧
        ¬DYKnows log.traffic (.nonce 777)) ∧
      (∃ μs log trHash,
        (dolevYaoLTS false L).MTr initialNetworkLog μs log ∧
        11 ∉ log.compromisedKeys ∧
        10 ∉ log.compromisedKeys ∧
        log.serverSigned = ∅ ∧
        (2, 1, .vc, some ⟨.vc, [iotaMethod]⟩, none, trHash) ∈ log.serverAccepted) := by
  let L : LedgerRegistry :=
    { didKey := fun
        | 0 => some 10
        | 1 => some 11
        | 2 => some 12
        | _ => none
      trustedIssuers := {0}
      trustedDIDs := {1, 2} }
  have huniq : L.UniqueKeyBinding := by
    intro d₁ d₂ sk h₁ h₂
    match d₁, d₂ with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
      have h := h₁.trans h₂.symm
      cases h
    | _ + 3, _ => cases h₁
    | _, _ + 3 => cases h₂
  refine ⟨L, huniq, ?_, ?_⟩
  · let cExt : Option SSIParameters := some ⟨.vc, [iotaMethod]⟩
    let claimByte : Byte := ⟨42, by decide⟩
    let vc := vcTerm 0 1 [claimByte] 10
    let l0 : NetworkLog := initialNetworkLog
    let l1 : NetworkLog :=
      { l0 with
        traffic := l0.traffic ∪ {vc}
        issuedVCs := l0.issuedVCs ∪ {(0, 1, [claimByte])} }
    let l2 : NetworkLog :=
      { l1 with traffic := l1.traffic ∪ {.pair (optExtTerm cExt) (.dhPub 100)} }
    let l3 : NetworkLog := serverRespondLog l2 1 100 200 cExt none vc 777 11
    let l4 : NetworkLog :=
      { l3 with
        traffic := l3.traffic ∪ {.sigKey 10}
        compromisedKeys := l3.compromisedKeys ∪ {10} }
    let l5 : NetworkLog :=
      { l4 with
        traffic := l4.traffic ∪ {.sigKey 11}
        compromisedKeys := l4.compromisedKeys ∪ {11} }
    have hs1 : ProtocolStep true L l0 (.issueVC 0 1 [claimByte]) l1 :=
      ProtocolStep.issueVC l0 0 1 [claimByte] 10 rfl
    have hs2 : ProtocolStep true L l1 (.clientHello 2 100 cExt) l2 :=
      ProtocolStep.clientHello l1 2 100 cExt
    have hs3 : ProtocolStep true L l2 (.serverRespondSSI 1 100 200 cExt none vc 777) l3 :=
      ProtocolStep.serverRespondSSI l2 1 100 200 cExt none vc 777 11 rfl
        (.base (Or.inl (Or.inr rfl))) (fun _ _ h => False.elim h)
    have hs4 : ProtocolStep true L l3 (.compromiseLongTermKey 10) l4 :=
      ProtocolStep.compromiseLongTermKey l3 10
    have hs5 : ProtocolStep true L l4 (.compromiseLongTermKey 11) l5 :=
      ProtocolStep.compromiseLongTermKey l4 11
    have hm : (dolevYaoLTS true L).MTr initialNetworkLog
        [.issueVC 0 1 [claimByte], .clientHello 2 100 cExt,
         .serverRespondSSI 1 100 200 cExt none vc 777,
         .compromiseLongTermKey 10, .compromiseLongTermKey 11] l5 :=
      dyStep hs1 (dyStep hs2 (dyStep hs3 (dyStep hs4 (dyStep hs5 LTS.MTr.refl))))
    have hpfs := perfect_forward_secrecy true L _ l5 hm 100 200 777
      (fun h => False.elim h) (fun h => False.elim h)
      (fun e₁ e₂ h => by
        rcases h with h0 | heq
        · exact False.elim h0
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, _⟩
          exact ⟨rfl, rfl⟩)
    exact ⟨_, l5, hm, Or.inl (Or.inr rfl), Or.inr rfl, hpfs.1, hpfs.2.2⟩
  · obtain ⟨μs, log, hm, hns, hni, hss, hacc⟩ :=
      mitm_attack_inclear_did_resolution L 2 0 1 [⟨42, by decide⟩] 100 300
        (some ⟨.vc, [iotaMethod]⟩) 10 11 99 rfl rfl (by decide) (by decide)
    exact ⟨μs, log, _, hm, hns, hni, hss, hacc⟩

end Papers.arxiv_2311_00386
