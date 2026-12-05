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

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Logic.Equiv.Defs

/-!
# SSI-TLS 1.3 Wire Format, Extensions, Cipher-Suite Binding, and `DIDVerify` Encoding

Formalizes the Self-Sovereign Identity (SSI) primitives and RFC 8446 TLS 1.3 extension and message
formats specified in Sections 2, 4, and 5 of `arXiv:2311.00386`
(`main.tex`).

## Main definitions

- `Papers.arxiv_2311_00386.AuthenticationMode`: RFC 8446 `AuthenticationMode` enum (`0`, `DID(1)`,
  `VC(2)`) from Section 4.1.1 (`main.tex:228-231`).
- `Papers.arxiv_2311_00386.DIDMethod`: 1-byte DID method identifier (`Cslib.Crypto.Byte`,
  `0..255`), including `iota(0)` and `btcr(1)` (`main.tex:232-234, 243`).
- `Papers.arxiv_2311_00386.SSIParameters`: the `ssi_parameters` TLS 1.3 extension
  (`main.tex:235-238, 245`) together with `SSIParameters.WellFormed` and
  `SSIParameters.StrictlyNonemptyList`.
- `Papers.arxiv_2311_00386.RFC8446SigScheme`, `Papers.arxiv_2311_00386.W3CSigSuite`, and
  `Papers.arxiv_2311_00386.cipherSuiteEquiv`: exact bijection between the three RFC 8446
  signature schemes and W3C signature suites in Table 1 (`main.tex:253-266`).
- `Papers.arxiv_2311_00386.DIDUri`, `Papers.arxiv_2311_00386.SSIRequest`,
  `Papers.arxiv_2311_00386.VCMessage`, `Papers.arxiv_2311_00386.DIDMessage`, and
  `Papers.arxiv_2311_00386.DIDVerifyMessage`: RFC 8446 message structures (`main.tex:63-67`,
  `270-315`).
- `Papers.arxiv_2311_00386.VerifyContext` and `Papers.arxiv_2311_00386.didVerifyContent`:
  exact byte-level construction `0x20^64 || context || 0x00 || transcriptHash` for `DIDVerify` and
  `CertificateVerify` signatures (`main.tex:292`).
- `Papers.arxiv_2311_00386.IdentityAuthKind` and
  `Papers.arxiv_2311_00386.signatureVerificationsPerPeer`: per-peer signature verification counts
  across 3-link X.509, VC, and DID authentication (`main.tex:107, 195, 307, 433`).

## Main results

- `Papers.arxiv_2311_00386.AuthenticationMode.toByte_injective`: distinct modes have distinct
  wire-level byte codes.
- `Papers.arxiv_2311_00386.SSIParameters.hybridClientTrigger_not_strictlyNonemptyList`: clarifies
  the wire-format boundary between the `<1..2^8-1>` syntax (`main.tex:237`) and the empty-list
  hybrid trigger `(0, [])` (`main.tex:245`).
- `Papers.arxiv_2311_00386.didVerifyContent_injective`: full injectivity of the `DIDVerify`
  signing input over `(VerifyContext, transcriptHash)`, preventing cross-role and cross-mode
  signature confusion (`serverDIDVerify_ne_clientDIDVerify`, `didVerify_ne_certVerify_server`,
  `didVerify_ne_certVerify_client`).
- `Papers.arxiv_2311_00386.did_reduces_verifications_by_one`: DID authentication reduces the
  number of signature verifications by one relative to VC authentication (`main.tex:307`).
-/

public section

namespace Papers.arxiv_2311_00386

open Cslib.Crypto

/-- Single-byte DID method identifier (`enum { iota(0), btcr(1), ..., (255) } DIDMethod`,
`main.tex:232-234, 243`). -/
abbrev DIDMethod := Byte

/-- Wire-level byte code `0` for the IOTA DID method (`iota(0)`, `main.tex:233`). -/
def iotaMethod : DIDMethod := ⟨0, by decide⟩

/-- Wire-level byte code `1` for the BTCR DID method (`btcr(1)`, `main.tex:233`). -/
def btcrMethod : DIDMethod := ⟨1, by decide⟩

/-- Distinctness of the two named DID methods (`iota(0)` and `btcr(1)`). -/
theorem iotaMethod_ne_btcrMethod : iotaMethod ≠ btcrMethod := by
  decide

/-- The TLS 1.3 `AuthenticationMode` enum (`enum { 0, DID(1), VC(2) }`, `main.tex:229-231`).
Value `0` (`x509OrHybrid`) signals the hybrid handshake of Section 3.3 / Figure 2(b) where the
client holds an SSI identity while requesting X.509 server authentication (`main.tex:245`). -/
inductive AuthenticationMode where
  /-- Code `0`: X.509 server authentication / hybrid SSI-client trigger (`main.tex:230, 245`). -/
  | x509OrHybrid
  /-- Code `1`: DID authentication mode (`DID(1)`, `main.tex:230, 302-318`). -/
  | did
  /-- Code `2`: Verifiable Credential authentication mode (`VC(2)`, `main.tex:230, 188-198`). -/
  | vc
  deriving DecidableEq, Repr

namespace AuthenticationMode

/-- Wire-level byte encoding of `AuthenticationMode` (`0`, `1`, `2`). -/
def toByte : AuthenticationMode → Byte
  | .x509OrHybrid => ⟨0, by decide⟩
  | .did => ⟨1, by decide⟩
  | .vc => ⟨2, by decide⟩

@[simp]
theorem toByte_x509OrHybrid : toByte .x509OrHybrid = ⟨0, by decide⟩ := by rfl

@[simp]
theorem toByte_did : toByte .did = ⟨1, by decide⟩ := by rfl

@[simp]
theorem toByte_vc : toByte .vc = ⟨2, by decide⟩ := by rfl

/-- Distinct authentication modes have distinct single-byte wire encodings. -/
theorem toByte_injective : Function.Injective toByte := by
  intro a b h
  cases a <;> cases b <;> simp_all [toByte]

/-- Whether an `AuthenticationMode` requests an SSI mode (`DID` or `VC`) for the peer. -/
def isSSI : AuthenticationMode → Bool
  | .x509OrHybrid => false
  | .did => true
  | .vc => true

@[simp]
theorem isSSI_x509OrHybrid : isSSI .x509OrHybrid = false := by rfl

@[simp]
theorem isSSI_did : isSSI .did = true := by rfl

@[simp]
theorem isSSI_vc : isSSI .vc = true := by rfl

end AuthenticationMode

/-- The `ssi_parameters` extension carried in `ClientHello` and `SSIRequest`
(`main.tex:226-245`). -/
@[ext]
structure SSIParameters where
  /-- Proposed or selected authentication mode. -/
  authn : AuthenticationMode
  /-- List of supported DID methods (DLTs the endpoint can interact with). -/
  didMethods : List DIDMethod
  deriving DecidableEq, Repr

namespace SSIParameters

/-- The hybrid-handshake `ssi_parameters` extension sent in `ClientHello` when an SSI client
requests X.509 server authentication (`authn = 0`, empty `did_methods`, `main.tex:209, 245`). -/
def hybridClientTrigger : SSIParameters where
  authn := .x509OrHybrid
  didMethods := []

@[simp]
theorem hybridClientTrigger_authn : hybridClientTrigger.authn = .x509OrHybrid := by rfl

@[simp]
theorem hybridClientTrigger_didMethods : hybridClientTrigger.didMethods = [] := by rfl

/-- Literal RFC 8446 vector-length grammar `did_methods<1..2^8-1>` written at `main.tex:237`. -/
def StrictlyNonemptyList (ext : SSIParameters) : Prop :=
  1 ≤ ext.didMethods.length ∧ ext.didMethods.length ≤ 255

/-- Characterization of `SSIParameters.StrictlyNonemptyList`. -/
theorem strictlyNonemptyList_iff {ext : SSIParameters} :
    ext.StrictlyNonemptyList ↔ 1 ≤ ext.didMethods.length ∧ ext.didMethods.length ≤ 255 := by
  rfl

/-- Full specification-consistent well-formedness of `SSIParameters`, reconciling the
`<1..2^8-1>` length range for SSI modes (`main.tex:237`) with the empty-list hybrid trigger
`(0, [])` (`main.tex:245`). -/
def WellFormed (ext : SSIParameters) : Prop :=
  (ext.authn = .x509OrHybrid ∧ ext.didMethods = []) ∨
  (ext.authn.isSSI = true ∧ ext.StrictlyNonemptyList)

/-- The hybrid client trigger `(0, [])` is well-formed under the combined Section 4.1.1 rules. -/
theorem hybridClientTrigger_wellFormed : hybridClientTrigger.WellFormed := by
  left
  exact ⟨rfl, rfl⟩

/-- Formalization note witness (`main.tex:237` vs. `main.tex:245`): the hybrid trigger `(0, [])`
does not satisfy the literal `<1..2^8-1>` lower bound `1 ≤ didMethods.length`, showing that the
wire vector length bound must be `<0..2^8-1>` when `authn = 0`. -/
theorem hybridClientTrigger_not_strictlyNonemptyList :
    ¬hybridClientTrigger.StrictlyNonemptyList := by
  intro h
  have h1 : 1 ≤ (0 : ℕ) := h.1
  omega

/-- Every well-formed `SSIParameters` extension has at most `255` DID methods. -/
theorem length_le_255_of_wellFormed {ext : SSIParameters} (h : ext.WellFormed) :
    ext.didMethods.length ≤ 255 := by
  rcases h with ⟨_, hnil⟩ | ⟨_, _, hle⟩
  · simp [hnil]
  · exact hle

/-- A well-formed SSI (`DID` or `VC`) `SSIParameters` extension lists at least one DID method. -/
theorem didMethods_nonempty_of_isSSI {ext : SSIParameters}
    (hwf : ext.WellFormed) (hssi : ext.authn.isSSI = true) :
    ext.didMethods ≠ [] := by
  rcases hwf with ⟨h0, _⟩ | ⟨_, hge, _⟩
  · simp [h0] at hssi
  · intro hnil
    simp [hnil] at hge

/-- Non-degenerate VC-mode `SSIParameters` supporting both `iota` and `btcr`. -/
theorem exists_wellFormed_vc_nontrivial :
    ∃ ext : SSIParameters, ext.WellFormed ∧ ext.authn = .vc ∧ 2 ≤ ext.didMethods.length := by
  refine ⟨⟨.vc, [iotaMethod, btcrMethod]⟩, ?_, rfl, by decide⟩
  right
  exact ⟨rfl, by decide, by decide⟩

end SSIParameters

/-- RFC 8446 signature algorithms supported in Table 1 (`main.tex:253-266`). -/
inductive RFC8446SigScheme where
  /-- `ecdsa_secp256r1_sha256`. -/
  | ecdsaSecp256r1Sha256
  /-- `rsa_pss_rsae_sha256`. -/
  | rsaPssRsaeSha256
  /-- `ed25519`. -/
  | ed25519
  deriving DecidableEq, Repr

/-- W3C signature suites aligned with RFC 8446 in Table 1 (`main.tex:253-266`). -/
inductive W3CSigSuite where
  /-- `EcdsaSecp256r1Signature2023`. -/
  | ecdsaSecp256r1Signature2023
  /-- `RsaSignature2023`. -/
  | rsaSignature2023
  /-- `Ed25519Signature2023`. -/
  | ed25519Signature2023
  deriving DecidableEq, Repr

/-- Map from RFC 8446 signature schemes to W3C signature suites (Table 1, `main.tex:253-266`). -/
def RFC8446SigScheme.toW3C : RFC8446SigScheme → W3CSigSuite
  | .ecdsaSecp256r1Sha256 => .ecdsaSecp256r1Signature2023
  | .rsaPssRsaeSha256 => .rsaSignature2023
  | .ed25519 => .ed25519Signature2023

/-- Inverse map from W3C signature suites to RFC 8446 signature schemes (Table 1). -/
def W3CSigSuite.toRFC8446 : W3CSigSuite → RFC8446SigScheme
  | .ecdsaSecp256r1Signature2023 => .ecdsaSecp256r1Sha256
  | .rsaSignature2023 => .rsaPssRsaeSha256
  | .ed25519Signature2023 => .ed25519

/-- The exact 1-to-1 cipher-suite binding between RFC 8446 and W3C specifications
(Table 1, `main.tex:253-266`). -/
def cipherSuiteEquiv : RFC8446SigScheme ≃ W3CSigSuite where
  toFun := RFC8446SigScheme.toW3C
  invFun := W3CSigSuite.toRFC8446
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl

@[simp]
theorem cipherSuiteEquiv_ecdsa :
    cipherSuiteEquiv .ecdsaSecp256r1Sha256 = .ecdsaSecp256r1Signature2023 := by rfl

@[simp]
theorem cipherSuiteEquiv_rsa :
    cipherSuiteEquiv .rsaPssRsaeSha256 = .rsaSignature2023 := by rfl

@[simp]
theorem cipherSuiteEquiv_ed25519 :
    cipherSuiteEquiv .ed25519 = .ed25519Signature2023 := by rfl

/-- Structured Decentralized Identifier `did : method-name : method-specific-id`
(`main.tex:63-67`). -/
@[ext]
structure DIDUri where
  /-- DID method identifying the underlying distributed ledger (`method-name`). -/
  method : DIDMethod
  /-- Ledger-specific address pointing to the DID Document (`method-specific-id`). -/
  specificId : List Byte
  deriving DecidableEq, Repr

/-- The `SSIRequest` handshake message (`main.tex:270-279`), sent only by the server to request
client SSI authentication and carrying both `ssi_parameters` and `signature_algorithms`. -/
@[ext]
structure SSIRequest where
  /-- Server's selected authentication mode and supported/common DID methods. -/
  ssiParams : SSIParameters
  /-- Signature algorithms the server accepts to verify the client's `DIDVerify`. -/
  sigAlgs : List RFC8446SigScheme
  deriving DecidableEq, Repr

/-- Well-formedness of an `SSIRequest`: the embedded `ssi_parameters` requests an SSI mode
(`DID` or `VC`) with a nonempty method list and at least one accepted signature algorithm
(`main.tex:270-273`). -/
def SSIRequest.WellFormed (req : SSIRequest) : Prop :=
  req.ssiParams.authn.isSSI = true ∧
  req.ssiParams.StrictlyNonemptyList ∧
  req.sigAlgs ≠ []

/-- Characterization of `SSIRequest.WellFormed`. -/
theorem SSIRequest.wellFormed_iff {req : SSIRequest} :
    req.WellFormed ↔
      req.ssiParams.authn.isSSI = true ∧
      req.ssiParams.StrictlyNonemptyList ∧
      req.sigAlgs ≠ [] := by
  rfl

/-- The `VC` handshake message (`struct { opaque vc<0..2^16-1>; } VC`, `main.tex:281-288`). -/
@[ext]
structure VCMessage where
  /-- Serialized Verifiable Credential bytes. -/
  payload : List Byte
  deriving DecidableEq, Repr

/-- RFC 8446 byte-length bound `<0..2^16-1>` for a `VC` message. -/
def VCMessage.ValidLength (msg : VCMessage) : Prop :=
  msg.payload.length < 2 ^ 16

/-- The `DID` handshake message (`struct { DIDMethod did_method; opaque did<0..2^16-1>; } DID`,
`main.tex:308-315`). -/
@[ext]
structure DIDMessage where
  /-- Byte identifier of the DID Method used to resolve `did`. -/
  method : DIDMethod
  /-- Opaque byte encoding of the endpoint's DID. -/
  did : List Byte
  deriving DecidableEq, Repr

/-- RFC 8446 byte-length bound `<0..2^16-1>` for a `DID` message. -/
def DIDMessage.ValidLength (msg : DIDMessage) : Prop :=
  msg.did.length < 2 ^ 16

/-- The `DIDVerify` handshake message (`struct { SignatureScheme algorithm; opaque
signature<0..2^16-1>; } DIDVerify`, `main.tex:290-299`). -/
@[ext]
structure DIDVerifyMessage where
  /-- Negotiated signature algorithm used to compute `signature`. -/
  algorithm : RFC8446SigScheme
  /-- Digital signature over the domain-separated handshake transcript hash. -/
  signature : List Byte
  deriving DecidableEq, Repr

/-- RFC 8446 byte-length bound `<0..2^16-1>` for a `DIDVerify` signature payload. -/
def DIDVerifyMessage.ValidLength (msg : DIDVerifyMessage) : Prop :=
  msg.signature.length < 2 ^ 16

/-- Non-degenerate wire-message witness inhabiting `VCMessage.ValidLength` (1072-byte EdDSA VC,
Table 2), `DIDMessage.ValidLength` (72-byte IOTA DID, `main.tex:433`), and
`DIDVerifyMessage.ValidLength` (64-byte Ed25519 signature, Table 2). -/
theorem exists_validLength_wire_messages :
    ∃ (vc : VCMessage) (did : DIDMessage) (dv : DIDVerifyMessage),
      vc.ValidLength ∧ did.ValidLength ∧ dv.ValidLength ∧
      vc.payload.length = 1072 ∧ did.did.length = 72 ∧ dv.signature.length = 64 := by
  let b : Byte := ⟨0x41, by decide⟩
  refine ⟨⟨List.replicate 1072 b⟩, ⟨iotaMethod, List.replicate 72 b⟩,
    ⟨.ed25519, List.replicate 64 b⟩, ?_, ?_, ?_,
    List.length_replicate, List.length_replicate, List.length_replicate⟩
  · simp only [VCMessage.ValidLength, List.length_replicate]; omega
  · simp only [DIDMessage.ValidLength, List.length_replicate]; omega
  · simp only [DIDVerifyMessage.ValidLength, List.length_replicate]; omega

/-- Domain-separation context strings used in TLS 1.3 `DIDVerify` (`main.tex:292`) and RFC 8446
`CertificateVerify` signatures. -/
inductive VerifyContext where
  /-- `"TLS 1.3, server DIDVerify"` (`main.tex:292`). -/
  | serverDIDVerify
  /-- `"TLS 1.3, client DIDVerify"` (`main.tex:292`). -/
  | clientDIDVerify
  /-- `"TLS 1.3, server CertificateVerify"` (RFC 8446 §4.4.3). -/
  | serverCertVerify
  /-- `"TLS 1.3, client CertificateVerify"` (RFC 8446 §4.4.3). -/
  | clientCertVerify
  deriving DecidableEq, Repr

private def asciiCharToByte (c : Char) : Byte :=
  ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

private def asciiCharsToBytes (cs : List Char) : List Byte :=
  cs.map asciiCharToByte

/-- The exact 64-byte prefix consisting of octet `32` (`0x20`) repeated `64` times
(`main.tex:292`). -/
def didVerifyPrefix : List Byte :=
  List.replicate 64 ⟨0x20, by decide⟩

/-- Exact ASCII context string for each verification context (`main.tex:292`). -/
def VerifyContext.label : VerifyContext → String
  | .serverDIDVerify => "TLS 1.3, server DIDVerify"
  | .clientDIDVerify => "TLS 1.3, client DIDVerify"
  | .serverCertVerify => "TLS 1.3, server CertificateVerify"
  | .clientCertVerify => "TLS 1.3, client CertificateVerify"

/-- Exact ASCII character list of each verification context string (`main.tex:292`). -/
def VerifyContext.asciiChars : VerifyContext → List Char
  | .serverDIDVerify =>
    ['T', 'L', 'S', ' ', '1', '.', '3', ',', ' ',
     's', 'e', 'r', 'v', 'e', 'r', ' ', 'D', 'I', 'D', 'V', 'e', 'r', 'i', 'f', 'y']
  | .clientDIDVerify =>
    ['T', 'L', 'S', ' ', '1', '.', '3', ',', ' ',
     'c', 'l', 'i', 'e', 'n', 't', ' ', 'D', 'I', 'D', 'V', 'e', 'r', 'i', 'f', 'y']
  | .serverCertVerify =>
    ['T', 'L', 'S', ' ', '1', '.', '3', ',', ' ',
     's', 'e', 'r', 'v', 'e', 'r', ' ',
     'C', 'e', 'r', 't', 'i', 'f', 'i', 'c', 'a', 't', 'e', 'V', 'e', 'r', 'i', 'f', 'y']
  | .clientCertVerify =>
    ['T', 'L', 'S', ' ', '1', '.', '3', ',', ' ',
     'c', 'l', 'i', 'e', 'n', 't', ' ',
     'C', 'e', 'r', 't', 'i', 'f', 'i', 'c', 'a', 't', 'e', 'V', 'e', 'r', 'i', 'f', 'y']

/-- Byte serialization of a `VerifyContext` string (`main.tex:292`). -/
def VerifyContext.bytes (ctx : VerifyContext) : List Byte :=
  asciiCharsToBytes ctx.asciiChars

/-- Consistency of `VerifyContext.asciiChars` with the human-readable `VerifyContext.label`. -/
theorem VerifyContext.ofList_asciiChars (ctx : VerifyContext) :
    String.ofList ctx.asciiChars = ctx.label := by
  cases ctx <;> rfl

/-- Separator byte `0x00` placed between context string and transcript hash (`main.tex:292`). -/
def zeroSeparatorByte : Byte := ⟨0, by decide⟩

/-- The exact byte sequence signed in a TLS 1.3 `DIDVerify` (or `CertificateVerify`) message:
64 copies of `0x20`, followed by the context string, a single `0x00` separator byte, and the
handshake transcript hash (`main.tex:292`). -/
def didVerifyContent (ctx : VerifyContext) (transcriptHash : List Byte) : List Byte :=
  didVerifyPrefix ++ ctx.bytes ++ [zeroSeparatorByte] ++ transcriptHash

/-- Every verification context byte string is free of the `0x00` separator byte. -/
theorem zeroSeparatorByte_not_mem_verifyContext (ctx : VerifyContext) :
    zeroSeparatorByte ∉ ctx.bytes := by
  cases ctx <;> simp only [VerifyContext.bytes, VerifyContext.asciiChars, asciiCharsToBytes,
    zeroSeparatorByte] <;> decide

/-- Distinct verification contexts serialize to distinct byte strings. -/
theorem verifyContext_bytes_injective : Function.Injective VerifyContext.bytes := by
  intro a b h
  cases a <;> cases b <;> first
    | rfl
    | (simp only [VerifyContext.bytes, VerifyContext.asciiChars, asciiCharsToBytes] at h
       exact absurd h (by decide))

private theorem list_append_delim_injective {α : Type*} {d : α} {l₁ l₂ r₁ r₂ : List α}
    (h₁ : d ∉ l₁) (h₂ : d ∉ l₂) (heq : l₁ ++ d :: r₁ = l₂ ++ d :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) h₂
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) h₁
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hxs : d ∉ xs := fun hm => h₁ (List.mem_cons_of_mem x hm)
      have hys : d ∉ ys := fun hm => h₂ (List.mem_cons_of_mem y hm)
      obtain ⟨hl, hr⟩ := ih hxs hys heq.2
      exact ⟨congrArg₂ List.cons heq.1 hl, hr⟩

/-- **Domain separation & unambiguous parsing of `DIDVerify` (`main.tex:292`)**: the signed
payload `0x20^64 || ctx || 0x00 || transcriptHash` uniquely determines both the verification
context `ctx` and the transcript hash `transcriptHash`. -/
theorem didVerifyContent_injective {ctx₁ ctx₂ : VerifyContext} {h₁ h₂ : List Byte}
    (heq : didVerifyContent ctx₁ h₁ = didVerifyContent ctx₂ h₂) :
    ctx₁ = ctx₂ ∧ h₁ = h₂ := by
  have h1 : didVerifyPrefix ++ (ctx₁.bytes ++ zeroSeparatorByte :: h₁) =
      didVerifyPrefix ++ (ctx₂.bytes ++ zeroSeparatorByte :: h₂) := by
    simpa only [didVerifyContent, List.append_assoc, List.singleton_append] using heq
  have h2 := List.append_cancel_left h1
  obtain ⟨hctx, hh⟩ := list_append_delim_injective
    (zeroSeparatorByte_not_mem_verifyContext ctx₁)
    (zeroSeparatorByte_not_mem_verifyContext ctx₂) h2
  exact ⟨verifyContext_bytes_injective hctx, hh⟩

/-- Cross-role domain separation: a server `DIDVerify` signing input can never collide with a
client `DIDVerify` signing input, for any transcript hashes. -/
theorem serverDIDVerify_ne_clientDIDVerify (h₁ h₂ : List Byte) :
    didVerifyContent .serverDIDVerify h₁ ≠ didVerifyContent .clientDIDVerify h₂ := by
  intro heq
  have h := (didVerifyContent_injective heq).1
  cases h

/-- Cross-mode domain separation (server side): a server `DIDVerify` signing input can never
collide with an RFC 8446 server `CertificateVerify` signing input. -/
theorem didVerify_ne_certVerify_server (h₁ h₂ : List Byte) :
    didVerifyContent .serverDIDVerify h₁ ≠ didVerifyContent .serverCertVerify h₂ := by
  intro heq
  have h := (didVerifyContent_injective heq).1
  cases h

/-- Cross-mode domain separation (client side): a client `DIDVerify` signing input can never
collide with an RFC 8446 client `CertificateVerify` signing input. -/
theorem didVerify_ne_certVerify_client (h₁ h₂ : List Byte) :
    didVerifyContent .clientDIDVerify h₁ ≠ didVerifyContent .clientCertVerify h₂ := by
  intro heq
  have h := (didVerifyContent_injective heq).1
  cases h

/-- Exact byte length of `didVerifyContent`. -/
theorem length_didVerifyContent (ctx : VerifyContext) (h : List Byte) :
    (didVerifyContent ctx h).length = 64 + ctx.bytes.length + 1 + h.length := by
  simp only [didVerifyContent, didVerifyPrefix, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]

/-- Authentication credential type verified per authenticating peer (`main.tex:154, 197, 307,
425`): 3-link X.509 certificate chain, Verifiable Credential (VC), or bare DID. -/
inductive IdentityAuthKind where
  /-- Three-link X.509 certificate chain (`Certificate` + `CertificateVerify`). -/
  | x509ThreeLink
  /-- Verifiable Credential (`VC` + `DIDVerify`, issuer signature + holder signature). -/
  | vc
  /-- Decentralized Identifier (`DID` + `DIDVerify`, holder signature only). -/
  | did
  deriving DecidableEq, Repr

/-- Number of asymmetric digital signature verifications performed to authenticate one peer
(`main.tex:107, 154-155, 197, 307, 443-453`):
- 3-link X.509 chain: leaf cert + intermediate cert + `CertificateVerify` = `3`;
- VC mode: Issuer's signature on VC + Holder's `DIDVerify` signature = `2`;
- DID mode: Holder's `DIDVerify` signature only = `1`. -/
def signatureVerificationsPerPeer : IdentityAuthKind → ℕ
  | .x509ThreeLink => 3
  | .vc => 2
  | .did => 1

@[simp]
theorem signatureVerificationsPerPeer_x509 :
    signatureVerificationsPerPeer .x509ThreeLink = 3 := by rfl

@[simp]
theorem signatureVerificationsPerPeer_vc :
    signatureVerificationsPerPeer .vc = 2 := by rfl

@[simp]
theorem signatureVerificationsPerPeer_did :
    signatureVerificationsPerPeer .did = 1 := by rfl

/-- Section 5 (`main.tex:307`): DID authentication reduces the number of signature verifications
by one compared to VC authentication. -/
theorem did_reduces_verifications_by_one :
    signatureVerificationsPerPeer .did + 1 = signatureVerificationsPerPeer .vc := by rfl

/-- VC authentication reduces the number of signature verifications by one compared to a
three-link X.509 certificate chain (`main.tex:443-449`). -/
theorem vc_reduces_verifications_by_one_vs_x509 :
    signatureVerificationsPerPeer .vc + 1 = signatureVerificationsPerPeer .x509ThreeLink := by rfl

end Papers.arxiv_2311_00386
