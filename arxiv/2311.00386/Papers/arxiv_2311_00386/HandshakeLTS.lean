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
# TLS 1.3 + SSI Handshake Protocol State Machine (`Cslib.LTS`)

Formalizes the message flows, negotiation rules, hybrid handshakes, fallback mechanism, and
`SSIRequest` abort conditions of Sections 3.1–3.4, 4.2, and 5 of `arXiv:2311.00386`
(`main.tex`) as a deterministic labelled transition system
`Cslib.LTS`.

## Main definitions

- `Papers.arxiv_2311_00386.EndpointCap`: endpoint SSI/X.509 capability and credential inventory
  (supported DID methods, owned DID method, VC availability, X.509 availability).
- `Papers.arxiv_2311_00386.ServerAuthPolicy`: server client-authentication request policy
  (unilateral, X.509 `CertificateRequest`, or SSI `SSIRequest` in VC or DID mode).
- `Papers.arxiv_2311_00386.clientAcceptsSSIRequest`: client-side `SSIRequest` acceptance check
  from Section 4.2.1 (`main.tex:271-272`).
- `Papers.arxiv_2311_00386.negotiateHandshake`: deterministic server-side negotiation of
  original X.509, SSI (VC or DID), hybrid (Figure 2(a)/(b)), and fallback modes
  (`main.tex:188-218, 302-318`).
- `Papers.arxiv_2311_00386.HandshakeStage`, `Papers.arxiv_2311_00386.HandshakeEvent`, and
  `Papers.arxiv_2311_00386.handshakeLTS`: the protocol state machine in `Cslib.LTS`.

## Main results

- `Papers.arxiv_2311_00386.handshakeLTS_deterministic`: `handshakeLTS` is a deterministic LTS
  (`Cslib.LTS.Deterministic`).
- `Papers.arxiv_2311_00386.original_handshake_completes`: Section 3.1 original TLS 1.3 handshake
  (unilateral and mutual).
- `Papers.arxiv_2311_00386.ssi_vc_handshake_completes` and
  `Papers.arxiv_2311_00386.ssi_did_handshake_completes`: Sections 3.2 and 5 SSI handshakes
  (unilateral and mutual).
- `Papers.arxiv_2311_00386.hybrid_clientX509_serverSSI_completes` and
  `Papers.arxiv_2311_00386.hybrid_clientSSI_serverX509_completes`: Section 3.3 Figures 2(a)
  and 2(b) hybrid handshakes.
- `Papers.arxiv_2311_00386.fallback_legacy_server_completes` and
  `Papers.arxiv_2311_00386.fallback_disjoint_didMethods_completes`: Section 3.4 fallback to the
  original X.509 handshake when the server does not support SSI or lacks a matching DID method.
- `Papers.arxiv_2311_00386.client_aborts_incompatible_ssiRequest` and
  `Papers.arxiv_2311_00386.aborted_cannot_reach_completed`: Section 4.2.1 abort soundness.
- `Papers.arxiv_2311_00386.completed_implies_negotiated`: reachability invariant proved via
  `Cslib.LTS.mtrInv_of_trInv`.
-/

public section

namespace Papers.arxiv_2311_00386

open Cslib

/-- Authentication capabilities and credential inventory of a TLS 1.3 endpoint
(`main.tex:188-218, 242-244, 305-318`). -/
@[ext]
structure EndpointCap where
  /-- Whether the endpoint implements the SSI TLS 1.3 extensions and messages. -/
  supportsSSI : Bool
  /-- Distributed ledgers (DID methods) the endpoint can resolve (`main.tex:242`). -/
  supportedMethods : List DIDMethod
  /-- DID method of the endpoint's own DID, if it holds one (`main.tex:242-244`). -/
  ownedDIDMethod : Option DIDMethod
  /-- Whether the endpoint holds a Verifiable Credential for its DID (`main.tex:100, 195`). -/
  hasVC : Bool
  /-- Whether the endpoint holds an X.509 certificate chain (`main.tex:154, 215-217`). -/
  hasX509 : Bool
  deriving DecidableEq, Repr

/-- Section 4.1.1 (`main.tex:242`): an SSI node creates its DID in at least one DLT it supports. -/
def EndpointCap.OwnsSupportedDID (e : EndpointCap) : Prop :=
  ∃ m : DIDMethod, e.ownedDIDMethod = some m ∧ m ∈ e.supportedMethods

/-- Whether an endpoint owns a DID belonging to at least one DID method in `methods`
(`main.tex:244, 272`). -/
def EndpointCap.hasDIDIn (e : EndpointCap) (methods : List DIDMethod) : Bool :=
  match e.ownedDIDMethod with
  | none => false
  | some m => methods.contains m

/-- Server policy for requesting client authentication during the handshake
(`main.tex:156, 193, 208-209, 270-273`). -/
inductive ServerAuthPolicy where
  /-- Unilateral (server-only) authentication. -/
  | unilateral
  /-- Request X.509 client authentication (`CertificateRequest`). -/
  | requestX509
  /-- Request SSI client authentication (`SSIRequest`) with preferred mode (`did` or `vc`) and
  accepted signature algorithms. -/
  | requestSSI (preferredMode : AuthenticationMode) (sigAlgs : List RFC8446SigScheme)
  deriving DecidableEq, Repr

/-- Outcome of server-side handshake mode negotiation (`main.tex:188-218, 270-273, 307-317`). -/
@[ext]
structure NegotiationOutcome where
  /-- Credential kind used by the server to authenticate to the client. -/
  serverAuth : IdentityAuthKind
  /-- Optional credential kind requested from the client (`none` for unilateral). -/
  clientAuth : Option IdentityAuthKind
  /-- `SSIRequest` message sent by the server when `clientAuth` is `some .vc` or `some .did`. -/
  ssiRequest : Option SSIRequest
  /-- Whether this outcome represents a fallback from an SSI proposal to original X.509. -/
  fellBackToX509 : Bool
  deriving DecidableEq, Repr

/-- Convert an SSI `AuthenticationMode` to its `IdentityAuthKind` (`vc ↦ .vc`, `did ↦ .did`,
`x509OrHybrid ↦ .x509ThreeLink`). -/
def authModeToKind : AuthenticationMode → IdentityAuthKind
  | .x509OrHybrid => .x509ThreeLink
  | .did => .did
  | .vc => .vc

@[simp]
theorem authModeToKind_vc : authModeToKind .vc = .vc := by rfl

@[simp]
theorem authModeToKind_did : authModeToKind .did = .did := by rfl

@[simp]
theorem authModeToKind_x509 : authModeToKind .x509OrHybrid = .x509ThreeLink := by rfl

/-- Common DID methods supported by both client and server (`main.tex:192, 271`). -/
def commonDIDMethods (serverMethods clientMethods : List DIDMethod) : List DIDMethod :=
  serverMethods.filter fun m => clientMethods.contains m

/-- Every DID method in `commonDIDMethods s c` belongs to both `s` and `c`. -/
theorem mem_commonDIDMethods_iff {s c : List DIDMethod} {m : DIDMethod} :
    m ∈ commonDIDMethods s c ↔ m ∈ s ∧ m ∈ c := by
  simp [commonDIDMethods, List.mem_filter]

/-- Client-side `SSIRequest` validation predicate from Section 4.2.1 (`main.tex:271-272`):
1. `req` is well-formed (`authn` is `DID` or `VC`, `didMethods` nonempty and `≤ 255`, `sigAlgs`
   nonempty);
2. If the client sent an SSI mode in `ClientHello`, `req` must select the exact same `authn` mode
   and a subset of the client's offered `didMethods`; if the client sent the hybrid trigger
   `(0, [])` (`main.tex:209, 245`), any SSI mode is allowed; if the client sent no
   `ssi_parameters`, an `SSIRequest` is rejected;
3. The client must own a DID in one of the ledgers listed in `req.ssiParams.didMethods` (and
   possess a VC when `req.ssiParams.authn = .vc`). -/
def clientAcceptsSSIRequest (c : EndpointCap) (offer : Option SSIParameters)
    (req : SSIRequest) : Prop :=
  c.supportsSSI = true ∧
  req.WellFormed ∧
  c.hasDIDIn req.ssiParams.didMethods = true ∧
  (req.ssiParams.authn = .vc → c.hasVC = true) ∧
  match offer with
  | none => False
  | some ext =>
      if ext.authn.isSSI = true then
        req.ssiParams.authn = ext.authn ∧
        ∀ m ∈ req.ssiParams.didMethods, m ∈ ext.didMethods
      else
        ext = SSIParameters.hybridClientTrigger

/-- Sufficient condition producing `clientAcceptsSSIRequest` in pure SSI mode (`VC` or `DID`)
when client and server share a common DID method owned by the client (`main.tex:271-272`). -/
theorem clientAcceptsSSIRequest_of_ssi_common (c : EndpointCap) (mode : AuthenticationMode)
    (clientMethods serverMethods : List DIDMethod) (sigAlgs : List RFC8446SigScheme)
    (hmode : mode.isSSI = true) (hcssi : c.supportsSSI = true)
    (hcvc : mode = .vc → c.hasVC = true)
    (hcdid : c.hasDIDIn (commonDIDMethods serverMethods clientMethods) = true)
    (hlen : (commonDIDMethods serverMethods clientMethods).length ≤ 255)
    (hsalgs : sigAlgs ≠ []) :
    clientAcceptsSSIRequest c (some ⟨mode, clientMethods⟩)
      ⟨⟨mode, commonDIDMethods serverMethods clientMethods⟩, sigAlgs⟩ := by
  have hne : commonDIDMethods serverMethods clientMethods ≠ [] := by
    intro hnil
    have hcdid' : c.hasDIDIn [] = true := hnil ▸ hcdid
    cases h : c.ownedDIDMethod <;> simp [EndpointCap.hasDIDIn, h] at hcdid'
  have hpos : 1 ≤ (commonDIDMethods serverMethods clientMethods).length :=
    List.length_pos_iff.mpr hne
  refine ⟨hcssi, SSIRequest.wellFormed_iff.mpr
    ⟨hmode, SSIParameters.strictlyNonemptyList_iff.mpr ⟨hpos, hlen⟩, hsalgs⟩,
    hcdid, hcvc, ?_⟩
  simp only [hmode, ↓reduceIte]
  exact ⟨trivial, fun m hm => (mem_commonDIDMethods_iff.mp hm).2⟩

/-- Whether the server can authenticate itself using SSI mode `mode` (`vc` or `did`) against a
client's offered `didMethods` (`main.tex:216-217, 244, 307`). -/
def serverCanAuthSSI (s : EndpointCap) (mode : AuthenticationMode)
    (clientMethods : List DIDMethod) : Bool :=
  s.supportsSSI &&
  s.hasDIDIn clientMethods &&
  match mode with
  | .vc => s.hasVC
  | .did => true
  | .x509OrHybrid => false

/-- Deterministic server-side handshake negotiation implementing Sections 3.1–3.4, 4.2.1, and 5
(`main.tex:146-218, 270-273, 307-317`). -/
def negotiateHandshake (s : EndpointCap) (policy : ServerAuthPolicy)
    (offer : Option SSIParameters) : NegotiationOutcome :=
  match offer with
  | none =>
    -- Section 3.1: Original TLS 1.3 handshake.
    match policy with
    | .unilateral => ⟨.x509ThreeLink, none, none, false⟩
    | .requestX509 => ⟨.x509ThreeLink, some .x509ThreeLink, none, false⟩
    | .requestSSI _ _ => ⟨.x509ThreeLink, some .x509ThreeLink, none, false⟩
  | some ext =>
    if !s.supportsSSI then
      -- Section 3.4 (main.tex:216): legacy server ignores `ssi_parameters` and falls back to X.509.
      match policy with
      | .unilateral => ⟨.x509ThreeLink, none, none, true⟩
      | .requestX509 => ⟨.x509ThreeLink, some .x509ThreeLink, none, true⟩
      | .requestSSI _ _ => ⟨.x509ThreeLink, some .x509ThreeLink, none, true⟩
    else if ext.authn.isSSI then
      if serverCanAuthSSI s ext.authn ext.didMethods then
        let srvKind := authModeToKind ext.authn
        match policy with
        | .unilateral =>
          -- Sections 3.2 & 5: Unilateral SSI handshake (VC or DID).
          ⟨srvKind, none, none, false⟩
        | .requestX509 =>
          -- Section 3.3, Fig. 2(a) (main.tex:208): Hybrid 1 (X.509 client, SSI server).
          ⟨srvKind, some .x509ThreeLink, none, false⟩
        | .requestSSI _ sigAlgs =>
          -- Sections 3.2, 4.2.1, 5 (main.tex:270-273): Mutual SSI handshake using client's mode
          -- and the common set of DID methods.
          let common := commonDIDMethods s.supportedMethods ext.didMethods
          let req : SSIRequest := ⟨⟨ext.authn, common⟩, sigAlgs⟩
          ⟨srvKind, some srvKind, some req, false⟩
      else
        -- Section 3.4 (main.tex:217): server lacks a DID in client's methods -> fallback to X.509.
        match policy with
        | .unilateral => ⟨.x509ThreeLink, none, none, true⟩
        | .requestX509 => ⟨.x509ThreeLink, some .x509ThreeLink, none, true⟩
        | .requestSSI _ _ => ⟨.x509ThreeLink, some .x509ThreeLink, none, true⟩
    else
      -- Section 3.3, Fig. 2(b) (main.tex:209, 245): Client sent `authn = 0`, empty `did_methods`.
      match policy with
      | .requestSSI prefMode sigAlgs =>
        if prefMode.isSSI && ext = SSIParameters.hybridClientTrigger then
          let req : SSIRequest := ⟨⟨prefMode, s.supportedMethods⟩, sigAlgs⟩
          ⟨.x509ThreeLink, some (authModeToKind prefMode), some req, false⟩
        else
          ⟨.x509ThreeLink, none, none, true⟩
      | .unilateral => ⟨.x509ThreeLink, none, none, true⟩
      | .requestX509 => ⟨.x509ThreeLink, some .x509ThreeLink, none, true⟩

/-- Protocol stages in the TLS 1.3 + SSI handshake state machine. -/
inductive HandshakeStage where
  /-- Initial state before `ClientHello`. -/
  | init
  /-- Client has sent `ClientHello` with optional `ssi_parameters`. -/
  | awaitServerHello (offer : Option SSIParameters)
  /-- Server has sent `ServerHello` and resolved the negotiation outcome. -/
  | awaitAuthRequest (offer : Option SSIParameters) (out : NegotiationOutcome)
  /-- Server sent `SSIRequest`; client must check Section 4.2.1 acceptance conditions. -/
  | checkSSIRequest (offer : Option SSIParameters) (out : NegotiationOutcome) (req : SSIRequest)
  /-- Server sends its identity message (`Certificate`, `VC`, or `DID`). -/
  | awaitServerIdentity (out : NegotiationOutcome)
  /-- Server sends `CertificateVerify` or `DIDVerify`. -/
  | awaitServerVerify (out : NegotiationOutcome)
  /-- Server sends `Finished`. -/
  | awaitServerFinished (out : NegotiationOutcome)
  /-- Client sends its identity message (mutual/hybrid handshakes only). -/
  | awaitClientIdentity (out : NegotiationOutcome) (cliKind : IdentityAuthKind)
  /-- Client sends `CertificateVerify` or `DIDVerify`. -/
  | awaitClientVerify (out : NegotiationOutcome) (cliKind : IdentityAuthKind)
  /-- Client sends `Finished`. -/
  | awaitClientFinished (out : NegotiationOutcome)
  /-- Handshake completed with authenticated `serverAuth` and optional `clientAuth`. -/
  | completed (out : NegotiationOutcome)
  /-- Handshake aborted by the client (e.g. Section 4.2.1 `SSIRequest` violation). -/
  | aborted
  deriving DecidableEq, Repr

/-- Transition labels corresponding to handshake messages and client verification actions
(`main.tex:150-218, 268-318`). -/
inductive HandshakeEvent where
  /-- `ClientHello` carrying optional `ssi_parameters` extension. -/
  | clientHello (offer : Option SSIParameters)
  /-- `ServerHello` establishing ephemeral DH key exchange and cipher suite. -/
  | serverHello
  /-- `CertificateRequest` requesting X.509 client authentication. -/
  | certificateRequest
  /-- `SSIRequest` requesting SSI (VC or DID) client authentication. -/
  | ssiRequest (req : SSIRequest)
  /-- Client accepts `SSIRequest` after Section 4.2.1 validation. -/
  | acceptSSIRequest
  /-- Client aborts upon incompatible `SSIRequest` (`main.tex:272`). -/
  | abortSSIRequest
  /-- Server `Certificate` message (X.509). -/
  | serverCertificate
  /-- Server `VC` message (`main.tex:281-288`). -/
  | serverVC
  /-- Server `DID` message (`main.tex:308-315`). -/
  | serverDID
  /-- Server `CertificateVerify` message. -/
  | serverCertificateVerify
  /-- Server `DIDVerify` message (`main.tex:290-299`). -/
  | serverDIDVerify
  /-- Server `Finished` message. -/
  | serverFinished
  /-- Client `Certificate` message (X.509). -/
  | clientCertificate
  /-- Client `VC` message. -/
  | clientVC
  /-- Client `DID` message. -/
  | clientDID
  /-- Client `CertificateVerify` message. -/
  | clientCertificateVerify
  /-- Client `DIDVerify` message. -/
  | clientDIDVerify
  /-- Client `Finished` message. -/
  | clientFinished
  deriving DecidableEq, Repr

/-- One-step transition relation of the TLS 1.3 + SSI handshake protocol for client `c`, server
`s`, and server authentication policy `policy`. -/
inductive HandshakeStep (c s : EndpointCap) (policy : ServerAuthPolicy) :
    HandshakeStage → HandshakeEvent → HandshakeStage → Prop where
  | sendClientHello (offer : Option SSIParameters) :
      HandshakeStep c s policy .init (.clientHello offer) (.awaitServerHello offer)
  | sendServerHello (offer : Option SSIParameters) :
      HandshakeStep c s policy
        (.awaitServerHello offer) .serverHello
        (.awaitAuthRequest offer (negotiateHandshake s policy offer))
  | sendCertRequest (offer : Option SSIParameters) (out : NegotiationOutcome)
      (h : out.clientAuth = some .x509ThreeLink) (hreq : out.ssiRequest = none) :
      HandshakeStep c s policy
        (.awaitAuthRequest offer out) .certificateRequest (.awaitServerIdentity out)
  | sendSSIRequest (offer : Option SSIParameters) (out : NegotiationOutcome) (req : SSIRequest)
      (hreq : out.ssiRequest = some req) :
      HandshakeStep c s policy
        (.awaitAuthRequest offer out) (.ssiRequest req) (.checkSSIRequest offer out req)
  | clientAcceptSSI (offer : Option SSIParameters) (out : NegotiationOutcome) (req : SSIRequest)
      (hacc : clientAcceptsSSIRequest c offer req) :
      HandshakeStep c s policy
        (.checkSSIRequest offer out req) .acceptSSIRequest (.awaitServerIdentity out)
  | clientAbortSSI (offer : Option SSIParameters) (out : NegotiationOutcome) (req : SSIRequest)
      (hrej : ¬clientAcceptsSSIRequest c offer req) :
      HandshakeStep c s policy
        (.checkSSIRequest offer out req) .abortSSIRequest .aborted
  | sendServerCertUnilateral (offer : Option SSIParameters) (out : NegotiationOutcome)
      (huni : out.clientAuth = none) (hsrv : out.serverAuth = .x509ThreeLink)
      (hx509 : s.hasX509 = true) :
      HandshakeStep c s policy
        (.awaitAuthRequest offer out) .serverCertificate (.awaitServerVerify out)
  | sendServerVCUnilateral (offer : Option SSIParameters) (out : NegotiationOutcome)
      (huni : out.clientAuth = none) (hsrv : out.serverAuth = .vc) :
      HandshakeStep c s policy
        (.awaitAuthRequest offer out) .serverVC (.awaitServerVerify out)
  | sendServerDIDUnilateral (offer : Option SSIParameters) (out : NegotiationOutcome)
      (huni : out.clientAuth = none) (hsrv : out.serverAuth = .did) :
      HandshakeStep c s policy
        (.awaitAuthRequest offer out) .serverDID (.awaitServerVerify out)
  | sendServerCert (out : NegotiationOutcome)
      (hsrv : out.serverAuth = .x509ThreeLink) (hx509 : s.hasX509 = true) :
      HandshakeStep c s policy
        (.awaitServerIdentity out) .serverCertificate (.awaitServerVerify out)
  | sendServerVC (out : NegotiationOutcome) (hsrv : out.serverAuth = .vc) :
      HandshakeStep c s policy
        (.awaitServerIdentity out) .serverVC (.awaitServerVerify out)
  | sendServerDID (out : NegotiationOutcome) (hsrv : out.serverAuth = .did) :
      HandshakeStep c s policy
        (.awaitServerIdentity out) .serverDID (.awaitServerVerify out)
  | sendServerCertVerify (out : NegotiationOutcome) (hsrv : out.serverAuth = .x509ThreeLink) :
      HandshakeStep c s policy
        (.awaitServerVerify out) .serverCertificateVerify (.awaitServerFinished out)
  | sendServerDIDVerify (out : NegotiationOutcome) (hsrv : out.serverAuth ≠ .x509ThreeLink) :
      HandshakeStep c s policy
        (.awaitServerVerify out) .serverDIDVerify (.awaitServerFinished out)
  | sendServerFinishedUnilateral (out : NegotiationOutcome) (huni : out.clientAuth = none) :
      HandshakeStep c s policy
        (.awaitServerFinished out) .serverFinished (.awaitClientFinished out)
  | sendServerFinishedMutual (out : NegotiationOutcome) (cliKind : IdentityAuthKind)
      (hmut : out.clientAuth = some cliKind) :
      HandshakeStep c s policy
        (.awaitServerFinished out) .serverFinished (.awaitClientIdentity out cliKind)
  | sendClientCert (out : NegotiationOutcome) (hx509 : c.hasX509 = true) :
      HandshakeStep c s policy
        (.awaitClientIdentity out .x509ThreeLink) .clientCertificate
        (.awaitClientVerify out .x509ThreeLink)
  | sendClientVC (out : NegotiationOutcome) :
      HandshakeStep c s policy
        (.awaitClientIdentity out .vc) .clientVC (.awaitClientVerify out .vc)
  | sendClientDID (out : NegotiationOutcome) :
      HandshakeStep c s policy
        (.awaitClientIdentity out .did) .clientDID (.awaitClientVerify out .did)
  | sendClientCertVerify (out : NegotiationOutcome) :
      HandshakeStep c s policy
        (.awaitClientVerify out .x509ThreeLink) .clientCertificateVerify (.awaitClientFinished out)
  | sendClientDIDVerify (out : NegotiationOutcome) (cliKind : IdentityAuthKind)
      (hssi : cliKind ≠ .x509ThreeLink) :
      HandshakeStep c s policy
        (.awaitClientVerify out cliKind) .clientDIDVerify (.awaitClientFinished out)
  | sendClientFinished (out : NegotiationOutcome) :
      HandshakeStep c s policy
        (.awaitClientFinished out) .clientFinished (.completed out)

/-- The canonical `Cslib.LTS` modelling the TLS 1.3 + SSI handshake protocol
(`main.tex:143-218, 268-318`). -/
def handshakeLTS (c s : EndpointCap) (policy : ServerAuthPolicy) :
    LTS HandshakeStage HandshakeEvent where
  Tr := HandshakeStep c s policy

/-- The TLS 1.3 + SSI handshake protocol state machine is deterministic
(`Cslib.LTS.Deterministic`). -/
theorem handshakeLTS_deterministic (c s : EndpointCap) (policy : ServerAuthPolicy) :
    (handshakeLTS c s policy).Deterministic := by
  constructor
  intro st μ st₁ st₂ h₁ h₂
  change HandshakeStep c s policy st μ st₁ at h₁
  change HandshakeStep c s policy st μ st₂ at h₂
  cases h₁ <;> cases h₂ <;> first | rfl | simp_all

/-- Both `completed out` and `aborted` are terminal states in `handshakeLTS`. -/
theorem completed_isTerminal (c s : EndpointCap) (policy : ServerAuthPolicy)
    (out : NegotiationOutcome) :
    (handshakeLTS c s policy).IsTerminal (.completed out) := by
  intro μ st' h
  change HandshakeStep c s policy (.completed out) μ st' at h
  cases h

/-- `aborted` is a terminal state in `handshakeLTS`. -/
theorem aborted_isTerminal (c s : EndpointCap) (policy : ServerAuthPolicy) :
    (handshakeLTS c s policy).IsTerminal .aborted := by
  intro μ st' h
  change HandshakeStep c s policy .aborted μ st' at h
  cases h

/-- Once aborted, the handshake can never reach any `completed` state. -/
theorem aborted_cannot_reach_completed (c s : EndpointCap) (policy : ServerAuthPolicy)
    (out : NegotiationOutcome) :
    ¬(handshakeLTS c s policy).CanReach .aborted (.completed out) := by
  rintro ⟨μs, hm⟩
  cases hm with
  | stepL hstep _ => exact aborted_isTerminal c s policy _ _ hstep

private theorem mtr_step {c s : EndpointCap} {policy : ServerAuthPolicy}
    {st₁ st₂ st₃ : HandshakeStage} {μ : HandshakeEvent} {μs : List HandshakeEvent}
    (h1 : HandshakeStep c s policy st₁ μ st₂)
    (h2 : (handshakeLTS c s policy).MTr st₂ μs st₃) :
    (handshakeLTS c s policy).MTr st₁ (μ :: μs) st₃ :=
  LTS.MTr.stepL h1 h2

/-- **Section 3.1 (`main.tex:146-156`)**: Original TLS 1.3 unilateral X.509 handshake completes
with server X.509 authentication and no client authentication. -/
theorem original_unilateral_handshake_completes (c s : EndpointCap) (hs : s.hasX509 = true) :
    ∃ μs, (handshakeLTS c s .unilateral).MTr .init μs
      (.completed ⟨.x509ThreeLink, none, none, false⟩) := by
  refine ⟨[.clientHello none, .serverHello, .serverCertificate,
    .serverCertificateVerify, .serverFinished, .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello none)
  apply mtr_step (.sendServerHello none)
  have hneg : negotiateHandshake s .unilateral none = ⟨.x509ThreeLink, none, none, false⟩ := rfl
  rw [hneg]
  apply mtr_step (.sendServerCertUnilateral none _ rfl rfl hs)
  apply mtr_step (.sendServerCertVerify _ rfl)
  apply mtr_step (.sendServerFinishedUnilateral _ rfl)
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 3.1 (`main.tex:146-156`)**: Original TLS 1.3 mutually authenticated X.509 handshake
completes with X.509 authentication for both server and client. -/
theorem original_mutual_handshake_completes (c s : EndpointCap)
    (hc : c.hasX509 = true) (hs : s.hasX509 = true) :
    ∃ μs, (handshakeLTS c s .requestX509).MTr .init μs
      (.completed ⟨.x509ThreeLink, some .x509ThreeLink, none, false⟩) := by
  refine ⟨[.clientHello none, .serverHello, .certificateRequest, .serverCertificate,
    .serverCertificateVerify, .serverFinished, .clientCertificate,
    .clientCertificateVerify, .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello none)
  apply mtr_step (.sendServerHello none)
  have hneg : negotiateHandshake s .requestX509 none =
      ⟨.x509ThreeLink, some .x509ThreeLink, none, false⟩ := rfl
  rw [hneg]
  apply mtr_step (.sendCertRequest none _ rfl rfl)
  apply mtr_step (.sendServerCert _ rfl hs)
  apply mtr_step (.sendServerCertVerify _ rfl)
  apply mtr_step (.sendServerFinishedMutual _ .x509ThreeLink rfl)
  apply mtr_step (.sendClientCert _ hc)
  apply mtr_step (.sendClientCertVerify _)
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 3.2 (`main.tex:188-198`)**: Unilateral SSI handshake with VC authentication mode
completes whenever the server supports SSI, holds a VC, and owns a DID in the client's offered
`didMethods`. -/
theorem ssi_vc_unilateral_handshake_completes (c s : EndpointCap) (methods : List DIDMethod)
    (hssi : s.supportsSSI = true) (hvc : s.hasVC = true) (hdid : s.hasDIDIn methods = true) :
    ∃ μs, (handshakeLTS c s .unilateral).MTr .init μs
      (.completed ⟨.vc, none, none, false⟩) := by
  let ext : SSIParameters := ⟨.vc, methods⟩
  refine ⟨[.clientHello (some ext), .serverHello, .serverVC,
    .serverDIDVerify, .serverFinished, .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello (some ext))
  apply mtr_step (.sendServerHello (some ext))
  have hneg : negotiateHandshake s .unilateral (some ext) = ⟨.vc, none, none, false⟩ := by
    simp [negotiateHandshake, serverCanAuthSSI, ext, hssi, hvc, hdid]
  rw [hneg]
  apply mtr_step (.sendServerVCUnilateral (some ext) _ rfl rfl)
  apply mtr_step (.sendServerDIDVerify _ (by decide))
  apply mtr_step (.sendServerFinishedUnilateral _ rfl)
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 3.2 & 4.2.1 (`main.tex:188-198, 270-299`)**: Mutually authenticated SSI handshake
with VC mode completes whenever both client and server support SSI, hold VCs, own DIDs in each
other's supported methods, and share at most `255` common DID methods with a nonempty algorithm
list. -/
theorem ssi_vc_mutual_handshake_completes (c s : EndpointCap) (methods : List DIDMethod)
    (sigAlgs : List RFC8446SigScheme)
    (hcssi : c.supportsSSI = true) (hcvc : c.hasVC = true)
    (hsssi : s.supportsSSI = true) (hsvc : s.hasVC = true)
    (hsdid : s.hasDIDIn methods = true)
    (hcdid : c.hasDIDIn (commonDIDMethods s.supportedMethods methods) = true)
    (hlen : (commonDIDMethods s.supportedMethods methods).length ≤ 255)
    (hsalgs : sigAlgs ≠ []) :
    ∃ req μs, (handshakeLTS c s (.requestSSI .vc sigAlgs)).MTr .init μs
      (.completed ⟨.vc, some .vc, some req, false⟩) := by
  let ext : SSIParameters := ⟨.vc, methods⟩
  let common := commonDIDMethods s.supportedMethods methods
  let req : SSIRequest := ⟨⟨.vc, common⟩, sigAlgs⟩
  have hacc : clientAcceptsSSIRequest c (some ext) req :=
    clientAcceptsSSIRequest_of_ssi_common c .vc methods s.supportedMethods sigAlgs
      AuthenticationMode.isSSI_vc hcssi (fun _ => hcvc) hcdid hlen hsalgs
  refine ⟨req, [.clientHello (some ext), .serverHello, .ssiRequest req, .acceptSSIRequest,
    .serverVC, .serverDIDVerify, .serverFinished, .clientVC, .clientDIDVerify,
    .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello (some ext))
  apply mtr_step (.sendServerHello (some ext))
  have hneg : negotiateHandshake s (.requestSSI .vc sigAlgs) (some ext) =
      ⟨.vc, some .vc, some req, false⟩ := by
    simp [negotiateHandshake, serverCanAuthSSI, ext, hsssi, hsvc, hsdid, req, common]
  rw [hneg]
  apply mtr_step (.sendSSIRequest (some ext) _ req rfl)
  apply mtr_step (.clientAcceptSSI (some ext) _ req hacc)
  apply mtr_step (.sendServerVC _ rfl)
  apply mtr_step (.sendServerDIDVerify _ (by simp))
  apply mtr_step (.sendServerFinishedMutual _ .vc rfl)
  apply mtr_step (.sendClientVC _)
  apply mtr_step (.sendClientDIDVerify _ .vc (by simp))
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 5 (`main.tex:302-318`)**: Unilateral SSI handshake with DID authentication mode
completes whenever the server supports SSI and owns a DID in the client's offered `didMethods`
(no VC required). -/
theorem ssi_did_unilateral_handshake_completes (c s : EndpointCap) (methods : List DIDMethod)
    (hssi : s.supportsSSI = true) (hdid : s.hasDIDIn methods = true) :
    ∃ μs, (handshakeLTS c s .unilateral).MTr .init μs
      (.completed ⟨.did, none, none, false⟩) := by
  let ext : SSIParameters := ⟨.did, methods⟩
  refine ⟨[.clientHello (some ext), .serverHello, .serverDID,
    .serverDIDVerify, .serverFinished, .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello (some ext))
  apply mtr_step (.sendServerHello (some ext))
  have hneg : negotiateHandshake s .unilateral (some ext) = ⟨.did, none, none, false⟩ := by
    simp [negotiateHandshake, serverCanAuthSSI, ext, hssi, hdid]
  rw [hneg]
  apply mtr_step (.sendServerDIDUnilateral (some ext) _ rfl rfl)
  apply mtr_step (.sendServerDIDVerify _ (by decide))
  apply mtr_step (.sendServerFinishedUnilateral _ rfl)
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 5 (`main.tex:307-317`)**: Mutually authenticated SSI handshake with DID
authentication mode completes without requiring VCs from either peer. -/
theorem ssi_did_mutual_handshake_completes (c s : EndpointCap) (methods : List DIDMethod)
    (sigAlgs : List RFC8446SigScheme)
    (hcssi : c.supportsSSI = true) (hsssi : s.supportsSSI = true)
    (hsdid : s.hasDIDIn methods = true)
    (hcdid : c.hasDIDIn (commonDIDMethods s.supportedMethods methods) = true)
    (hlen : (commonDIDMethods s.supportedMethods methods).length ≤ 255)
    (hsalgs : sigAlgs ≠ []) :
    ∃ req μs, (handshakeLTS c s (.requestSSI .did sigAlgs)).MTr .init μs
      (.completed ⟨.did, some .did, some req, false⟩) := by
  let ext : SSIParameters := ⟨.did, methods⟩
  let common := commonDIDMethods s.supportedMethods methods
  let req : SSIRequest := ⟨⟨.did, common⟩, sigAlgs⟩
  have hacc : clientAcceptsSSIRequest c (some ext) req :=
    clientAcceptsSSIRequest_of_ssi_common c .did methods s.supportedMethods sigAlgs
      AuthenticationMode.isSSI_did hcssi (fun h => by cases h) hcdid hlen hsalgs
  refine ⟨req, [.clientHello (some ext), .serverHello, .ssiRequest req, .acceptSSIRequest,
    .serverDID, .serverDIDVerify, .serverFinished, .clientDID, .clientDIDVerify,
    .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello (some ext))
  apply mtr_step (.sendServerHello (some ext))
  have hneg : negotiateHandshake s (.requestSSI .did sigAlgs) (some ext) =
      ⟨.did, some .did, some req, false⟩ := by
    simp [negotiateHandshake, serverCanAuthSSI, ext, hsssi, hsdid, req, common]
  rw [hneg]
  apply mtr_step (.sendSSIRequest (some ext) _ req rfl)
  apply mtr_step (.clientAcceptSSI (some ext) _ req hacc)
  apply mtr_step (.sendServerDID _ rfl)
  apply mtr_step (.sendServerDIDVerify _ (by simp))
  apply mtr_step (.sendServerFinishedMutual _ .did rfl)
  apply mtr_step (.sendClientDID _)
  apply mtr_step (.sendClientDIDVerify _ .did (by simp))
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 3.3, Figure 2(a) (`main.tex:205-208, 317`)**: Hybrid handshake 1 — the client
authenticates with an X.509 certificate while the server authenticates with a VC (or DID). -/
theorem hybrid_clientX509_serverSSI_completes (c s : EndpointCap) (mode : AuthenticationMode)
    (methods : List DIDMethod)
    (hmode : mode.isSSI = true) (hcx509 : c.hasX509 = true)
    (hcan : serverCanAuthSSI s mode methods = true) :
    ∃ μs, (handshakeLTS c s .requestX509).MTr .init μs
      (.completed ⟨authModeToKind mode, some .x509ThreeLink, none, false⟩) := by
  let ext : SSIParameters := ⟨mode, methods⟩
  have hsssi : s.supportsSSI = true := by
    cases h : s.supportsSSI
    · simp [serverCanAuthSSI, h] at hcan
    · rfl
  have hneg : negotiateHandshake s .requestX509 (some ext) =
      ⟨authModeToKind mode, some .x509ThreeLink, none, false⟩ := by
    simp [negotiateHandshake, ext, hsssi, hmode, hcan]
  cases mode with
  | x509OrHybrid => simp at hmode
  | vc =>
    refine ⟨[.clientHello (some ext), .serverHello, .certificateRequest, .serverVC,
      .serverDIDVerify, .serverFinished, .clientCertificate,
      .clientCertificateVerify, .clientFinished], ?_⟩
    apply mtr_step (.sendClientHello (some ext))
    apply mtr_step (.sendServerHello (some ext))
    rw [hneg]
    apply mtr_step (.sendCertRequest (some ext) _ rfl rfl)
    apply mtr_step (.sendServerVC _ rfl)
    apply mtr_step (.sendServerDIDVerify _ (by decide))
    apply mtr_step (.sendServerFinishedMutual _ .x509ThreeLink rfl)
    apply mtr_step (.sendClientCert _ hcx509)
    apply mtr_step (.sendClientCertVerify _)
    apply mtr_step (.sendClientFinished _)
    exact LTS.MTr.refl
  | did =>
    refine ⟨[.clientHello (some ext), .serverHello, .certificateRequest, .serverDID,
      .serverDIDVerify, .serverFinished, .clientCertificate,
      .clientCertificateVerify, .clientFinished], ?_⟩
    apply mtr_step (.sendClientHello (some ext))
    apply mtr_step (.sendServerHello (some ext))
    rw [hneg]
    apply mtr_step (.sendCertRequest (some ext) _ rfl rfl)
    apply mtr_step (.sendServerDID _ rfl)
    apply mtr_step (.sendServerDIDVerify _ (by decide))
    apply mtr_step (.sendServerFinishedMutual _ .x509ThreeLink rfl)
    apply mtr_step (.sendClientCert _ hcx509)
    apply mtr_step (.sendClientCertVerify _)
    apply mtr_step (.sendClientFinished _)
    exact LTS.MTr.refl

/-- **Section 3.3, Figure 2(b) (`main.tex:209, 245, 317`)**: Hybrid handshake 2 — the client
sends `ssi_parameters` with `authn = 0` and empty `did_methods`, the server responds with
`SSIRequest` (its full supported DID methods) plus `Certificate`/`CertificateVerify`, and the
client authenticates with VC (or DID). -/
theorem hybrid_clientSSI_serverX509_completes (c s : EndpointCap) (mode : AuthenticationMode)
    (sigAlgs : List RFC8446SigScheme)
    (hmode : mode.isSSI = true) (hcssi : c.supportsSSI = true)
    (hsssi : s.supportsSSI = true) (hsx509 : s.hasX509 = true)
    (hcdid : c.hasDIDIn s.supportedMethods = true)
    (hcvc : mode = .vc → c.hasVC = true)
    (hlen : s.supportedMethods.length ≤ 255) (hsalgs : sigAlgs ≠ []) :
    ∃ req μs, (handshakeLTS c s (.requestSSI mode sigAlgs)).MTr .init μs
      (.completed ⟨.x509ThreeLink, some (authModeToKind mode), some req, false⟩) := by
  let ext := SSIParameters.hybridClientTrigger
  let req : SSIRequest := ⟨⟨mode, s.supportedMethods⟩, sigAlgs⟩
  have hne : s.supportedMethods ≠ [] := by
    intro hnil
    have hcdid' : c.hasDIDIn [] = true := hnil ▸ hcdid
    cases h : c.ownedDIDMethod <;> simp [EndpointCap.hasDIDIn, h] at hcdid'
  have hpos : 1 ≤ s.supportedMethods.length := List.length_pos_iff.mpr hne
  have hacc : clientAcceptsSSIRequest c (some ext) req := by
    refine ⟨hcssi, SSIRequest.wellFormed_iff.mpr
      ⟨hmode, SSIParameters.strictlyNonemptyList_iff.mpr ⟨hpos, hlen⟩, hsalgs⟩,
      hcdid, hcvc, ?_⟩
    simp [ext]
  have hneg : negotiateHandshake s (.requestSSI mode sigAlgs) (some ext) =
      ⟨.x509ThreeLink, some (authModeToKind mode), some req, false⟩ := by
    simp [negotiateHandshake, ext, hsssi, hmode, req]
  cases mode with
  | x509OrHybrid => simp at hmode
  | vc =>
    refine ⟨req, [.clientHello (some ext), .serverHello, .ssiRequest req, .acceptSSIRequest,
      .serverCertificate, .serverCertificateVerify, .serverFinished,
      .clientVC, .clientDIDVerify, .clientFinished], ?_⟩
    apply mtr_step (.sendClientHello (some ext))
    apply mtr_step (.sendServerHello (some ext))
    rw [hneg]
    apply mtr_step (.sendSSIRequest (some ext) _ req rfl)
    apply mtr_step (.clientAcceptSSI (some ext) _ req hacc)
    apply mtr_step (.sendServerCert _ rfl hsx509)
    apply mtr_step (.sendServerCertVerify _ rfl)
    apply mtr_step (.sendServerFinishedMutual _ .vc rfl)
    apply mtr_step (.sendClientVC _)
    apply mtr_step (.sendClientDIDVerify _ .vc (by simp))
    apply mtr_step (.sendClientFinished _)
    exact LTS.MTr.refl
  | did =>
    refine ⟨req, [.clientHello (some ext), .serverHello, .ssiRequest req, .acceptSSIRequest,
      .serverCertificate, .serverCertificateVerify, .serverFinished,
      .clientDID, .clientDIDVerify, .clientFinished], ?_⟩
    apply mtr_step (.sendClientHello (some ext))
    apply mtr_step (.sendServerHello (some ext))
    rw [hneg]
    apply mtr_step (.sendSSIRequest (some ext) _ req rfl)
    apply mtr_step (.clientAcceptSSI (some ext) _ req hacc)
    apply mtr_step (.sendServerCert _ rfl hsx509)
    apply mtr_step (.sendServerCertVerify _ rfl)
    apply mtr_step (.sendServerFinishedMutual _ .did rfl)
    apply mtr_step (.sendClientDID _)
    apply mtr_step (.sendClientDIDVerify _ .did (by simp))
    apply mtr_step (.sendClientFinished _)
    exact LTS.MTr.refl

/-- **Section 3.4 (`main.tex:216`) — Fallback on legacy server (unilateral)**: when a client sends
`ssi_parameters` to a server that does not support SSI, the server ignores the extension and
falls back cleanly to an original X.509 handshake. -/
theorem fallback_legacy_server_unilateral_completes (c s : EndpointCap) (ext : SSIParameters)
    (hlegacy : s.supportsSSI = false) (hsx509 : s.hasX509 = true) :
    ∃ μs, (handshakeLTS c s .unilateral).MTr .init μs
      (.completed ⟨.x509ThreeLink, none, none, true⟩) := by
  refine ⟨[.clientHello (some ext), .serverHello, .serverCertificate,
    .serverCertificateVerify, .serverFinished, .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello (some ext))
  apply mtr_step (.sendServerHello (some ext))
  have hneg : negotiateHandshake s .unilateral (some ext) =
      ⟨.x509ThreeLink, none, none, true⟩ := by
    simp [negotiateHandshake, hlegacy]
  rw [hneg]
  apply mtr_step (.sendServerCertUnilateral (some ext) _ rfl rfl hsx509)
  apply mtr_step (.sendServerCertVerify _ rfl)
  apply mtr_step (.sendServerFinishedUnilateral _ rfl)
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 3.4 (`main.tex:216`) — Fallback on legacy server (mutual)**: when a legacy server
ignores `ssi_parameters` and requests client authentication, the client proceeds with the original
X.509 handshake. -/
theorem fallback_legacy_server_mutual_completes (c s : EndpointCap) (ext : SSIParameters)
    (hlegacy : s.supportsSSI = false) (hcx509 : c.hasX509 = true) (hsx509 : s.hasX509 = true) :
    ∃ μs, (handshakeLTS c s .requestX509).MTr .init μs
      (.completed ⟨.x509ThreeLink, some .x509ThreeLink, none, true⟩) := by
  refine ⟨[.clientHello (some ext), .serverHello, .certificateRequest, .serverCertificate,
    .serverCertificateVerify, .serverFinished, .clientCertificate,
    .clientCertificateVerify, .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello (some ext))
  apply mtr_step (.sendServerHello (some ext))
  have hneg : negotiateHandshake s .requestX509 (some ext) =
      ⟨.x509ThreeLink, some .x509ThreeLink, none, true⟩ := by
    simp [negotiateHandshake, hlegacy]
  rw [hneg]
  apply mtr_step (.sendCertRequest (some ext) _ rfl rfl)
  apply mtr_step (.sendServerCert _ rfl hsx509)
  apply mtr_step (.sendServerCertVerify _ rfl)
  apply mtr_step (.sendServerFinishedMutual _ .x509ThreeLink rfl)
  apply mtr_step (.sendClientCert _ hcx509)
  apply mtr_step (.sendClientCertVerify _)
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 3.4 (`main.tex:217`) — Fallback on incompatible DID methods**: when an SSI server
does not own a DID in any method listed by the client in `ssi_parameters`, it falls back cleanly
to the original X.509 handshake. -/
theorem fallback_disjoint_didMethods_completes (c s : EndpointCap) (mode : AuthenticationMode)
    (methods : List DIDMethod)
    (hmode : mode.isSSI = true) (hsssi : s.supportsSSI = true)
    (hnodid : s.hasDIDIn methods = false) (hsx509 : s.hasX509 = true) :
    ∃ μs, (handshakeLTS c s .unilateral).MTr .init μs
      (.completed ⟨.x509ThreeLink, none, none, true⟩) := by
  let ext : SSIParameters := ⟨mode, methods⟩
  refine ⟨[.clientHello (some ext), .serverHello, .serverCertificate,
    .serverCertificateVerify, .serverFinished, .clientFinished], ?_⟩
  apply mtr_step (.sendClientHello (some ext))
  apply mtr_step (.sendServerHello (some ext))
  have hneg : negotiateHandshake s .unilateral (some ext) =
      ⟨.x509ThreeLink, none, none, true⟩ := by
    simp [negotiateHandshake, serverCanAuthSSI, ext, hsssi, hmode, hnodid]
  rw [hneg]
  apply mtr_step (.sendServerCertUnilateral (some ext) _ rfl rfl hsx509)
  apply mtr_step (.sendServerCertVerify _ rfl)
  apply mtr_step (.sendServerFinishedUnilateral _ rfl)
  apply mtr_step (.sendClientFinished _)
  exact LTS.MTr.refl

/-- **Section 4.2.1 (`main.tex:272`) — Client abort on incompatible `SSIRequest`**: if the server
sends an `SSIRequest` whose DID methods contain no DID owned by the client (or violates mode/subset
matching), the client transitions to `aborted`. -/
theorem client_aborts_incompatible_ssiRequest (c s : EndpointCap) (ext : SSIParameters)
    (policy : ServerAuthPolicy) (req : SSIRequest)
    (hreq : (negotiateHandshake s policy (some ext)).ssiRequest = some req)
    (hrej : ¬clientAcceptsSSIRequest c (some ext) req) :
    ∃ μs, (handshakeLTS c s policy).MTr .init μs .aborted := by
  refine ⟨[.clientHello (some ext), .serverHello, .ssiRequest req, .abortSSIRequest], ?_⟩
  apply mtr_step (.sendClientHello (some ext))
  apply mtr_step (.sendServerHello (some ext))
  apply mtr_step (.sendSSIRequest (some ext) _ req hreq)
  apply mtr_step (.clientAbortSSI (some ext) _ req hrej)
  exact LTS.MTr.refl

/-- Reachability invariant predicate linking every stage after `ServerHello` to a valid
`negotiateHandshake` outcome and ensuring `completed` respects X.509 availability. -/
def HandshakeStage.ConsistentWith (c s : EndpointCap) (policy : ServerAuthPolicy) :
    HandshakeStage → Prop
  | .init => True
  | .awaitServerHello _ => True
  | .awaitAuthRequest offer out => out = negotiateHandshake s policy offer
  | .checkSSIRequest offer out req =>
      out = negotiateHandshake s policy offer ∧ out.ssiRequest = some req
  | .awaitServerIdentity out => ∃ offer, out = negotiateHandshake s policy offer
  | .awaitServerVerify out =>
      (∃ offer, out = negotiateHandshake s policy offer) ∧
      (out.serverAuth = .x509ThreeLink → s.hasX509 = true)
  | .awaitServerFinished out =>
      (∃ offer, out = negotiateHandshake s policy offer) ∧
      (out.serverAuth = .x509ThreeLink → s.hasX509 = true)
  | .awaitClientIdentity out cliKind =>
      (∃ offer, out = negotiateHandshake s policy offer) ∧
      (out.serverAuth = .x509ThreeLink → s.hasX509 = true) ∧
      out.clientAuth = some cliKind
  | .awaitClientVerify out cliKind =>
      (∃ offer, out = negotiateHandshake s policy offer) ∧
      (out.serverAuth = .x509ThreeLink → s.hasX509 = true) ∧
      out.clientAuth = some cliKind ∧
      (cliKind = .x509ThreeLink → c.hasX509 = true)
  | .awaitClientFinished out =>
      (∃ offer, out = negotiateHandshake s policy offer) ∧
      (out.serverAuth = .x509ThreeLink → s.hasX509 = true) ∧
      (out.clientAuth = some .x509ThreeLink → c.hasX509 = true)
  | .completed out =>
      (∃ offer, out = negotiateHandshake s policy offer) ∧
      (out.serverAuth = .x509ThreeLink → s.hasX509 = true) ∧
      (out.clientAuth = some .x509ThreeLink → c.hasX509 = true)
  | .aborted => True

/-- Every single-step transition of `handshakeLTS` preserves `HandshakeStage.ConsistentWith`. -/
theorem handshakeStep_preserves_consistent (c s : EndpointCap) (policy : ServerAuthPolicy) :
    (handshakeLTS c s policy).TrInv (HandshakeStage.ConsistentWith c s policy) := by
  intro st μ st' htr hinv
  change HandshakeStep c s policy st μ st' at htr
  cases htr with
  | sendClientHello _ => trivial
  | sendServerHello _ => rfl
  | sendCertRequest offer out _ _ => exact ⟨offer, hinv⟩
  | sendSSIRequest offer out req hreq => exact ⟨hinv, hreq⟩
  | clientAcceptSSI offer out _ _ => exact ⟨offer, hinv.1⟩
  | clientAbortSSI _ _ _ _ => trivial
  | sendServerCertUnilateral offer out _ _ hx509 => exact ⟨⟨offer, hinv⟩, fun _ => hx509⟩
  | sendServerVCUnilateral offer out _ hsrv =>
    exact ⟨⟨offer, hinv⟩, fun h => by simp [hsrv] at h⟩
  | sendServerDIDUnilateral offer out _ hsrv =>
    exact ⟨⟨offer, hinv⟩, fun h => by simp [hsrv] at h⟩
  | sendServerCert _ _ hx509 => exact ⟨hinv, fun _ => hx509⟩
  | sendServerVC _ hsrv => exact ⟨hinv, fun h => by simp [hsrv] at h⟩
  | sendServerDID _ hsrv => exact ⟨hinv, fun h => by simp [hsrv] at h⟩
  | sendServerCertVerify _ _ => exact hinv
  | sendServerDIDVerify _ _ => exact hinv
  | sendServerFinishedUnilateral _ huni =>
    exact ⟨hinv.1, hinv.2, fun h => by simp [huni] at h⟩
  | sendServerFinishedMutual _ _ hmut => exact ⟨hinv.1, hinv.2, hmut⟩
  | sendClientCert _ hx509 => exact ⟨hinv.1, hinv.2.1, hinv.2.2, fun _ => hx509⟩
  | sendClientVC _ => exact ⟨hinv.1, hinv.2.1, hinv.2.2, fun h => by cases h⟩
  | sendClientDID _ => exact ⟨hinv.1, hinv.2.1, hinv.2.2, fun h => by cases h⟩
  | sendClientCertVerify _ =>
    exact ⟨hinv.1, hinv.2.1, fun _ => hinv.2.2.2 rfl⟩
  | sendClientDIDVerify _ cliKind hssi =>
    refine ⟨hinv.1, hinv.2.1, fun h => ?_⟩
    rw [hinv.2.2.1] at h
    exact absurd (Option.some.inj h) hssi
  | sendClientFinished _ => exact hinv

/-- **Protocol Reachability Invariant** (via `Cslib.LTS.mtrInv_of_trInv`): every completed
handshake reachable from `init` matches `negotiateHandshake` for some client offer and respects
both endpoints' X.509 credential availability. -/
theorem completed_implies_negotiated (c s : EndpointCap) (policy : ServerAuthPolicy)
    (μs : List HandshakeEvent) (out : NegotiationOutcome)
    (hm : (handshakeLTS c s policy).MTr .init μs (.completed out)) :
    (∃ offer, out = negotiateHandshake s policy offer) ∧
    (out.serverAuth = .x509ThreeLink → s.hasX509 = true) ∧
    (out.clientAuth = some .x509ThreeLink → c.hasX509 = true) :=
  LTS.mtrInv_of_trInv (handshakeStep_preserves_consistent c s policy) _ _ _ hm trivial

/-- Non-degenerate joint-hypothesis witness inhabiting mutual SSI VC, mutual SSI DID, both hybrid
modes, and legacy/disjoint-ledger fallbacks on realistic IoT endpoints supporting `iota` and
`btcr`. -/
theorem handshake_modes_nonvacuous_witness :
    ∃ (c s legacy : EndpointCap) (sigAlgs : List RFC8446SigScheme),
      c.OwnsSupportedDID ∧ s.OwnsSupportedDID ∧
      (∃ req μs, (handshakeLTS c s (.requestSSI .vc sigAlgs)).MTr .init μs
        (.completed ⟨.vc, some .vc, some req, false⟩)) ∧
      (∃ μs, (handshakeLTS c legacy .unilateral).MTr .init μs
        (.completed ⟨.x509ThreeLink, none, none, true⟩)) ∧
      (∃ req μs, (handshakeLTS c s (.requestSSI .did sigAlgs)).MTr .init μs
        (.completed ⟨.x509ThreeLink, some .did, some req, false⟩)) := by
  let c : EndpointCap :=
    ⟨true, [iotaMethod, btcrMethod], some iotaMethod, true, true⟩
  let s : EndpointCap :=
    ⟨true, [iotaMethod, btcrMethod], some btcrMethod, true, true⟩
  let legacy : EndpointCap := ⟨false, [], none, false, true⟩
  let sigAlgs : List RFC8446SigScheme := [.ecdsaSecp256r1Sha256, .ed25519]
  have hsdid : s.hasDIDIn [iotaMethod, btcrMethod] = true := by
    simp [s, EndpointCap.hasDIDIn]
  have hcdid_common : c.hasDIDIn (commonDIDMethods s.supportedMethods [iotaMethod, btcrMethod]) =
      true := by
    simp [c, s, EndpointCap.hasDIDIn, commonDIDMethods]
  have hcdid_s : c.hasDIDIn s.supportedMethods = true := by
    simp [c, s, EndpointCap.hasDIDIn]
  have hlen_common :
      (commonDIDMethods s.supportedMethods [iotaMethod, btcrMethod]).length ≤ 255 := by
    have hle : (commonDIDMethods s.supportedMethods [iotaMethod, btcrMethod]).length ≤
        s.supportedMethods.length := List.length_filter_le _ _
    have hs2 : s.supportedMethods.length = 2 := rfl
    omega
  refine ⟨c, s, legacy, sigAlgs,
    ⟨iotaMethod, rfl, by simp [c]⟩,
    ⟨btcrMethod, rfl, by simp [s]⟩, ?_, ?_, ?_⟩
  · exact ssi_vc_mutual_handshake_completes c s [iotaMethod, btcrMethod] sigAlgs
      rfl rfl rfl rfl hsdid hcdid_common hlen_common (by simp [sigAlgs])
  · exact fallback_legacy_server_unilateral_completes c legacy ⟨.vc, [iotaMethod]⟩ rfl rfl
  · exact hybrid_clientSSI_serverX509_completes c s .did sigAlgs AuthenticationMode.isSSI_did
      rfl rfl rfl hcdid_s (fun h => by cases h) (by simp [s]) (by simp [sigAlgs])

end Papers.arxiv_2311_00386
