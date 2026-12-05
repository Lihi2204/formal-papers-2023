module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Aguilar-Melchor, Thomas Bailleux,
   Jason Goertzen, Adrien Guinet, David Joseph, Douglas Stebila, "TurboTLS: TLS connection
   establishment with 1 less round trip", arXiv:2302.05311, https://arxiv.org/abs/2302.05311.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import CslibFrontier.Crypto.Primitives.ByteString

/-!
# TLS 1.3 vs. TurboTLS Labeled Transition Systems, Weak Bisimilarity, and Causal RTT Reduction

Formalizes the message-flow semantics and round-trip complexity of vanilla TLS 1.3 over TCP
versus TurboTLS over UDP+TCP (including TCP fallback, DNS HTTPS RR signaling, and the PSK/ECH
and UDP-stage+PSK variants) from Section 1 (`fig:tls`, `fig:turbotls`, `fig:tls_vs_turbotls`,
`main.tex:426-561`), Section 3 (`sec:design`, `main.tex:696-705`), Section 5.1 (`main.tex:808-809`),
and Section 5.3 (`sec:discussion:variants`, `main.tex:852-872`) of `arXiv:2302.05311`.

## Main definitions

* `Papers.arxiv_2302_05311.TlsHandshake`: abstract TLS 1.3 handshake transcript relation over
  an arbitrary message type `Msg : Type u`.
* `Papers.arxiv_2302_05311.TlsAction`: observable TLS flight labels plus internal transport
  label `tau` (`Cslib.HasTau`).
* `Papers.arxiv_2302_05311.vanillaTlsLts`, `Papers.arxiv_2302_05311.turboTlsLts`: canonical
  `Cslib.LTS` transition systems for vanilla TLS 1.3 (`fig:tls`) and TurboTLS with UDP fast path
  and TCP fallback (`fig:turbotls`, `main.tex:696-700`).
* `Papers.arxiv_2302_05311.Endpoint`, `Papers.arxiv_2302_05311.CausalEvent`: half-RTT causal
  dependency DAG for computing exact critical-path round-trip counts without hardcoding.

## Main results

* `Papers.arxiv_2302_05311.vanillaTlsLts_weakBisimilar_turboTlsLts`: vanilla TLS 1.3 and
  TurboTLS (including both UDP fast path and TCP fallback) are weakly bisimilar
  (`Cslib.LTS.WeakBisimilarity`) for every TLS handshake relation.
* `Papers.arxiv_2302_05311.vanillaTlsLts_saturate_traceEq_turboTlsLts`: exact saturated TLS
  trace equivalence (`Cslib.LTS.TraceEq`), formalizing "no change to the contents or state
  machine of the TLS protocol" (`main.tex:560, 809`).
* `Papers.arxiv_2302_05311.turbotls_saves_one_rtt_to_first_app_byte`,
  `Papers.arxiv_2302_05311.turbotls_saves_one_rtt_to_first_response`,
  `Papers.arxiv_2302_05311.turbotls_fallback_rtt_eq_vanilla`,
  `Papers.arxiv_2302_05311.dns_https_rr_zero_extra_rtt`: exact causal-path RTT theorems.
-/

public section

namespace Papers.arxiv_2302_05311

open Cslib Cslib.LTS Cslib.Crypto

universe u

/-! ### Part 1: Labeled Transition Systems and Weak Bisimilarity (`fig:tls`, `fig:turbotls`) -/

/-- Abstract TLS 1.3 handshake acceptance relations over an arbitrary message carrier `Msg`.
Parameterizing over `TlsHandshake Msg` formalizes the paper's claim that TurboTLS leaves the
contents and state machine of TLS completely unchanged (`main.tex:560, 809`). -/
structure TlsHandshake (Msg : Type u) where
  /-- Server accepts `ch` (`ClientHello`) and produces valid first server flight `sf`
  (`SH, {ENCEXT, CRTREQ*, CRT*, CRTVER*, FIN}`). -/
  acceptServer : Msg → Msg → Prop
  /-- Client accepts `(ch, sf)` and produces valid final client flight `cf`
  (`{CRT*, CRTVER*, FIN}`). -/
  acceptClientFin : Msg → Msg → Msg → Prop

/-- Observable TLS-layer actions together with an internal transport-layer `tau` action
representing TCP SYN/SYN-ACK/ACK, UDP fragmentation/reassembly, connection-ID linking, and
UDP-to-TCP fallback. -/
inductive TlsAction (Msg : Type u) where
  /-- Internal transport-layer transition (invisible to the TLS state machine). -/
  | tau
  /-- Client sends `ClientHello` (`CH`). -/
  | clientHello (ch : Msg)
  /-- Server sends `ServerHello, {ENCEXT, CRTREQ*, CRT*, CRTVER*, FIN}`. -/
  | serverFlight (sf : Msg)
  /-- Client sends `{CRT*, CRTVER*, FIN}`. -/
  | clientFinished (cf : Msg)
  /-- Client sends encrypted application data `[Application Data]`. -/
  | appDataC2S (d : Msg)
  /-- Server sends encrypted application data `[Application Data]`. -/
  | appDataS2C (d : Msg)
  deriving DecidableEq

/-- Canonical `Cslib.HasTau` instance on `TlsAction Msg`. -/
instance instHasTauTlsAction {Msg : Type u} : HasTau (TlsAction Msg) where
  τ := TlsAction.tau

/-- Protocol phases of vanilla TLS 1.3 over TCP (`fig:tls`, `main.tex:465-477`). -/
inductive VanillaPhase (Msg : Type u) where
  /-- Before TCP connection establishment. -/
  | init
  /-- After client sends `TCP SYN`. -/
  | synSent
  /-- After server replies `TCP SYN ACK`. -/
  | synAckRecv
  /-- After client sends `TCP ACK` (TCP connection established). -/
  | tcpEstablished
  /-- After client sends `TLS ClientHello` over TCP. -/
  | chSent (ch : Msg)
  /-- After server sends `TLS SH, {ENCEXT, ..., FIN}` over TCP. -/
  | sfRecv (ch sf : Msg)
  /-- After client sends `TLS {CRT*, CRTVER*, FIN}`; application data can flow. -/
  | established (ch sf cf : Msg)

/-- Single-step transition relation for vanilla TLS 1.3 over TCP (`fig:tls`). -/
inductive VanillaTr {Msg : Type u} (H : TlsHandshake Msg) :
    VanillaPhase Msg → TlsAction Msg → VanillaPhase Msg → Prop where
  | sendSyn : VanillaTr H .init .tau .synSent
  | recvSynAck : VanillaTr H .synSent .tau .synAckRecv
  | sendAck : VanillaTr H .synAckRecv .tau .tcpEstablished
  | sendCH (ch : Msg) : VanillaTr H .tcpEstablished (.clientHello ch) (.chSent ch)
  | sendSF {ch sf : Msg} (hs : H.acceptServer ch sf) :
      VanillaTr H (.chSent ch) (.serverFlight sf) (.sfRecv ch sf)
  | sendCF {ch sf cf : Msg} (hc : H.acceptClientFin ch sf cf) :
      VanillaTr H (.sfRecv ch sf) (.clientFinished cf) (.established ch sf cf)
  | appC2S {ch sf cf : Msg} (d : Msg) :
      VanillaTr H (.established ch sf cf) (.appDataC2S d) (.established ch sf cf)
  | appS2C {ch sf cf : Msg} (d : Msg) :
      VanillaTr H (.established ch sf cf) (.appDataS2C d) (.established ch sf cf)

/-- Canonical `Cslib.LTS` for vanilla TLS 1.3 over TCP (`fig:tls`). -/
def vanillaTlsLts {Msg : Type u} (H : TlsHandshake Msg) :
    LTS (VanillaPhase Msg) (TlsAction Msg) where
  Tr := VanillaTr H

/-- Protocol phases of TurboTLS over UDP+TCP (`fig:turbotls`, `main.tex:522-540`), including
both the UDP fast path and the TCP fallback path (`main.tex:696-700`). -/
inductive TurboPhase (Msg : Type u) where
  /-- Before flight 1. -/
  | init
  /-- After sending `UDP(id, CH frags, empty frags)` in parallel with `TCP SYN`. -/
  | parallelFlight1
  /-- Fast path: server reassembled `ClientHello` from UDP fragments. -/
  | udpChRecv (ch : Msg)
  /-- Fast path: server sent UDP TLS response fragments in parallel with `TCP SYN ACK`. -/
  | udpSfRecv (ch sf : Msg)
  /-- Fast path: client sent `TCP ACK` and linked connection ID `id` on TCP. -/
  | tcpLinked (ch sf : Msg)
  /-- Fallback path: UDP lost/timed out after `TCP SYN ACK`, falling back to TCP. -/
  | tcpFallback
  /-- Fallback path: client sent `ClientHello` over the established TCP connection. -/
  | tcpChRecv (ch : Msg)
  /-- Fallback path: server replied with `SH, {ENCEXT, ..., FIN}` over TCP. -/
  | tcpSfRecv (ch sf : Msg)
  /-- Handshake complete; application data flows over TCP. -/
  | established (ch sf cf : Msg)

/-- Single-step transition relation for TurboTLS (`fig:turbotls`, `main.tex:522-540, 696-700`). -/
inductive TurboTr {Msg : Type u} (H : TlsHandshake Msg) :
    TurboPhase Msg → TlsAction Msg → TurboPhase Msg → Prop where
  | startParallel : TurboTr H .init .tau .parallelFlight1
  | udpCH (ch : Msg) : TurboTr H .parallelFlight1 (.clientHello ch) (.udpChRecv ch)
  | udpSF {ch sf : Msg} (hs : H.acceptServer ch sf) :
      TurboTr H (.udpChRecv ch) (.serverFlight sf) (.udpSfRecv ch sf)
  | linkTcp {ch sf : Msg} : TurboTr H (.udpSfRecv ch sf) .tau (.tcpLinked ch sf)
  | fastCF {ch sf cf : Msg} (hc : H.acceptClientFin ch sf cf) :
      TurboTr H (.tcpLinked ch sf) (.clientFinished cf) (.established ch sf cf)
  | fallbackToTcp : TurboTr H .parallelFlight1 .tau .tcpFallback
  | fallbackCH (ch : Msg) : TurboTr H .tcpFallback (.clientHello ch) (.tcpChRecv ch)
  | fallbackSF {ch sf : Msg} (hs : H.acceptServer ch sf) :
      TurboTr H (.tcpChRecv ch) (.serverFlight sf) (.tcpSfRecv ch sf)
  | fallbackCF {ch sf cf : Msg} (hc : H.acceptClientFin ch sf cf) :
      TurboTr H (.tcpSfRecv ch sf) (.clientFinished cf) (.established ch sf cf)
  | appC2S {ch sf cf : Msg} (d : Msg) :
      TurboTr H (.established ch sf cf) (.appDataC2S d) (.established ch sf cf)
  | appS2C {ch sf cf : Msg} (d : Msg) :
      TurboTr H (.established ch sf cf) (.appDataS2C d) (.established ch sf cf)

/-- Canonical `Cslib.LTS` for TurboTLS with UDP fast path and TCP fallback. -/
def turboTlsLts {Msg : Type u} (H : TlsHandshake Msg) :
    LTS (TurboPhase Msg) (TlsAction Msg) where
  Tr := TurboTr H

/-- Weak bisimulation relation pairing vanilla TLS 1.3 phases with equivalent TurboTLS phases
(both fast-path and TCP-fallback phases) sharing the exact same TLS handshake progress. -/
def HandshakeRel {Msg : Type u} : VanillaPhase Msg → TurboPhase Msg → Prop
  | .init, .init | .init, .parallelFlight1 | .init, .tcpFallback => True
  | .synSent, .init | .synSent, .parallelFlight1 | .synSent, .tcpFallback => True
  | .synAckRecv, .init | .synAckRecv, .parallelFlight1 | .synAckRecv, .tcpFallback => True
  | .tcpEstablished, .init | .tcpEstablished, .parallelFlight1
  | .tcpEstablished, .tcpFallback => True
  | .chSent ch, .udpChRecv ch' | .chSent ch, .tcpChRecv ch' => ch = ch'
  | .sfRecv ch sf, .udpSfRecv ch' sf' | .sfRecv ch sf, .tcpSfRecv ch' sf'
  | .sfRecv ch sf, .tcpLinked ch' sf' => ch = ch' ∧ sf = sf'
  | .established ch sf cf, .established ch' sf' cf' => ch = ch' ∧ sf = sf' ∧ cf = cf'
  | _, _ => False

private lemma vanilla_tau_to_tcpEstablished {Msg : Type u} (H : TlsHandshake Msg)
    (s : VanillaPhase Msg)
    (hs : s = .init ∨ s = .synSent ∨ s = .synAckRecv ∨ s = .tcpEstablished) :
    (vanillaTlsLts H).τSTr s .tcpEstablished := by
  rcases hs with rfl | rfl | rfl | rfl
  · exact .head VanillaTr.sendSyn (.head VanillaTr.recvSynAck (.head VanillaTr.sendAck .refl))
  · exact .head VanillaTr.recvSynAck (.head VanillaTr.sendAck .refl)
  · exact .head VanillaTr.sendAck .refl
  · exact .refl

private lemma turbo_str_clientHello {Msg : Type u} (H : TlsHandshake Msg)
    (t : TurboPhase Msg) (ht : t = .init ∨ t = .parallelFlight1 ∨ t = .tcpFallback) (ch : Msg) :
    ∃ t', (turboTlsLts H).STr t (.clientHello ch) t' ∧ HandshakeRel (.chSent ch) t' := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨.udpChRecv ch,
      STr.tr (.head TurboTr.startParallel .refl) (TurboTr.udpCH ch) .refl, rfl⟩
  · exact ⟨.udpChRecv ch, STr.single (TurboTr.udpCH ch), rfl⟩
  · exact ⟨.tcpChRecv ch, STr.single (TurboTr.fallbackCH ch), rfl⟩

/-- `HandshakeRel` is an sw-bisimulation (`Cslib.LTS.IsSWBisimulation`) between vanilla TLS 1.3
and TurboTLS for every TLS handshake relation `H` (`main.tex:560, 809`). -/
theorem handshakeRel_isSWBisimulation {Msg : Type u} (H : TlsHandshake Msg) :
    IsSWBisimulation (vanillaTlsLts H) (turboTlsLts H) HandshakeRel := by
  intro s t hrel μ
  constructor
  · intro s' htr
    cases htr with
    | sendSyn =>
      cases t <;> simp only [HandshakeRel] at hrel
      all_goals exact ⟨_, STr.refl, trivial⟩
    | recvSynAck =>
      cases t <;> simp only [HandshakeRel] at hrel
      all_goals exact ⟨_, STr.refl, trivial⟩
    | sendAck =>
      cases t <;> simp only [HandshakeRel] at hrel
      all_goals exact ⟨_, STr.refl, trivial⟩
    | sendCH ch =>
      cases t <;> simp only [HandshakeRel] at hrel
      · exact turbo_str_clientHello H .init (Or.inl rfl) ch
      · exact turbo_str_clientHello H .parallelFlight1 (Or.inr (Or.inl rfl)) ch
      · exact turbo_str_clientHello H .tcpFallback (Or.inr (Or.inr rfl)) ch
    | sendSF hs =>
      cases t <;> simp only [HandshakeRel] at hrel
      · subst hrel
        exact ⟨.udpSfRecv _ _, STr.single (TurboTr.udpSF hs), rfl, rfl⟩
      · subst hrel
        exact ⟨.tcpSfRecv _ _, STr.single (TurboTr.fallbackSF hs), rfl, rfl⟩
    | sendCF hc =>
      cases t <;> simp only [HandshakeRel] at hrel
      · rcases hrel with ⟨rfl, rfl⟩
        exact ⟨.established _ _ _,
          STr.tr (.head TurboTr.linkTcp .refl) (TurboTr.fastCF hc) .refl, rfl, rfl, rfl⟩
      · rcases hrel with ⟨rfl, rfl⟩
        exact ⟨.established _ _ _, STr.single (TurboTr.fastCF hc), rfl, rfl, rfl⟩
      · rcases hrel with ⟨rfl, rfl⟩
        exact ⟨.established _ _ _, STr.single (TurboTr.fallbackCF hc), rfl, rfl, rfl⟩
    | appC2S d =>
      cases t <;> simp only [HandshakeRel] at hrel
      rcases hrel with ⟨rfl, rfl, rfl⟩
      exact ⟨.established _ _ _, STr.single (TurboTr.appC2S d), rfl, rfl, rfl⟩
    | appS2C d =>
      cases t <;> simp only [HandshakeRel] at hrel
      rcases hrel with ⟨rfl, rfl, rfl⟩
      exact ⟨.established _ _ _, STr.single (TurboTr.appS2C d), rfl, rfl, rfl⟩
  · intro t' htr
    cases htr with
    | startParallel =>
      cases s <;> simp only [HandshakeRel] at hrel
      all_goals exact ⟨_, STr.refl, trivial⟩
    | udpCH ch =>
      cases s <;> simp only [HandshakeRel] at hrel
      · exact ⟨.chSent ch, STr.tr (vanilla_tau_to_tcpEstablished H .init (Or.inl rfl))
          (VanillaTr.sendCH ch) .refl, rfl⟩
      · exact ⟨.chSent ch, STr.tr (vanilla_tau_to_tcpEstablished H .synSent (Or.inr (Or.inl rfl)))
          (VanillaTr.sendCH ch) .refl, rfl⟩
      · exact ⟨.chSent ch,
          STr.tr (vanilla_tau_to_tcpEstablished H .synAckRecv (Or.inr (Or.inr (Or.inl rfl))))
            (VanillaTr.sendCH ch) .refl, rfl⟩
      · exact ⟨.chSent ch, STr.single (VanillaTr.sendCH ch), rfl⟩
    | udpSF hs =>
      cases s <;> simp only [HandshakeRel] at hrel
      subst hrel
      exact ⟨.sfRecv _ _, STr.single (VanillaTr.sendSF hs), rfl, rfl⟩
    | linkTcp =>
      cases s <;> simp only [HandshakeRel] at hrel
      exact ⟨.sfRecv _ _, STr.refl, hrel⟩
    | fastCF hc =>
      cases s <;> simp only [HandshakeRel] at hrel
      rcases hrel with ⟨rfl, rfl⟩
      exact ⟨.established _ _ _, STr.single (VanillaTr.sendCF hc), rfl, rfl, rfl⟩
    | fallbackToTcp =>
      cases s <;> simp only [HandshakeRel] at hrel
      all_goals exact ⟨_, STr.refl, trivial⟩
    | fallbackCH ch =>
      cases s <;> simp only [HandshakeRel] at hrel
      · exact ⟨.chSent ch, STr.tr (vanilla_tau_to_tcpEstablished H .init (Or.inl rfl))
          (VanillaTr.sendCH ch) .refl, rfl⟩
      · exact ⟨.chSent ch, STr.tr (vanilla_tau_to_tcpEstablished H .synSent (Or.inr (Or.inl rfl)))
          (VanillaTr.sendCH ch) .refl, rfl⟩
      · exact ⟨.chSent ch,
          STr.tr (vanilla_tau_to_tcpEstablished H .synAckRecv (Or.inr (Or.inr (Or.inl rfl))))
            (VanillaTr.sendCH ch) .refl, rfl⟩
      · exact ⟨.chSent ch, STr.single (VanillaTr.sendCH ch), rfl⟩
    | fallbackSF hs =>
      cases s <;> simp only [HandshakeRel] at hrel
      subst hrel
      exact ⟨.sfRecv _ _, STr.single (VanillaTr.sendSF hs), rfl, rfl⟩
    | fallbackCF hc =>
      cases s <;> simp only [HandshakeRel] at hrel
      rcases hrel with ⟨rfl, rfl⟩
      exact ⟨.established _ _ _, STr.single (VanillaTr.sendCF hc), rfl, rfl, rfl⟩
    | appC2S d =>
      cases s <;> simp only [HandshakeRel] at hrel
      rcases hrel with ⟨rfl, rfl, rfl⟩
      exact ⟨.established _ _ _, STr.single (VanillaTr.appC2S d), rfl, rfl, rfl⟩
    | appS2C d =>
      cases s <;> simp only [HandshakeRel] at hrel
      rcases hrel with ⟨rfl, rfl, rfl⟩
      exact ⟨.established _ _ _, STr.single (VanillaTr.appS2C d), rfl, rfl, rfl⟩

/-- Main behavioral equivalence theorem (`main.tex:560, 809`): vanilla TLS 1.3 over TCP and
TurboTLS over UDP+TCP (covering both UDP fast path and TCP fallback) are weakly bisimilar under
`Cslib.LTS.WeakBisimilarity`. -/
theorem vanillaTlsLts_weakBisimilar_turboTlsLts {Msg : Type u} (H : TlsHandshake Msg) :
    WeakBisimilarity (vanillaTlsLts H) (turboTlsLts H) VanillaPhase.init TurboPhase.init :=
  ⟨HandshakeRel, trivial, (handshakeRel_isSWBisimulation H).isWeakBisimulation⟩

/-- Observable TLS trace equivalence (`Cslib.LTS.TraceEq`): the saturated observable TLS traces
of vanilla TLS 1.3 and TurboTLS are identical (`main.tex:560, 809`). -/
theorem vanillaTlsLts_saturate_traceEq_turboTlsLts {Msg : Type u} (H : TlsHandshake Msg) :
    TraceEq (vanillaTlsLts H).saturate (turboTlsLts H).saturate
      VanillaPhase.init TurboPhase.init :=
  ((handshakeRel_isSWBisimulation H).isWeakBisimulation).traceEq trivial

/-- Both the TurboTLS UDP fast path and the TCP fallback path complete any valid TLS 1.3
handshake `(ch, sf, cf)` with the exact TLS transcript `[clientHello ch, serverFlight sf,
clientFinished cf]` (`main.tex:522-540, 696-700`). -/
theorem turbo_fast_and_fallback_complete {Msg : Type u} (H : TlsHandshake Msg)
    {ch sf cf : Msg} (hs : H.acceptServer ch sf) (hc : H.acceptClientFin ch sf cf) :
    (turboTlsLts H).MTr .init
        [.tau, .clientHello ch, .serverFlight sf, .tau, .clientFinished cf]
        (.established ch sf cf) ∧
      (turboTlsLts H).MTr .init
        [.tau, .tau, .clientHello ch, .serverFlight sf, .clientFinished cf]
        (.established ch sf cf) := by
  constructor
  · exact .stepL TurboTr.startParallel
      (.stepL (TurboTr.udpCH ch)
        (.stepL (TurboTr.udpSF hs)
          (.stepL TurboTr.linkTcp (.single _ (TurboTr.fastCF hc)))))
  · exact .stepL TurboTr.startParallel
      (.stepL TurboTr.fallbackToTcp
        (.stepL (TurboTr.fallbackCH ch)
          (.stepL (TurboTr.fallbackSF hs) (.single _ (TurboTr.fallbackCF hc)))))

/-! ### Part 2: Causal Round-Trip (RTT) Complexity (`fig:tls`, `fig:turbotls`, `sec:design`) -/

/-- Network party executing a protocol event (`C` or `S` in `fig:tls_vs_turbotls`). -/
inductive Endpoint where
  /-- TLS client (`C`). -/
  | client
  /-- TLS or DNS server (`S`). -/
  | server
  deriving DecidableEq

/-- Half-RTT network crossing cost between two endpoints (`0` locally, `1` across the wire). -/
def crossHalfRtt (src dst : Endpoint) : ℕ :=
  if src = dst then 0 else 1

/-- Recursive causal-DAG event capturing its executing endpoint and finite list of direct causal
prerequisite events. Its critical-path arrival time in half-RTTs is derived purely from the
causal dependency graph (`fig:tls`, `fig:turbotls`). -/
inductive CausalEvent where
  /-- Event executed at `loc` once every prerequisite event in `deps` has arrived at `loc`. -/
  | mk (loc : Endpoint) (deps : List CausalEvent)

/-- Executing endpoint of a causal event. -/
def CausalEvent.loc : CausalEvent → Endpoint
  | .mk l _ => l

/-- Earliest arrival time in half-RTTs of a causal event, computed as the longest causal path
weighted by cross-endpoint wire crossings (`1` half-RTT per network hop, `0` locally). -/
def CausalEvent.halfRtt : CausalEvent → ℕ
  | .mk l deps =>
      deps.foldl (fun acc d => max acc (d.halfRtt + crossHalfRtt d.loc l)) 0

/-- Round-trip count (in full RTTs, where `2` half-RTTs equal `1` RTT) required to reach `e`. -/
def CausalEvent.fullRtts (e : CausalEvent) : ℕ :=
  e.halfRtt / 2

private lemma halfRtt_mk (l : Endpoint) (deps : List CausalEvent) :
    (CausalEvent.mk l deps).halfRtt =
      deps.foldl (fun acc d => max acc (d.halfRtt + crossHalfRtt d.loc l)) 0 := by
  rw [CausalEvent.halfRtt]

/-- DNS lookup without HTTPS RR: parallel `A` and `AAAA` queries (`main.tex:453-458, 704`). -/
def dnsLookupBaseline : CausalEvent :=
  let qA := CausalEvent.mk .client []
  let qAAAA := CausalEvent.mk .client []
  let rA := CausalEvent.mk .server [qA]
  let rAAAA := CausalEvent.mk .server [qAAAA]
  CausalEvent.mk .client [rA, rAAAA]

/-- DNS lookup with parallel HTTPS RR carrying the TurboTLS flag (`main.tex:509-514, 704`). -/
def dnsLookupWithHttpsRr : CausalEvent :=
  let qA := CausalEvent.mk .client []
  let qAAAA := CausalEvent.mk .client []
  let qHttps := CausalEvent.mk .client []
  let rA := CausalEvent.mk .server [qA]
  let rAAAA := CausalEvent.mk .server [qAAAA]
  let rHttps := CausalEvent.mk .server [qHttps]
  CausalEvent.mk .client [rA, rAAAA, rHttps]

/-- Vanilla TLS 1.3 causal event: client sends first application data byte (`fig:tls`,
`main.tex:465-476, 552`). -/
def vanillaTlsFirstAppSend : CausalEvent :=
  let syn := CausalEvent.mk .client []
  let synAck := CausalEvent.mk .server [syn]
  let ackAndCH := CausalEvent.mk .client [synAck]
  let sf := CausalEvent.mk .server [ackAndCH]
  CausalEvent.mk .client [sf]

/-- Vanilla TLS 1.3 causal event: client receives first application response (`fig:tls`,
`main.tex:477, 552`). -/
def vanillaTlsFirstAppResp : CausalEvent :=
  let serverApp := CausalEvent.mk .server [vanillaTlsFirstAppSend]
  CausalEvent.mk .client [serverApp]

/-- TurboTLS causal event: client sends first application data byte after parallel UDP flight 1
and TCP 3-way handshake (`fig:turbotls`, `main.tex:522-539, 559`). -/
def turboTlsFirstAppSend : CausalEvent :=
  let tcpSyn := CausalEvent.mk .client []
  let udpCh := CausalEvent.mk .client []
  let tcpSynAck := CausalEvent.mk .server [tcpSyn]
  let udpSf := CausalEvent.mk .server [udpCh]
  CausalEvent.mk .client [tcpSynAck, udpSf]

/-- TurboTLS causal event: client receives first application response (`fig:turbotls`,
`main.tex:540`). -/
def turboTlsFirstAppResp : CausalEvent :=
  let serverApp := CausalEvent.mk .server [turboTlsFirstAppSend]
  CausalEvent.mk .client [serverApp]

/-- TurboTLS TCP-fallback causal event: client falls back to the already-established TCP
connection after UDP loss (`main.tex:697`). -/
def turboTlsFallbackFirstAppSend : CausalEvent :=
  let tcpSyn := CausalEvent.mk .client []
  let tcpSynAck := CausalEvent.mk .server [tcpSyn]
  let tcpCh := CausalEvent.mk .client [tcpSynAck]
  let tcpSf := CausalEvent.mk .server [tcpCh]
  CausalEvent.mk .client [tcpSf]

/-- TurboTLS + PSK or TurboTLS + ECH causal event: client sends early application data in the
initial UDP flight (`tab:comparison`, `main.tex:614-616, 856-865`). -/
def turboTlsPskOrEchFirstAppSend : CausalEvent :=
  CausalEvent.mk .client []

/-- TurboTLS UDP-first-stage + TLS 1.3 PSK over TCP variant: forward-secure UDP stage exports a
PSK used on the parallel-established TCP connection (`main.tex:867-872`). -/
def turboTlsUdpStagePskFirstAppSend : CausalEvent :=
  let tcpSyn := CausalEvent.mk .client []
  let udpStage1Ch := CausalEvent.mk .client []
  let tcpSynAck := CausalEvent.mk .server [tcpSyn]
  let udpStage1Sf := CausalEvent.mk .server [udpStage1Ch]
  CausalEvent.mk .client [tcpSynAck, udpStage1Sf]

/-- Advertising TurboTLS support in a parallel DNS HTTPS resource record incurs zero additional
round trips (`main.tex:419, 509-514, 704`). -/
theorem dns_https_rr_zero_extra_rtt :
    dnsLookupWithHttpsRr.fullRtts = dnsLookupBaseline.fullRtts ∧
      dnsLookupWithHttpsRr.fullRtts = 1 := by
  simp [dnsLookupWithHttpsRr, dnsLookupBaseline, CausalEvent.fullRtts, halfRtt_mk,
    CausalEvent.loc, crossHalfRtt]

/-- Core RTT-reduction theorem (`main.tex:419, 552, 559`): excluding DNS resolution, vanilla
TLS 1.3 takes 2 RTTs before the client sends its first byte of application data, whereas
TurboTLS takes 1 RTT — saving exactly 1 round trip without pre-shared state. -/
theorem turbotls_saves_one_rtt_to_first_app_byte :
    vanillaTlsFirstAppSend.fullRtts = 2 ∧
      turboTlsFirstAppSend.fullRtts = 1 ∧
      turboTlsFirstAppSend.fullRtts + 1 = vanillaTlsFirstAppSend.fullRtts := by
  simp [vanillaTlsFirstAppSend, turboTlsFirstAppSend, CausalEvent.fullRtts, halfRtt_mk,
    CausalEvent.loc, crossHalfRtt]

/-- Response-latency RTT reduction (`fig:tls`, `fig:turbotls`, `main.tex:477, 540, 552`):
vanilla TLS 1.3 requires 3 RTTs until the client receives its first application response, whereas
TurboTLS requires 2 RTTs. -/
theorem turbotls_saves_one_rtt_to_first_response :
    vanillaTlsFirstAppResp.fullRtts = 3 ∧
      turboTlsFirstAppResp.fullRtts = 2 ∧
      turboTlsFirstAppResp.fullRtts + 1 = vanillaTlsFirstAppResp.fullRtts := by
  simp [vanillaTlsFirstAppResp, turboTlsFirstAppResp, vanillaTlsFirstAppSend,
    turboTlsFirstAppSend, CausalEvent.fullRtts, halfRtt_mk, CausalEvent.loc, crossHalfRtt]

/-- Fallback RTT parity (`main.tex:697`): if UDP fails, falling back to the parallel TCP
connection takes the same 2 RTTs as vanilla TLS 1.3 (never an extra round trip). -/
theorem turbotls_fallback_rtt_eq_vanilla :
    turboTlsFallbackFirstAppSend.fullRtts = vanillaTlsFirstAppSend.fullRtts := by
  simp [turboTlsFallbackFirstAppSend, vanillaTlsFirstAppSend, CausalEvent.fullRtts, halfRtt_mk,
    CausalEvent.loc, crossHalfRtt]

/-- TurboTLS + PSK / ECH (`tab:comparison`, `main.tex:614-616, 856-865`) and the UDP-first-stage
+ TLS 1.3 PSK over TCP variant (`main.tex:867-872`) achieve 0 RTT and 1 RTT to first application
byte respectively. -/
theorem turbotls_variants_rtt :
    turboTlsPskOrEchFirstAppSend.fullRtts = 0 ∧
      turboTlsUdpStagePskFirstAppSend.fullRtts = 1 := by
  simp [turboTlsPskOrEchFirstAppSend, turboTlsUdpStagePskFirstAppSend, CausalEvent.fullRtts,
    halfRtt_mk, CausalEvent.loc, crossHalfRtt]

/-! ### Concrete non-degenerate TLS 1.3 LTS witness -/

/-- Concrete TLS 1.3 record-layer handshake relation over `List Byte`: requires TLS handshake
content type `0x16` and record version `0x03 0x03`, `ClientHello` tag `0x01`, `ServerHello` tag
`0x02` echoing the client's nonce byte, and `Finished` tag `0x14` bound to both `ch` and `sf`. -/
def concreteTls13Handshake : TlsHandshake (List Byte) where
  acceptServer ch sf :=
    ch.take 4 = [0x16, 0x03, 0x03, 0x01] ∧
      sf.take 4 = [0x16, 0x03, 0x03, 0x02] ∧
      ch.length ≥ 6 ∧ sf.length ≥ 6 ∧ sf[4]? = ch[4]?
  acceptClientFin ch sf cf :=
    cf = [0x16, 0x03, 0x03, 0x14] ++ ch.take 5 ++ sf.take 5

/-- Non-degenerate intended-domain witness inhabiting `vanillaTlsLts_weakBisimilar_turboTlsLts`,
`vanillaTlsLts_saturate_traceEq_turboTlsLts`, and `turbo_fast_and_fallback_complete` on concrete
multi-byte TLS 1.3 messages. -/
theorem concrete_tls13_handshake_bisim_witness :
    let ch : List Byte := [0x16, 0x03, 0x03, 0x01, 0x42, 0x99]
    let sf : List Byte := [0x16, 0x03, 0x03, 0x02, 0x42, 0x77]
    let cf : List Byte := [0x16, 0x03, 0x03, 0x14] ++ ch.take 5 ++ sf.take 5
    WeakBisimilarity (vanillaTlsLts concreteTls13Handshake)
        (turboTlsLts concreteTls13Handshake) .init .init ∧
      TraceEq (vanillaTlsLts concreteTls13Handshake).saturate
        (turboTlsLts concreteTls13Handshake).saturate .init .init ∧
      (turboTlsLts concreteTls13Handshake).MTr .init
        [.tau, .clientHello ch, .serverFlight sf, .tau, .clientFinished cf]
        (.established ch sf cf) ∧
      (turboTlsLts concreteTls13Handshake).MTr .init
        [.tau, .tau, .clientHello ch, .serverFlight sf, .clientFinished cf]
        (.established ch sf cf) := by
  intro ch sf cf
  have hs : concreteTls13Handshake.acceptServer ch sf := by
    simp [concreteTls13Handshake, ch, sf]
  have hc : concreteTls13Handshake.acceptClientFin ch sf cf := rfl
  obtain ⟨hfast, hfb⟩ := turbo_fast_and_fallback_complete concreteTls13Handshake hs hc
  exact ⟨vanillaTlsLts_weakBisimilar_turboTlsLts concreteTls13Handshake,
    vanillaTlsLts_saturate_traceEq_turboTlsLts concreteTls13Handshake, hfast, hfb⟩

end Papers.arxiv_2302_05311
