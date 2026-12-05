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

public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2302_05311.Fragmentation

import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Crypto.Negligible.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad

/-!
# Cryptographic Security Preservation under Transparent TurboTLS Delivery

Formalizes the paper's cryptographic invariance claim from the Abstract (`main.tex:419`),
Section 1 (`main.tex:560`), and Section 5.1 ("No TLS changes", `main.tex:808-809`): TurboTLS
alters only the transport delivery mechanism (random 12-byte connection ID, request-based UDP
fragmentation, and TCP handover) and makes no changes to TLS handshake contents, so it can be
implemented via transparent client/server proxies and leaves every game-based cryptographic
security property of TLS untouched.

## Main definitions

* `Papers.arxiv_2302_05311.TlsTranscript`: raw three-flight TLS 1.3 handshake transcript.
* `Papers.arxiv_2302_05311.TurboWireTrace`: TurboTLS UDP+TCP wire representation carrying a
  12-byte `ConnectionId`, request-based client UDP fragments, server UDP response fragments, and
  the TCP connection-ID handover carrying `ClientFinished`.
* `Papers.arxiv_2302_05311.encodeTurboWire`, `Papers.arxiv_2302_05311.sampleTurboWire`:
  deterministic and randomized transparent-proxy encoders.
* `Papers.arxiv_2302_05311.vanillaExperiment`, `Papers.arxiv_2302_05311.turboExperiment`,
  `Papers.arxiv_2302_05311.proxyReduction`: `Cslib.Crypto.Game` security experiments and the
  zero-loss transparent-proxy adversary reduction.

## Main results

* `Papers.arxiv_2302_05311.decode_encodeTurboWire`: out-of-order UDP reassembly plus TCP
  handover recovers the exact `TlsTranscript` byte-for-byte.
* `Papers.arxiv_2302_05311.encodeTurboWire_injective`: injectivity of the wire encoding for
  positive MTU.
* `Papers.arxiv_2302_05311.turbo_advantage_eq_vanilla_advantage`: exact zero-loss equality of
  distinguishing advantages in `Cslib.Crypto.Game`.
* `Papers.arxiv_2302_05311.turbo_indistinguishable_of_vanilla`: transfer of any two-game
  `Cslib.Crypto.Game.Indistinguishable` security property (e.g. key indistinguishability,
  confidentiality) from vanilla TLS to TurboTLS.
* `Papers.arxiv_2302_05311.turbo_one_sided_security_of_vanilla`: transfer of any one-sided
  security property (e.g. authentication, unforgeability) from vanilla TLS to TurboTLS.
* `Papers.arxiv_2302_05311.turbo_wire_indistinguishable_of_vanilla_tls`: concrete specialization
  to randomized 12-byte connection ID + request-based fragmentation wire delivery.
-/

public section

namespace Papers.arxiv_2302_05311

open Cslib.Crypto Cslib.Crypto.Game
open scoped NNReal

/-! ### Part 1: Transparent TurboTLS Wire Encoding and Round-Trip Decoding -/

/-- Raw byte-level TLS 1.3 handshake transcript consisting of the three handshake flights
(`fig:tls`, `main.tex:470-475`). -/
@[ext]
structure TlsTranscript where
  /-- First C→S flight (`ClientHello`). -/
  clientHello : List Byte
  /-- First S→C flight (`ServerHello, {ENCEXT, CRTREQ*, CRT*, CRTVER*, FIN}`). -/
  serverFlight : List Byte
  /-- Final C→S flight (`{CRT*, CRTVER*, FIN}`). -/
  clientFinished : List Byte
  deriving DecidableEq

/-- TurboTLS wire-level delivery of a TLS 1.3 handshake across UDP and TCP (`fig:turbotls`,
`main.tex:522-539, 690, 694`). -/
@[ext]
structure TurboWireTrace where
  /-- 12-byte connection identifier linking UDP fragments and TCP handover. -/
  connId : ConnectionId
  /-- Request-based client UDP flight (`ClientHello` fragments plus empty padding requests). -/
  udpClientFlight : List UdpFragment
  /-- Server UDP response fragments. -/
  udpServerFlight : List UdpFragment
  /-- First TCP payload linking `connId` with the final client TLS handshake flight. -/
  tcpFinalLink : ConnectionId × List Byte
  deriving DecidableEq

/-- Deterministic transparent-proxy wire encoder mapping a raw TLS 1.3 handshake transcript to
its TurboTLS UDP+TCP delivery under connection ID `cid`, payload MTU `mtu`, and predicted server
fragment bound `predictedRespFrags` (`main.tex:522-539, 690, 694, 809`). -/
def encodeTurboWire (cid : ConnectionId) (mtu predictedRespFrags : ℕ)
    (tr : TlsTranscript) : TurboWireTrace where
  connId := cid
  udpClientFlight := requestBasedFlight cid mtu tr.clientHello predictedRespFrags
  udpServerFlight := fragmentMessage cid mtu tr.serverFlight
  tcpFinalLink := (cid, tr.clientFinished)

/-- Randomized transparent-proxy delivery channel sampling a fresh 12-byte `ConnectionId` from
`cidDist` and applying `encodeTurboWire` (`main.tex:690, 809`). -/
noncomputable def sampleTurboWire (cidDist : PMF ConnectionId) (mtu predictedRespFrags : ℕ)
    (tr : TlsTranscript) : PMF TurboWireTrace :=
  cidDist.map (fun cid => encodeTurboWire cid mtu predictedRespFrags tr)

/-- End-to-end transparent-proxy round-trip theorem (`main.tex:690, 809`): for any positive MTU
and any out-of-order permutations of the client and server UDP flights, buffer reassembly plus
TCP connection-ID handover recovers the exact original `TlsTranscript` byte-for-byte. -/
theorem decode_encodeTurboWire {cid : ConnectionId} {mtu predictedRespFrags : ℕ}
    (hmtu : 0 < mtu) (tr : TlsTranscript)
    {recvC recvS : List UdpFragment}
    (hpermC : recvC.Perm (encodeTurboWire cid mtu predictedRespFrags tr).udpClientFlight)
    (hpermS : recvS.Perm (encodeTurboWire cid mtu predictedRespFrags tr).udpServerFlight) :
    (∃ hC : ((ReassemblyBuffer.empty cid tr.clientHello.length).insertAll recvC).IsComplete,
      ((ReassemblyBuffer.empty cid tr.clientHello.length).insertAll recvC).reassemble hC =
        tr.clientHello) ∧
    (∃ hS : ((ReassemblyBuffer.empty cid tr.serverFlight.length).insertAll recvS).IsComplete,
      ((ReassemblyBuffer.empty cid tr.serverFlight.length).insertAll recvS).reassemble hS =
        tr.serverFlight) ∧
    (encodeTurboWire cid mtu predictedRespFrags tr).tcpFinalLink = (cid, tr.clientFinished) := by
  have hC := reassemble_of_perm_requestBasedFlight_with_foreign (cid := cid) (mtu := mtu) hmtu
    (msg := tr.clientHello) (predictedRespFrags := predictedRespFrags) (foreign := [])
    (received := recvC) (fun _ h => nomatch h) (by simpa [encodeTurboWire] using hpermC)
  have hS := reassemble_of_perm_fragmentMessage (cid := cid) (mtu := mtu) hmtu
    (msg := tr.serverFlight) (received := recvS) (by simpa [encodeTurboWire] using hpermS)
  exact ⟨hC, hS, rfl⟩

/-- Whenever `0 < mtu`, `encodeTurboWire` is injective on `TlsTranscript`: distinct TLS
transcripts produce distinct TurboTLS wire traces. -/
theorem encodeTurboWire_injective {cid : ConnectionId} {mtu predictedRespFrags : ℕ}
    (hmtu : 0 < mtu) :
    Function.Injective (encodeTurboWire cid mtu predictedRespFrags) := by
  intro tr₁ tr₂ heq
  have hch : tr₁.clientHello = tr₂.clientHello :=
    requestBasedFlight_injective hmtu (congrArg TurboWireTrace.udpClientFlight heq)
  have hsf : tr₁.serverFlight = tr₂.serverFlight :=
    fragmentMessage_injective hmtu (congrArg TurboWireTrace.udpServerFlight heq)
  have hcf : tr₁.clientFinished = tr₂.clientFinished :=
    congrArg (fun w => w.tcpFinalLink.2) heq
  exact TlsTranscript.ext hch hsf hcf

/-! ### Part 2: `Cslib.Crypto.Game` Security Preservation via Transparent Proxy Reduction -/

/-- Vanilla TLS security experiment: sample a TLS-level view from `gen n` and feed it directly
to the adversary `adv n`. -/
noncomputable def vanillaExperiment {View : Type*} (gen : ℕ → PMF View)
    (adv : ℕ → View → Game) (n : ℕ) : Game :=
  (gen n).bind (adv n)

/-- TurboTLS-delivered security experiment: sample the identical TLS-level view from `gen n`,
deliver it through the transparent transport channel `channel n`, and feed the wire trace to the
TurboTLS adversary `adv n` (`main.tex:808-809`). -/
noncomputable def turboExperiment {View Wire : Type*} (gen : ℕ → PMF View)
    (channel : ℕ → View → PMF Wire) (adv : ℕ → Wire → Game) (n : ℕ) : Game :=
  (gen n).bind fun v => (channel n v).bind (adv n)

/-- Transparent-proxy black-box reduction (`main.tex:809`): given any TurboTLS adversary `adv`
expecting a wire-level `Wire`, compose `adv` with the transport proxy `channel` to obtain a
vanilla TLS adversary operating directly on `View`. -/
noncomputable def proxyReduction {View Wire : Type*} (channel : ℕ → View → PMF Wire)
    (adv : ℕ → Wire → Game) : ℕ → View → Game :=
  fun n v => (channel n v).bind (adv n)

/-- Exact distributional identity between the TurboTLS experiment and the vanilla TLS experiment
under the transparent-proxy reduction. -/
theorem turboExperiment_eq_vanillaExperiment_proxyReduction {View Wire : Type*}
    (gen : ℕ → PMF View) (channel : ℕ → View → PMF Wire) (adv : ℕ → Wire → Game) (n : ℕ) :
    turboExperiment gen channel adv n =
      vanillaExperiment gen (proxyReduction channel adv) n := by
  rfl

/-- Zero-loss distinguishing-advantage equality (`main.tex:560, 809`): the advantage of any
TurboTLS adversary `adv` between two transport-wrapped TLS experiments equals the exact vanilla
TLS advantage of `proxyReduction channel adv`. -/
theorem turbo_advantage_eq_vanilla_advantage {View Wire : Type*}
    (gen₁ gen₂ : ℕ → PMF View) (channel : ℕ → View → PMF Wire)
    (adv : ℕ → Wire → Game) (n : ℕ) :
    advantage (turboExperiment gen₁ channel adv n) (turboExperiment gen₂ channel adv n) =
      advantage (vanillaExperiment gen₁ (proxyReduction channel adv) n)
        (vanillaExperiment gen₂ (proxyReduction channel adv) n) := by
  rfl

/-- Main cryptographic security preservation theorem (`main.tex:560, 808-809`): any two-game
indistinguishability security property (`Cslib.Crypto.Game.Indistinguishable`) of vanilla TLS
transfers with zero security loss to TurboTLS whenever the transparent-proxy reduction preserves
adversary admissibility. -/
theorem turbo_indistinguishable_of_vanilla {View Wire : Type*}
    {gen₁ gen₂ : ℕ → PMF View} {channel : ℕ → View → PMF Wire}
    {VanillaAdm : (ℕ → View → Game) → Prop} {TurboAdm : (ℕ → Wire → Game) → Prop}
    (hsec : Indistinguishable (vanillaExperiment gen₁) (vanillaExperiment gen₂) VanillaAdm)
    (hadm : ∀ adv, TurboAdm adv → VanillaAdm (proxyReduction channel adv)) :
    Indistinguishable (turboExperiment gen₁ channel) (turboExperiment gen₂ channel) TurboAdm := by
  refine Indistinguishable.of_reduction hsec (proxyReduction channel) hadm ?_
  intro adv _
  refine ⟨fun _ => 1, fun _ => 0, ?_, negligible_zero, ?_⟩
  · exact ⟨0, Filter.Eventually.of_forall fun _ => by simp⟩
  · intro n
    simp [turbo_advantage_eq_vanilla_advantage]

/-- One-sided cryptographic security preservation theorem (`main.tex:809`): any search,
authentication, or unforgeability security property (`Indistinguishable ... (PMF.pure false)`)
of vanilla TLS transfers with zero security loss to TurboTLS. -/
theorem turbo_one_sided_security_of_vanilla {View Wire : Type*}
    {gen : ℕ → PMF View} {channel : ℕ → View → PMF Wire}
    {VanillaAdm : (ℕ → View → Game) → Prop} {TurboAdm : (ℕ → Wire → Game) → Prop}
    (hsec : Indistinguishable (vanillaExperiment gen) (fun _ _ => PMF.pure false) VanillaAdm)
    (hadm : ∀ adv, TurboAdm adv → VanillaAdm (proxyReduction channel adv)) :
    Indistinguishable (turboExperiment gen channel) (fun _ _ => PMF.pure false) TurboAdm := by
  refine Indistinguishable.of_succProbability_reduction hsec (proxyReduction channel) hadm ?_
  intro adv _ n
  simp [turboExperiment_eq_vanillaExperiment_proxyReduction]

/-- Concrete specialization to TurboTLS's randomized 12-byte connection-ID and request-based
fragmentation wire delivery (`sampleTurboWire`, `main.tex:690, 694, 809`). -/
theorem turbo_wire_indistinguishable_of_vanilla_tls
    {gen₁ gen₂ : ℕ → PMF TlsTranscript}
    (cidDist : ℕ → PMF ConnectionId) (mtu predictedRespFrags : ℕ → ℕ)
    {VanillaAdm : (ℕ → TlsTranscript → Game) → Prop}
    {TurboAdm : (ℕ → TurboWireTrace → Game) → Prop}
    (hsec : Indistinguishable (vanillaExperiment gen₁) (vanillaExperiment gen₂) VanillaAdm)
    (hadm : ∀ adv, TurboAdm adv →
      VanillaAdm (proxyReduction
        (fun n tr => sampleTurboWire (cidDist n) (mtu n) (predictedRespFrags n) tr) adv)) :
    Indistinguishable
      (turboExperiment gen₁
        (fun n tr => sampleTurboWire (cidDist n) (mtu n) (predictedRespFrags n) tr))
      (turboExperiment gen₂
        (fun n tr => sampleTurboWire (cidDist n) (mtu n) (predictedRespFrags n) tr))
      TurboAdm :=
  turbo_indistinguishable_of_vanilla hsec hadm

/-! ### Concrete non-degenerate security-preservation witness -/

/-- Non-degenerate intended-domain witness inhabiting `encodeTurboWire_injective` and
`turbo_wire_indistinguishable_of_vanilla_tls` on two distinct multi-byte TLS 1.3 transcripts
(`tr₀ ≠ tr₁`) whose real/ideal distributions differ on a single exceptional event of probability
`2 ^ -(n + 1)` and are delivered with a randomized 12-byte `ConnectionId`. -/
theorem concrete_security_preservation_witness :
    let cid₀ : ConnectionId := natToFixedBytesBE 12 0x112233445566778899aabbcc
    let cid₁ : ConnectionId := natToFixedBytesBE 12 0x0102030405060708090a0b0c
    let tr₀ : TlsTranscript :=
      { clientHello := [0x16, 0x03, 0x03, 0x01, 0x10, 0x20, 0x30, 0x40]
        serverFlight := [0x16, 0x03, 0x03, 0x02, 0x50, 0x60, 0x70, 0x80, 0x90]
        clientFinished := [0x16, 0x03, 0x03, 0x14, 0xaa, 0xbb] }
    let tr₁ : TlsTranscript :=
      { clientHello := [0x16, 0x03, 0x03, 0x01, 0x99, 0x88, 0x77, 0x66]
        serverFlight := [0x16, 0x03, 0x03, 0x02, 0x50, 0x60, 0x70, 0x80, 0x90]
        clientFinished := [0x16, 0x03, 0x03, 0x14, 0xcc, 0xdd] }
    let cidDist : PMF ConnectionId :=
      (Cslib.Probability.PMF.uniformOfFintype Bool).map (fun b => if b then cid₀ else cid₁)
    let gen₁ : ℕ → PMF TlsTranscript := fun _ => PMF.pure tr₀
    let gen₂ : ℕ → PMF TlsTranscript := fun n =>
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (n + 1)))).map
        (fun k => if k.val = 0 then tr₁ else tr₀)
    tr₀ ≠ tr₁ ∧
      Function.Injective (encodeTurboWire cid₀ 4 3) ∧
      Indistinguishable
        (turboExperiment gen₁ (fun _ t => sampleTurboWire cidDist 4 3 t))
        (turboExperiment gen₂ (fun _ t => sampleTurboWire cidDist 4 3 t))
        (fun _ => True) := by
  intro cid₀ cid₁ tr₀ tr₁ cidDist gen₁ gen₂
  have htr_ne : tr₀ ≠ tr₁ := by
    intro h
    have hc := congrArg TlsTranscript.clientFinished h
    simp [tr₀, tr₁] at hc
  have hvan : Indistinguishable (vanillaExperiment gen₁) (vanillaExperiment gen₂)
      (fun _ => True) := by
    intro adv _
    apply negligible_of_le (negligible_geometric (ratio := (2 : ℝ≥0)⁻¹) (by norm_num) |>.shift 1)
    intro n
    rw [advantage_comm]
    have hbind : vanillaExperiment gen₂ adv n =
        (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ (n + 1)))).bind
          (fun k => adv n (if k.val = 0 then tr₁ else tr₀)) := by
      simp only [vanillaExperiment, gen₂, PMF.bind_map]
      rfl
    have hpure : vanillaExperiment gen₁ adv n = adv n tr₀ := by
      simp [vanillaExperiment, gen₁]
    rw [hbind, hpure]
    have hle := advantage_bind_uniformOfFintype_of_ne_le
      (α := Fin (2 ^ (n + 1))) (a₀ := ⟨0, by positivity⟩)
      (g := fun k => adv n (if k.val = 0 then tr₁ else tr₀))
      (p := adv n tr₀)
      (fun k hk => by
        have hval : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
        simp [hval])
    simpa [Fintype.card_fin, inv_pow] using hle
  refine ⟨htr_ne, encodeTurboWire_injective (by omega), ?_⟩
  exact turbo_wire_indistinguishable_of_vanilla_tls (gen₁ := gen₁) (gen₂ := gen₂)
    (fun _ => cidDist) (fun _ => 4) (fun _ => 3) hvan (fun _ _ => trivial)

end Papers.arxiv_2302_05311
