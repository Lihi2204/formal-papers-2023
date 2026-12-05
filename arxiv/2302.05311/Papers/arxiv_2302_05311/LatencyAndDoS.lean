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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2302_05311.Fragmentation

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# TurboTLS Fallback Latency Tradeoff, Proxy Latency, DoS Bounds, and Protocol Comparison

Formalizes the quantitative reliability/latency analysis, transparent-proxy latency reduction,
server DoS resource bounds, Table 1 protocol comparison uniqueness, and Appendix A benchmark
relations from Section 1 (`tab:comparison`, `main.tex:564-629`), Section 3 ("Reliability",
`main.tex:696-701`), Section 4 (`sec:experiment`, `main.tex:731-748`), Section 5.1–5.2
(`sec:discussion:comparison`, `sec:discussion:DoS`, `main.tex:785-850`), and Appendix A
(`sec:results`, `main.tex:879-919`) of `arXiv:2302.05311`.

## Main definitions

* `Papers.arxiv_2302_05311.vanillaLatency`, `Papers.arxiv_2302_05311.turboFastLatency`,
  `Papers.arxiv_2302_05311.turboFallbackLatency`,
  `Papers.arxiv_2302_05311.expectedTurboLatency`: latency model for the UDP fast path and
  TCP fallback with client timeout `δ` and fallback probability `p`.
* `Papers.arxiv_2302_05311.vanillaEndToEndLatency`,
  `Papers.arxiv_2302_05311.proxyTurboLatency`: end-to-end latency with transparent proxies.
* `Papers.arxiv_2302_05311.UdpBufferPolicy`, `Papers.arxiv_2302_05311.admitUdpEntry`:
  capacity-bounded server UDP fragment buffer preventing memory exhaustion under DoS.
* `Papers.arxiv_2302_05311.ProtocolRow`, `Papers.arxiv_2302_05311.comparisonTable`:
  structured encoding of all 14 protocols in Table 1 (`main.tex:588-616`).
* `Papers.arxiv_2302_05311.BenchmarkPair`, `Papers.arxiv_2302_05311.appendixABenchmarks`:
  the 8 paired empirical measurements in Appendix A (`main.tex:891-915`).

## Main results

* `Papers.arxiv_2302_05311.expectedTurboLatency_eq_vanilla_sub`: exact savings decomposition
  `2 * rtt - ((1 - p) * rtt - p * δ)` matching `main.tex:700`.
* `Papers.arxiv_2302_05311.expectedTurboLatency_lt_vanilla_iff`: sharp break-even threshold
  `p < rtt / (rtt + δ)`.
* `Papers.arxiv_2302_05311.expectedTurboLatency_caida_2ms_threshold`: for `δ = 2` ms and
  CAIDA median RTTs `rtt ≥ 50` ms, expected latency strictly improves for all `p < 25 / 26`.
* `Papers.arxiv_2302_05311.proxyTurboLatency_saves_wan_rtt`: transparent co-located proxies
  save exactly one wide-area RTT `rWan` (`main.tex:809`).
* `Papers.arxiv_2302_05311.admitStream_memory_le`: unconditional server UDP buffer memory bound
  under arbitrary packet-flood streams (`main.tex:840-841`).
* `Papers.arxiv_2302_05311.turbotls_unique_avoiding_all_three_drawbacks`: TurboTLS is the
  unique protocol in Table 1 avoiding all three limitation categories of Section 5.1
  (`main.tex:788-795`).
* `Papers.arxiv_2302_05311.appendixA_turbotls_strictly_improves_all_metrics`: verified strict
  improvement across all 8 empirical configurations in Appendix A (`main.tex:891-915`).
-/

public section

namespace Papers.arxiv_2302_05311

/-! ### Part 1: Reliability and Expected-Latency Tradeoff (`main.tex:696-701`) -/

/-- Vanilla TLS 1.3 latency until the client sends its first application byte: `2 * rtt`
(`main.tex:552`). -/
def vanillaLatency (rtt : ℝ) : ℝ := 2 * rtt

/-- TurboTLS fast-path latency when UDP handshake fragments succeed: `1 * rtt`
(`main.tex:559, 697`). -/
def turboFastLatency (rtt : ℝ) : ℝ := rtt

/-- TurboTLS TCP-fallback latency when a UDP packet is lost or delayed beyond client wait `δ`
after `TCP SYN ACK`: `2 * rtt + δ` (`main.tex:697-700`). -/
def turboFallbackLatency (rtt δ : ℝ) : ℝ := 2 * rtt + δ

/-- Expected TurboTLS latency to first application byte under fallback fraction `p ∈ [0, 1]`
(corresponding to `$X$\%` fallback and `$(100 - X)$\%` fast path in `main.tex:700`). -/
def expectedTurboLatency (rtt δ p : ℝ) : ℝ :=
  (1 - p) * turboFastLatency rtt + p * turboFallbackLatency rtt δ

/-- Exact algebraic savings decomposition (`main.tex:700`): tolerating `δ` extra latency on a
fraction `p` of connections saves an entire `rtt` on the complementary fraction `1 - p`. -/
theorem expectedTurboLatency_eq_vanilla_sub (rtt δ p : ℝ) :
    expectedTurboLatency rtt δ p = vanillaLatency rtt - ((1 - p) * rtt - p * δ) := by
  simp only [expectedTurboLatency, vanillaLatency, turboFastLatency, turboFallbackLatency]
  ring

/-- Sharp break-even threshold (`main.tex:700`): for `0 < rtt` and `0 ≤ δ`, TurboTLS achieves
strictly lower expected latency than vanilla TLS 1.3 if and only if `p < rtt / (rtt + δ)`. -/
theorem expectedTurboLatency_lt_vanilla_iff {rtt δ p : ℝ} (hrtt : 0 < rtt) (hδ : 0 ≤ δ) :
    expectedTurboLatency rtt δ p < vanillaLatency rtt ↔ p < rtt / (rtt + δ) := by
  have hden : 0 < rtt + δ := by linarith
  rw [expectedTurboLatency_eq_vanilla_sub, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Monotonicity of expected TurboTLS latency in the UDP fallback probability `p`. -/
@[gcongr]
theorem expectedTurboLatency_mono_prob {rtt δ p₁ p₂ : ℝ} (hrtt : 0 ≤ rtt) (hδ : 0 ≤ δ)
    (hp : p₁ ≤ p₂) :
    expectedTurboLatency rtt δ p₁ ≤ expectedTurboLatency rtt δ p₂ := by
  simp only [expectedTurboLatency, turboFastLatency, turboFallbackLatency]
  nlinarith

/-- Monotonicity of expected TurboTLS latency in the fallback wait time `δ`. -/
@[gcongr]
theorem expectedTurboLatency_mono_delay {rtt δ₁ δ₂ p : ℝ} (hp : 0 ≤ p) (hδ : δ₁ ≤ δ₂) :
    expectedTurboLatency rtt δ₁ p ≤ expectedTurboLatency rtt δ₂ p := by
  simp only [expectedTurboLatency, turboFastLatency, turboFallbackLatency]
  nlinarith

/-- Two-sided latency envelope: for `0 ≤ rtt`, `0 ≤ δ`, and `p ∈ [0, 1]`, expected TurboTLS
latency lies between the fast-path `1 * rtt` and worst-case fallback `2 * rtt + δ`. -/
theorem expectedTurboLatency_bounds {rtt δ p : ℝ} (hrtt : 0 ≤ rtt) (hδ : 0 ≤ δ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    turboFastLatency rtt ≤ expectedTurboLatency rtt δ p ∧
      expectedTurboLatency rtt δ p ≤ turboFallbackLatency rtt δ := by
  simp only [expectedTurboLatency, turboFastLatency, turboFallbackLatency]
  constructor <;> nlinarith

/-- Worst-case overhead under 100% UDP loss or DoS buffer flushing (`p = 1`,
`main.tex:697, 842, 845`): fallback latency exceeds vanilla TLS 1.3 by exactly `δ`. -/
theorem worstCase_fallback_overhead (rtt δ : ℝ) :
    expectedTurboLatency rtt δ 1 - vanillaLatency rtt = δ := by
  simp only [expectedTurboLatency, vanillaLatency, turboFastLatency, turboFallbackLatency]
  ring

/-- Concrete CAIDA / 2 ms threshold (`main.tex:700, 731, 799`): with a `2` ms fallback delay and
any Internet RTT `rtt ≥ 50` ms (CAIDA median range 50–200 ms), TurboTLS strictly reduces expected
latency whenever UDP fallback occurs on fewer than `25 / 26` (~96.15%) of connections. -/
theorem expectedTurboLatency_caida_2ms_threshold {rtt p : ℝ} (hrtt : 50 ≤ rtt)
    (hp : p < 25 / 26) :
    expectedTurboLatency rtt 2 p < vanillaLatency rtt := by
  rw [expectedTurboLatency_lt_vanilla_iff (by linarith) (by norm_num)]
  have hden : (0 : ℝ) < rtt + 2 := by linarith
  have hthresh : (25 : ℝ) / 26 ≤ rtt / (rtt + 2) := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    linarith
  exact lt_of_lt_of_le hp hthresh

/-! ### Part 2: Transparent-Proxy Deployment Latency (`main.tex:809`) -/

/-- Vanilla end-to-end TLS 1.3 latency through client-side (`rC`), wide-area (`rWan`), and
server-side (`rS`) hops: `2 * (rC + rWan + rS)`. -/
def vanillaEndToEndLatency (rC rWan rS : ℝ) : ℝ :=
  2 * (rC + rWan + rS)

/-- Transparent-proxy TurboTLS latency (`main.tex:809`): each host observes two local RTTs
(`2 * rC` and `2 * rS`) to its proxy, while the wide-area hop is traversed in only one RTT
(`rWan`). -/
def proxyTurboLatency (rC rWan rS : ℝ) : ℝ :=
  2 * rC + rWan + 2 * rS

/-- Transparent proxies save exactly one wide-area RTT `rWan` regardless of local proxy hops
(`main.tex:809`). -/
theorem proxyTurboLatency_saves_wan_rtt (rC rWan rS : ℝ) :
    vanillaEndToEndLatency rC rWan rS - proxyTurboLatency rC rWan rS = rWan := by
  simp only [vanillaEndToEndLatency, proxyTurboLatency]
  ring

/-- Transparent-proxy TurboTLS strictly improves latency whenever the wide-area RTT is positive
(`main.tex:809`). -/
theorem proxyTurboLatency_lt_vanilla_iff (rC rWan rS : ℝ) :
    proxyTurboLatency rC rWan rS < vanillaEndToEndLatency rC rWan rS ↔ 0 < rWan := by
  have h := proxyTurboLatency_saves_wan_rtt rC rWan rS
  constructor <;> intro hp <;> linarith

/-! ### Part 3: Server DoS Buffer Memory Bounding (`main.tex:839-845`) -/

/-- Capacity policy for a server's UDP `ClientHello` fragment buffer (`main.tex:840-841`). -/
@[ext]
structure UdpBufferPolicy where
  /-- Maximum number of concurrent half-open UDP handshake entries stored in memory. -/
  maxEntries : ℕ
  /-- Maximum byte size allocated per buffered UDP handshake entry. -/
  maxBytesPerEntry : ℕ
  deriving DecidableEq

/-- Total memory (in bytes) currently occupied by a list of `(connId, entryBytes)` records. -/
def bufferMemoryBytes (entries : List (ConnectionId × ℕ)) : ℕ :=
  (entries.map Prod.snd).sum

/-- Admission step for an incoming UDP handshake entry `(cid, bytes)` under `policy`:
admits the entry only if `bytes ≤ policy.maxBytesPerEntry` and capacity remains (otherwise drops
the UDP entry, leaving legitimate clients to fall back to TCP, `main.tex:841-842`). -/
def admitUdpEntry (policy : UdpBufferPolicy) (entries : List (ConnectionId × ℕ))
    (incoming : ConnectionId × ℕ) : List (ConnectionId × ℕ) :=
  if entries.length < policy.maxEntries ∧ incoming.2 ≤ policy.maxBytesPerEntry then
    incoming :: entries
  else
    entries

/-- Process an arbitrary stream of incoming UDP connection attempts under `policy`. -/
def admitUdpStream (policy : UdpBufferPolicy) (init : List (ConnectionId × ℕ))
    (stream : List (ConnectionId × ℕ)) : List (ConnectionId × ℕ) :=
  stream.foldl (admitUdpEntry policy) init

private lemma bufferMemoryBytes_le_length_mul {entries : List (ConnectionId × ℕ)} {cap : ℕ}
    (hall : ∀ e ∈ entries, e.2 ≤ cap) :
    bufferMemoryBytes entries ≤ entries.length * cap := by
  induction entries with
  | nil => simp [bufferMemoryBytes]
  | cons hd tl ih =>
    simp only [bufferMemoryBytes, List.map_cons, List.sum_cons, List.length_cons]
    have hhd : hd.2 ≤ cap := hall hd List.mem_cons_self
    have htl : bufferMemoryBytes tl ≤ tl.length * cap :=
      ih (fun e he => hall e (List.mem_cons_of_mem _ he))
    simp only [bufferMemoryBytes] at htl
    nlinarith

private lemma admitUdpEntry_invariants (policy : UdpBufferPolicy)
    {entries : List (ConnectionId × ℕ)} (hlen : entries.length ≤ policy.maxEntries)
    (hall : ∀ e ∈ entries, e.2 ≤ policy.maxBytesPerEntry) (incoming : ConnectionId × ℕ) :
    (admitUdpEntry policy entries incoming).length ≤ policy.maxEntries ∧
      ∀ e ∈ admitUdpEntry policy entries incoming, e.2 ≤ policy.maxBytesPerEntry := by
  unfold admitUdpEntry
  split_ifs with hcond
  · refine ⟨by simp; omega, ?_⟩
    intro e he
    rw [List.mem_cons] at he
    rcases he with rfl | hmem
    · exact hcond.2
    · exact hall e hmem
  · exact ⟨hlen, hall⟩

/-- Unconditional DoS memory-exhaustion bound (`main.tex:840-841`): starting from an empty UDP
buffer, after processing ANY stream of attacker or client packets of arbitrary length and payload
sizes, server UDP buffer memory never exceeds `policy.maxEntries * policy.maxBytesPerEntry`. -/
theorem admitUdpStream_memory_le (policy : UdpBufferPolicy)
    (stream : List (ConnectionId × ℕ)) :
    bufferMemoryBytes (admitUdpStream policy [] stream) ≤
      policy.maxEntries * policy.maxBytesPerEntry := by
  suffices h : ∀ (init : List (ConnectionId × ℕ)),
      init.length ≤ policy.maxEntries →
      (∀ e ∈ init, e.2 ≤ policy.maxBytesPerEntry) →
      (admitUdpStream policy init stream).length ≤ policy.maxEntries ∧
        ∀ e ∈ admitUdpStream policy init stream, e.2 ≤ policy.maxBytesPerEntry by
    obtain ⟨hlen, hall⟩ := h [] (Nat.zero_le _) (fun _ hm => nomatch hm)
    exact le_trans (bufferMemoryBytes_le_length_mul hall) (Nat.mul_le_mul_right _ hlen)
  induction stream with
  | nil =>
    intro init hlen hall
    exact ⟨hlen, hall⟩
  | cons hd tl ih =>
    intro init hlen hall
    obtain ⟨hlen', hall'⟩ := admitUdpEntry_invariants policy hlen hall hd
    exact ih (admitUdpEntry policy init hd) hlen' hall'

/-! ### Part 4: Table 1 Comparison Uniqueness (`tab:comparison`, `main.tex:564-629, 788-795`) -/

/-- Underlying transport stack column of Table 1 (`main.tex:569, 578`). -/
inductive TransportStack where
  /-- Runs over TCP. -/
  | tcp
  /-- Runs exclusively over UDP. -/
  | udp
  /-- Runs over UDP for initial handshake flights and TCP thereafter. -/
  | udpTcp
  deriving DecidableEq

/-- Qualitative support indicator in Table 1 (`main.tex:623`). -/
inductive SupportLevel where
  /-- Full support (`\circleFull`). -/
  | full
  /-- Partial support (`\circleThrQ`, `\circleHalf`, `\circleQuar`). -/
  | partialSupport
  /-- No support (`\circleZero`). -/
  | none
  /-- Not applicable (`\NA`). -/
  | notApplicable
  deriving DecidableEq

/-- Structured row of Table 1 (`tab:comparison`, `main.tex:564-629`) together with the
transport-usage classification analyzed in Section 5.1 (`main.tex:788-804`). -/
@[ext]
structure ProtocolRow where
  /-- Transport stack (`Runs over`). -/
  runsOver : TransportStack
  /-- `UDP 1 req. ⇒ 1 resp.` column. -/
  udpOneToOne : SupportLevel
  /-- `Provides conn.` column. -/
  providesConn : SupportLevel
  /-- `Kernel netw.` column. -/
  kernelNetw : SupportLevel
  /-- `No state` column (achieves optimization without pre-shared state). -/
  noPreSharedState : SupportLevel
  /-- `TLS-based` column. -/
  tlsBased : SupportLevel
  /-- `Widely deployed` column. -/
  widelyDeployed : SupportLevel
  /-- `RTT to 1st byte` column. -/
  rttToFirstByte : ℕ
  /-- Whether the protocol modifies TCP/UDP directly (e.g., TCP Fast Open, `main.tex:791, 801`). -/
  modifiesTcpOrUdp : Bool
  /-- Whether the protocol uses long-term bidirectional UDP exchanges (`main.tex:791, 801-803`). -/
  longTermBidirUdp : Bool
  deriving DecidableEq

/-- Category 1 drawback from Section 5.1 (`main.tex:790`): requires more than 1 RTT. -/
def ProtocolRow.hasMoreThanOneRtt (r : ProtocolRow) : Bool :=
  1 < r.rttToFirstByte

/-- Category 2 drawback from Section 5.1 (`main.tex:791, 801`): modifies TCP/UDP or departs from
standard expected TCP / 1-query-1-reply UDP usage. -/
def ProtocolRow.nonStandardTransportUsage (r : ProtocolRow) : Bool :=
  r.modifiesTcpOrUdp || r.longTermBidirUdp

/-- Category 3 drawback from Section 5.1 (`main.tex:792, 805`): requires pre-shared state. -/
def ProtocolRow.requiresPreSharedState (r : ProtocolRow) : Bool :=
  r.noPreSharedState != .full

/-- Whether a protocol avoids all three drawback categories of Section 5.1 (`main.tex:788-795`). -/
def ProtocolRow.avoidsAllThreeDrawbacks (r : ProtocolRow) : Bool :=
  !r.hasMoreThanOneRtt && !r.nonStandardTransportUsage && !r.requiresPreSharedState

/-- Complete 14-protocol comparison table from Table 1 (`main.tex:588-616`) and Section 5.1
(`main.tex:788-795`). -/
def comparisonTable : List (String × ProtocolRow) :=
  [ ("TLS 1.2",
      ⟨.tcp, .notApplicable, .full, .full, .full, .full, .full, 3, false, false⟩),
    ("TLS 1.2 FalseStart",
      ⟨.tcp, .notApplicable, .full, .full, .full, .full, .full, 2, false, false⟩),
    ("TLS 1.3",
      ⟨.tcp, .notApplicable, .full, .full, .full, .full, .full, 2, false, false⟩),
    ("TLS 1.3 PSK",
      ⟨.tcp, .notApplicable, .full, .full, .none, .full, .full, 1, false, false⟩),
    ("TLS 1.3 ECH",
      ⟨.tcp, .notApplicable, .full, .full, .none, .full, .partialSupport, 1, false, false⟩),
    ("OPTLS",
      ⟨.tcp, .notApplicable, .full, .full, .none, .full, .none, 1, false, false⟩),
    ("TLS 1.3 + TCP Fast Open",
      ⟨.tcp, .notApplicable, .full, .full, .none, .full, .partialSupport, 1, true, false⟩),
    ("DTLS 1.3",
      ⟨.udp, .full, .none, .full, .full, .full, .full, 2, false, true⟩),
    ("QUIC",
      ⟨.udp, .none, .full, .none, .full, .partialSupport, .partialSupport, 1, false, true⟩),
    ("MinimaLT",
      ⟨.udp, .full, .full, .none, .full, .none, .none, 1, false, true⟩),
    ("MinimaLT with state",
      ⟨.udp, .full, .full, .none, .none, .none, .none, 0, false, true⟩),
    ("TurboTLS",
      ⟨.udpTcp, .full, .full, .partialSupport, .full, .full, .notApplicable, 1, false, false⟩),
    ("TurboTLS + PSK",
      ⟨.udpTcp, .full, .full, .partialSupport, .none, .full, .notApplicable, 0, false, false⟩),
    ("TurboTLS + ECH",
      ⟨.udpTcp, .full, .full, .partialSupport, .none, .full, .notApplicable, 0, false, false⟩) ]

/-- Uniqueness claim of Section 5.1 (`main.tex:788-795`): among all 14 protocols in Table 1,
TurboTLS is the unique protocol that requires at most 1 RTT, uses TCP and UDP without modifying
them or performing long-term bidirectional UDP exchanges, and requires no pre-shared state. -/
theorem turbotls_unique_avoiding_all_three_drawbacks :
    (comparisonTable.filter (fun p => p.2.avoidsAllThreeDrawbacks)).map Prod.fst =
      ["TurboTLS"] := by
  decide

/-! ### Part 5: Appendix A Experimental Benchmark Relations (`sec:results`, `main.tex:883-917`) -/

/-- Paired TLS 1.3 vs. TurboTLS empirical benchmark entry from Appendix A (`main.tex:883-917`),
with ping and latencies in microseconds and throughput in handshakes/sec. -/
@[ext]
structure BenchmarkPair where
  /-- Datacenter pair label. -/
  route : String
  /-- Cryptographic suite label. -/
  suite : String
  /-- Observed ICMP ping in microseconds. -/
  pingUs : ℕ
  /-- Vanilla TLS 1.3 throughput (hs/sec) and median/P90/P99 latency (μs). -/
  tlsThroughput : ℕ
  /-- Vanilla TLS 1.3 median latency (μs). -/
  tlsMedianUs : ℕ
  /-- Vanilla TLS 1.3 90th-percentile latency (μs). -/
  tlsP90Us : ℕ
  /-- Vanilla TLS 1.3 99th-percentile latency (μs). -/
  tlsP99Us : ℕ
  /-- TurboTLS 1.3 throughput (hs/sec). -/
  turboThroughput : ℕ
  /-- TurboTLS 1.3 median latency (μs). -/
  turboMedianUs : ℕ
  /-- TurboTLS 1.3 90th-percentile latency (μs). -/
  turboP90Us : ℕ
  /-- TurboTLS 1.3 99th-percentile latency (μs). -/
  turboP99Us : ℕ
  deriving DecidableEq

/-- Exact 8 paired measurements reported in Appendix A (`main.tex:891-915`). -/
def appendixABenchmarks : List BenchmarkPair :=
  [ ⟨"Paris-Paris", "ECDSAp256 & ECDH nistp256", 261,
      2901, 1299, 1608, 1935, 3461, 1057, 1274, 1634⟩,
    ⟨"Paris-Paris", "Dilithium2 & Kyber512", 261,
      2478, 1546, 1946, 2497, 4400, 821, 1024, 1290⟩,
    ⟨"Paris-Belgium", "ECDSAp256 & ECDH nistp256", 4979,
      421, 9507, 10493, 10647, 745, 5207, 5650, 5893⟩,
    ⟨"Paris-Belgium", "Dilithium2 & Kyber512", 4979,
      357, 11131, 12565, 13583, 776, 5046, 5538, 5885⟩,
    ⟨"Paris-Oregon", "ECDSAp256 & ECDH nistp256", 133021,
      16, 266984, 268386, 268540, 32, 133981, 135450, 135583⟩,
    ⟨"Paris-Oregon", "Dilithium2 & Kyber512", 133021,
      16, 269477, 271276, 272534, 32, 133764, 135781, 135835⟩,
    ⟨"Paris-Australia", "ECDSAp256 & ECDH nistp256", 269478,
      8, 540036, 540370, 540464, 16, 270276, 270506, 270792⟩,
    ⟨"Paris-Australia", "Dilithium2 & Kyber512", 269478,
      8, 542831, 543375, 543488, 16, 270154, 270414, 271569⟩ ]

/-- Verified summary of Section 4 (`main.tex:742-747`) and Appendix A (`main.tex:891-915`): in
every reported datacenter and cryptographic suite configuration, TurboTLS achieves strictly
higher handshake throughput and strictly lower median, P90, and P99 latencies; on all four
transcontinental configurations (`pingUs > 100000`), throughput doubles (`turboThroughput =
2 * tlsThroughput`) and median latency decreases by more than 49% of TLS 1.3 latency and more
than 99% of one ping; and on all four post-quantum configurations (`Dilithium2 & Kyber512`),
median latency reduction strictly exceeds one ping. -/
theorem appendixA_turbotls_strictly_improves_all_metrics :
    (∀ b ∈ appendixABenchmarks,
      b.tlsThroughput < b.turboThroughput ∧
        b.turboMedianUs < b.tlsMedianUs ∧
        b.turboP90Us < b.tlsP90Us ∧
        b.turboP99Us < b.tlsP99Us) ∧
    (∀ b ∈ appendixABenchmarks, b.pingUs > 100000 →
      b.turboThroughput = 2 * b.tlsThroughput ∧
        99 * b.pingUs ≤ 100 * (b.tlsMedianUs - b.turboMedianUs) ∧
        49 * b.tlsMedianUs ≤ 100 * (b.tlsMedianUs - b.turboMedianUs)) ∧
    (∀ b ∈ appendixABenchmarks, b.suite = "Dilithium2 & Kyber512" →
      b.pingUs < b.tlsMedianUs - b.turboMedianUs) := by
  decide

/-! ### Concrete non-degenerate latency and DoS witness -/

/-- Non-degenerate witness instantiating the fallback latency tradeoff (`rtt = 133` ms,
`δ = 2` ms, `p = 1 / 100`), transparent-proxy WAN RTT savings (`rC = 1` ms, `rWan = 133` ms,
`rS = 1` ms), and bounded DoS UDP buffer admission (`maxEntries = 2`, `maxBytesPerEntry = 4096`)
under a 4-packet flood including an oversized entry. -/
theorem concrete_latency_and_dos_witness :
    let policy : UdpBufferPolicy := ⟨2, 4096⟩
    let cid1 : ConnectionId := Cslib.Crypto.natToFixedBytesBE 12 1
    let cid2 : ConnectionId := Cslib.Crypto.natToFixedBytesBE 12 2
    let cid3 : ConnectionId := Cslib.Crypto.natToFixedBytesBE 12 3
    let flood : List (ConnectionId × ℕ) :=
      [(cid1, 2048), (cid2, 9000), (cid2, 4096), (cid3, 4096)]
    expectedTurboLatency 133 2 (1 / 100) < vanillaLatency 133 ∧
      proxyTurboLatency 1 133 1 + 133 = vanillaEndToEndLatency 1 133 1 ∧
      bufferMemoryBytes (admitUdpStream policy [] flood) ≤
        policy.maxEntries * policy.maxBytesPerEntry := by
  intro policy cid1 cid2 cid3 flood
  refine ⟨?_, ?_, admitUdpStream_memory_le policy flood⟩
  · exact expectedTurboLatency_caida_2ms_threshold (by norm_num) (by norm_num)
  · have h := proxyTurboLatency_saves_wan_rtt 1 133 1
    linarith

end Papers.arxiv_2302_05311
