# TurboTLS: TLS Connection Establishment with 1 Less Round Trip (`arXiv:2302.05311`)

Lean 4 (`v4.36.0`) formalization of the protocol, fragmentation, behavioral-equivalence,
cryptographic-security-preservation, latency, DoS, and comparison claims in
*TurboTLS: TLS connection establishment with 1 less round trip* (`arXiv:2302.05311`).
All definitions and theorems live inside `namespace Papers.arxiv_2302_05311`, are exported via
`Papers/arxiv_2302_05311.lean`, and are proved unconditionally under standard Lean axioms using
canonical `Cslib` (`Cslib.LTS`, `Cslib.Crypto.FixedBytes`, `Cslib.Crypto.Game`,
`Cslib.Probability.PMF`) and `Mathlib` carriers.

## Source & Attribution

- **Title**: *TurboTLS: TLS connection establishment with 1 less round trip*
- **Author(s)**: Carlos Aguilar-Melchor, Thomas Bailleux, Jason Goertzen, Adrien Guinet, David Joseph, Douglas Stebila
- **Copyright**: Copyright © 2023 Carlos Aguilar-Melchor, Thomas Bailleux, Jason Goertzen, Adrien Guinet, David Joseph, Douglas Stebila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.05311 (`arXiv:2302.05311`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The source manuscript (`main.tex`) is a protocol-design and
experimental networking paper presenting its claims through prose, TikZ message-flow diagrams
(`Figure 1`), a protocol comparison matrix (`Table 1`), and empirical microsecond benchmarks
(`Section 4`, `Appendix A`) rather than formal theorem environments. This formalization
translates every protocol, behavioral, security, latency, DoS, and comparison claim in the
compiled manuscript into Lean 4 under standard Lean axioms:

1. **Fragmentation, out-of-order reassembly, and request-based anti-amplification**
   (`Papers/arxiv_2302_05311/Fragmentation.lean`): models 12-byte connection IDs
   (`Cslib.Crypto.FixedBytes 12`), bounded-MTU contiguous fragmentation, empty UDP padding
   requests (`requestBasedFlight`), byte-indexed out-of-order reassembly buffers resistant to
   arbitrary permutations, empty padding, and foreign connection IDs, an injective 1-to-1
   response-to-request pairing, an incomplete-`ClientHello` anti-amplification gate, and
   explicit packet and byte amplification bounds.
2. **Protocol LTS equivalence and causal RTT reduction**
   (`Papers/arxiv_2302_05311/ProtocolLTS.lean`): constructs `Cslib.LTS` models of vanilla
   TLS 1.3 over TCP and TurboTLS over UDP+TCP (including both the UDP fast path and TCP
   fallback), proves `Cslib.LTS.WeakBisimilarity` and saturated `Cslib.LTS.TraceEq` for any
   abstract TLS handshake relation, and derives exact RTT counts (2 RTT vs. 1 RTT to first
   client application byte, 3 RTT vs. 2 RTT to first server response, 2 RTT on TCP fallback,
   0 extra RTT for DNS HTTPS RR, 0 RTT for TurboTLS+PSK/ECH, and 1 RTT for the
   UDP-first-stage + TLS 1.3 PSK variant) from causal dependency DAG critical paths.
3. **Cryptographic security preservation**
   (`Papers/arxiv_2302_05311/SecurityPreservation.lean`): proves injectivity and byte-exact
   out-of-order decoding of TurboTLS wire delivery (`encodeTurboWire`), and uses
   `Cslib.Crypto.Game.Indistinguishable.of_reduction` and
   `Cslib.Crypto.Game.Indistinguishable.of_succProbability_reduction` to prove that any
   two-game indistinguishability or one-sided security property of vanilla TLS transfers with
   zero advantage loss through transparent TurboTLS proxies.
4. **Fallback latency, proxy latency, DoS bounds, Table 1, and Appendix A**
   (`Papers/arxiv_2302_05311/LatencyAndDoS.lean`): proves the exact expected-latency savings
   decomposition and sharp break-even threshold `p < rtt / (rtt + δ)` (including the `δ = 2` ms
   / CAIDA `rtt ≥ 50` ms bound `p < 25 / 26`), exact wide-area RTT savings under transparent
   proxies, unconditional server UDP buffer memory bounds under arbitrary flood streams,
   uniqueness of TurboTLS among all 14 protocols in Table 1 with respect to the three Section 5.1
   limitation categories, and verified metric inequalities across all 8 Appendix A benchmark pairs.

## Source Correspondence

| Source location (`main.tex`) | Claim / Construction | Lean declaration(s) in `Papers.arxiv_2302_05311` |
| :--- | :--- | :--- |
| §3 (`sec:design`, L688–694) | 12-byte connection ID, bounded-MTU fragmentation, exact fragment count | `ConnectionId`, `UdpFragment`, `fragmentMessage`, `length_fragmentMessage`, `mem_fragmentMessage_bounds` |
| §3 (`sec:design`, L690) | Out-of-order reassembly & foreign-ID isolation | `ReassemblyBuffer`, `ReassemblyBuffer.insertFragment_of_ne_connId`, `reassemble_of_consistent_and_complete`, `reassemble_of_perm_fragmentMessage`, `reassemble_of_perm_requestBasedFlight_with_foreign` |
| Fig. 1b, Table 1, §3, §5.2 (L522–532, L579, L694, L850) | Request-based fragmentation (1 UDP req ⇒ ≤ 1 resp), complete `ClientHello` gate, amplification bounds | `requestBasedFlight`, `length_requestBasedFlight`, `exists_response_injection_of_requestBasedFlight`, `not_isComplete_of_uncovered_byte`, `packetAmplification_le_one`, `byteAmplification_le`, `fig1b_turbotls_fragmentation_witness` |
| Fig. 1a–b, §1, §3, §5.1 (L426–560, L696–700, L808–809) | Vanilla TLS 1.3 vs. TurboTLS LTS, weak bisimilarity & saturated trace equivalence | `TlsHandshake`, `TlsAction`, `vanillaTlsLts`, `turboTlsLts`, `handshakeRel_isSWBisimulation`, `vanillaTlsLts_weakBisimilar_turboTlsLts`, `vanillaTlsLts_saturate_traceEq_turboTlsLts`, `turbo_fast_and_fallback_complete`, `concrete_tls13_handshake_bisim_witness` |
| Fig. 1a–b, §1, §3, §5.3 (L453–560, L614–616, L697, L704, L856–872) | Causal critical-path RTT counts (1 RTT vs. 2 RTT, DNS HTTPS RR, TCP fallback, PSK/ECH & UDP-stage+PSK variants) | `CausalEvent`, `dns_https_rr_zero_extra_rtt`, `turbotls_saves_one_rtt_to_first_app_byte`, `turbotls_saves_one_rtt_to_first_response`, `turbotls_fallback_rtt_eq_vanilla`, `turbotls_variants_rtt` |
| §1, §5.1 (L560, L808–809) | Transparent proxy wire encoding & zero-loss `Cslib.Crypto.Game` security preservation | `TlsTranscript`, `TurboWireTrace`, `encodeTurboWire`, `sampleTurboWire`, `decode_encodeTurboWire`, `encodeTurboWire_injective`, `turbo_advantage_eq_vanilla_advantage`, `turbo_indistinguishable_of_vanilla`, `turbo_one_sided_security_of_vanilla`, `turbo_wire_indistinguishable_of_vanilla_tls`, `concrete_security_preservation_witness` |
| §3, §4, §5.1–5.2 (L696–701, L731, L799, L809, L840–845) | Fallback expected-latency tradeoff, sharp threshold, proxy WAN RTT savings, DoS memory bound | `expectedTurboLatency_eq_vanilla_sub`, `expectedTurboLatency_lt_vanilla_iff`, `expectedTurboLatency_caida_2ms_threshold`, `expectedTurboLatency_bounds`, `worstCase_fallback_overhead`, `proxyTurboLatency_saves_wan_rtt`, `proxyTurboLatency_lt_vanilla_iff`, `admitUdpStream_memory_le`, `concrete_latency_and_dos_witness` |
| Table 1, §5.1 (L564–629, L788–795) | Uniqueness of TurboTLS among 14 protocols across the 3 limitation categories | `ProtocolRow`, `comparisonTable`, `turbotls_unique_avoiding_all_three_drawbacks` |
| §4, Appendix A (L742–747, L883–917) | Empirical throughput and latency comparisons across all 8 configurations | `BenchmarkPair`, `appendixABenchmarks`, `appendixA_turbotls_strictly_improves_all_metrics` |

## Formalization Notes

- **Round-trip convention:** Following `main.tex:552, 559`, connection-establishment RTT counts
  exclude DNS resolution (whose parallel HTTPS RR query is analyzed separately in
  `dns_https_rr_zero_extra_rtt`).
- **Empirical transcontinental median delta (`sec:results`, `main.tex:905-906`):** In the
  Paris–Oregon ECDSA benchmark row (`ping = 133,021 μs`), the reported median reduction is
  `266,984 - 133,981 = 133,003 μs` (`99.986%` of one ping, `18 μs` shy of `133,021 μs`),
  consistent with the paper's prose ("basically halves the latency", `main.tex:742`).
  Accordingly, `appendixA_turbotls_strictly_improves_all_metrics` states the exact verified
  bounds (`≥ 99%` of one ping and `≥ 49%` of TLS 1.3 median latency across all four
  transcontinental rows, and strictly exceeding `1 * ping` across all four post-quantum rows).
- **Excluded uncompiled text:** Lines 811–830 of `main.tex` are wrapped in `\iffalse ... \fi`
  (an earlier draft subsection) and are excluded from the formalization.
