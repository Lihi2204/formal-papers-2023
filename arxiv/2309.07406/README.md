# Secure and Scalable Circuit-based Protocol for Multi-Party Private Set Intersection (`arXiv:2309.07406`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jiuheng Su and Zhili Chen, *"Secure and Scalable Circuit-based Protocol for Multi-Party Private Set Intersection"* (`arXiv:2309.07406`). Every protocol construction, circuit evaluation identity, non-free gate count, privacy theorem, Chernoff/union failure bound, and asymptotic complexity claim in the compiled paper is formalized under standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Secure and Scalable Circuit-based Protocol for Multi-Party Private Set Intersection*
- **Author(s)**: Jiuheng Su, Zhili Chen
- **Copyright**: Copyright © 2023 Jiuheng Su, Zhili Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.07406 (`arXiv:2309.07406v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2309_07406` in [`Papers/arxiv_2309_07406/`](Papers/arxiv_2309_07406/):

- [`Defs.lean`](Papers/arxiv_2309_07406/Defs.lean): Multi-party PSI ideal functionality (`multiPartyIntersection`, `psiFunctionality`), `BitString σ ≃ Fin (2 ^ σ)`, and Zhegalkin (`{1, ⊕, ∧}`) circuit gadgets (`eqBitStringCircuit`, `maskBitStringCircuit`, `condSwapCircuit`, `gtBitStringCircuit`, `twoSorterCircuit`).
- [`BitwiseAnd.lean`](Papers/arxiv_2309_07406/BitwiseAnd.lean): Section 3 & Figure 2 `mBWA` circuit over `HalfGates.signature` (`mbwaCircuit`, exact XOR/AND counts and Half-Gates ciphertext slots) plus the delegated 2-server semi-honest MPC architecture (`delegatedProtocol`, `delegatedProtocol_private_nonColluding`, `perfectSemiHonestPrivateLe_one_delegatedProtocol`).
- [`KBitonicSort.lean`](Papers/arxiv_2309_07406/KBitonicSort.lean): Section 4.1 & Algorithm 1 (`KBS`) `k`-bitonic sorting network (`kbs`, `kbsTight`, full permutation & sorting correctness via the 0–1 principle, alternating-order `⌈m / 2⌉`-bitonicity, exact L725 comparison count, and `kbsCircuit`).
- [`Compare.lean`](Papers/arxiv_2309_07406/Compare.lean): Section 4.2 & Figure 6 `Compare` stage (`nonAdjacent_eq_iff`, `IsSortedUnion`, `window_unique_match_and_middle`, `compareTagged`, `compareMasked`, `dupSelectWindowCircuit`, `compareCircuit`, and exact non-free gate counts).
- [`Shuffle.lean`](Papers/arxiv_2309_07406/Shuffle.lean): Section 4.3 uniform shuffle privacy (`shuffleDist_compare_eq_of_inter_eq`), recursive Beneš network universality (`benesEval_universal`) and circuit realization (`benesCircuit`), and end-to-end zero-cost padded `mscsCircuit` (`eval_mscsCircuit`) with the Section 5.3 L864 combined gate bounds for arbitrary `m` and `n` (`mscs_total_andCost_le_paper_bound`, `mscs_total_andCost_le_unpadded_bound`).
- [`HashingSecurity.lean`](Papers/arxiv_2309_07406/HashingSecurity.lean): Section 2.6 & Section 5 permutation-based hashing (`permHashEquiv`, `binwise_intersection_eq`, `feistelQuotient_eq_of_bin_eq`), simple-hashing Chernoff and union bounds (`singleBin_overflow_prob_le`, `protocol_hashingFailure_prob_le`), counterexample and sharp repair of `main.tex:827`, `Cslib.Crypto.Negligible` failure probability (`hashingFailureBound_negligible`), and Section 5.3 asymptotic and per-bin gate bounds (`hashing_mscs_comparisons_isBigO`, `hashing_mscs_perBin_gate_bound`, `hashing_mscs_perBin_gate_bound_unpadded`).

## Upstream Declarations Reused

- **Circuits & Zhegalkin/Half-Gates**: `Cslib.Computability.Circuit.{Basic,Composition,Simulation}`, `CslibFrontier.Computability.Circuit.{Parallel,Pi,Replication,Simulation}`, `CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.Basis`, `CslibFrontier.Crypto.Primitives.Garbling.HalfGates` (`HalfGates.signature`, `HalfGates.interpretation`, `HalfGates.card_slot`).
- **MPC & Secret Sharing**: `CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive` (`additiveUniformAccessScheme`, `additiveUniform_viewDist_eq`), `CslibFrontier.Crypto.Protocols.MPC.Basic` (`Protocol`, `Steps`, `PartyView`, `PerfectSemiHonestPrivateLe`).
- **Hashing, Probability & Negligibility**: `CslibFrontier.DataStructure.Dictionary.FeistelQuotient` (`eq_of_feistelBucket_eq_of_keyQuotient_eq`), `CslibFrontier.Probability.Chernoff` (`Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one`), `CslibFrontier.Probability.PMF.Uniform` (`uniformOfFintype`, `uniformOfFintype_map_equiv`), `CslibFrontier.Probability.Product` (`Cslib.Probability.PMF.pi`), `Cslib.Crypto.Negligible` (`Cslib.Crypto.Negligible`, `negligible_iff`).

## Paper-to-Lean Correspondence

| Paper Location (`main.tex`) | Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| §2.1–§2.2 (L579–585) | Multi-party PSI ideal functionality | `multiPartyIntersection`, `psiFunctionality` |
| §2.3–§2.4 (L587–599) | Free-XOR / Half-Gates, 2-party additive sharing & delegated MPC | `twoPartyAdditiveShare_private`, `delegatedProtocol`, `delegatedProtocol_private_nonColluding`, `perfectSemiHonestPrivateLe_one_delegatedProtocol` |
| §2.6 (L608–614) | Permutation-based hashing & uniqueness | `permHashBin`, `permHashVal`, `permHashEquiv`, `permHash_eq_of_bin_eq_of_val_eq`, `feistelQuotient_eq_of_bin_eq` |
| §3, Fig. 2 (L626–653) | `mBWA` circuit, correctness, `M·2^σ` XOR & `(M-1)·2^σ` AND gates, Half-Gates slots (`M = m + 1`) | `setBitVector`, `mbwaCircuit`, `eval_mbwaCircuit_eq_true`, `xorCount_mbwaCircuit`, `andCount_mbwaCircuit`, `card_slot_mbwaCircuit` |
| §4.1, Fig. 4a–c (L668–692) | 1-bit & `σ`-bit Comparator (`σ` ANDs), CondSwap (`σ` ANDs), 2-Sorter (`2σ` ANDs) | `gtBitStringCircuit`, `condSwapCircuit`, `twoSorterCircuit`, `eval_twoSorterCircuit`, `andCost_twoSorterCircuit` |
| §4.1, Alg. 1 (L694–723) | `k`-Bitonic Sort `KBS(V, N, U)`, alternating `⌈m/2⌉`-bitonicity, permutation & sorting correctness | `kbs`, `kbsTight`, `isKBitonic_alternating`, `kbs_perm`, `monotone_kbs`, `monotone_kbsTight` |
| §4.1 (L725) | `KBS` comparisons `(N/4) log₂ N log₂(N/2) + N - 1` & circuit (`2σ·C` ANDs) | `kbsComparisons_real_eq`, `kbsCircuit`, `eval_kbsCircuit`, `andCost_kbsCircuit`, `andCost_kbsCircuit_real_eq` |
| §4.2, Fig. 5 (L733–741) | Non-adjacent comparison `l_i = l_{i+m-1}` & `(2m-1)`-window unique middle match, padded `KBS` bridge (`m * n ≤ 2^p`) | `nonAdjacent_eq_iff`, `IsSortedUnion`, `kbs_padMax_prefix_perm`, `isSortedUnion_kbs`, `IsSortedUnion.endpoint_eq_iff`, `window_unique_match_and_middle` |
| §4.2, Fig. 6a–b (L743–765) | Duplicate-selection circuit, soundness & exact gate counts `((m+1)σ-1)(n-1)+(2σ-1)` (`(4n-2)σ-n` at `m=3`) | `compareTagged_correct`, `compareMasked_count_eq`, `dupSelectWindowCircuit`, `compareCircuit`, `eval_compareCircuit`, `andCost_compareCircuit`, `andCost_compareCircuit_three_parties` |
| §4.3 (L767–772) | Uniform shuffle positional privacy, Beneš universality & circuit (`σ(2q-1)2^{q-1}` ANDs), padded `mSCS` | `shuffleDist_compare_eq_of_inter_eq`, `benesEval_universal`, `benesCircuit`, `eval_benesCircuit`, `andCost_benesCircuit_eq`, `mscsCircuit`, `eval_mscsCircuit` |
| §5.1, Fig. 7 (L781–809) | Bin-wise PSI soundness under permutation-based hashing | `partyBinContents`, `binwise_intersection_eq` |
| §5.2 (L816–826) | Expected bin load `b = n/β`, Chernoff bound & `mβ` union bound | `expected_binLoad`, `singleBin_overflow_prob_le`, `protocol_hashingFailure_prob_le`, `paper_eq_l825_l826` |
| §5.2 (L827–840) | L827 counterexample, exact iff, sharp repair (`m ≤ b, δ > 0`) & failure thresholds | `paper_eq_l827_counterexample`, `paper_eq_l827_iff`, `paper_eq_l827_of_le`, `failure_prob_lt_two_pow_neg_gamma`, `failure_prob_lt_two_pow_neg_gamma_unconditional` |
| §5.3 (L858–866) | Negligibility at `δ = 1, b = log₂² n`, `O(mn log²(m log n))`, combined L864 & per-bin L866 gate bounds | `hashingFailureBound_negligible`, `hashing_mscs_comparisons_isBigO`, `mscs_total_andCost_le_paper_bound`, `mscs_total_andCost_le_unpadded_bound`, `hashing_mscs_perBin_gate_bound`, `hashing_mscs_perBin_gate_bound_unpadded` |

## Formalization Notes

- **Side condition in the Section 5.2 failure-bound step (`main.tex:827`, `arXiv:2309.07406`)**:
  In Equation (L826–L827), the paper steps from $2^{\log_2 e^{-\delta^2 b / 3} + \log_2(mn/b)}$ to $< 2^{-\delta^2 b / 3 + \log_2 n}$ without stating a relation between the party count $m$ and ideal bin load $b$ (or positivity of $\delta$). Without such a condition, the strict inequality fails whenever $m / b \ge (e / 2)^{\delta^2 b / 3}$; concrete counterexamples proved under standard Lean axioms are `Papers.arxiv_2309_07406.paper_eq_l827_counterexample` ($m = 4, n = 4, b = 1, \delta = 1$) and `Papers.arxiv_2309_07406.paper_eq_l827_counterexample_delta_zero` ($m = 3, n = 2, b = 1, \delta = 0$). We formalize the exact necessary and sufficient condition $m / b < (e / 2)^{\delta^2 b / 3}$ (`paper_eq_l827_iff`), the clean sufficient repair $m \le b$ and $0 < \delta$ (`paper_eq_l827_of_le`, satisfied in the paper's parameter regimes including Section 5.3 where $b = \log_2^2 n$ and $\delta = 1$), the resulting L834/L838/L840 bounds (`failure_prob_lt_two_pow_neg_gamma`), and an unconditional threshold `failure_prob_lt_two_pow_neg_gamma_unconditional` replacing $\log_2 n$ by $\log_2(mn/b)$ when $m > b$.
- **Bit-vector length notation in Section 3 (`main.tex:650`, `arXiv:2309.07406`)**:
  Line 650 writes "$2\sigma$" in prose for the characteristic bit-vector length of a $\sigma$-bit universe, whereas Figure 2 (`main.tex:626`), Section 1 (`main.tex:453`), and Section 3 (`main.tex:632`, `main.tex:652`) consistently specify length $2^\sigma$ with $m 2^\sigma$ XOR gates and $(m - 1) 2^\sigma$ AND gates. The formalization uses length $2^\sigma$ (`setBitVector`, `mbwaCircuit`).
- **Modeling conventions & power-of-two padding**:
  - Algorithm 1 (`KBS`) and the recursive Beneš shuffling network are natively defined for power-of-two array sizes ($N_{\mathrm{pad}} = 2^p$, $n_{\mathrm{pad}} = 2^q$). To handle arbitrary party counts $m \ge 2$ (including $m = 3, 5, 7, 9$) and arbitrary set sizes / bin capacities $n, B \ge 1$ without restricting $m$ or $n$ to powers of two, `isSortedUnion_kbs`, `mscsCircuit`, `eval_mscsCircuit`, `mscs_total_andCost_le_paper_bound`, and `hashing_mscs_perBin_gate_bound` pad Stage 1 inputs to $2^p \ge mn$ with `allOnesBitString σ` ($1^\sigma$) and Stage 3 inputs to $2^q \ge n$ with `zeroBitString σ` ($0^\sigma$) using zero non-free AND gates. Under tight ceiling-log padding ($p = \lceil \log_2(mn) \rceil$, $q = \lceil \log_2 n \rceil$), `mscs_total_andCost_le_unpadded_bound` and `hashing_mscs_perBin_gate_bound_unpadded` establish explicit upper bounds purely in terms of the unpadded parameters $m, n, B$ (since $N_{\mathrm{pad}} < 2mn$ and $n_{\mathrm{pad}} < 2n$), while the combined bounds take positive bit-length $\sigma \ge 1$ (since `dupSelectWindowFlagCircuit` uses $m - 1$ OR gates independently of $\sigma$).
  - Stage 2 (`Compare`) is formalized both with an explicit match indicator (`compareTagged`, exact for all input sets) and with a dummy sentinel `dummy` (`compareMasked`, exact whenever `dummy ∉ multiPartyIntersection hm sets`, matching `0^σ` masking when `0^σ` is reserved as dummy).
