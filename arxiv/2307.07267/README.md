# Random Wheeler Automata (`arXiv:2307.07267v1`)

Lean 4 (`v4.36.0`) formalization of *Random Wheeler Automata* by Ruben Becker, Davide Cenzato,
Sung-Hwan Kim, Bojana Kodric, Riccardo Maso, and Nicola Prezza (`arXiv:2307.07267v1`).

## Source & Attribution

- **Title**: *Random Wheeler Automata*
- **Author(s)**: Ruben Becker, Davide Cenzato, Sung-Hwan Kim, Bojana Kodric, Riccardo Maso, Nicola Prezza
- **Copyright**: Copyright © 2023 Ruben Becker, Davide Cenzato, Sung-Hwan Kim, Bojana Kodric, Riccardo Maso, and Nicola Prezza
- **Source**: https://arxiv.org/abs/2307.07267v1 (`arXiv:2307.07267v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper initiates the study of uniform random Wheeler deterministic finite automata (WDFAs) over
an effective alphabet `[\sigma]` with `n` states and `m` transitions (`\mathcal{D}_{n, m, \sigma}`):

1. **Combinatorial Bijection (Section 3 & Section 4.1)**: Establishes a bijection
   `wdfaEquivSignature : WDFA n m σ ≃ Signature n m σ` between WDFAs and pairs `(O, I)` consisting
   of an `n × σ` bit-matrix `O` of `L_{1,1}`-norm `m` with no all-zero columns and a length-`m`
   bit-vector `I` of `L_1`-norm `n - 1` having `1`-bits at every column-start rank of `O`.
2. **Exact & Asymptotic Counting (Section 5 & Appendix C)**: Derives the exact inclusion-exclusion
   formula for `|\mathcal{O}_{n, \sigma, m}|`, the exact cardinalities `|\mathcal{D}_{n, m, \sigma}|`
   and `|\hat{\mathcal{D}}_{n, m, \sigma}|` (non-effective alphabet), and tight base-2 logarithmic
   bounds on `|\mathcal{D}_{n, \sigma}| = \sum_m |\mathcal{D}_{n, m, \sigma}|`, matching
   `n σ + (n - σ) \log_2 σ` up to an explicit `\Theta(n)` additive term.
3. **Uniform Basic & Constant-Space Streaming Samplers (Section 3.1, Section 3.2, Section 4.1,
   Appendix A & Appendix B)**: Formalizes Algorithms 1–5 (`sample_D`, `sample_O`, `sample_I`,
   `build_D`, `sample_D_constant_space`), proves exact uniformity over `WDFA n m σ`, builds a
   concrete 3-word constant-space sequential shuffler (`SeqShufflerState`, `seqPop`), proves exact
   online-to-offline equivalence and `11`-word (`O(1)`) working space for Algorithm 5, bounds the
   rejection rate (`≤ 1/e`, expected iterations `≤ 1.6`, w.h.p. termination in `⌈c \ln m⌉` trials
   under `m ≥ σ \ln(e σ)`), and proves Main Theorem 1 for all `1 ≤ σ ≤ m / \ln m` (`≤ 2 m` expected
   loop steps, `≤ ⌈c \log_2 m⌉ m` worst-case steps with probability `≥ 1 - m^{-c}`).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2307_07267.Defs` | Bit-vector/matrix norms & ranks, partial `WDFA` (with `toCslibNA` bridge to `Cslib.Automata.NA`), `NonEffectiveWDFA`, `AllWDFA`, `OutMatrix`, `InVec`, `ValidInVec`, `Signature`, Figures 1–2 witness `runningExampleWDFA` |
| `Papers.arxiv_2307_07267.Bijection` | Encoding `encode` (`r(D)`), rank relation (`encode_delta_eq_bitRank`), `decode`, Algorithm 4 `buildD`, `buildD_eq_decode`, `encode_surjective`, `decode_encode`, `wdfaEquivSignature`, `nonempty_wdfa_iff` |
| `Papers.arxiv_2307_07267.Counting` | `card_validInVec`, `card_outMatrix_eq`, `card_wdfa_eq`, `card_nonEffectiveWDFA_eq`, `card_allWDFA_eq_sum`, `logb_card_allWDFA_ge`, `logb_card_allWDFA_le_explicit`, `logb_card_allWDFA_le` |
| `Papers.arxiv_2307_07267.Sampler` | `PMF (Option α)` rejection sampling (`rejectionDist`, `runTrials`), `shuffleVec`, `reshape`, Algorithm 2 `sampleOTrial`/`sampleO`, `mask`/`fill`, Algorithm 3 `sampleI`, Algorithm 1 `sampleD`, `sampleD_eq_uniform` |
| `Papers.arxiv_2307_07267.SeqShuffler` | Concrete 3-word sequential shuffler (`SeqShufflerState`, `seqGapPMF`, `seqPop`, `seqSampleFrom`), exact uniformity (`seqSampleFrom_apply_of_valid`, `seqSampleList_map_listToBitVec`), edge-stream `toEdgeList` |
| `Papers.arxiv_2307_07267.Streaming` | Algorithm 5 `StreamState` (`streamWorkingSpaceWords = 11`), `streamLoopOnline`, `streamTrial`, online-to-offline coupling (`streamTrial_eq_det`), `streamTrial_steps_le`, `sampleDConstSpace`, `sampleDConstSpace_eq_uniform` |
| `Papers.arxiv_2307_07267.Analysis` | Union bound on rejection rate, Lemma 6 (rejection rate: `expectedIterations_sampleOTrial_le`, `probTerminatesWithin_sampleOTrial_ge`), full regime `σ ≤ m / \ln m`, Main Theorem 1 (`main_theorem_random_wdfa`, `main_theorem_random_wdfa_large_m`) |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2307_07267`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| --- | --- | --- |
| Definition 1 (DFA) & Definition 2 (WDFA) | `IsWheelerTransition`, `WDFA`, `WDFA.toCslibNA` (`Defs.lean`) | Proved |
| Definition 3 (`\mathcal{D}_{n, m, \sigma}`) & feasibility | `WDFA`, `WDFA.le_edgeCount`, `WDFA.edgeCount_le`, `WDFA.sigma_le`, `nonempty_wdfa_iff` (`Defs.lean`, `Bijection.lean`) | Proved |
| Definition 4 (`\mathcal{O}_{n, \sigma, m}`, `\mathcal{I}_{m, n}`), Definition 5 (`\mathcal{I}_O`), Definition 6 (`\mathcal{R}_{n, m, \sigma}`) | `OutMatrix`, `InVec`, `ValidInVec`, `Signature`, `signatureEquivSigma` (`Defs.lean`) | Proved |
| Figures 1–2 (running example) | `runningExampleWDFA` (`Defs.lean`), `runningExample_encodeI`, `runningExample_roundtrip` (`Bijection.lean`) | Proved |
| Lemma 1 (`r(D) ∈ \mathcal{R}_{n,m,\sigma}`) | `encode` (`Bijection.lean`) | Proved |
| Algorithm 1 (`sample_D`) | `sampleD` (`Sampler.lean`) | Proved |
| Algorithm 2 (`sample_O`) | `sampleOTrial`, `sampleO`, `sampleO_eq_uniform` (`Sampler.lean`) | Proved |
| Algorithm 3 (`sample_I`) | `mask`, `wildcardIndexEquiv`, `fill`, `sampleI`, `sampleI_eq_uniform` (`Sampler.lean`) | Proved |
| Algorithm 4 (`build_D`) | `decode`, `buildD`, `buildD_eq_decode` (`Bijection.lean`) | Proved |
| Algorithm 5 (`sample_D_constant_space`) | `SeqShufflerState`, `seqPop` (`SeqShuffler.lean`), `StreamState`, `streamWorkingSpaceWords`, `streamTrial`, `sampleDConstSpace` (`Streaming.lean`) | Proved |
| Lemma 2 (`O`–`I` rank relation) | `encode_delta_eq_bitRank` (`Bijection.lean`) | Proved |
| Lemma 3 (`r` is surjective) | `encode_decode`, `encode_surjective` (`Bijection.lean`) | Proved |
| Lemma 4 (`f` is left-inverse of `r`) | `decode_encode`, `buildD_encode` (`Bijection.lean`) | Proved |
| Corollary 1 (`r` is bijective) | `encode_bijective`, `wdfaEquivSignature` (`Bijection.lean`) | Proved |
| Lemma 5 (uniformity of Algorithm 1) | `sampleD_eq_uniform` (`Sampler.lean`), `sampleDConstSpace_eq_uniform` (`Streaming.lean`) | Proved |
| Lemma 6 (rejection rate) | `trialRejectProb_sampleOTrial_le_inv_exp`, `expectedIterations_sampleOTrial_le`, `expectedIterations_streamTrial_le`, `probTerminatesWithin_sampleOTrial_ge`, `probTerminatesWithin_streamTrial_ge` (`Analysis.lean`) | Proved |
| Theorem 1 (main theorem) | `main_theorem_random_wdfa`, `main_theorem_random_wdfa_large_m` (`Analysis.lean`) | Proved |
| Lemma 7 (`|\mathcal{O}_{n, m, \sigma}|`) & `|\mathcal{I}_O|` | `card_outMatrix_eq`, `card_validInVec` (`Counting.lean`) | Proved |
| Theorem 3 (exact count of WDFAs) | `card_wdfa_eq` (`Counting.lean`) | Proved |
| Corollary 2 (non-effective alphabet count) | `NonEffectiveWDFA`, `card_nonEffectiveWDFA_eq` (`Defs.lean`, `Counting.lean`) | Proved |
| Theorem 4 (asymptotic bounds on `|\mathcal{D}_{n, \sigma}|`) | `AllWDFA`, `card_allWDFA_eq_sum`, `logb_card_allWDFA_ge`, `logb_card_allWDFA_le_explicit`, `logb_card_allWDFA_le` (`Defs.lean`, `Counting.lean`) | Proved |

## Modeling Conventions & Scope

- **Zero-indexed canonical carriers**: States `[n] = {1, …, n}` (source `1`) and effective alphabet
  `[\sigma] = {1, …, \sigma}` are represented via the order-isomorphic types `Fin n` (source `0`)
  and `Fin σ`. Under this isomorphism, all transition relations, Wheeler order axioms, ranks,
  bit-vectors, and exact cardinalities match the paper 1:1.
- **Partial DFA bridge to `Cslib`**: Wheeler DFAs have partial transition functions `δ : Fin n →
  Fin σ → Option (Fin n)` (`main.tex:264`). `WDFA.toCslibNA` embeds every `WDFA` into
  `Cslib.Automata.NA (Fin n) (Fin σ)`.
- **Upstream reuse**: Reuses `Cslib.Automata.NA`, `Cslib.Probability.PMF` (`uniformOfFintype`,
  `uniformOfFinset`), `CslibFrontier.Foundations.Data.Nat.Choose.Real`
  (`Cslib.mul_logb_div_le_logb_choose`, `Cslib.logb_choose_le_mul_logb_exp_mul_div`), and
  `Mathlib` (`Finset.inclusion_exclusion_card_inf_compl`, `PMF`, `Real.logb`, `Real.exp`).
- **Algorithmic cost model**: Following `main.tex:525–531, 627`, the constant-space sequential
  shuffler (`SeqShufflerState`, `seqPop`) models unit-cost `O(1)`-time, `O(1)`-word `pop()` and
  `empty()` operations (Shekelyan & Cormode, `hiddenShuffle`) via the exact hypergeometric gap
  distribution `seqGapPMF`. `StreamState` stores `11` integer words (`streamWorkingSpaceWords = 11`,
  independent of `n, m, σ`), and runtime is measured in exact `while`-loop iterations
  (`streamTrial_steps_le`, `exactExpectedSteps`).
- **Empirical section (out of scope)**: Section 6 (`main.tex:663–683`, Figure 3) reports
  C++ implementation benchmarks without mathematical theorems and is out of scope.
