# Longest Common Prefix Arrays for Succinct $k$-Spectra (`arXiv:2306.04850`)

Lean 4 (`v4.36.0`) formalization of Jarno N. Alanko, Elena Biagi, and Simon J. Puglisi,
*"Longest Common Prefix Arrays for Succinct $k$-Spectra"* (`arXiv:2306.04850`).

All mathematical definitions, structural properties, LCS construction algorithms (Sections 2–5),
correctness theorems, complexity bounds, and the Figure 1 DNA running example are formalized and
verified with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Two minor statement discrepancies in literal Algorithm 2 (`main.tex:388-392, 437`) are documented
under `## Formalization Notes` below, with compiling disproof theorems, concrete witnesses, and
repaired algorithms proved unconditionally correct and $O(n)$-time.

## Source & Attribution

- **Title**: *Longest Common Prefix Arrays for Succinct k-Spectra*
- **Author(s)**: Jarno N. Alanko, Elena Biagi, Simon J. Puglisi
- **Copyright**: Copyright © 2023 Jarno N. Alanko, Elena Biagi, Simon J. Puglisi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.04850 (`arXiv:2306.04850`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2306_04850` and are re-exported by
`Papers/arxiv_2306_04850.lean`.

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Defs.lean` | §2 (`main.tex:148-252`) | Definitions 1–7 ($k$-spectrum, $k$-prefix set, $k$-source set, extended $k$-spectrum, SBWT subset sequence, plain matrix SBWT, LCS array), colexicographic order, Footnote 1 LCS/LCP reversal equivalence |
| `SBWTProperties.lean` | §2, §5 (`main.tex:192-245, 381`) | SBWT predecessor bijection, $C$-array and subset rank formula, colexicographic intervals, `EnumerateRight`, `ExtendRight` |
| `BasicAlgo.lean` | §3 (`main.tex:290-336`) | Algorithm 1 (`basicLCSAlgo`), full spectrum recovery from `(M, C)` (`basicRecoverKmer`), correctness, and $O(nk)$ `Cslib.CostIsBigO` bound |
| `SuperAlphabet.lean` | §4 (`main.tex:337-374`) | Concatenated SBWT `(V, B)` round-trip encoding, multi-step super-alphabet transitions (`superTarget_append` doubling), two-phase super-alphabet LCS algorithm (`superAlphabetLCSAlgo`), correctness, Phase 1+2 $O(n(c\sigma + k/c))$ step bound (`superAlphabetLCSSteps_le`), and $c = 2$ (`SA-2`) specialization |
| `LIntervals.lean` | §5.1 (`main.tex:417-433`) | L-intervals (`IsLInterval`), uniqueness and existence, Lemma 1 (`lemma_L_interval_to_lcs`), and Lemma 2 (`lemma_L_interval_tree`) |
| `LinearAlgo.lean` | §5 (`main.tex:375-442`) | Literal Algorithm 2 + boundary/termination omission disproofs, repaired Algorithm 2 (`linearLCSAlgo`), Theorem 1 correctness, and $O(n)$ `Cslib.CostIsBigO` bound |
| `LinearEndpoints.lean` | §5.1 (`main.tex:443`) | Endpoint-only small-alphabet variant (`linearLCSEndpointsAlgo`) tracking only right endpoints `r` with full correctness and $O(n)$ `Cslib.CostIsBigO` bound |
| `Examples.lean` | Fig. 1 (`main.tex:197-236`) | Kernel-checked verification of the Figure 1 DNA running example (`n = 18`, `k = 4`), agreement of all four algorithms, non-degenerate Lemma 1–2 witnesses, and concrete counterexamples |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2306_04850.*`) |
| :--- | :--- |
| Footnote 1 (`main.tex:148`) | `lcsArray_eq_lcpArray_rev` |
| Definition 1: $k$-spectrum (`main.tex:171-178`) | `kSpectrum`, `kSpectrumMulti` |
| Definition 2: $k$-prefix set (`main.tex:175-178`) | `padPrefix`, `kPrefixSet`, `kPrefixSetMulti` |
| Definition 3: $k$-source set (`main.tex:180-183`) | `kSourceSet` |
| Definition 4: Extended $k$-spectrum (`main.tex:185-188`) | `extendedKSpectrum`, `sortedSpectrum`, `sbwtSize`, `sortedKmer` |
| Definition 5: SBWT (`main.tex:192-194`) | `sbwtSubset`, `sbwtSequence`, `existsUnique_sbwt_pred`, `sbwt_rank_target` |
| Definition 6: Plain Matrix SBWT (`main.tex:242-245`) | `plainMatrixSBWT` |
| Definition 7: LCS array (`main.tex:248-251`) | `lcsVal`, `lcsArray` |
| §3 Spectrum recovery (`main.tex:293-296`) | `basicRecoverKmer`, `basicRecoverKmer_eq_sortedKmer` |
| §3 Algorithm 1 (`main.tex:301-336`) | `basicLCSAlgo`, `basicLCSAlgo_correct`, `basicLCSSteps_le`, `basicLCSAlgo_costIsBigO` |
| §4 Concatenated SBWT `(V, B)` (`main.tex:341-348`) | `concatSBWT`, `decodeConcatSBWT`, `decodeConcatSBWT_concatSBWT`, `length_concatSBWT_sbwt` |
| §4 Super-alphabet doubling & construction (`main.tex:349-364`) | `superTarget`, `superTarget_append`, `superSubsets`, `super_rank_target`, `sum_superSubsets_card_le` |
| §4 Super-alphabet LCS algorithm (`main.tex:365-374`) | `superAlphabetLCSAlgo`, `superAlphabetLCSAlgo_correct`, `superAlphabetLCSSteps_le`, `superAlphabetLCSAlgo_two_correct` |
| §5 Colex intervals, `EnumerateRight`, `ExtendRight` (`main.tex:381`) | `IsColexInterval`, `enumerateRight`, `extendRight`, `mem_enumerateRight_iff`, `isColexInterval_extendRight` |
| §5.1 L-interval (`main.tex:417`) | `IsLInterval`, `isLInterval_unique`, `exists_isLInterval_of_lt` |
| Lemma 1 (`lemma:L_interval_to_lcs`, `main.tex:419-424`) | `lemma_L_interval_to_lcs`, `lemma_L_interval_to_lcs_withBot` |
| Lemma 2 (`lemma:L_interval_tree`, `main.tex:427-433`) | `lemma_L_interval_tree`, `lemma_L_interval_tree_withBot` |
| §5 Algorithm 2 & Theorem 1 (`main.tex:385-412, 436-442`) | `linearLCSAlgo`, `linearLCSAlgo_correct`, `linearLCSSteps_le`, `linearLCSAlgo_costIsBigO` (literal disproofs: `linearLCSLiteral_entry_one_none`, `linearLCSLiteral_not_O_n`) |
| §5.1 Endpoint-only variant (`main.tex:443`) | `linearLCSEndpointsAlgo`, `linearLCSEndpointsAlgo_correct`, `linearLCSEndpointsSteps_le`, `linearLCSEndpointsAlgo_costIsBigO` |
| Figure 1 running example (`main.tex:197-236`) | `fig1_sortedSpectrum`, `fig1_sbwtSize`, `fig1_lcsArray`, `fig1_all_algos_agree`, `fig1_lemma1_lemma2_witness` |

## Upstream Reuse

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` carriers and lemmas:

- `WithBot α` (`⊥` as the sentinel `$` strictly smaller than every alphabet symbol in `α`), `List`, `Finset`, and `Matrix` from `Mathlib`.
- `List.lcpLen` and its prefix/monotonicity API from `CslibFrontier.Foundations.Data.List.CommonPrefix`.
- `List.IsPrefix.of_prefix_of_le_of_le` and lexicographic list comparison lemmas from `CslibFrontier.Foundations.Data.List.Lex`.
- `Cslib.CostIsBigO` and `Cslib.CostIsBigO.of_le_add_mul` from `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`.

## Formalization Notes

During formalization of `arXiv:2306.04850`, two minor discrepancies were identified between the
literal pseudocode of Algorithm 2 (`main.tex:385-412`) and Theorem 1 (`main.tex:436-438`). Both
are repairable without changing the algorithm's design; we formalize disproofs of the literal
statements, concrete witnesses, and proofs of the sharp repairs:

1. **Missing initialization of `LCS[2]` in Algorithm 2 (`main.tex:388-391`, `arXiv:2306.04850`):**
   Literal Algorithm 2 initializes `LCS[1] ← 0` (0-indexed index `0`), `I ← ([1, n])`, and
   `I' ← ([1, 1])` (the interval of `$`), and only writes `LCS[r' + 1] ← i - 1` when extending an
   interval by `c ∈ EnumerateRight(ℓ, r)` with `c ∈ Σ`. Because every non-empty right extension
   lands in a `Σ`-character block (`rank_c(r) ≥ 1`), the resulting right endpoint satisfies
   `r' ≥ 2` in 1-indexing (`r' ≥ 1` in 0-indexing), so `r' + 1 ≥ 3` (0-indexed `≥ 2`). Hence
   1-indexed `LCS[2]` (0-indexed index `1`) is never assigned and remains `⊥` (`none`) on every
   input with `n ≥ 2`.
   - **Formal disproof:** `Papers.arxiv_2306_04850.linearLCSLiteral_entry_one_none` and
     `Papers.arxiv_2306_04850.linearLCSLiteral_ne_lcsArray`.
   - **Concrete witness (Figure 1 running example, `n = 18`, `k = 4`):**
     `Papers.arxiv_2306_04850.fig1_linearLCSLiteral_fails` (standing-hypothesis witness on the
     same input in `Papers.arxiv_2306_04850.fig1_sortedSpectrum`).
   - **Repair:** Initialize 1-indexed `LCS[2] ← 0` (0-indexed `LCS[1] ← some 0` whenever `1 < n`)
     alongside seeding `I' ← ([1, 1])`, matching Lemma 1 for the `$`-interval `[1, 1]_$`. Proved
     correct in `Papers.arxiv_2306_04850.linearLCSAlgo_correct` and
     `Papers.arxiv_2306_04850.linearLCSEndpointsAlgo_correct`.

2. **Outer loop `for i = 1..k` when $k > n$ (`main.tex:392`, Theorem 1 `main.tex:436-438`, `arXiv:2306.04850`):**
   When the $k$-source set $R_k(S_k)$ is empty, the extended $k$-spectrum can have size $n$
   strictly smaller than $k$. In particular, for any $k \ge 1$ and symbol $c_0 \in \Sigma$, the
   valid single-string input $\{c_0^k\}$ has non-empty $k$-spectrum $\{c_0^k\}$, empty $k$-source
   set, and constant SBWT size $n = 2$ (`Papers.arxiv_2306_04850.sbwtSize_singleton_replicate`),
   while the literal `for i = 1..k` outer loop performs $k$ outer rounds, which cannot be bounded
   by $O(n)$ uniformly in $(n, k)$.
   - **Formal disproof:** `Papers.arxiv_2306_04850.linearLCSLiteral_not_O_n`.
   - **Concrete witness (`k = 100`, `T = A^{100}`, `n = 2`):**
     `Papers.arxiv_2306_04850.replicate_counterexample_witness`.
   - **Repair:** Terminate the outer loop early as soon as the active queue `I` is empty (which
     preserves the exact output since subsequent rounds are no-ops). A potential-function argument
     then establishes the unconditional bound `≤ (σ + 2) * n + 3` elementary operations
     independent of $k$ (`Papers.arxiv_2306_04850.linearLCSSteps_le`,
     `Papers.arxiv_2306_04850.linearLCSAlgo_costIsBigO`, and
     `Papers.arxiv_2306_04850.linearLCSEndpointsSteps_le`,
     `Papers.arxiv_2306_04850.linearLCSEndpointsAlgo_costIsBigO`). Additionally,
     `Papers.arxiv_2306_04850.lt_card_extendedKSpectrum_of_source_nonempty` proves that whenever
     $R_k(S_k)$ is non-empty we automatically have $k < n$, so the unmodified $k$-round loop also
     runs in $O(n)$ time on all inputs with at least one $k$-source node.
