# Formalization of `arXiv:2310.12556v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"An Efficient Algorithm for Counting Cycles in QC and APM LDPC Codes"* (`arXiv:2310.12556v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

All items below concern compiled statements in `elsarticle-template-num.tex` (`arXiv:2310.12556v1`) that require sharp domain, summation, or conclusion adjustments to hold in general under all standing assumptions of the paper. Every discrepancy is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with an explicit counterexample theorem on genuine `TauCeti.tannerGraph` / `CycleChain` carriers in [`ExamplesAndErrata.lean`](Papers/arxiv_2310_12556/ExamplesAndErrata.lean) and a amended theorem in [`Allowability.lean`](Papers/arxiv_2310_12556/Allowability.lean) or [`CycleMultiplicity.lean`](Papers/arxiv_2310_12556/CycleMultiplicity.lean).

1. **APM allowability quantified over non-closing initial row offsets (`\label{lem-allow}`, `elsarticle-template-num.tex:375-380`)**
   - **Compiled statement**: Requires $\delta^{\rightarrow, q} \neq \delta^{\rightarrow, p}$ (when $i_p = i_q$) and $\delta^{\uparrow, q} \neq \delta^{\uparrow, p}$ (when $j_p = j_q$) for *every* initial row offset $0 \le r \le m - 1$ and all $0 \le p < q \le l - 1$.
   - **Note**: For a general APM-LDPC cycle chain with $p_0 \not\equiv 1 \pmod m$, an arbitrary offset $r \in \mathbb{Z}_m$ does not satisfy the closing condition $\delta^{\rightarrow, l} = r$ (i.e., $(p_0 - 1)r \equiv \Delta \pmod m$) assumed in the proof's closed path $\mathcal{P}_r$ ($v_1 = v_{2l+1}$). An allowable chain whose closing walks are all simple $2l$-cycles can nonetheless collide at intermediate steps for a non-closing $r$.
   - **Verified witness**: `Papers.arxiv_2310_12556.erratum_lem_allow_counterexample` exhibits a `(2, 3)` APM code with `m = 5`, `l = 4`, satisfying `IsAPMCycleChain` and `IsAllowableAPMChain` (its unique closing offset `r = 0` yields a simple `8`-cycle in `TauCeti.tannerGraph`), while the non-closing offset `r = 4` satisfies `L.rowIdx 0 = L.rowIdx 2` and `apmRowTrace S A L 4 0 = apmRowTrace S A L 4 2`.
   - **Sharp formalization**: `Papers.arxiv_2310_12556.isAllowableAPMChain_iff` restricts the distinctness check to closing initial row offsets `apmRowTrace S A L r l = r`.

2. **QC allowability partial-sum endpoints and upper index bound (`\label{lem-allow-qc}`, `elsarticle-template-num.tex:387-390`)**
   - **Compiled statement**: Defines $\Delta_{p,q}^{\rightarrow} = \sum_{k=p}^{q} (s_{i_{k+1},j_k} - s_{i_k,j_k}) \bmod m$ and $\Delta_{p,q}^{\uparrow} = \sum_{k=p}^{q} (s_{i_{k+1},j_{k+1}} - s_{i_{k+1},j_k}) \bmod m$ (inclusive upper limit `k = q`), and checks only $0 \le p < q < l - 1$.
   - **Discrepancies**:
     1. Including the $k = q$ term shifts the telescoping differences $\delta^{\rightarrow, q} - \delta^{\rightarrow, p}$ and $\delta^{\uparrow, p} - \delta^{\uparrow, q}$ by an extra edge difference; the exact half-open range is $p \le k \le q - 1$ (`Finset.Ico p q`).
     2. Restricting to $q < l - 1$ misses collisions between step $p$ and step $q = l - 1$.
   - **Verified witnesses**: `Papers.arxiv_2310_12556.erratum_lem_allow_qc_upper_bound_counterexample` gives a non-allowable `(3, 4)` QC chain (`m = 5`, `l = 4`) where all `Finset.Icc p q` sums are nonzero for `0 ≤ p < q ≤ l - 1`; `Papers.arxiv_2310_12556.erratum_lem_allow_qc_strict_bound_counterexample` gives a non-allowable `(3, 4)` QC chain (`m = 5`, `l = 4`) satisfying both `Finset.Ico` and `Finset.Icc` nonvanishing vacuously for `0 ≤ p < q < l - 1`, with collision at `(p, q) = (1, 3)`.
   - **Sharp formalization**: `Papers.arxiv_2310_12556.isAllowableQCChain_iff` uses `qcRowDiff` / `qcColDiff` summed over `Finset.Ico p q` and quantifies over `0 ≤ p < q ≤ l - 1`.

3. **Period equality vs. divisibility for `A(i, j)` (`\label{lem3}`, `elsarticle-template-num.tex:454-460`)**
   - **Compiled statement**: States that $n(L) \mid m$ and, when $I(L) \neq \emptyset$, for every $(i, j) \in I(L)$, the row-offset set $A(i, j)$ has minimal period $p_m(A(i, j)) = m / n(L)$.
   - **Note**: Under the Section 3 standing convention restricting to allowable cycle chains (`elsarticle-template-num.tex:403`), $n(L) \mid m$ holds (`chainRepetition_dvd_m_of_allowable`, and allowability is necessary as shown by `erratum_lem3_without_allowability_counterexample`). However, even for allowable QC cycle chains, a block `(i, j)` can be traversed multiple times within one minimal translational period `e`, giving `A(i, j)` a minimal period properly dividing `m / n(L)`.
   - **Verified witness**: `Papers.arxiv_2310_12556.erratum_lem3_period_equality_counterexample` constructs an allowable `(2, 3)` QC chain (`m = 4`, `l = 8`, `n(L) = 2`) with `(0, 0) ∈ repeatedBlockSet L`, where `blockRowSet S L 0 0 0 = Finset.univ` has `subsetPeriod = 1 ≠ 2 = 4 / chainRepetition L` (while `1 ∣ 2`).
   - **Sharp formalization**: `Papers.arxiv_2310_12556.subsetPeriod_blockRowSet_dvd_of_allowable` proves the sharp divisibility `subsetPeriod m (blockRowSet S L r i j) ∣ m / chainRepetition L`. The downstream multiplicity theorem (`card_cyclesOfChain_eq`) is unaffected because its proof uses the single-orbit sets $R^{(t)}(i, j)$ rather than `A(i, j)`.

## Source & Attribution

- **Title**: *An Efficient Algorithm for Counting Cycles in QC and APM LDPC Codes*
- **Author(s)**: Mohammad Gholami, Zahra Gholami
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2310.12556 (`arXiv:2310.12556v1`); arXiv cs.IT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 2–4 of `elsarticle-template-num.tex` (`arXiv:2310.12556v1`), proved unconditionally under standard Lean axioms:

- **Definitions & carriers (`Defs.lean`)**: Affine and circulant permutation matrices (`apmMatrix`, `cpmMatrix`, `cpmMatrix_eq_circulant` identifying CPMs with `Matrix.circulant`), `(v, k)` block designs and binary base matrices (`BlockDesign`, `baseMatrix`), lifted parity-check matrices and `TauCeti.LinearCode` presentations (`apmParityCheckMatrix`, `qcParityCheckMatrix`, `apmCode`, `qcCode`), Tanner graphs (`TauCeti.tannerGraph`), extended girth (`tannerGirth`), tailless backtrackless closed (TBC) walks (`IsTBCWalk`), and cycle chains with APM/QC modular closure (`CycleChain`, `IsAPMCycleChain`, `IsQCCycleChain`).
- **Cycle-chain correspondence & allowability (`Allowability.lean`)**: Recursive check-node and variable-node modular offset traces (`apmRowTrace`, `apmColTrace`, `qcRowTrace`, `qcColTrace`), explicit closed walks (`apmChainWalk`, `qcChainWalk`), correspondence from simple Tanner-graph `2l`-cycles to valid APM/QC cycle chains and walks (`exists_apmChainWalk_of_isCycle`, `exists_isAPMCycleChain_of_isCycle`, `exists_isQCCycleChain_of_isCycle`, `exists_qcChainWalk_of_isCycle`), and sharp allowability characterizations (`isAllowableAPMChain_iff`, `isAllowableQCChain_iff`, `qcChainWalk_isCycle_iff_isAllowableQCChain`).
- **Dihedral isomorphism, `k`-adic encoding, subset periods & repetition (`IsomorphismAndPeriod.lean`)**: Cyclic shifts and reversals (`IsomorphicChains`, `equivalence_isomorphicChains`), `k`-adic characterization (`kAdicForward`, `kAdicBackward`, `isomorphicChains_iff_kAdic`), block row-offset sets `A(i, j)` (`blockRowSet`), additive subset periods `p_m(A)` and coset partitions (`subsetPeriod`, `exists_cosetOrbit_partition_of_finset`, `card_cosetOrbit_dvd_gcd`, prime-modulus characterization), minimal translational chain period `e` and repetition count `n(L)` (`minChainPeriod`, `chainRepetition`, `repeatedBlockSet`), `gcd(s, m)` coset partitioning (`zmod_coset_partition_gcd`), and sharp period divisibility (`chainRepetition_dvd_m`, `subsetPeriod_blockRowSet_dvd`).
- **Cycle multiplicity & global cycle count (`CycleMultiplicity.lean`)**: Chain chirality (`no_rotate_reverse_eq_self`), correspondence between allowable QC chains and `SimpleCycle` orbits (`qcChainCycle`, `qcChainCycle_eq_iff_coset`, `qcChainCycle_eq_imp_isomorphic`), the multiplicity formula `card (cyclesOfChain S L hallow) = m / chainRepetition L`, prime-`m` corollaries (`card_cyclesOfChain_prime_eq_one_or_m`, `chainRepetition_eq_one_of_prime`), and the global decomposition `(tannerGraph (qcParityCheckMatrix m B S)).cycleCount (2 * l) = ∑ L ∈ 𝒜, m / chainRepetition L` over any complete transversal `𝒜`.
- **Incremental counting algorithm & complexity (`CountingAlgorithm.lean`)**: Prefix block designs `ℬ^{(e)}` (`prefixBlockDesign`), lexicographic step factorization (`exists_step_factorization_of_cycleChain`), worked prefix-design example (`prefixBlockDesign_section4_example`), deterministic enumeration and dihedral deduplication (`algChainClasses`, `countQCCyclesAlg`), exact correctness theorem `countQCCyclesAlg_eq_cycleCount`, per-step chain bound `card_prefixChainsStartingAt_le`, and Section 4 complexity bounds (`alg1_doubleSum_complexity_eq`, `alg1_doubleSum_complexity_le`, `alg1_frontier_comparisons_le`, `alg1_full_comparisons_le`).
- **Examples & formalization notes counterexamples (`ExamplesAndErrata.lean`)**: Standing-hypothesis non-vacuity witness (`exists_standing_hypotheses_allowable_witness`), Figure 1 unallowable 14-cycle chain (`fig1_isQCCycleChain_and_not_allowable`), 16-cycle and 8-cycle examples (`ex35_allowable_and_period`, `ex314_blockRowSet_and_subsetPeriod`, `ex311_chains`), the `(3, 4)` `m = 100` code's three exceptional 16-cycle chains and all 60 Table 1 12-cycle chains (`ex316_length16_chains`, `table1Chains_allowable`, `table1Chains_repetition`, `table1Chains_pairwise_nonisomorphic`, `ex316_six_thousand_cycles_le`), and genuine-carrier counterexamples for the compiled source discrepancies documented in `## Formalization Notes`.
- **Scope note on numerical benchmarks**: Empirical C# timing comparisons and IEEE 802.11n benchmark tables (`\label{ex4}`, `elsarticle-template-num.tex:623-644`, whose parity-check matrices are referenced externally rather than specified inline) are empirical performance measurements and are not formalized. Similarly, for the `(3, 4)` code (`\label{ex3}`, `m = 100`), all 60 Table 1 length-12 chains are verified allowable, repetition-free (`r = 100`), and pairwise non-isomorphic (establishing `6000 ≤ cycleCount 12`), without brute-forcing all `3^6 · 4^6` length-12 base chains in the kernel.

## Modules

| Module | Summary |
|:--- |:--- |
| [`Papers.arxiv_2310_12556`](Papers/arxiv_2310_12556/) | Top-level umbrella re-exporting all six formalization modules |
| [`Defs.lean`](Papers/arxiv_2310_12556/Defs.lean) | APM/CPM matrices, block designs, Tanner graphs, TBC walks, cycle chains |
| [`Allowability.lean`](Papers/arxiv_2310_12556/Allowability.lean) | Modular offset traces, cycle-walk extraction, APM/QC allowability criteria |
| [`IsomorphismAndPeriod.lean`](Papers/arxiv_2310_12556/IsomorphismAndPeriod.lean) | Dihedral chain equivalence, `k`-adic encodings, subset periods, coset partitions |
| [`CycleMultiplicity.lean`](Papers/arxiv_2310_12556/CycleMultiplicity.lean) | Chirality, `SimpleCycle` orbits, `m / n(L)` multiplicity, prime corollaries |
| [`CountingAlgorithm.lean`](Papers/arxiv_2310_12556/CountingAlgorithm.lean) | Prefix block designs, incremental counting algorithm, correctness, complexity |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2310_12556/ExamplesAndErrata.lean) | Worked examples, 60 Table 1 chains, non-vacuity and formalization notes counterexamples |
