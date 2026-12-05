# Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac (`arXiv:2309.14441`)

Lean 4 formalization of Florian Ingels, *"Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac"* (`arXiv:2309.14441`).

Every mathematical definition, algorithm, remark, lemma, proposition, and theorem in the compiled paper is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. In three places where the literal preprint statement requires a mild boundary or logarithmic sharpening (Lemma 1 at `#T = 1`, Lemma 2 at `c = 0`, and Proposition 3's divide-and-conquer product depth), we formalize both a compiling counterexample to the literal wording and the sharp repaired theorem, confirming that all downstream results—including Theorem 2's linear complexity of `PrimesAHU` under Assumption 1—remain valid.

## Source & Attribution

- **Title**: *Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac*
- **Author(s)**: Florian Ingels
- **Copyright**: Copyright © 2023 Florian Ingels (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14441 (`arXiv:2309.14441`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2309_14441.lean` | Public re-export entrypoint for the full package. |
| `Papers/arxiv_2309_14441/Defs.lean` | Definition 1 (`RootedTreeIsoDef`) bridged to `PaperLib.Combinatorics.SimpleGraph.RootedTreeAut` (`SimpleGraph.TreeRootedIso`), node/tree degree, depth, level slices `T^d`, subtree-class quotient `FinTreeClass`, tree width `W(T)`, `logPos`/`bitLen`, and Figure 1 benchmark trees. |
| `Papers/arxiv_2309_14441/IdealAHU.lean` | Algorithm 1 (`idealAHU`), Proposition 1 (`prop_idealAHU_linear`), Original AHU (`originalAHU`), Assumption 1 (`BoundedLogSize`), Theorem 1 (`thm_originalAHU_linear`), and Remark 1 (`remark_originalAHU_unbounded_nlogn`). |
| `Papers/arxiv_2309_14441/PrimesAndSieve.lean` | 1-indexed primes `nthPrimeOne`, elementary Chebyshev/Bertrand upper bounds (`p_n ≤ (2 / log 2) * n * log n`, `p_n ≤ 4 * n * logPos n`), Fundamental Theorem of Arithmetic on prime multisets, and Algorithm 3 (`nextPrime`, segmented Sieve of Eratosthenes). |
| `Papers/arxiv_2309_14441/PrimesAHU.lean` | Algorithm 2 (`primesAHU`) correctness, prime-index and sieve bounds (`≤ p_{W(T) + 1}`), 2-node off-by-one prime-index witness, and FKS perfect-hashing bridge via `CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table`. |
| `Papers/arxiv_2309_14441/TreeCounts.lean` | Ordered (plane) trees and Dyck/Euler-tour encoding (`a_n ≤ 4 ^ (n - 1)`, `b_m < 4 ^ m`), Table 1 values (`a_1, a_2, b_1, b_2, t_1, t_2`), and Lemma 1 (1-node disproof, `#T ≥ 2` sharp repair, and tightness construction for all `k ≥ 1`). |
| `Papers/arxiv_2309_14441/WidthBound.lean` | Lemma 2 (`c = 0` disproof and `c > 0` sharp repair), Proposition 4 (both unconditional elementary proof and Appendix A Otter asymptotic derivation), Proposition 2 (`W(T) (ln W(T) + ln ln W(T)) = O(#T)`), and `p_{W(T)} = O(#T)`. |
| `Papers/arxiv_2309_14441/Complexity.lean` | Divide-and-conquer product tree analysis (Master Theorem Case 2 disproof for Schönhage–Strassen vs. Case 3 for `M(x) = x ^ α`), Proposition 3 disproof and repair, Theorem 2 (`thm_primesAHU_linear`), and unconditional joint non-vacuity witnesses. |

## Claim-to-Formalization Correspondence

| Source item (`main.tex`) | Lean 4 declaration (`Papers.arxiv_2309_14441.*`) |
| --- | --- |
| Definition 1 (`main.tex:152-156`) | `RootedTreeIsoDef`, `rootedTreeIsoDefEquiv`, `IsRootedTreeIso`, `isRootedTreeIso_iff_def` |
| Figure 1 isomorphism (`main.tex:182-279`) | `fig1Left`, `fig1Right`, `fig1_isRootedTreeIso`, `nonvacuity_fig1_algorithms` |
| Algorithm 1 (`IdealAHU`, `main.tex:316-336`) | `idealAHU`, `idealAHU_eq_true_iff` |
| Proposition 1 (`main.tex:341-343`) | `idealAHUCost`, `prop_idealAHU_linear` |
| Original AHU (`main.tex:355-368`) | `originalAHU`, `originalAHU_eq_true_iff` |
| Assumption 1 (`main.tex:374-376`) | `BoundedLogSize` |
| Theorem 1 (`main.tex:380-382`) | `originalAHUWordCost`, `originalAHUBitCost`, `thm_originalAHU_linear` |
| Remark 1 (`main.tex:389-391`) | `remark_originalAHU_unbounded_nlogn` |
| FTA prime bijection (`main.tex:398, 408`) | `multiset_prod_eq_iff_of_prime`, `multiset_prod_eq_one_iff_of_prime` |
| Algorithm 2 (`PrimesAHU`, `main.tex:415-438`) | `primesAHU`, `primesAHU_eq_true_iff`, `primesAHURun_self_prime_bound` |
| Algorithm 3 (`NextPrime`, `main.tex:443-453`) | `SieveState`, `sieveStep`, `sieveStep_valid`, `nextPrime`, `nextPrime_spec`, `sieveCost` |
| Section 3.2(i) FKS hashing (`main.tex:472-474`) | `fks_lookup_level_products` (using `CslibFrontier.DataStructure.Dictionary.PerfectHashing.Table`) |
| Proposition 2 (`width_bound`, `main.tex:480-482`) | `prop_width_bound`, `prop_width_bound_log`, `nthPrimeOne_treeWidth_le_card` |
| Section 3.2(iii) product tree (`main.tex:537-539`) | `ssMulCost`, `dcProdCost`, `dcProdCost_ssMul_not_isBigO_ssMul`, `dcProdCost_ssMul_le`, `dcProdCost_rpow_le` |
| Proposition 3 (`prop:complexity_primes_draft`, `main.tex:543-546`) | `prop_complexity_primes_draft_counterexample`, `prop_complexity_primes_repaired`, `prop_complexity_primes_of_linear_dc` |
| Theorem 2 (`main.tex:561-563`) | `primesAHUOneTreeCost`, `primesAHUPairCost`, `thm_primesAHU_linear` |
| Table 1 & `a_n, b_n, t_k` (`main.tex:719-736`) | `unlabeledTreeCount`, `cumulTreeCount`, `minNodesForWidth`, `unlabeledTreeCount_one`, `unlabeledTreeCount_two`, `cumulTreeCount_one`, `cumulTreeCount_two`, `minNodesForWidth_one`, `minNodesForWidth_two` |
| Lemma 1 (`lemma:bound`, `main.tex:741-743`) | `lemma_bound_counterexample_singleNode`, `lemma_bound_of_two_le_card`, `lemma_bound_add_one`, `exists_tree_width_eq_and_card_eq_minNodes` |
| Proposition 4 (`prop:k`, `main.tex:746-748`) | `prop_k_explicit`, `prop_k_isBigO`, `otter_implies_prop_k_limit` |
| Lemma 2 (`lemma:technical`, `main.tex:754-756`) | `lemma_technical_counterexample_c_zero`, `lemma_technical_repaired` |

## Formalization Notes

During formalization of `arXiv:2309.14441`, we identified and resolved three boundary or asymptotic nuances in the preprint statements, along with one minor indexing nuance in Algorithm 2. Every disproof and sharp repair below is machine-checked unconditionally under standard Lean axioms.

1. **Lemma 1 (`lemma:bound`, `main.tex:741-743`, `arXiv:2309.14441`) — Single-Node Boundary Case.**
   - *Observation:* Lemma 1 states `#T ≥ t_{W(T)}` for any tree `T`, where `t_1 = 2` (by `main.tex:721` and Table 1, `main.tex:732`). On the single-node tree (`singleNodeTree`), `#T = 1` and `W(T) = 1`, so `#T = 1 < 2 = t_1`.
   - *Formalized counterexample:* `Papers.arxiv_2309_14441.lemma_bound_counterexample_singleNode`.
   - *Sharp repair & tightness:* Under the minimal hypothesis `2 ≤ #T`, `#T ≥ t_{W(T)}` holds unconditionally (`Papers.arxiv_2309_14441.lemma_bound_of_two_le_card`), while `#T + 1 ≥ t_{W(T)}` holds for all finite rooted trees (`Papers.arxiv_2309_14441.lemma_bound_add_one`). Tightness (`W(T) = k` and `#T = t_k`) is achieved for every `k ≥ 1` (`Papers.arxiv_2309_14441.exists_tree_width_eq_and_card_eq_minNodes`).

2. **Lemma 2 (`lemma:technical`, `main.tex:754-756`, `arXiv:2309.14441`) — Non-Zero Leading Coefficient `c > 0`.**
   - *Observation:* Lemma 2 allows `c ≥ 0`, including `c = 0`, whereas the proof cancels `c` on `main.tex:759` (and uses a reversed inequality on `main.tex:761` together with a shifted summation index `j = 1 .. n` instead of `0 .. n - 1`). At `c = 0`, the sequence `u_1 = 1` and `u_n = 0` (`n ≥ 2`) satisfies `u_n ~ 0`, yet `∑_{k=1}^n u_k = 1` is not asymptotically equivalent to `0`.
   - *Formalized counterexample:* `Papers.arxiv_2309_14441.lemma_technical_counterexample_c_zero`.
   - *Sharp repair:* Requiring `c > 0` (and allowing any `α : ℝ`, `d > 1`), `Papers.arxiv_2309_14441.lemma_technical_repaired` proves `∑_{k=1}^n u_k ~ c * (d / (d - 1)) * d^n * n^{-α}` via a three-zone split of the tail `∑_{j=0}^{n-1} d^{-j} (1 - j/n)^{-α}`. Both our elementary proof of Proposition 4 (`Papers.arxiv_2309_14441.prop_k_explicit`, `Papers.arxiv_2309_14441.prop_k_isBigO`) and the paper's Appendix A Otter-asymptotic derivation (`Papers.arxiv_2309_14441.otter_implies_prop_k_limit`) follow cleanly.

3. **Section 3.2(iii) (`main.tex:539`) & Proposition 3 (`prop:complexity_primes_draft`, `main.tex:543-546`, `arXiv:2309.14441`) — Master Theorem Case 2 vs. Case 3 for Divide-and-Conquer Products.**
   - *Observation:* Line `main.tex:539` states that multiplying `m` `b`-bit integers via a balanced binary product tree takes `O(M(m b))` by the Master Theorem when `M(x) = x log x log log x` (Schönhage–Strassen). However, the recurrence `T(m) = 2 T(m / 2) + M(m b / 2)` has branching factor `a = b = 2` (`m^{log_2 2} = m`), placing `M(m b / 2) = Θ(m · polylog(m))` in Master Theorem Case 2 rather than Case 3 and incurring an extra logarithmic depth factor `Θ(log m)`. On star trees `starRootedGraph (2 ^ k)` (`#T = 2^k + 1`, `deg(T) = 2^k`, `W(T) = 1`), the root's product tree costs `Θ(k · M(2^k))`, exceeding the literal bound of Proposition 3 by `Θ(k) → ∞`.
   - *Formalized counterexamples:* `Papers.arxiv_2309_14441.dcProdCost_ssMul_not_isBigO_ssMul` (for `main.tex:539`) and `Papers.arxiv_2309_14441.prop_complexity_primes_draft_counterexample` (for Proposition 3). For contrast, `Papers.arxiv_2309_14441.dcProdCost_rpow_le` shows that Master Theorem Case 3 (`O(M(m b))`) does hold for strictly superlinear polynomial multiplication costs `M(x) = x ^ α` (`α > 1`, such as Karatsuba or schoolbook).
   - *Sharp repair & downstream invariance:* Multiplying the leading term of Proposition 3 by `logPos (max 1 (deg T))` yields the sharp universal bound `Papers.arxiv_2309_14441.prop_complexity_primes_repaired` (and `Papers.arxiv_2309_14441.prop_complexity_primes_of_linear_dc` recovers the literal bound conditionally given an `O(M(m b))` product primitive). Crucially, **Theorem 2 (`main.tex:561-563`) remains completely true**: under Assumption 1 (`log #T ≤ W`), `deg(T) < #T` implies `log deg(T) ≤ W`, so the extra factor absorbs into the word-size constant (`Papers.arxiv_2309_14441.thm_primesAHU_linear` proves `primesAHUPairCost ≤ 180000 * W ^ 3 * logPos W * n`).

4. **Additional implementation observations (no claim falsified):**
   - *Algorithm 2 prime pre-reservation (`main.tex:425, 478`):* Because line 6 of Algorithm 2 initializes `f : 1 ↦ 2` for leaves at every level, a level with no leaves and `W(T)` distinct non-leaf subtrees assigns primes up to `p_{W(T) + 1}` rather than `p_{W(T)}` (witnessed by `Papers.arxiv_2309_14441.primesAHU_twoNode_assigns_three` on the 2-node tree, where `W(T) = 1`, `p_1 = 2`, and the root receives `3 = p_2`). Since `p_{w+1} ≤ 2 p_w` by Bertrand's postulate, all asymptotic bounds (`p_{W(T)+1} ≤ 128 * #T`) are unaffected.
   - *Section 4 empirical benchmarks (`main.tex:565-692`):* Section 4 reports Python timing experiments on random trees (no mathematical theorems or proofs to formalize); the analytical tightness construction behind Figure 4 (`main.tex:645-649`) is formally proved in `Papers.arxiv_2309_14441.exists_tree_width_eq_and_card_eq_minNodes`.
