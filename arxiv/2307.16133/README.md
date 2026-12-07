# Formalization of `arXiv:2307.16133v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qingwen Wang, Ying Jiang, Shiguang Feng, and Lvzhou Li,
*"Universal approach to deterministic spatial search via alternating quantum walks"*
(`arXiv:2307.16133v4`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` and zero custom axioms.

## Source & Attribution

- **Title**: *Universal approach to deterministic spatial search via alternating quantum walks*
- **Author(s)**: Qingwen Wang, Ying Jiang, Shiguang Feng, Lvzhou Li
- **Copyright**: Copyright © 2023 Qingwen Wang, Ying Jiang, Shiguang Feng, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.16133 (`arXiv:2307.16133v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All declarations live inside `namespace Papers.arxiv_2307_16133` and reuse canonical upstream
carriers directly:

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.lapMatrix`, `SimpleGraph.adjMatrix`,
  `SimpleGraph.boxProd` (`G □ H`), `completeBipartiteGraph`, `Matrix.IsHermitian.eigenvectorBasis`,
  `EuclideanSpace`, `NormedSpace.exp`.
- **`CslibFrontier.Foundations.Quantum.Measurement`**: `Cslib.Quantum.ket`, `measureProb`,
  `norm_ket`.
- **`PaperLib.Combinatorics.SpectralGraph.HeatKernel`**: `SimpleGraph.lapEuclideanEigenspace`,
  `lapSpectralProj`, `lapSpectrumFinset`, `Connected.lapEuclideanEigenspace_zero`,
  `finrank_lapEuclideanEigenspace_eq_count_roots`, `IsRegularOfDegree.lapEuclideanEigenspace_eq`.
- **`PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph`**: `SimpleGraph.IsVertexTransitive`.
- **`PaperLib.Combinatorics.{SimpleGraph,SpectralGraph}`**: `SimpleGraph.johnsonGraph`,
  `SimpleGraph.connected_johnsonGraph`, `SimpleGraph.exists_perm_johnsonGraphIso_apply`,
  `SimpleGraph.isRegularOfDegree_johnsonGraph`, `SimpleGraph.johnsonEigenvalue`,
  `SimpleGraph.johnsonMultiplicity`, `SimpleGraph.finrank_adjEuclideanEigenspace_johnsonGraph_eq`.

## Module Overview & Theorem Map

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2307_16133.*`) | Module |
| :--- | :--- | :--- |
| Lemma 1 (lines 100–105) | `lemma1_iff_ne_inv_sqrt_two`, `lemma1_of_le_half`, `lemma1_of_ge_sqrt_three_div_two`, `lemma1_of_eq_one`, `lemma1_impossible_of_inner_eq_inv_sqrt_two`, `lemma1_no_uniform_O_bound`, `long_one_step_inv_sqrt_two` | `DeterministicSearch.lean` |
| Lemma 2 (lines 116–124) | `lemma2_i_simple_zero_eigenvalue`, `lemma2_ii_real_eigenbasis`, `ket_eq_sum_real_eigenbasis` | `SpectralPartition.lean` |
| Definition 1 (lines 138–166), Eq. (2) (line 227) | `lambdaIdx`, `lambdaBarIdx`, `spectralDepth`, `wVec`, `wBarVec`, `spectralDepth_lt_card_image`, `toEuclideanLin_walkOp_wVec_reflect`, `IsVertexTransitive.subsetWeight_eq_card_div`, `vertexTransitive_inner_wVec_succ`, `connected_wVec_spectralDepth_eq_uniformState` | `SpectralPartition.lean` |
| Example 1 / Fig. 1 (lines 169–219) | `example1Lam`, `example1_partition_and_depth`, `example1_leaf_states` | `SpectralPartition.lean` |
| Lemma 3 (lines 293–301) & Eq. (10) flattening | `altWalkProd_flattenBlock`, `exists_flattenIterated`, `lemma3_of_ne_half`, `lemma3_last_level_bypass` | `SearchFramework.lean` |
| Theorem 1 (lines 240–355) & Remark 1 (lines 356–360) | `theorem1_of_split_ne_half`, `theorem1_of_separated_splits`, `theorem1_search_of_separated_splits`, `theorem1_literal_bound_of_small_splits`, `remark1_rational_eigenvalues`, `completeGraph_two_deterministic_search`, `completeGraph_five_nonvacuity_witness`, `completeGraph_twentyfive_literal_bound_witness` | `SearchFramework.lean` |
| Theorem 2 — Johnson graphs `J(n, k)` (lines 365–375) | `KSubset`, `johnsonGraph`, `connected_johnsonGraph`, `isVertexTransitive_johnsonGraph`, `lapMatrix_johnsonGraph_eigenvalues`, `theorem2_johnsonGraph` | `JohnsonGraph.lean` |
| Cartesian-product & 2D reachability infrastructure (for lines 376–378) | `twoDim_reach_of_unitary_bounded`, `kronVecC`, `completeGraph_walkOp_eq_self_of_exp_eq_one`, `boxProd_completeGraph_stage2`, `vt_eigenbasis_frame`, `evalFrameStep`, `evalFrameProd`, `vt_altWalkProd_frame`, `vt_search_of_single_vertex`, `vt_search_of_e0_prep` | `TwoDimReachability.lean`, `KroneckerReduction.lean`, `EigenbasisFrame.lean` |
| Rook graphs `K_m □ K_n` (lines 376–377) | `rookGraph`, `lapMatrix_boxProd_eigenvalues`, `lapMatrix_rookGraph_eigenvalues`, `rookGraph_deterministic_search`, `rookGraph_two_four_split_half`, `rookGraph_deterministic_search_all` | `ProductGraphs.lean` |
| Complete-square graphs `K_n □ Q_2` (lines 376, 378) | `squareGraph`, `completeSquareGraph`, `lapMatrix_completeSquareGraph_eigenvalues`, `completeSquareGraph_hits_half_split`, `completeSquareGraph_even_no_nonhalf_reflection`, `squareGraph_eq16_fixed_time_counterexample`, `squareGraph_deterministic_search`, `completeSquareGraph_odd_deterministic_search` | `CompleteSquareGraphs.lean` |
| Complete-square graphs `n = 2, 4` (line 378) | `completeSquareGraph_two_search`, `completeSquareGraph_four_search` | `CompleteSquareFour.lean` |
| Complete-square graphs `n ≥ 6` even & unified `n ≥ 1` (line 378) | `completeSquareGraph_six_search`, `completeSquareGraph_div8_search`, `completeSquareGraph_even_ge10_search`, `completeSquareGraph_deterministic_search` | `CompleteSquareEven.lean` |
| Theorem 3 — Complete bipartite graphs `K(N₁, N₂)` (lines 384–441) | `bipartite_adj_action_left_right`, `bipartite_walkOp_pi_div_sqrt_eq_phaseOp`, `eq31_fixed_time_counterexample_two`, `bipartite_search_two_left`, `theorem3_completeBipartite` | `CompleteBipartite.lean` |

## Formalization Notes

During formalization of `arXiv:2307.16133v4`, several boundary obstructions in the source preprint's
fixed-$\pi$-reflection formulation surfaced and were analyzed with compiling witnesses and sharp
repairs under standard Lean axioms.

1. **Lemma 1 (`main.tex:100-105`, `arXiv:2307.16133v4`) — Singularity at $|\langle m|s\rangle| = 1/\sqrt{2}$ and non-uniformity of the $O(1/|\langle m|s\rangle|)$ query bound:**
   - The source states Lemma 1 for arbitrary nonzero overlap $x = |\langle m|s\rangle| \in (0, 1]$
     using the fixed-$\pi$ operator $U_1(\pi) = I - 2|s\rangle\langle s|$ paired with tunable phases
     $U_2(\beta_k) = I - (1 - e^{-i\beta_k})|m\rangle\langle m|$, claiming $p = O(1/x)$.
   - When $x = 1/\sqrt{2}$, $U_1(\pi)$ swaps $|s\rangle$ and $|s_\perp\rangle$ in
     $\mathrm{span}\{|s\rangle, |m\rangle\}$ up to phase and every $U_2(\beta)$ preserves the
     equal-magnitude locus $|a| = |b|$ in the $\{|m\rangle, |m_\perp\rangle\}$ basis, making exact
     state transfer impossible for every $p \in \mathbb{N}$ and all real $\gamma, \beta_1,\dots,\beta_p$.
     This is proved in `lemma1_impossible_of_inner_eq_inv_sqrt_two` (with concrete $\mathbb{C}^2$
     witness `lemma1_counterexample_fin_two`).
   - Moreover, as $x \to 1/\sqrt{2}$, any valid schedule must satisfy $p \ge \Omega(1/|2x^2 - 1|)$
     (`lemma1_lower_bound_near_inv_sqrt_two`), so no uniform constant $C$ can bound
     $p \le C / |\langle m|s\rangle|$ across all $x \ne 1/\sqrt{2}$ (`lemma1_no_uniform_O_bound`).
   - **Sharp repair:** Exact preparation holds **if and only if** $|\langle m|s\rangle| \ne 1/\sqrt{2}$
     (`lemma1_iff_ne_inv_sqrt_two`), with explicit quantitative bounds: `lemma1_of_eq_one`
     constructs a `Fin 1` ($p = 1$, $\beta = 0$) witness at $x = 1$ (though $p = 0$ also suffices
     mathematically at $x = 1$), $p \le 1/x$ and $2p + 1 \le 5/(2x)$ for $x \le 1/2$ (and
     $2p + 1 \le 2/x$ for $x \le 1/5$, `lemma1_of_le_half`), and $p = 2$ for
     $x \in [\sqrt{3}/2, 1)$ (`lemma1_of_ge_sqrt_three_div_two`). Allowing a quarter-turn reflection
     ($-\pi/2$ instead of $\pi$) resolves $x = 1/\sqrt{2}$ in a single step
     (`long_one_step_inv_sqrt_two`).

2. **Lemma 3 & Theorem 1 (`main.tex:240-355`, `arXiv:2307.16133v4`) — Spectral splits of ratio $1/2$ and telescoping query-bound constant:**
   - Because Lemma 3 invokes Lemma 1 at level $k$ with overlap
     $|\langle w_{k+1}|w_k\rangle| = \sqrt{|\Lambda_{k+1}| / |\Lambda_k|}$ and fixed walk time
     $t_k = \pi / \gcd(\Lambda_k)$, any level with $2|\Lambda_{k+1}| = |\Lambda_k|$ hits the
     $1/\sqrt{2}$ singularity. Concrete graphs exhibiting this include $K_2$ (final level),
     $Q_2 = C_4$ (`squareGraph_eq16_fixed_time_counterexample`, showing Eq. (7) fails for all
     $p, \gamma, \theta$), $K_2 \mathbin{\square} K_4$ (`rookGraph_two_four_split_half`), and
     every complete-square graph $K_n \mathbin{\square} Q_2$ (`completeSquareGraph_hits_half_split`).
   - **Sharp repairs:**
     - `lemma3_of_ne_half` proves Lemma 3 whenever $2|\Lambda_{k+1}| \ne |\Lambda_k|$, and
       `lemma3_last_level_bypass` unconditionally repairs a $1/2$ split at the final level
       $k = d_L - 1$ using $t_{\mathrm{last}} = \pi / (2\lambda_*)$ and $\theta'' = -\pi/2$ (solving
       $K_2$ directly in `completeGraph_two_deterministic_search`).
     - `theorem1_of_split_ne_half` establishes Theorem 1 whenever every non-final split satisfies
       $2|\Lambda_{k+1}| \ne |\Lambda_k|$.
     - `theorem1_of_separated_splits` and `theorem1_search_of_separated_splits` establish the
       explicit uniform bound $p \le \frac{5^{d_L}}{2}\sqrt{N}$ whenever every non-final split lies
       outside $(1/4, 3/4)$ (witnessed on $K_5$ by `completeGraph_five_nonvacuity_witness`).
     - `theorem1_literal_bound_of_small_splits` recovers the paper's exact constant-1 telescoping
       bound $p \le 2^{d_L - 1}\sqrt{N}$ (from the unnumbered query-count derivation at the end of
       the proof of Theorem 1) when $25|\Lambda_{k+1}| \le |\Lambda_k|$ at every level (witnessed on
       $K_{25}$ by `completeGraph_twentyfive_literal_bound_witness`).

3. **Applications (`main.tex:365-378`, `arXiv:2307.16133v4`) — Johnson, Rook, and Complete-Square Graphs:**
   - **Johnson graphs (`theorem2_johnsonGraph`):** Proved unconditionally for every fixed $k \ge 1$
     and all $n \ge 6k$ via `PaperLib`'s `JohnsonSpectrum` / `HeatKernel` characterization of the
     Laplacian spectrum $\mu_\ell = \ell(n + 1 - \ell)$ and telescoping split separation, yielding
     $p \le \frac{5^k}{2}\sqrt{\binom{n}{k}}$.
   - **Rook graphs (`rookGraph_deterministic_search`, `rookGraph_deterministic_search_all`):**
     For $m, n \ge 8$, a 3-case 2-adic valuation analysis gives $d_L = 2$ and separated splits,
     yielding the explicit bound $p \le \frac{25}{2}\sqrt{mn}$ (`rookGraph_deterministic_search`).
     Small pairs such as $K_2 \mathbin{\square} K_4$ hit a non-final $1/2$ split
     (`rookGraph_two_four_split_half`). Combining `rookGraph_deterministic_search` with direct
     unitary preparations and Stage-2 Kronecker reductions across all remaining small pairs
     $m < 8$ or $n < 8$, `rookGraph_deterministic_search_all` establishes universal $O(\sqrt{mn})$
     deterministic spatial search **unconditionally for all** $m \ge 1, n \ge 1$.
   - **Complete-square graphs (`CompleteSquareGraphs.lean`, `CompleteSquareFour.lean`, `CompleteSquareEven.lean`):**
     The source (`main.tex:378`) suggests applying Theorem 1 directly to $K_n \mathbin{\square} Q_2$.
     However, `completeSquareGraph_hits_half_split` proves that for **every** $n \ge 1$, the
     Definition 1 partition tree of $K_n \mathbin{\square} Q_2$ hits a non-final $1/2$ split;
     moreover, for every even $n \ge 2$, `completeSquareGraph_even_no_nonhalf_reflection` proves
     that no single walk time $t \in \mathbb{R}$ produces a nontrivial 2-eigenvalue reflection
     avoiding a $1/2$ split. We resolve $Q_2 = C_4$ in `p = 7` steps
     (`squareGraph_deterministic_search`), all odd $n \ge 1$ (`completeSquareGraph_odd_deterministic_search`),
     $n = 2, 4$ (`completeSquareGraph_two_search`, `completeSquareGraph_four_search`),
     $8 \mid n$ (`completeSquareGraph_div8_search`), $n = 6$ (`completeSquareGraph_six_search`),
     and all even $n \ge 10$ (`completeSquareGraph_even_ge10_search`), yielding the unified
     **unconditional** $O(\sqrt{4n})$ deterministic search theorem
     `completeSquareGraph_deterministic_search` for **all** $n \ge 1$.

4. **Theorem 3 (`main.tex:384-441`, `arXiv:2307.16133v4`) — Complete Bipartite Graphs at $N_1 = 2$ (or $N_2 = 2$):**
   - In the proof of Theorem 3, the unnumbered fixed-time search equation (`main.tex:434`) uses the
     walk time $t = \pi / \sqrt{N_1 N_2}$ and invokes Lemma 1 with overlap $1/\sqrt{N_1}$. At
     $N_1 = 2$ (and symmetrically $N_2 = 2$), this hits the $1/\sqrt{2}$ obstruction of Lemma 1, so
     that fixed-time equation has no solution for any $N_2 \ge 1$ and any $p, \gamma, \theta$
     (`eq31_fixed_time_counterexample_two`).
   - **Unconditional repair:** Using the 2-step (1-nontrivial-oracle-call) alternating schedule
     $W(\pi/(2\omega)) S(\pi) W(\pi/(4\omega)) |s_1\rangle = -|m\rangle$
     (`bipartite_search_two_left`, $\omega = \sqrt{2 N_2}$), `theorem3_completeBipartite` proves
     Theorem 3 **unconditionally for all $N_1 \ge 1, N_2 \ge 1$** with total query count
     $p_1 + p_2 \le C\sqrt{N_1 + N_2}$ and exact measurement probability $1$.
