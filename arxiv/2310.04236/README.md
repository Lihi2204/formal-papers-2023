# Optimization with Pattern-Avoiding Input (`arXiv:2310.04236v4`)

Lean 4 formalization of Benjamin Aram Berendsohn, László Kozma, and Michal Opler, *Optimization with pattern-avoiding input*, `arXiv:2310.04236v4`.

## Source & Attribution

- **Title**: *Optimization with pattern-avoiding input*
- **Author(s)**: Benjamin Aram Berendsohn, László Kozma, Michal Opler
- **Copyright**: Copyright © 2023 Benjamin Aram Berendsohn, László Kozma, Michal Opler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.04236 (`arXiv:2310.04236v4`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 1–7 of `arXiv:2310.04236v4` — including the Marcus–Tardos theorem and non-square Füredi–Hajnal limit lemma, twin-width and distance-balanced merge sequences, arborally satisfied supersets, BST geometric equivalence, sparse and small Manhattan networks, $k$-server on the line upper and lower bounds, and Euclidean TSP / Steiner tree upper and lower bounds — are formally proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the single-exponential Füredi–Hajnal bound $c_\pi \le 2^{\mathcal{O}(k)}$ from the unrefereed preprint Fox (2013, `arXiv:1310.8378`) passed as an explicit `Prop` hypothesis alongside unconditional Marcus–Tardos bounds.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Equiv.Perm.FurediHajnalExponentialBoundHypothesis` (`PaperLib.Combinatorics.Grid.FoxFurediHajnal`) — Jacob Fox, *Stanley-Wilf limits are typically exponential*, `arXiv:1310.8378` (2013, unrefereed preprint), passed as an explicit `Prop` binder in `Papers.arxiv_2310_04236.bstOpt_le_of_avoidsPattern_exp` and `Papers.arxiv_2310_04236.exists_distanceBalanced_of_twinWidth_of_fox` (alongside unconditional Marcus–Tardos bounds under standard Lean axioms alone).

## Module Map

### Shared Mathematical Prerequisites (`PaperLib/`)

- `PaperLib.Combinatorics.Grid.MarcusTardos` — Marcus–Tardos theorem (`exPattern_le_marcus_tardos`), Füredi–Hajnal limit (`furediHajnalLimit`), and the non-square pattern-avoidance bound (`containsPermPattern_of_furediHajnalLimit_lt`, Lemma 2.1).
- `PaperLib.Combinatorics.Grid.FoxFurediHajnal` — Unconditional $2^{\mathcal{O}(k \log k)}$ Füredi–Hajnal upper bound (`furediHajnalLimit_le_two_pow_mul_log`), canonical `Prop` hypothesis `FurediHajnalExponentialBoundHypothesis`, and base-case verifications (`k = 1, 2`).

### Paper Modules (`Papers.arxiv_2310_04236`)

- `Papers/arxiv_2310_04236.lean` — Top-level umbrella exporting all 31 paper submodules.
- **Preliminaries & Twin-Width (Section 2)**:
  - `Basic` — Planar point sets (`EuclideanSpace ℝ (Fin 2)`), axis-parallel bounding boxes (`AxisRect`), pattern avoidance, merge sequences, twin-width (`pointSetTwinWidth`, `permTwinWidth`), and `k`-increasing / `t`-separable classes.
  - `TwinWidth` — Symmetries and monotonicity of twin-width (Observation 2.2: `permTwinWidth_le_of_contains`, `permTwinWidth_rev`, `permTwinWidth_compl`, `permTwinWidth_symm`).
  - `TwinWidthInflation` — Twin-width of inflations, direct/skew sums, separable (`tww = 1`) characterization, and `k`-separable upper bound (Observation 2.2: `permTwinWidth_inflation`, `permTwinWidth_directSum`, `permTwinWidth_skewSum`, `isSeparablePerm_iff_permTwinWidth_eq_one`, `permTwinWidth_le_of_isKSeparablePerm`).
  - `CanonicalGrid` — Canonical `k × ℓ` grid permutations and lower bound on their twin-width (`min_le_permTwinWidth_canonicalGridPerm`; equality `permTwinWidth_canonicalGridPerm_eq` completed in `KServer231Bound`, Lemma 2.3).
  - `Perturbation` — General-position perturbation preserving pattern avoidance (Section 3.4).
- **Distance-Balanced Merge Sequences (Section 5 & Section 2.2)**:
  - `DistanceBalanced` — Distance-balanced merge sequences, interval partitions, wide-column / tall-row counting.
  - `GridDecomp` — Coarsening step state and bounding-box merge step invariants.
  - `MainTheorems` — Existence of distance-balanced merge sequences of width $O(c_\pi)$ (`exists_distanceBalanced_mergeSequence_unitSquare`, Theorem 5.1) and Guillemot–Marx twin-width bound (`pointSetTwinWidth_le_of_avoidsPattern`, `permTwinWidth_le_of_avoidsPattern`, Theorem 2.4).
  - `BalancedCorollaries` — Distance-balanced merge sequences parameterized by twin-width (Corollary 5.2) with explicit $2^{\mathcal{O}(d^2 \log d)}$ unconditional bound (`exists_distanceBalanced_of_twinWidth`) and $2^{\mathcal{O}(d^2)}$ bound under Fox's hypothesis (`exists_distanceBalanced_of_twinWidth_of_fox`), plus merged rectangle perimeter sum bound (`sum_merged_width_height_le`, Corollary 5.3).
- **BSTs, Arborally Satisfied Supersets & Manhattan Networks (Sections 3.1 & 4)**:
  - `ArborallyCount` — Arborally satisfied point sets (`IsArborallySatisfied`), rectangle grid `rectGrid`, and step cardinality bound (`card_assStepAdded_le`, Lemma 4.2).
  - `ArborallySatisfied` — Monotone connectivity invariants (`assStep_invariants`, Lemma 4.1) and arborally satisfied superset bound by twin-width (`exists_arborallySatisfied_superset_of_twinWidth`, Theorem 3.2).
  - `PatternAss` — Pattern-avoiding arborally satisfied superset bound (`exists_arborallySatisfied_superset_of_avoidsPattern`, Theorem 1.1).
  - `BSTModel`, `BSTGraft`, `BSTGraftAnc`, `BSTExecution`, `BSTConverse` — Binary search tree execution model (`BinaryTree (Fin n)`), geometric equivalence with arborally satisfied supersets (`bstExecution_of_gridArborallySatisfied_seq`, `bstExecution_of_arborallySatisfied`, `exists_arborallySatisfied_superset_le_bstOpt`, Theorem 3.1 of Demaine et al.), permutation corollary (`bstOpt_le_of_avoidsPattern`), and full general-sequence **Theorem 1.1** (`bstOpt_le_of_avoidsPattern_seq`, `bstOpt_le_of_avoidsPattern_seq_exp`, and `bstOpt_le_of_avoidsPattern_exp` achieving $2^{\mathcal{O}(k)} \cdot m$ under Fox's hypothesis).
  - `ManhattanNetwork` — Harmon's staircase-path characterization of arborally satisfied point sets (Section 3.1.1) and the `321`-avoiding small Manhattan network length lower bound (`smallMNLowerBound_totalLength_ge`, Section 3.1.2 Observation).
- **$k$-Server on the Line (Sections 3.2 & 6)**:
  - `KServerDefs` — Offline $k$-server model (`kServerOpt`), balanced gridding (`exists_balanced_gridding_of_avoidsPattern`, Corollary 5.4), general $n/k$ and $k$-increasing observations (`kServerOpt_le_div_add`, `kServerOpt_le_div_of_equidistant_init`, `exists_kServerOpt_ge_div`, `kServerOpt_le_of_isKIncreasing`, `exists_isKIncreasing_kServerOpt_ge`, Observation 3.4).
  - `KServerUpper` — General pattern-avoiding $k$-server upper bound (`kServerOpt_le_of_avoidsPattern`, Theorem 3.12 / Theorem 1.2).
  - `KServer231Upper` — `231`-avoiding (and symmetric `213`/`132`/`312`-avoiding) $k$-server upper bounds (`kServerOpt_le_of_avoids231`, `kServerOpt_le_of_avoids213`, `kServerOpt_le_of_avoids132`, `kServerOpt_le_of_avoids312`, Lemmas 6.2 and 6.3).
  - `KServerSeparableUpper` — Proper subclasses of `Av(231)` (`kServerOpt_le_of_avoids231_and_pattern`) and $t$-separable upper bounds (`kServerOpt_le_of_isKSeparable`, Lemmas 6.4 and 6.5).
  - `KServerLower`, `KServer231Lower`, `KServer231Bound` — Bounded twin-width lower bound (`pointSetTwinWidth_kServerTwwStep`, `kServerOpt_kServerTwwSeq_ge`, `exists_twinWidth_kServerOpt_ge`, Lemmas 6.6 and 6.7), pattern-avoiding $\Omega(\log\log k)$ lower bound (`exists_pattern_kServerOpt_ge_loglog`, Corollary 3.6), and `231`-avoiding / symmetric lower bounds (`kServerOpt_kServer231Seq_ge`, `exists_avoids231_kServerOpt_ge`, `exists_avoids213_kServerOpt_ge`, `exists_avoids132_kServerOpt_ge`, `exists_avoids312_kServerOpt_ge`, Lemma 6.8).
  - `KServerErrata` — Counterexample witnesses for two minor boundary discrepancies in Section 3.2 (Observation 3.4) and Section 6.2.1 (Lemma 6.6) (`counterexample_obs_kServer_upper_allZeroInit`, `counterexample_lem_kServerTwwStep_without_d_le_k`).
- **Euclidean TSP & Steiner Trees (Sections 3.3 & 7)**:
  - `EuclideanTSP` — Euclidean MST, Steiner tree, and TSP definitions on planar point sets (`euclideanMST`, `euclideanSteinerTree`, `euclideanTSP`), $k$-increasing bound (`euclideanTSP_le_of_isKIncreasing`), and general pattern-avoiding upper bound (`euclideanMST_le_of_avoidsPattern`, `euclideanTSP_le_of_avoidsPattern`, Theorem 1.3).
  - `EuclideanTSPLower` — `231`-avoiding balanced binary tree point set achieving $\Omega(\log n)$ TSP cost (`exists_avoids231_euclideanTSP_ge_log`).
  - `EuclideanTSPSubclassUpper` — Constant upper bound for `(231, π)`-avoiding point sets (`euclideanTSP_le_of_avoids231_and_pattern`).
  - `EuclideanTSPTwwConstr` — Nearest-neighbor Steiner tree bound (`half_nearestNeighborSum_le_euclideanSteinerTree`), scaled canonical grid `G_d`, and iterated grid inflation `P^d_t` with exact twin-width (`pointSetTwinWidth_gridInflationPoints`).
  - `EuclideanTSPTwwLower` — Inductive Steiner tree lower bound (`euclideanSteinerTree_gridInflation_ge`, Lemma 7.1) and twin-width Euclidean TSP lower bound (`exists_twinWidth_euclideanTSP_ge`).

## Formalization Notes

Three minor boundary/quantitative discrepancies in `arXiv:2310.04236v4` require qualification relative to the literal statements in the preprint (the first two are formalized with explicit counterexamples in `KServerErrata.lean` and repaired bounds used throughout downstream proofs):

1. **All-zero initial configuration in the $k$-server upper bound (Section 3.2, Observation 3.4)**: Under the paper's standing initial condition $p_0^j = 0$, the literal inequality $\mathrm{OPT}_k(X) \le n / k$ fails when $n < k$ and requests lie near $1$ (e.g. $k = 2$, $n = 1$, $X = (1)$ gives $\mathrm{OPT}_2(X) = 1 > 1/2$, witnessed by `Papers.arxiv_2310_04236.counterexample_obs_kServer_upper_allZeroInit`). As noted in Section 3.2, initial server placement only affects the cost by an additive $O(k)$ term: `KServerDefs.lean` proves both the repaired all-zero-start bound `Papers.arxiv_2310_04236.kServerOpt_le_div_add` ($\mathrm{OPT}_k(X) \le n / k + (k - 1)/2$) and the literal bound from an equidistant initial configuration (`Papers.arxiv_2310_04236.kServerOpt_le_div_of_equidistant_init`).
2. **Side condition $d \le k$ in the twin-width step identity (Section 6.2.1, Lemma 6.6)**: The literal identity $\mathrm{tww}(S_d(X, k)) = \max(\mathrm{tww}(X), d)$ requires $d \le k$ (the paper's proof merges $k$ epochs across $d$ rows, which can otherwise have twin-width smaller than $d$: for $d = 2$, $k = 1$, $X = (1/2)$, $S_2(X, 1)$ is strictly increasing of length 4 and has twin-width $1 \neq \max(1, 2) = 2$, witnessed by `Papers.arxiv_2310_04236.counterexample_lem_kServerTwwStep_without_d_le_k`). Under the intended regime $d \le k$ (which holds in all recursive applications $X^d_t(m)$), `KServer231Lower.lean` proves `Papers.arxiv_2310_04236.pointSetTwinWidth_kServerTwwStep` and all downstream lower bounds (`Papers.arxiv_2310_04236.kServerOpt_kServerTwwSeq_ge`, `Papers.arxiv_2310_04236.exists_twinWidth_kServerOpt_ge`, `Papers.arxiv_2310_04236.exists_pattern_kServerOpt_ge_loglog`).
3. **Twin-width distance-balanced exponent (Section 5, Corollary 5.2)**: The paper cites Fox (`arXiv:1310.8378`, which proves $c_\pi \in 2^{\mathcal{O}(|\pi|)}$ for $|\pi|$-permutations) on a $(d + 1) \times (d + 1)$ grid permutation $\pi$ of size $(d + 1)^2$ and writes $c_\pi \in 2^{\mathcal{O}(d)}$ (giving a $2^{\mathcal{O}(d)}$-wide merge sequence), whereas applying $c_\pi \in 2^{\mathcal{O}(|\pi|)}$ to $|\pi| = (d + 1)^2$ yields $2^{\mathcal{O}(d^2)}$ (and Marcus–Tardos yields $2^{\mathcal{O}(d^2 \log d)}$). `BalancedCorollaries.lean` formalizes both the unconditional $2^{\mathcal{O}(d^2 \log d)}$ width bound (`Papers.arxiv_2310_04236.exists_distanceBalanced_of_twinWidth`) and the $2^{\mathcal{O}(d^2)}$ width bound under Fox's hypothesis (`Papers.arxiv_2310_04236.exists_distanceBalanced_of_twinWidth_of_fox`).
