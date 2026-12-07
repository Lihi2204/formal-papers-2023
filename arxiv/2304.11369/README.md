# Formalization of `arXiv:2304.11369`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) of:

> D. Kępa-Maksymowicz and Y. Kozitsky, *Uniqueness of Markov random fields with higher-order
> dependencies*, `arXiv:2304.11369v3`.

## Formalization Notes

Every repair hypothesis or bypassed intermediate claim in this formalization of
D. Kępa-Maksymowicz and Y. Kozitsky, *Uniqueness of Markov random fields with higher-order
dependencies* (`arXiv:2304.11369v3`), corresponds to a statement discrepancy
as literally written in the source and is backed by a compiling Lean disproof under standard Lean
axioms satisfying all remaining standing assumptions.

---

### Note 1: Missing low-degree threshold term in Proposition 2.4

1. **Source location**: Section 2.1, Proposition 2.4 and equation (2.7).
2. **Counterexample**: The source states that whenever a strictly increasing sequence
   $\{t_k\} \subset \mathbb{N}$ satisfies $\bar{b} := \sum_{k=1}^\infty g(t_{k+1}) / \phi(t_k) < \infty$,
   every graph $G \in \mathbb{G}_-(\phi)$ (with $G$-specific hub threshold $n_* > 0$) is
   $(g, 2\bar{b})$-tempered. Because $\mathbb{G}_-(\phi)$ imposes no distance separation on
   vertices of degree $< n_*$ and the band partition $[t_k, t_{k+1})$ omits degrees $< t_0$,
   low-degree vertices are unconstrained by $\bar{b}$. Taking the $2$-regular integer line graph
   $G = G_{\mathbb{Z}}$ (`SimpleGraph.intLineGraph`), $g(n) = \log n$, $\phi(n) = 100 \cdot 2^n$,
   $n_* = 3$, and $t_k = k + 1$, we have $G \in \mathbb{G}_-(\phi)$ vacuously and
   $2\bar{b} < \log 2$, yet every animal $A \subseteq G_{\mathbb{Z}}$ has average
   $\mathfrak{G}(A; \log) = \log 2 > 2\bar{b}$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2304_11369.not_isTempered_two_mul_tsum_of_hasSparseHubs_counterexample` in
   `Papers/arxiv_2304_11369/ErrataWitnesses.lean`.
4. **Sharp amended theorem**:
   `SimpleGraph.exists_isTempered_of_hasSparseHubs` and
   `SimpleGraph.isTempered_of_hasSparseHubs_nonneg` in
   `PaperLib/Combinatorics/SimpleGraph/TemperedGrowth/SparseHubs.lean` (and
   `Papers.arxiv_2304_11369.isTempered_of_sparseHubs_repaired` in
   `Papers/arxiv_2304_11369/TemperedLineGraph.lean`), adding the low-degree threshold term
   $\max(g(\max(n_*, t_0)), 0)$ to $2\bar{b}$.

---

### Note 2: Lower bound $|e| - 1 \le n_{\mathsf{L}}(e)$ in (2.16) under separability (2.15)

1. **Source location**: Section 2.3, equations (2.15) and (2.16) and proof sketch.
2. **Counterexample**: The source states that separability $\bigcap_{e \in \mathsf{E}_x} e = \{x\}$
   (2.15) implies the lower bound $|e| - 1 \le n_{\mathsf{L}}(e)$ in (2.16), arguing that each
   distinct vertex $y \in e$ requires its own distinct neighbor $e' \in \mathcal{E}_e$. In fact,
   separability only requires the incidence subsets $\{e' \in \mathcal{E}_e : x \in e'\}$ ($x \in e$)
   to form a Sperner antichain, allowing up to $\binom{d}{\lfloor d/2 \rfloor}$ vertices in $e$ to be
   separated by $d = n_{\mathsf{L}}(e)$ neighbors. For $d = 4$, taking
   $e_0 = \{0, 1, 2, 3, 4, 5\}$ ($|e_0| = 6$) together with the four intersecting triples
   $\{0, 1, 2\}$, $\{0, 3, 4\}$, $\{1, 3, 5\}$, $\{2, 4, 5\}$ (and a disjoint infinite tail
   $\{k, k+1\}$ for $k \ge 6$ plus $\{6, 8\}$) gives a locally finite hypergraph with infinitely many
   finite hyperedges of size $\ge 2$ satisfying (2.15) at every vertex, yet
   $n_{\mathsf{L}}(e_0) = 4 < 5 = |e_0| - 1$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2304_11369.exists_separable_hypergraph_lineGraph_degree_lt_card_sub_one` in
   `Papers/arxiv_2304_11369/ErrataWitnesses.lean`.
4. **Sharp amended theorem**:
   - The upper bounds $n_{\mathsf{L}}(e) \le \sum_{x \in e} (n_{\mathsf{H}}(x) - 1) \le
     |e| \max_{x \in e} (n_{\mathsf{H}}(x) - 1)$ hold unconditionally:
     `Papers.arxiv_2304_11369.lineGraph_degree_le_sum_degree_sub_one` and
     `Papers.arxiv_2304_11369.lineGraph_degree_le_card_mul_sup_degree_sub_one`.
   - The lower bound $|e| - 1 \le n_{\mathsf{L}}(e)$ holds sharply when the hypergraph is **linear**
     ($|e_1 \cap e_2| \le 1$ for distinct $e_1, e_2 \in \mathsf{E}$, as in the overlapping cliques
     model) together with property (a) (which follows from (2.15)):
     `Papers.arxiv_2304_11369.card_sub_one_le_lineGraph_degree_of_isLinear` and
     `Papers.arxiv_2304_11369.two_sided_lineGraph_degree_bound` in
     `Papers/arxiv_2304_11369/TemperedLineGraph.lean`.

---

### Note 3: Single-site marginal uniqueness in Proposition 4.2

1. **Source location**: Section 4.1, Proposition 4.2.
2. **Counterexample**: The source asserts (citing Georgii, *Gibbs Measures and Phase Transitions*,
   Theorem 1.33) that for any $\mu_1, \mu_2 \in \mathcal{G}(\gamma^{\Delta, \omega})$ of a strictly
   positive pre-modification specification, equality of all single-site marginals
   $\mu_1(F_x^A) = \mu_2(F_x^A)$ ($x \in \Delta$, $A \in \mathcal{S}$) implies $\mu_1 = \mu_2$.
   (Georgii Theorem 1.33 states that single-site kernels determine finite-volume kernels,
   not that single-site marginals determine a Gibbs measure.) Take two disjoint copies of the
   rooted binary tree (`Bool × ℕ` with heap edges $\{k/2, k+1\}$), binary spins $S = \mathrm{Bool}$
   with uniform reference measure $\chi$, and ferromagnetic Ising pre-modification weights
   $h_e(\sigma) = 7$ if $\sigma_u = \sigma_v$ and $2$ otherwise ($m_e = 2 > 0$, $M_e = 7$). The
   explicit homogeneous tree Markov chain $\mu_+$ with root law $\pi_+(+) = 4/5$ and transitions
   $P_+(+|+) = 14/15$, $P_+(+|-) = 8/15$ satisfies the exact prefix-weight identity
   $p_{2M}^+(\sigma) = 5^{-1} 225^{-M} (\prod_{e \in E_{2M}} h_e(\sigma)) \prod_{j=M}^{2M} 4^{\mathbf{1}_{\sigma_j = +}}$
   and is therefore DLR-compatible, as is its spin-flip $\mu_-$. The two convex mixtures
   $\mu_1 := \frac{1}{2}(\mu_+ \otimes \mu_+) + \frac{1}{2}(\mu_- \otimes \mu_-)$ and
   $\mu_2 := \frac{1}{2}(\mu_+ \otimes \mu_-) + \frac{1}{2}(\mu_- \otimes \mu_+)$ both lie in
   $\mathcal{G}(\gamma)$ and have identical single-site marginals $\frac{1}{2}(\mu_+ + \mu_-)$ at
   every vertex, yet $\mu_1(\sigma_{(0,0)} = +, \sigma_{(1,0)} = +) = 17/50 \ne 8/50 =
   \mu_2(\sigma_{(0,0)} = +, \sigma_{(1,0)} = +)$, so $\mu_1 \ne \mu_2$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2304_11369.exists_distinct_dlr_same_single_site_marginals` in
   `Papers/arxiv_2304_11369/ErratumSingleSite.lean`.
4. **Sharp resolution**:
   Lemma 4.1, Theorem 2.6, and Theorem 3.1 hold unconditionally
   without Proposition 4.2. We prove them directly for arbitrary finite cylinder events
   $B \in \mathcal{F}_\Gamma$ ($\Gamma \subseteq \Delta$ finite) via the full $D_{+,k}$ cluster
   expansion (`Papers.arxiv_2304_11369.abs_boundarySpecKernel_real_sub_le_sum_pathOscWeightSum`
   and `Papers.arxiv_2304_11369.eq_of_isVolDLRCompatible_boundarySpecKernel_of_tendsto_pathOscWeightSum`
   in `Papers/arxiv_2304_11369/StrongUniqueness.lean`) and $\pi$-$\lambda$ uniqueness on finite
   measurable rectangles. (This also bypasses the index slip in (4.17), where
   $e_x \notin \breve{\mathsf{D}}_k$ yet $e_x \in \mathsf{A}_\vartheta$.)

---

### Note 4: Literal quantifier order in Proposition 2.7

1. **Source location**: Section 2.3, Proposition 2.7.
2. **Counterexample**: The statement reads "Assume that, for some $\epsilon \in (0, 1)$, there
   exists $\varkappa \in (0, 1)$, dependent on $\bar{a}$ and $\epsilon$ only, such that
   $\forall e \in \mathsf{E},\, \delta(e) \le \varkappa[\bar{a} + g(n_{\mathsf{L}}(e))]$. Then
   (2.12) is satisfied with this $\epsilon$." Read literally with $\exists \varkappa \in (0, 1)$
   inside the hypothesis, the statement fails: on the $2$-uniform integer-chain hypergraph
   (whose line graph is $2$-regular $G_{\mathbb{Z}}$, $(\log, \log 2)$-tempered with
   $\bar{a} = \log 2 > 0$), taking $\epsilon = 1/2$, $\varkappa = 1/2 \in (0, 1)$, and constant
   $\delta(e) = \log 2$ satisfies $\delta(e) \le \varkappa(\bar{a} + \log 2)$, yet
   $\log(e^{2\delta(e)} - 1) = \log 3 > -(\log 2 + 1/2)$, so (2.12)
   (`Papers.arxiv_2304_11369.SatisfiesPathLogOscBound`) fails for every $(\log, \bar{a})$-tempered
   sequence family $N$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2304_11369.exists_kappa_in_Ioo_failing_Gb1pn` in
   `Papers/arxiv_2304_11369/ErrataWitnesses.lean`.
4. **Sharp amended theorem**:
   `Papers.arxiv_2304_11369.pathLogOscAvg_le_of_le_kappa_mul` (for every $0 < \varkappa \le
   e^{-(7\bar{a} + \epsilon)}$) and `Papers.arxiv_2304_11369.prop_Gb1pn_exists_kappa` (with
   $\exists \varkappa \in (0, 1)$ outside the implication, valid for all $\epsilon > 0$) in
   `Papers/arxiv_2304_11369/TemperedLineGraph.lean`.

---

### Note 5: Sparse-hubs condition (3.5) and temperedness / threshold bounds in Section 3.1 for the overlapping cliques Husimi model

1. **Source location**: Section 3.1, equations (3.5)–(3.7) and the unnumbered linear-temperedness
   and Curie–Weiss threshold displays following (3.9).
2. **Counterexamples**:
   - **(a) Failure of (3.5) $\implies \mathsf{L}(\mathsf{H}) \in \mathbb{G}_-(\phi)$**: The
     source permits arbitrary $n_{m_s + j} \le n_{m_s}$ on intermediate levels $1 \le j < l_s$ and
     imposes only $l_s \ge \phi(n_{m_s})$. Whenever $n_{m_{s+1} - 1} \ge 3$, two distinct sibling
     vertices in the rooted tree $\mathsf{L}(\mathsf{H})$ at hub level $m_{s+1}$ share a parent and
     hence have tree distance $2$ regardless of how large $l_s$ is, violating (2.6) for every
     threshold $n_* \in \mathbb{N}$ once $n_{m_{s+1}} \to \infty$ (and even with $n_m = 2$ off hub
     levels, cousins at level $m_{s+1}$ have distance $2 l_s$, requiring control by
     $\phi(n_{m_{s+1}})$ rather than $\phi(n_{m_s})$).
   - **(b) Failure of $(\log, 2a/(a-1))$-temperedness**: Because of Note 1 (missing low-degree
     term), taking constant $n_m = 100$ and $l_s = 1000 + s$ satisfies every requirement of
     (3.5), yet $\mathsf{L}(\mathsf{H})$ is the $100$-regular tree with constant animal average
     $\log 100 > 3 = 2a/(a-1)$ at $a = 3$, giving a counterexample to $(\log, 2a/(a-1))$-temperedness
     (claimed via (3.6)).
   - **(c) Failure of the unnumbered displays following (3.9) ($g(t) = t$ temperedness and
     $K < 2 e^{-14}$ Curie–Weiss bound)**: Similarly, under the unnumbered condition
     $l_s \ge \phi(n_{m_s}) = n_{m_s}^2$, taking constant $n_m = 100$ and
     $l_s = 10000 + s$ refutes $(t, 2a/(a-1))$-temperedness at $a = 2$ (animal average $100 > 4$).
     Moreover, taking constant $n_0 = 2 \cdot 3^{14}$, $l_s = n_0^2 + s$, Curie–Weiss oscillation
     $c = 3^{14}$, and $K = e^{-14} \in (0, 2 e^{-14})$ satisfies both unnumbered displays, yet
     $2 K c = 2 \cdot 3^{14} e^{-14} > 2 > 1$, so $\log(e^{2Kc} - 1) > 0 > -(\bar{a} + \epsilon)$
     along every path, giving a counterexample to (2.12).
   - *(Sign restriction note in (3.1) vs (3.8))*: Equation (3.1) writes $0 < a_e \le \varphi_e$,
     whereas the Curie–Weiss potential (3.8) has minimum $-\frac{1}{|e|}\lfloor |e|/2\rfloor < 0$;
     since $m_e = \exp(K a_e) > 0$ holds for every $a_e \in \mathbb{R}$, our formalization drops the
     unnecessary $0 < a_e$ restriction everywhere.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2304_11369.exists_husimiTree_Aa25_not_hasSparseHubs`,
   `Papers.arxiv_2304_11369.husimiTree_const_100_not_tempered_two_a_div`,
   `Papers.arxiv_2304_11369.husimiTree_const_100_not_tempered_linear_two_a_div`, and
   `Papers.arxiv_2304_11369.husimiTree_curieWeiss_exp_neg_fourteen_counterexample` in
   `Papers/arxiv_2304_11369/HusimiCliques.lean`.
4. **Sharp amended theorems**:
   - Sparse hubs for Husimi trees requiring $n_d = 2$ off hub levels $m_s$ and
     $l_s \ge \phi(n_{m_{s+1}})$ (without needing monotonicity of $s \mapsto n_{m_s}$):
     `Papers.arxiv_2304_11369.hasSparseHubs_husimiTree_repaired` in
     `Papers/arxiv_2304_11369/HusimiCliques.lean`.
   - End-to-end uniqueness and global Markov theorems for unbounded logarithmic and Curie–Weiss
     Husimi models (including explicit threshold $a = 7$, $K \le 2 e^{-50}$ for Curie–Weiss):
     `Papers.arxiv_2304_11369.husimi_unbounded_log_unique_dlr_globalMarkov` and
     `Papers.arxiv_2304_11369.husimi_curieWeiss_unbounded_unique_dlr_globalMarkov` in
     `Papers/arxiv_2304_11369/Main.lean`.

---

### Note 6: Unrestricted event $\sigma$-algebra $A \in \mathcal{F}$ vs.\ cylinder $\sigma$-algebra $A \in \mathcal{F}_\Delta$ in (1.11), Theorem 2.6, and Theorem 3.1

1. **Source location**: Section 1, equation (1.11) and global Markov definition, Dobrushin
   consequence (1.12), Section 2.2, Theorem 2.6, and Section 3.2, Theorem 3.1,
   contrasted with Section 4.3, equation (4.22).
2. **Counterexample**: Equation (1.11) literally states
   $\mu(A \mid \mathcal{F}_{\Lambda^c}) = \mu(A \mid \mathcal{F}_{\partial\Lambda})$ for **all**
   $A \in \mathcal{F}$ (rather than $A \in \mathcal{F}_\Lambda$), and the immediately following
   text defines $\mu$ to be globally Markov when (1.11) holds for all $\Delta \subset \mathsf{V}$
   (invoked in (1.12), Theorem 2.6, and Theorem 3.1). Whenever
   $\Delta^c \setminus \partial\Delta \ne \varnothing$, any event
   $A \in \mathcal{F}_{\Delta^c \setminus \partial\Delta}$ is $\mathcal{F}_{\Delta^c}$-measurable
   ($\mu(A \mid \mathcal{F}_{\Delta^c}) = \mathbf{1}_A$ a.s.) while under an i.i.d.\ product
   measure $\mu(A \mid \mathcal{F}_{\partial\Delta}) = \mu(A)$ is constant. Explicitly, on the
   $2$-uniform integer-chain hypergraph $\mathsf{H}$ on $\mathbb{Z}$ with edges $\{z, z+1\}$,
   binary spins $S = \mathrm{Bool}$ with fair coin reference measure $\chi$, and unit
   pre-modification weights $h_e \equiv 1$ ($m_e = M_e = 1$, $\delta(e) = 0$, satisfying
   Dobrushin's condition (1.12), Theorem 2.6's condition (2.12), and Theorem 3.1's condition
   (3.10)), the unique DLR Gibbs measure $\mu$ is the i.i.d.\ fair-coin product measure; for
   $\Lambda = \{0\}$ ($\partial\Lambda = \{-1, 1\}$) and
   $A = \{\sigma \in \mathrm{Bool}^{\mathbb{Z}}: \sigma_2 = \mathrm{true}\} \in \mathcal{F}$, we
   have $\mu(\mathbf{1}_A \mid \mathcal{F}_{\Lambda^c}) = \mathbf{1}_A \ne \frac{1}{2} =
   \mu(\mathbf{1}_A \mid \mathcal{F}_{\partial\Lambda})$ on a set of positive $\mu$-measure. Note
   that in the paper's own Föllmer proof ((4.22) in Section 4.3), events are correctly restricted
   to $A \in \mathcal{F}_\Delta$.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2304_11369.exists_dlr_failing_unrestricted_markov_Ga9` in
   `Papers/arxiv_2304_11369/ErrataWitnesses.lean`.
4. **Sharp amended theorems**:
   Restricting $A$ to `cylinderEvents Λ` / `cylinderEvents Δ` ($A \in \mathcal{F}_\Lambda$ /
   $A \in \mathcal{F}_\Delta$, matching Georgii, Föllmer, and (4.22)) yields
   `ProbabilityTheory.IsCylinderLocalMarkov` and `ProbabilityTheory.IsCylinderGlobalMarkov`, proved
   sharply in `Papers.arxiv_2304_11369.preMod_setup_summary` and
   `Papers.arxiv_2304_11369.exists_unique_dlr_and_globalMarkov_of_dobrushin_lt_two`
   (`Papers/arxiv_2304_11369/Setup.lean`),
   `Papers.arxiv_2304_11369.existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered` and its
   Husimi applications (`Papers/arxiv_2304_11369/Main.lean`), and
   `Papers.arxiv_2304_11369.ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`
   (`Papers/arxiv_2304_11369/RandomInteractions.lean`).

## Source & Attribution

- **Title**: *Uniqueness of Markov random fields with higher-order dependencies*
- **Author(s)**: Dorota Kepa-Maksymowicz, Yuri Kozitsky
- **Copyright**: Copyright © 2023 Dorota Kepa-Maksymowicz, Yuri Kozitsky (retained under CC BY 4.0; preprint `arXiv:2304.11369v3`, updated 2023-07-12).
- **Source**: https://arxiv.org/abs/2304.11369 (`arXiv:2304.11369v3`); DOI: https://doi.org/10.1214/23-aihp1423; *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## `PaperLib` Reusable Foundations

- `PaperLib.Combinatorics.SimpleGraph.TemperedGrowth.{Basic,SparseHubs}`:
  Graph animals, degree averages, $(g, a)$-temperedness, ball-constrained simple paths,
  exponential path-counting bound (`SimpleGraph.ncard_ballSimplePathsCard_le`), sparse-hubs class
  $\mathbb{G}_-(\phi)$, repaired sparse-hubs temperedness theorem
  (`SimpleGraph.exists_isTempered_of_hasSparseHubs`), and bounded / unbounded-degree / factorial-tree
  witnesses.
- `PaperLib.Probability.StatisticalMechanics.PreModification.{Defs,Kernels,Dobrushin,Markov,Existence,GlobalMarkov,Witnesses}`:
  Locally finite hypergraph boundaries, pre-modification product weights and consistency,
  finite-volume and boundary-conditioned Markov specifications (`preModKernel`,
  `boundarySpecKernel`), Georgii Proposition 8.8 Dobrushin uniqueness, local/global cylinder Markov
  properties, Georgii Theorem 8.7 DLR existence, and Föllmer's strong-uniqueness implies global
  Markov theorem (`isCylinderGlobalMarkov_of_strong_uniqueness`).

## Paper Modules & Main Results (`Papers.arxiv_2304_11369`)

All declarations in `Papers/arxiv_2304_11369/` live inside `namespace Papers.arxiv_2304_11369`:

| Module | Paper Section | Key Declarations (`Papers.arxiv_2304_11369.*`) |
|:--- |:--- |:--- |
| `Setup.lean` | §1 (Assumption 1.1, (1.1)–(1.13)) & (3.1)–(3.2) | `lineGraphLocallyFinite`, `countable_edgeSet_of_hasFiniteEdges`, `preMod_setup_summary`, `exists_unique_dlr_and_globalMarkov_of_dobrushin_lt_two`, `expPotentialWeight`, `isPreModWeights_expPotentialWeight` |
| `TemperedLineGraph.lean` | §2 (Definitions 2.1–2.2, Propositions 2.3–2.4, Remark 2.5, Proposition 2.7, (2.1)–(2.16)) | `card_ballSimplePathsCard_le_of_log_tempered`, `remark_G1rk_chain`, `isTempered_of_sparseHubs_repaired`, `pathLogOscAvg`, `SatisfiesPathLogOscBound`, `pathLogOscAvg_le_of_le_kappa_mul`, `prop_Gb1pn_exists_kappa`, `IsSeparable`, `lineGraph_degree_le_sum_degree_sub_one`, `card_sub_one_le_lineGraph_degree_of_isLinear` |
| `StrongUniqueness.lean` | §4.1–4.2 (Lemma 4.1, (4.1)–(4.21)) | `vertexBall`, `vertexBoundary_vertexBall_eq`, `pathOscWeightSum`, `abs_boundarySpecKernel_real_sub_le_sum_pathOscWeightSum`, `eq_of_isVolDLRCompatible_boundarySpecKernel_of_tendsto_pathOscWeightSum`, `strongUniqueness_of_tempered_pathLogOscBound`, `existsUnique_dlr_boundarySpecKernel_of_tempered_pathLogOscBound` |
| `Main.lean` | Theorem 2.6 ((4.22)–(4.24)) & §3.1 applications ((3.5)–(3.9)) + joint witnesses | `existsUnique_dlr_and_isCylinderGlobalMarkov_of_tempered`, `existsUnique_dlr_and_isCylinderGlobalMarkov_of_le_kappa_mul`, `husimi_const_unique_dlr_globalMarkov`, `husimi_unbounded_log_unique_dlr_globalMarkov`, `husimi_curieWeiss_unbounded_unique_dlr_globalMarkov`, `exists_unbounded_curieWeiss_husimi_witness`, `exists_unbounded_real_spin_husimi_witness` |
| `HusimiCliques.lean` | §3.1 construction, (3.1)–(3.4), (3.8)–(3.9), repaired sparse hubs & §3.1 discrepancies | `husimiHypergraph`, `husimiLineGraphEquiv`, `husimi_preModDobrushinBound_eq`, `husimi_dobrushin_const_iff`, `curieWeissPotential`, `curieWeissOscillation_eq`, `hasSparseHubs_husimiTree_repaired`, `exists_husimiTree_Aa25_not_hasSparseHubs`, `husimiTree_const_100_not_tempered_two_a_div`, `husimiTree_const_100_not_tempered_linear_two_a_div`, `husimiTree_curieWeiss_exp_neg_fourteen_counterexample` |
| `RandomInteractions.lean` | §3.2 & §4.3 (Theorem 3.1, (3.10), (4.25)–(4.26)) + random witness | `randomOscMGF`, `randomOscMGF_threshold_dichotomy`, `integral_pathOscWeightSum_le`, `ae_tendsto_pathOscWeightSum_zero`, `ae_existsUnique_dlr_and_isCylinderGlobalMarkov_random`, `exists_nontrivial_random_interactions_witness` |
| `ErrataWitnesses.lean` | Compiling disproofs of Proposition 2.4, (2.16), Proposition 2.7, (1.11) | `not_isTempered_two_mul_tsum_of_hasSparseHubs_counterexample`, `exists_separable_hypergraph_lineGraph_degree_lt_card_sub_one`, `exists_kappa_in_Ioo_failing_Gb1pn`, `exists_dlr_failing_unrestricted_markov_Ga9` |
| `ErratumSingleSite.lean` | Compiling disproof of Proposition 4.2 | `exists_distinct_dlr_same_single_site_marginals` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2304_11369
lake exe axioms --module Papers.arxiv_2304_11369
```
