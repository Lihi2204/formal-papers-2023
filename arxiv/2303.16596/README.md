# Connectivity of Random Graphs After Centrality-Based Vertex Removal (`arXiv:2303.16596`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Remco van der Hofstad and Manish Pandey, *"Connectivity of random graphs after centrality-based vertex removal"*, `arXiv:2303.16596v1` (*Journal of Applied Probability*, DOI: `10.1017/jpr.2023.106`).

## Formalization Notes

### Source Notes and Amended Statements (`arXiv:2303.16596`)

This document records mathematical discrepancies and omitted boundary hypotheses identified while formalizing Remco van der Hofstad and Manish Pandey, *"Connectivity of random graphs after centrality-based vertex removal"*, `arXiv:2303.16596v1` (`new.tex`), together with the repaired Lean statements and explicit counterexamples proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

### 1. Theorem A.1 and Lemma B.1: Survival Conditioning and Convergence Mode

- **Source location**: `new.tex` lines 152–157 (Theorem A.1) and lines 603–609 (Lemma B.1).
- **Observation**:
  1. For a rooted connected locally finite graph $(G, o) \in \mathscr{G}_\star$, deleting vertices with $R(v) > r$ deletes the root $o$ itself whenever $R(o) > r$, so $(G, o) \mapsto (G(R, r), o)$ takes values in $\mathscr{G}_\star \sqcup \{\emptyset\}$ (`Option RootedMultigraphClass`) rather than $\mathscr{G}_\star$. Moreover, the empirical rooted neighborhood measure of $G_n(R, r)$ normalizes by $|V(G_n(R, r))|$ rather than $|V(G_n)|$.
  2. Consequently, convergence of $G_n(R, r)$ in $\mathscr{G}_\star$ requires positive limiting survival probability $\mu(R(o) \le r) > 0$, and the limit is the survival-conditioned law $\mu(\cdot \mid R(o) \le r)$ pushed forward by root-surviving deletion (`killedCondLimitMeasure`).
  3. Because the empirical survival denominator $|V(G_n(R, r))| / |V(G_n)|$ is random under local weak convergence alone, local weak convergence $G_n \to (G, o)$ with $\mu(R(o) \le r) > 0$ does not imply local weak convergence of $G_n(R, r)$ to the conditioned law; local convergence in probability is needed for the ratio to concentrate.
- **Counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2303_16596.erratum_killedGraph_zero_survival`: deterministic cycles $C_{n+3}$ converge locally in probability to the bi-infinite line $\mathbb{Z}$ (degree $2 > 1$), so $V(G_n(\deg, 1)) = \emptyset$ for all $n$.
  - `Papers.arxiv_2303_16596.erratum_killedGraph_weakOnly_positive_survival`: a $1/2$–$1/2$ mixture of $K_2 \sqcup (n+1)K_3$ and $\overline{K}_{n+1} \sqcup (n+1)K_3$ converges locally weakly with $\mu(\deg \le 1) = 1/8 > 0$, yet $G_n(\deg, 1)$ fails to converge locally weakly to `killedCondLimitMeasure`.
- **Amended formalization**:
  - Unconditional pushforward convergence on `Option RootedMultigraphClass`: `tendstoLocallyWeakly_killedOpt`, `tendstoLocallyInProb_killedOpt`, `continuous_killedClassOpt`, and `continuous_killedClassSurv`.
  - Conditional convergence on $\mathscr{G}_\star$ under local convergence in probability and `0 < μ.real {x | R.evalClassUniv x ≤ r}`: `tendstoLocallyInProb_killedGraph`.

---

### 2. Corollary A.1: Convergence Mode for the Giant Upper Bound

- **Source location**: `new.tex` lines 161–165.
- **Observation**: Corollary A.1 states $\mathbb{P}(|\mathscr{C}_{\max}(G_n(R, r))| / |V(G_n)| \le \zeta + \varepsilon) \to 1$ assuming only local weak convergence $G_n \to \mu$. As noted in van der Hofstad (*Random Graphs and Complex Networks*, Vol. 2, Corollary 2.27), probability upper bounds on $|\mathscr{C}_{\max}| / |V|$ require local convergence in probability, whereas local weak convergence yields the expectation bound $\limsup_{n \to \infty} \mathbb{E}[|\mathscr{C}_{\max}(G_n(R, r))| / |V(G_n)|] \le \zeta$.
- **Counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2303_16596.erratum_giant_upperBound_weakOnly`: a $1/2$–$1/2$ mixture of $C_{n+3}$ and $\overline{K}_{n+3}$ with constant $0$-local centrality $R \equiv 0 \le 1$ has $\zeta = 1/2$, yet $\mathbb{P}(|\mathscr{C}_{\max}| / |V| \le \zeta + 1/4) = 1/2 \not\to 1$.
- **Amended formalization**:
  - Probability upper bound under `TendstoLocallyInProb`: `tendsto_maxComponentCard_killedGraph_le_one`.
  - Expectation `limsup` upper bound under `TendstoLocallyWeakly`: `limsup_expected_maxComponentCard_killedGraph_div_le`.

---

### 3. Theorem A.2 and Theorem A.3: Algebraic Sign in $\rho(\boldsymbol{r})$

- **Source location**: `new.tex` lines 265, 414, 419, 770–774, and 899–921 (compare Section 3.3 `new.tex` line 1013).
- **Observation**: On `new.tex` line 769, the giant vertex proportion is correctly derived as
  $$\rho(\boldsymbol{r}) = \beta_{\boldsymbol{r}}(1 - g_{\boldsymbol{r}}(\eta_{\boldsymbol{r}})) - (1 - \eta_{\boldsymbol{r}})\mathbb{E}[D r_D].$$
  When substituting $\beta_{\boldsymbol{r}} g_{\boldsymbol{r}}(\eta_{\boldsymbol{r}}) = \sum_{i \ge 1}(1 - r_i)p_i \eta_{\boldsymbol{r}}^i + \eta_{\boldsymbol{r}}\mathbb{E}[D r_D]$ on line 770, the two $\pm \eta_{\boldsymbol{r}}\mathbb{E}[D r_D]$ terms cancel:
  $$\rho(\boldsymbol{r}) = 1 - \alpha - \sum_{i \ge 1}(1 - r_i)p_i \eta_{\boldsymbol{r}}^i$$
  (which is the exact formula used later in `new.tex` line 1013). In line 770 and Theorem A.2 (Eq. (A.9)), a sign slip wrote $-2\mathbb{E}[D r_D]\eta_{\boldsymbol{r}}$, and propagating that term into Theorem A.3 (Eqs. (A.19)–(A.20)) subtracted $2\mathbb{E}[D r_D]\frac{\mathbb{E}[D r_D]}{\mathbb{E}[D]}$ (and $2\alpha^2 \mathbb{E}[D]$), which can make the right-hand sides strictly negative.
- **Counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2303_16596.pure3_errata_counterexample`: for the $3$-regular law $p = \delta_3$ at $\alpha = 2/5$ ($r_3 = 2/5$), the true giant vertex proportion is $\rho(\boldsymbol{r}) = 19/45 > 0$, whereas the literal Eq. (A.9) expression evaluates to $-53/45 < 0$ and the literal Eqs. (A.19)–(A.20) upper bounds evaluate to $-9/25 < 0$.
- **Amended formalization**:
  - Exact cancelled formula: `giantVertexProp`, `giantVertexProp_eq_genFun`, `giantVertexProp_eq_pmfPGF_explodedPMF`, and `giant_vertices_after_removal_supercritical`.
  - Sharp $\eta$-free upper bounds: `IsAlphaSeq.giantVertexProp_lt_one_sub_alpha`, `IsAlphaSeq.giantVertexProp_le_of_positivelyCorrelated`, and `giantVertexProp_topRemovalSeq_le` ($\rho(\boldsymbol{r}) \le \min(1 - \alpha, (1 - \alpha)^2 \mathbb{E}[D])$ under positive correlation with degree).

---

### 4. Corollary A.3 and Empirical Quantile Sequences: $\sup$ vs. $\inf$ and Zero-Mass Degrees

- **Source location**: `new.tex` lines 213, 328–332, 692, and 788–795.
- **Observation**:
  1. **$\sup$ vs. $\inf$ in $\bar{\alpha}_c$ and $\underline{\alpha}_c$ (`new.tex` lines 328–332)**: Because $\alpha \mapsto \nu_{\bar{\boldsymbol{r}}(\alpha)}$ and $\alpha \mapsto \nu_{\underline{\boldsymbol{r}}(\alpha)}$ are decreasing in $\alpha$ and converge to $\nu > 1$ as $\alpha \downarrow 0$, the supercritical regime $\{\alpha \in (0, 1) : \nu(\alpha) > 1\}$ is an initial interval $(0, \alpha_c)$. Writing $\inf\{\alpha > 0 : \nu(\alpha) > 1\}$ (or $\inf\{\alpha > 0 : B(\alpha) > \mathbb{E}[D]\}$) therefore yields $0$ whenever $\nu > 1$; the intended critical threshold is the supremum $\sup\{\alpha \in (0, 1) : \nu(\alpha) > 1\}$ (equivalently $\inf\{\alpha \in (0, 1) : \nu(\alpha) \le 1\}$).
  2. **Zero-mass degrees in `rSet` vs. `rSetWeak` (`new.tex` line 793)**: In the proof of Corollary A.3, the empirical quantile sequence $\bar{\boldsymbol{r}}^{(n)}(\alpha)$ satisfies $(n_j / n)\bar{r}_j^{(n)}(\alpha) \to p_j \bar{r}_j(\alpha)$ for all $j \ge 1$, hence $\bar{r}_j^{(n)}(\alpha) \to \bar{r}_j(\alpha)$ whenever $p_j > 0$ (`rSetWeak`). However, when $\alpha = \mathbb{P}(D \ge k_\alpha)$ and a zero-mass degree $p_j = 0$ lies strictly between $k^{(n)}$ and $k_\alpha$, $\bar{r}_j^{(n)}(\alpha) = 1 \not\to 0 = \bar{r}_j(\alpha)$, so $\bar{\boldsymbol{r}}^{(n)}(\alpha)$ need not lie in literal `rSet`.
  3. **Finite-$n$ clamping in vertex removal (Section 1.3.2, `new.tex` line 213 vs. line 692)**: Section 1.3.2 removes $\lfloor n r_i^{(n)} p_i \rfloor$ degree-$i$ vertices (clamped to $n_i$), whereas Section 3.1 removes $\lfloor n_i r_i^{(n)} \rfloor$; both coincide asymptotically on `rSetWeak`.
- **Counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2303_16596.erratum_crit_sInf_eq_zero`, `erratum_crit_sInf_literal_eq_zero`, and `erratum_crit_sInf_pure3`.
  - `Papers.arxiv_2303_16596.erratum_empiricalTopRemovalSeq_not_mem_rSet`: on $p = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_3$ at $\alpha = 1/2$ with $n_1 = n + 3$ and $n_3 = n + 1$, $\bar{r}_2^{(n)}(1/2) = 1$ for every $n$ while $\bar{r}_2(1/2) = 0$.
- **Amended formalization**:
  - `barAlphaCrit`, `underAlphaCrit`, `alpha_lt_barAlphaCrit_iff`, `alpha_lt_underAlphaCrit_iff`.
  - `rSetWeak` sufficiency for Theorem A.2 (`GiantRemovedAsymptotics`), `clampedTargetRemovalSeq_mem_rSetWeak`, `empiricalTopRemovalSeq_mem_rSetWeak`, `empiricalBottomRemovalSeq_mem_rSetWeak`, and end-to-end Corollary A.3(1)–(2) (`TopBottomGiantAsymptotics`).

---

### 5. Definition C.1 and Proposition C.2: $\varepsilon$-Domain Endpoint and Chain-Rule Term

- **Source location**: `new.tex` line 947 (Definition C.1) and lines 1287–1293, 1304 (Proposition C.2).
- **Observation**:
  1. **Domain endpoint**: Shifting probability-weighted mass $\varepsilon$ from $k + l$ to $k$ sets $r_k^{k,l}(\varepsilon) = r_k + \varepsilon / p_k$ and $r_{k+l}^{k,l}(\varepsilon) = r_{k+l} - \varepsilon / p_{k+l}$. Keeping $r_k^{k,l}(\varepsilon) \le 1$ requires $\varepsilon \le p_k(1 - r_k)$ in addition to $\varepsilon \le p_{k+l} r_{k+l}$, so the valid interval is $[0, \min(p_k(1 - r_k), p_{k+l} r_{k+l})]$ (`epsMax`).
  2. **Chain-rule derivative of $\rho^{k,l}(\varepsilon)$**: Differentiating $\varepsilon(\eta_\varepsilon^k - \eta_\varepsilon^{k+l})$ with respect to $\varepsilon$ produces $(\eta_\varepsilon^k - \eta_\varepsilon^{k+l}) + \varepsilon(k\eta_\varepsilon^{k-1} - (k+l)\eta_\varepsilon^{k+l-1})\frac{\partial \eta_\varepsilon}{\partial \varepsilon}$. Line 1291 omitted the factor $\frac{\partial \eta_\varepsilon}{\partial \varepsilon}$ on the second term. Including it simplifies the derivative cleanly via the fixed-point balance identity to
     $$\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\rho(\boldsymbol{r}^{k,l}(\varepsilon)) = -\bigl(\mathbb{E}[D]\eta_\varepsilon - \mathbb{E}[D r_D^{k,l}(\varepsilon)]\bigr)\frac{\partial \eta_\varepsilon}{\partial \varepsilon} + \eta_\varepsilon^k(1 - \eta_\varepsilon^l) > 0,$$
     matching the $\varepsilon = 0$ derivative formula (`new.tex` line 1304) and remaining strictly positive across the entire valid $\varepsilon$-interval without restricting to small $\varepsilon$.
- **Counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2303_16596.epsTransform_domain_errata_counterexample`.
  - `Papers.arxiv_2303_16596.giantVertexProp_deriv_errata_counterexample`.
- **Amended formalization**:
  - `epsMax`, `isAlphaSeq_epsTransform`, `hasDerivWithinAt_giantVertexProp_epsTransform`, `rhoEpsDeriv_pos`, and `strictMonoOn_giantVertexProp_epsTransform`.

---

### 6. Theorem A.4: Non-Degeneracy for Strict Threshold Separation $\bar{\alpha}_c < \underline{\alpha}_c$

- **Source location**: `new.tex` line 441.
- **Observation**: For a deterministic $d$-regular degree law $p = \delta_d$ ($d \ge 3$), every vertex has the same degree, so top $\alpha$-removal and bottom $\alpha$-removal coincide ($\bar{\boldsymbol{r}}(\alpha) = \underline{\boldsymbol{r}}(\alpha)$) and $\bar{\alpha}_c = \underline{\alpha}_c = \frac{d - 2}{d - 1}$. Strict inequality $\bar{\alpha}_c < \underline{\alpha}_c$ holds whenever $\nu > 1$ and no single degree carries mass $1$ (`∀ d : ℕ, (p d).toReal < 1`).
- **Counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2303_16596.erratum_barAlphaCrit_eq_underAlphaCrit_pure3`: on $p = \delta_3$, $\nu = 2 > 1$ and $\bar{\alpha}_c = \underline{\alpha}_c = 1/2$.
- **Amended formalization**:
  - General weak inequality `barAlphaCrit_le_underAlphaCrit` (in `stochastic_comparison_alphaSeq`) and sharp strict inequality `barAlphaCrit_lt_underAlphaCrit` under `∀ d : ℕ, (p d).toReal < 1`.

---

### 7. Theorem A.6: Positive-Degree Support (`p 0 = q 0 = 0`)

- **Source location**: `new.tex` lines 500–506 and Appendix A (Lemma A.1, `new.tex` lines 1426–1435).
- **Observation**: Throughout Sections 1.3.2–3, the paper assumes minimum degree $\ge 1$ ($p_0 = 0$), and Appendix A (Lemma A.1, `new.tex` lines 1426–1435) only defines PMF $\varepsilon$-transformations for coordinates $k \ge 1$. If $p_0 > 0$ is allowed in Theorem A.6, shifting mass from degree $0$ to degree $1$ stochastically increases the degree distribution ($\boldsymbol{p} \preccurlyeq_{\mathrm{st}} \boldsymbol{q}$) while increasing the mean degree $\mathbb{E}[D]$ without creating branching edges ($j(j-2) = -1 < 0$ at $j = 1$), which can destroy supercriticality and strictly decrease $\rho_{\mathrm{CM}}$.
- **Counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2303_16596.erratum_stochDomPMF_zero_deg_counterexample`: for $p = \frac{7}{10}\delta_0 + \frac{1}{10}\delta_1 + \frac{2}{10}\delta_3 \preccurlyeq_{\mathrm{st}} q = \frac{8}{10}\delta_1 + \frac{2}{10}\delta_3$, $p$ is supercritical with $\rho_{\mathrm{CM}}(p) = 61/216 > 0$ whereas $q$ is subcritical with $\rho_{\mathrm{CM}}(q) = 0$.
- **Amended formalization**:
  - `rhoCM_le_of_stochDomPMF` proves the literal inequality $\rho_{\mathrm{CM}}(\boldsymbol{p}) \le \rho_{\mathrm{CM}}(\boldsymbol{q})$ (`new.tex` lines 502–504) under `p 0 = 0`, `q 0 = 0`, and finite first moment for $\boldsymbol{q}$ (without assuming `0 < p 1` or `0 < q 1`).
  - `stochastic_ordering_configuration_model` additionally deduces configuration-model giant-proportion convergence in probability (`TendstoInConfigProb`) via Janson–Łuczak (`new.tex` lines 482–494), retaining the standing positive-atom hypotheses `0 < p 1` and `0 < q 1` from `new.tex` line 483 (without which, e.g. at $\boldsymbol{p} = \delta_2$, $\rho_{\mathrm{CM}}(\delta_2) = 0$ whereas the largest cycle of a random $2$-regular configuration model has linear size $\Theta(n)$ with positive limiting probability).

## Source & Attribution

- **Title**: *Connectivity of random graphs after centrality-based vertex removal*
- **Author(s)**: Remco van der Hofstad, Manish Pandey
- **Copyright**: Copyright © 2024 Remco van der Hofstad, Manish Pandey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.16596 (`arXiv:2303.16596`); DOI: https://doi.org/10.1017/jpr.2023.106; Journal of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Reusable `PaperLib` Infrastructure

The formalization separates general reusable random-graph infrastructure (`PaperLib/`) from paper-specific definitions, theorems, counterexamples, and non-vacuity witnesses, organized across 18 leaf modules under `Papers/arxiv_2303_16596/` in `namespace Papers.arxiv_2303_16596`.

### Reusable `PaperLib` Modules (4 modules)

| Module | Contents | Axioms |
| --- | --- | --- |
| `PaperLib.Combinatorics.Graph.RootedMultigraph` | Quotient carrier `RootedMultigraphClass` ($\mathscr{G}_\star$) of connected locally finite rooted multigraphs (`TauCeti.Combinatorics.Graph` preserving self-loops and parallel-edge multiplicities), ultrametric $d_{\mathscr{G}_\star}(x,y) = (R+1)^{-1}$, Polish topology, König's lemma (`forall_ballSubgraph_isRootedMultigraphIso_iff`), ball indicators, component size `componentENCard`, and `invComponentCardBCF`. | Standard Lean axioms |
| `PaperLib.Probability.Combinatorics.LocalWeakConvergence` | Empirical rooted neighborhood law, `TendstoLocallyWeakly`, `TendstoLocallyInProb`, characterization via ball proportions (`tendstoLocallyWeakly_iff_forall_ball`, `tendstoLocallyInProb_iff_forall_bcf`), and implication `TendstoLocallyInProb.tendstoLocallyWeakly_of_countable`. | Standard Lean axioms |
| `PaperLib.Probability.Combinatorics.LocalComponentAsymptotics` | `Graph.maxComponentCard`, `Graph.componentCount`, Euler/handshaking component-count identity `sum_inv_ncard_connectedComponentOf`, expectation and probability giant-component upper bounds (`limsup_expected_maxComponentCard_div_le`, `tendsto_prob_maxComponentCard_div_le_one`), and normalized component-count convergence (`tendsto_expected_componentCount_div`, `tendsto_inProb_componentCount_div`). | Standard Lean axioms |
| `PaperLib.Probability.ConfigurationModel.GiantComponent` | Canonical half-edge pairing space `Configuration d`, induced multigraph `Configuration.toGraph`, uniform configuration-model law `configProb`, regularity predicate `IsRegularDegreeSeq`, generating functions `pmfPGF`/`pmfPGFDeriv`, extinction fixed point `halfEdgeExtinction`, `rhoCM`, and the Janson–Łuczak (2009) giant-component theorem `janson_luczak_giant_component`. | Standard Lean axioms |

### Paper-Specific Modules (`Papers/arxiv_2303_16596/`, 18 leaf modules)

| Module | Source Sections | Summary |
| --- | --- | --- |
| `Centrality.lean` | §1.2.1 | `IsCentralityMeasure`, `rawDegreeCentrality`, tie-broken degree rank `IsDegreeRankOrder`/`degreeRankCentrality`, `walkTransitionMatrix`, `pageRankVec` ($R_n = n \boldsymbol{\pi}_n$, $\boldsymbol{\pi}_n = \frac{1-c}{n}\boldsymbol{1}(I - cP)^{-1}$) and power-iteration series `pageRankVec_power_iteration`, finite-radius PageRank `finiteRadiusPageRankRaw`/`graphNormalizedFiniteRadiusPageRank`, `StrictlyLocalCentrality`, `constStrictlyLocalCentrality`, `degreeStrictlyLocalCentrality`, `finiteRadiusPageRankCentrality`, and `StrictlyLocalCentrality.evalClass`. |
| `CentralityContinuity.lean` | §1.3.1, §2.1–2.2 | Universe-polymorphic lift `liftRootedGraph` and `StrictlyLocalCentrality.evalClassUniv`, `killedGraph` $G(R, r)$, ball-transfer isomorphism `isRootedMultigraphIso_killedGraph_ballSubgraph`, continuous maps `killedClassSurv` and `killedClassOpt` into `Option RootedMultigraphClass`, and pullback functions `pullbackKilledOptBCF` and `pullbackKilledZeroBCF`. |
| `CentralityRemoval.lean` | §1.3.1, §2.2 | Unconditional `Option RootedMultigraphClass` convergence (`tendstoLocallyWeakly_killedOpt`, `tendstoLocallyInProb_killedOpt`), conditional limit law `killedCondLimitMeasure`, conditional local convergence in probability `tendstoLocallyInProb_killedGraph`, giant-component upper bounds (`tendsto_maxComponentCard_killedGraph_le_one`, `limsup_expected_maxComponentCard_killedGraph_div_le`), and component-count convergence (`tendsto_componentCount_killedGraph_div_inProb`, `tendsto_expected_componentCount_killedGraph_div`). |
| `CentralityRemovalCounterexamples.lean` | §1.3.1, §2.2 (Formalization notes 1–2) | Genuine-graph counterexamples `erratum_killedGraph_zero_survival`, `erratum_killedGraph_weakOnly_positive_survival`, and `erratum_giant_upperBound_weakOnly`. |
| `AlphaSequence.lean` | §1.3.2 | `DegreeConditions` and bridge `DegreeConditions.isRegularDegreeSeq`, `IsRemovalSeq`, `IsAlphaSeq`, `nuENNReal`/`nuReal`, `rSet` ($S(\boldsymbol{r})$), quantiles `topAlphaQuantile` ($k_\alpha$) and `bottomAlphaQuantile` ($l_\alpha$), and `topRemovalSeq` ($\bar{\boldsymbol{r}}(\alpha)$) / `bottomRemovalSeq` ($\underline{\boldsymbol{r}}(\alpha)$). |
| `ExplodedPGF.lean` | §1.3.2, §3.1, §3.3 | `betaParam` ($\beta_{\boldsymbol{r}}$), exploded degree law `explodedPMF`, PGF `genFun` ($g_{\boldsymbol{r}}$) and derivatives `genFunDeriv`/`genFunDeriv2`, `branchingPGF`, `uniqueness_of_eta`, `etaParam`, `IsAlphaSeq.etaParam_unique_Ioo`, `giantVertexProp` ($\rho(\boldsymbol{r})$), and `giantEdgeProp` ($e(\boldsymbol{r})$). |
| `GiantBounds.lean` | §1.3.2, §3.2 | Extinction lower bounds (`expectedDegRemoval_div_pmfMean_le_etaParam`, `IsAlphaSeq.expectedDegRemoval_div_pmfMean_lt_etaParam`, `IsAlphaSeq.alpha_div_pmfMean_bounds`), mean-value and quadratic bounds (`giantVertexProp_ge_mvt`, `giantVertexProp_le_mvt`, `giantVertexProp_le_sq_div_pmfMean`, `giantEdgeProp_le_sq_div_two_pmfMean`), positive correlation (`IsPositivelyCorrelatedWithDeg`, `isPositivelyCorrelatedWithDeg_topRemovalSeq`), repaired survival bounds (`IsAlphaSeq.giantVertexProp_lt_one_sub_alpha`, `IsAlphaSeq.giantVertexProp_le_of_positivelyCorrelated`, `giantVertexProp_topRemovalSeq_le`), and the $3$-regular counterexample `pure3_errata_counterexample`. |
| `GiantRemoved.lean` | §1.4.2, §3.1 | Exploded vertex carrier `ExplodedVert`, `explodedDeg`, uniform-law-preserving bijection `explodeConfigEquiv` (`configProb_explodeConfigEquiv`), and multigraph leaf-deletion isomorphism `explodedDeleteRedIso` with component vertex/edge accounting (`survivingInComp_eq_component_and_edges`, `componentEdgeCount_survivingInComp`). |
| `DegRemovalHypergeometric.lean` | §1.3.2, §3.1 | Degree removal sets `IsDegRemovalSet`, uniform conditional probability `degRemovalProb`, and permutation-averaged hypergeometric concentration (`sum_card_filter_perm_eq`, `sum_sq_card_filter_perm_le`, `hypergeometric_perm_chebyshev`). |
| `ExplodedRegularity.lean` | §1.3.2, §3.1 | Reindexing invariance (`largestComponentDegVertices_reindexVerts_of_lt`, `largestComponentEdges_reindexVerts_of_lt`), hypergeometric red-leaf concentration (`configProb_redInLargest_diff_le`), weak $\boldsymbol{r}$-set `rSetWeak`, regularity verification `isRegularDegreeSeq_explodedDeg` / `canon_exploded_regular`, and tie-vanishing `configProb_tie_tendsto`. |
| `GiantRemovedAsymptotics.lean` | §1.3.2, §3.1 | Uniform convergence `TendstoUnifDegRemoval`, supercritical and subcritical giant vertex and edge asymptotics (`giant_vertices_after_removal_supercritical`, `giant_vertices_after_removal_subcritical`, `giant_edges_after_removal_supercritical`, `giant_edges_after_removal_subcritical`), dichotomies, and `degRemovalProb_*` corollaries. |
| `EpsilonTransform.lean` | §3.3 | Left-moving `epsTransform` on `[0, epsMax p r k l]`, supercriticality preservation (`one_lt_nuENNReal_epsTransform`), implicit differentiation and strict decrease of $\eta_\varepsilon$ (`hasDerivWithinAt_etaEps`, `etaEpsDeriv_neg`, `continuousOn_etaEpsDeriv`, `exists_neg_lower_bound_etaEpsDeriv`, `strictAntiOn_etaEps`), derivatives and strict increase of $e^{k,l}(\varepsilon)$ and $\rho^{k,l}(\varepsilon)$ (`hasDerivWithinAt_giantEdgeProp_epsTransform`, `edgeEpsDeriv_pos`, `strictMonoOn_giantEdgeProp_epsTransform`, `hasDerivWithinAt_giantVertexProp_epsTransform`, `rhoEpsDeriv_pos`, `strictMonoOn_giantVertexProp_epsTransform`), and counterexamples `epsTransform_domain_errata_counterexample` and `giantVertexProp_deriv_errata_counterexample`. |
| `DegreeComparison.lean` | §1.3.2, §1.5, App. A | Stochastic orders `StochDomPMF` and `StochDomAlpha`, interval-overlap greedy transport `greedyTransport`, PMF $\varepsilon$-transformation `pmfEpsTransform` (`pmfEpsTransform_step`), `rhoCM_le_of_stochDomPMF`, `stochastic_ordering_configuration_model`, and `p 0 > 0` counterexample `erratum_stochDomPMF_zero_deg_counterexample`. |
| `TopBottomRemoval.lean` | §1.3.2 | Monotonicity of quantiles and `topRemovalSeq`/`bottomRemovalSeq` in degree and $\alpha$, piecewise-linear formulas (`pmf_mul_topRemovalSeq_eq`, `pmf_mul_bottomRemovalSeq_eq`), continuity on `(0, 1)` and left-limits at `1`, and strict decrease of $\nu_{\bar{\boldsymbol{r}}(\alpha)}$ and $\nu_{\underline{\boldsymbol{r}}(\alpha)}$ (`strictAntiOn_nuReal_topRemovalSeq`, `strictAntiOn_nuReal_bottomRemovalSeq`). |
| `AlphaCriticality.lean` | §1.3.2 | Repaired critical thresholds `barAlphaCrit` ($\bar{\alpha}_c$) and `underAlphaCrit` ($\underline{\alpha}_c$), threshold equivalences (`alpha_lt_barAlphaCrit_iff`, `barAlphaCrit_le_iff`, `alpha_lt_underAlphaCrit_iff`, `underAlphaCrit_le_iff`), criticality $\nu = 1$ (`nuReal_topRemovalSeq_barAlphaCrit`, `nuReal_bottomRemovalSeq_underAlphaCrit`), exact `PMF.pure 3` values (`barAlphaCrit_pure3`, `underAlphaCrit_pure3`), and proofs that the literal `sInf` formulas evaluate to `0` (`erratum_crit_sInf_eq_zero`, `erratum_crit_sInf_literal_eq_zero`, `erratum_crit_sInf_pure3`). |
| `StochasticOrderComparison.lean` | §1.3.2, §3.4, App. B | Finite $\varepsilon$-transformation chains (`alphaEpsChain`, `ValidAlphaEpsChain`), `etaParam_le_of_stochDomAlpha`, `giantVertexProp_le_of_stochDomAlpha`, `giantEdgeProp_le_of_stochDomAlpha`, `stochastic_comparison_alphaSeq`, strict gap `barAlphaCrit_lt_underAlphaCrit`, `erratum_barAlphaCrit_eq_underAlphaCrit_pure3`, `exists_delta_stochDomAlpha`, and general comparison `giantVertexProp_le_of_stochDomAlpha_general` / `giantEdgeProp_le_of_stochDomAlpha_general`. |
| `TopBottomGiantAsymptotics.lean` | §1.3.2, §3.1 | Removed-fraction limit `tendsto_card_degRemovalSet_div`, clamped target bridge (`clampedTargetRemovalSeq`, `floor_mul_clampedTargetRemovalSeq`, `clampedTargetRemovalSeq_mem_rSetWeak`), empirical quantile sequences (`empiricalTopRemovalSeq`, `empiricalBottomRemovalSeq`, `empiricalTopRemovalSeq_mem_rSetWeak`, `empiricalBottomRemovalSeq_mem_rSetWeak`, `erratum_empiricalTopRemovalSeq_not_mem_rSet`), and end-to-end phase transitions (`top_alpha_removal_giant_*`, `empirical_top_alpha_removal_giant_*`, `bottom_alpha_removal_giant_*`, `empirical_bottom_alpha_removal_giant_*`). |
| `JointWitnesses.lean` | All sections | Unconditional non-degenerate joint-hypothesis witnesses `local_centrality_joint_witness`, `configuration_model_joint_hypothesis_witness`, and `configuration_model_joint_asymptotics_witness`. |

## Source-to-Lean Correspondence Table

| Source Item (`new.tex`) | Label / Lines | Lean Declaration(s) |
| --- | --- | --- |
| Centrality measure | L35–37 | `IsCentralityMeasure` |
| Degree centrality | L41–48 | `rawDegreeCentrality`, `IsDegreeRankOrder`, `exists_isDegreeRankOrder`, `degreeRankCentrality` |
| PageRank & finite-radius PageRank | L53–96 | `walkTransitionMatrix`, `pageRankVec`, `pageRankVec_eq_unique`, `pageRankVec_power_iteration`, `graphNormalizedPageRank`, `finiteRadiusPageRankRaw`, `graphNormalizedFiniteRadiusPageRank`, `tendsto_finiteRadiusPageRankRaw`, `tendsto_graphNormalizedFiniteRadiusPageRank` |
| Strictly local centrality measure | L104–111 | `StrictlyLocalCentrality`, `constStrictlyLocalCentrality`, `degreeStrictlyLocalCentrality`, `finiteRadiusPageRankCentrality`, `StrictlyLocalCentrality.evalClass` |
| $r$-killed graph $G(R, r)$ | L149–152 | `killedGraph` |
| Continuity of vertex removal | Theorem A.1, L154–156 | `tendstoLocallyWeakly_killedOpt`, `tendstoLocallyInProb_killedOpt`, `killedCondLimitMeasure`, `tendstoLocallyInProb_killedGraph` |
| Upper bound on giant | Corollary A.1, L161–165 | `tendsto_maxComponentCard_killedGraph_le_one`, `limsup_expected_maxComponentCard_killedGraph_div_le` |
| Number of connected components | Corollary A.2, L170–179 | `tendsto_componentCount_killedGraph_div_inProb`, `tendsto_expected_componentCount_killedGraph_div` |
| Degree conditions | L188–196 | `DegreeConditions`, `DegreeConditions.isRegularDegreeSeq` |
| $\alpha$-sequence & vertex removal | L204–221 | `IsRemovalSeq`, `IsAlphaSeq`, `IsDegRemovalSet`, `clampedTargetRemovalSeq`, `floor_mul_clampedTargetRemovalSeq`, `tendsto_card_degRemovalSet_div` |
| $\boldsymbol{r}$-set $S(\boldsymbol{r})$ | L230–233 | `rSet`, `rSetWeak`, `rSet_subset_rSetWeak` |
| Giant after vertex removal | Theorem A.2, L258–281 | `giant_vertices_after_removal_supercritical`, `giant_vertices_after_removal_subcritical`, `giant_edges_after_removal_supercritical`, `giant_edges_after_removal_subcritical` |
| Top/bottom quantiles & $\alpha$-sequences | L289–321 | `topAlphaQuantile`, `bottomAlphaQuantile`, `topRemovalSeq`, `bottomRemovalSeq` |
| Highest/lowest $\alpha$-removal & $\bar{\alpha}_c, \underline{\alpha}_c$ | Corollary A.3, L327–396, L788–795 | `barAlphaCrit`, `underAlphaCrit`, `empiricalTopRemovalSeq_mem_rSetWeak`, `empiricalBottomRemovalSeq_mem_rSetWeak`, `top_alpha_removal_giant_supercritical`, `top_alpha_removal_giant_subcritical`, `bottom_alpha_removal_giant_supercritical`, `bottom_alpha_removal_giant_subcritical`, `empirical_top_alpha_removal_giant_supercritical`, `empirical_top_alpha_removal_giant_subcritical`, `empirical_bottom_alpha_removal_giant_supercritical`, `empirical_bottom_alpha_removal_giant_subcritical` |
| Bounds for proportion of giant | Theorem A.3, L404–427 | `giantVertexProp_ge_mvt`, `giantVertexProp_le_mvt`, `giantVertexProp_le_sq_div_pmfMean`, `giantEdgeProp_le_sq_div_two_pmfMean`, `IsPositivelyCorrelatedWithDeg`, `isPositivelyCorrelatedWithDeg_topRemovalSeq`, `IsAlphaSeq.giantVertexProp_lt_one_sub_alpha`, `IsAlphaSeq.giantVertexProp_le_of_positivelyCorrelated`, `giantVertexProp_topRemovalSeq_le` |
| Stochastically dominant sequences | L431–433 | `StochDomAlpha` |
| Comparison between $\alpha$-sequences | Theorem A.4, L435–442 | `stochastic_comparison_alphaSeq`, `barAlphaCrit_lt_underAlphaCrit` |
| General comparison on $[0, 1]^{\mathbb{N}}$ | Corollary A.4, L445–447 | `giantVertexProp_le_of_stochDomAlpha_general`, `giantEdgeProp_le_of_stochDomAlpha_general` |
| Exploded configuration model | Lemma A.1, L472–474 | `explodeConfigEquiv`, `configProb_explodeConfigEquiv` |
| Stochastic ordering in CM | Theorem A.6, L502–504 | `rhoCM_le_of_stochDomPMF`, `stochastic_ordering_configuration_model` |
| Continuity of centrality removal | Lemma B.1, L603–609 | `isRootedMultigraphIso_killedGraph_ballSubgraph`, `continuous_killedClassSurv`, `continuous_killedClassOpt` |
| Lower bound for $\eta_{\boldsymbol{r}}$ | Lemma C.1, L820–842 | `expectedDegRemoval_div_pmfMean_le_etaParam`, `IsAlphaSeq.expectedDegRemoval_div_pmfMean_lt_etaParam`, `IsAlphaSeq.alpha_div_pmfMean_bounds` |
| $\varepsilon$-transformation | Definition C.1, L940–949 | `epsTransform`, `epsMax` |
| Uniqueness of $\eta$ | Lemma C.2, L1020–1026 | `uniqueness_of_eta`, `IsAlphaSeq.etaParam_unique_Ioo` |
| $\eta_\varepsilon$ derivatives & bounds | Lemma C.4, Corollary C.1–C.2, L1178–1255 | `continuousOn_etaEps`, `hasDerivWithinAt_etaEps`, `etaEpsDeriv_neg`, `strictAntiOn_etaEps`, `continuousOn_etaEpsDeriv`, `exists_neg_lower_bound_etaEpsDeriv` |
| $e^{k,l}(\varepsilon)$ & $\rho^{k,l}(\varepsilon)$ derivatives | Proposition C.1–C.3, L1261–1385 | `hasDerivWithinAt_giantEdgeProp_epsTransform`, `edgeEpsDeriv_pos`, `strictMonoOn_giantEdgeProp_epsTransform`, `hasDerivWithinAt_giantVertexProp_epsTransform`, `rhoEpsDeriv_pos`, `strictMonoOn_giantVertexProp_epsTransform` |
| Stochastic ordering & $\varepsilon$-chains | Lemma C.5, L1388–1390 | `etaParam_le_of_stochDomAlpha`, `giantVertexProp_le_of_stochDomAlpha`, `giantEdgeProp_le_of_stochDomAlpha` |
| Excess $\varepsilon$-sequence | Lemma C.6, L1403–1405 | `exists_delta_stochDomAlpha` |
| PMF $\varepsilon$-transformation | Appendix A, Lemma A.1–A.2, L1426–1612 | `pmfEpsTransform`, `pmfEpsTransform_step`, `rhoCM_le_of_stochDomPMF` |

## Repaired Formalization Notes & Joint Witnesses

Seven mathematical subtleties in `arXiv:2303.16596v1` (boundary/mode hypotheses in local convergence after vertex removal, an algebraic sign slip in an expanded formula for $\rho(\boldsymbol{r})$, $\inf$ vs. $\sup$ in critical-threshold definitions and zero-mass degrees in `rSetWeak`, the upper endpoint and chain-rule term in $\varepsilon$-transformations, non-degeneracy for $\bar{\alpha}_c < \underline{\alpha}_c$, and positive-degree support `p 0 = q 0 = 0` in Theorem A.6) are amended in the formalization and paired with explicit counterexamples proved under standard Lean axioms. Full details and exact line references are documented in [Formalization Notes](#formalization-notes).
