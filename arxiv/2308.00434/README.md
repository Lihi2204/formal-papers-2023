# Monotonicity of Equilibria in Nonatomic Congestion Games

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Roberto Cominetti, Valerio Dose, and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`, DOI: `10.1016/j.ejor.2024.01.050`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2308_00434`.

## Source & Attribution

- **Title**: *Monotonicity of Equilibria in Nonatomic Congestion Games*
- **Author(s)**: Roberto Cominetti, Valerio Dose, Marco Scarsini
- **Copyright**: Copyright © 2023 Roberto Cominetti, Valerio Dose, Marco Scarsini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.00434 (`arXiv:2308.00434v2`); DOI: https://doi.org/10.1016/j.ejor.2024.01.050; arXiv cs.GT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all compiled definitions, propositions, theorems, lemmas, remarks, figures, and worked examples in `MonoFlows20240107.tex` (`arXiv:2308.00434v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero external axiomatizations.

Four minor statement discrepancies in the compiled source text are documented in [Formalization Notes](#formalization-notes) alongside explicit counterexamples on genuine carriers and sharp repaired theorems:
- Remark 14 (`remark4_erratum_counterexample`, `CongestionGame.strictMono_eqCost_and_active_load_of_strictMonoOn`),
- Theorem 12(c) reverse boundary inclusion (`thm6CounterexampleGame`, `CongestionGame.isSubregionBoundaryPoint_of_isSingleBreakPoint`),
- Remark 28 on Braess' network (`braessCRG_not_hasFixedVertexSequence`), and
- Theorem 27's routing converse (`thm11CounterexampleCRG_not_gameEquiv_of_isProductUnionGame`, `isEquivalentGame_isProductUnionGame_of_subsingleton`).

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2308_00434/Defs.lean) | Sec. 2, App. A | `CongestionGame`, Wardrop equilibria, Beckmann potential, active regimes, Definition 5 (`IsMES`), `IsSingletonGame`, `IsComonotonic`, Lemma 31 (`isComonotonic_iff_exists_monotone_sum`) |
| [`Continuity.lean`](Papers/arxiv_2308_00434/Continuity.lean) | Sec. 2, App. A | Proposition 1 (`eqCost_monotone_pairing`, `convexOn_minBeckmannValue`, `continuousOn_eqResourceCost`, `continuousOn_eqCost`), Remark 2 (`continuousOn_eqLoad_of_strictMonoOn`), Example 3 / Fisk's paradox (`fiskGame_paradox`, `fiskGame_not_hasMES`) |
| [`Dual.lean`](Papers/arxiv_2308_00434/Dual.lean) | Sec. 2, App. A | `hasDerivWithinAt_minBeckmannValue`, `hasDerivAt_minBeckmannValue`, Fukushima dual (`fukushimaDual`, `isMinOn_fukushimaDual_eqResourceCost`), Appendix A Fukushima dual optimality remark (`zero_mem_subdifferential_fukushimaDual` via `TauCeti.subdifferential`), `fiskGame_socialCost_paradox` |
| [`Singleton.lean`](Papers/arxiv_2308_00434/Singleton.lean) | Sec. 3 | Theorem 6 (`IsSingletonGame.hasMES`) via strictly increasing cost monotonicity and quadratic Tikhonov regularization (`perturbedGame`, `tendsto_perturbedGame_eqLoad_minNormEqLoad`) |
| [`Regimes.lean`](Papers/arxiv_2308_00434/Regimes.lean) | Sec. 4 | Definitions 9–10 (weak orders, cost ranking regions `Γ^≾`, cost classes, `costClassGame`), Theorem 12 (`isEquilibriumLoad_costClassGame`, `isComonotonic_on_costOrderRegion_of_unique`, `exists_isSingleBreakPoint_of_isSubregionBoundaryPoint`, `isSubregionBoundaryPoint_of_isSingleBreakPoint`), repaired Remark 14, and Section 4 remarks on cost-class equilibria and active-regime cardinality (`ncard_range_activeRegime_le_prod`, `ncard_range_activeRegime_le_two_of_two_strategies`) |
| [`RegimesExamples.lean`](Papers/arxiv_2308_00434/RegimesExamples.lean) | Sec. 4 | Comonotonicity failure remark (`not_isComonotonic_remark6Game`), Theorem 12(c) counterexample (`thm6CounterexampleGame`), Example 11 and Section 4 worked examples (affine and quadratic regions, break points, Remark 14 counterexample, `ncard_range_activeRegime_example3Game`) |
| [`ProductUnion.lean`](Papers/arxiv_2308_00434/ProductUnion.lean) | Sec. 5 | Constrained series-parallel / product-union operations (`productGame`, `unionGame`, `IsProductUnionGame`, `IsCarrierProductUnionGame`), Theorem 23 (`IsProductUnionGame.hasMES`, `IsProductUnionGame.eqCost_mono`) |
| [`ConstrainedRouting.lean`](Papers/arxiv_2308_00434/ConstrainedRouting.lean) | Sec. 5 | Constrained routing games (`ConstrainedRoutingGame` over `PaperLib.Combinatorics.MatrixTree.Directed.DirectedMultigraph`), `GameEquiv`, `IsEquivalentGame`, `GameEquiv.not_hasMES_of_load_drop` |
| [`SeriesParallelBypass.lean`](Papers/arxiv_2308_00434/SeriesParallelBypass.lean) | Sec. 5 | Inductive two-terminal series-parallel graphs (`IsSeriesParallelGraph`), `chainSPGraph`, Proposition 19 (`bypassCRG`, `exists_seriesParallel_commonOD_equiv`) |
| [`ProductUnionRouting.lean`](Papers/arxiv_2308_00434/ProductUnionRouting.lean) | Sec. 5 | Series-parallel walk splitting, routing conditions (ii) `HasFixedVertexSequence` and (iii) `HasEdgeExchangeClosure`, and path-splicing equivalence (`hasPathSplicingClosure_iff_hasEdgeExchangeClosure`) |
| [`CommonODReduction.lean`](Papers/arxiv_2308_00434/CommonODReduction.lean) | Sec. 5 | Super-source/super-sink common-OD reduction (`toCommonOD`, `toCommonODEquiv`) and parallel-link subnetwork characterizations (`HasParallelLinkSubnetwork`) |
| [`ProductUnionCongruence.lean`](Papers/arxiv_2308_00434/ProductUnionCongruence.lean) | Sec. 5 | Embedding transport (`gameEquivOfEmbedding`, `hasMES_of_embedding_equiv`) and congruence (`GameEquiv.product`, `GameEquiv.union`) |
| [`ProductUnionTheorem11.lean`](Papers/arxiv_2308_00434/ProductUnionTheorem11.lean) | Sec. 5 | Theorem 27 forward (`exists_commonOD_routing_equiv_of_isProductUnionGame`) and repaired single-commodity converse (`isEquivalentGame_isProductUnionGame_of_subsingleton`, `hasMES_of_subsingleton_of_seriesParallel_of_fixed_and_exchange`) |
| [`ProductUnionExamples.lean`](Papers/arxiv_2308_00434/ProductUnionExamples.lean) | Sec. 2, Sec. 5 | Example 4 / Braess Wheatstone network & Fig. 2(b) equilibrium regimes (`braessCRG`, `braessGame_not_hasMES`), Fisk embedded network example (`fiskEmbeddedCRG`, `fiskEmbeddedEquiv`), two-link series games (`IsTwoLinkSeriesGame`), Remark 28 clauses 1–2 |
| [`Theorem11Counterexample.lean`](Papers/arxiv_2308_00434/Theorem11Counterexample.lean) | Sec. 5, Sec. 6 | Bypass-Braess example (`bypassBraessCRG`), Remark 28 clause 3, Section 6 bypass recognition note (`sec6SingletonGame_bypassCRG_not_hasEdgeExchangeClosure`), and multi-commodity counterexample to the Theorem 27 converse (`thm11CounterexampleCRG_not_gameEquiv_of_isProductUnionGame`) |

## Upstream Carrier Reuse

- `DirectedMultigraph` from `PaperLib.Combinatorics.MatrixTree.Directed` serves as the multigraph carrier for all constrained routing games, series-parallel graphs, Braess' Wheatstone network, and Fisk's embedded network.
- `TauCeti.subdifferential` and `TauCeti.mem_subdifferential_coe_iff` from `TauCeti.Analysis.Convex.Subdifferential` are used directly for the Fukushima dual optimality characterization `0 ∈ ∂Ψ(τ̂)` in the Appendix A dual remark.

## Formalization Notes

This section records minor statement discrepancies identified while formalizing Roberto Cominetti, Valerio Dose, and Marco Scarsini, *"Monotonicity of Equilibria in Nonatomic Congestion Games"* (`arXiv:2308.00434v2`, `MonoFlows20240107.tex`). Each item is paired with a zero-`sorry` Lean 4 counterexample on genuine carriers under standard Lean axioms and a repaired theorem capturing the intended claim.

---

### 1. Remark 14 (strictly increasing costs and active resources; Section 4, `MonoFlows20240107.tex:1397–1404`)

**Source statement.** Remark 14 states that for strictly increasing costs, when the aggregate demand $\mu_{\mathcal{C}} = \sum_{h \in \mathcal{C}} \mu^h$ of a cost class $\mathcal{C}$ strictly increases within $\Gamma^{\precsim}$, "all their loads $x_r(\mu)$ [for $r \in \mathcal{R}_{\mathcal{C}}$] must strictly increase simultaneously."

**Observation.** A resource $r \in \mathcal{R}_{\mathcal{C}}$ with free-flow cost $c_r(0) > \lambda_{\mathcal{C}}(\mu)$ carries zero equilibrium load $x_r(\mu) = 0$. If $\mu_{\mathcal{C}}$ strictly increases while remaining below the activation threshold of $r$, then $x_r$ stays identically $0$, whereas every **active** resource of $\mathcal{G}_{\mathcal{C}}$ ($c_r(0) \le \lambda_{\mathcal{C}}(\mu_1)$) experiences a strict increase in equilibrium load.

**Formalization.**
- Counterexample (`Papers/arxiv_2308_00434/RegimesExamples.lean`): `Papers.arxiv_2308_00434.remark4_erratum_counterexample` on `example1Game` (`c_0(x) = x + 1`, `c_1(x) = x`, `c_2(x) = x + 2`) compares `μ₁ = ![0.1, 0.1]` and `μ₂ = ![0.25, 0.25]` in the purple region `example1Game.costOrderRegion allEquivRel`, where `eqLoad μ₁ 0 = 0` and `eqLoad μ₂ 0 = 0` despite strictly increasing costs and `∑ h, μ₁ h < ∑ h, μ₂ h`.
- Repaired statement (`Papers/arxiv_2308_00434/Regimes.lean`): `Papers.arxiv_2308_00434.CongestionGame.strictMono_eqCost_and_active_load_of_strictMonoOn` proves strict increase of the equilibrium cost `G.eqCost · h₀` and strict increase `G.eqLoad μ₁ r < G.eqLoad μ₂ r` for every active resource `r ∈ G.costClassResources rel C` with `G.cost r 0 ≤ G.eqCost μ₁ h₀`.

---

### 2. Theorem 12(c) (boundary between active-regime sub-regions; Section 4, `MonoFlows20240107.tex:1303–1310`)

**Source statement.** Theorem 12(c) asserts that for a singleton congestion game with strictly increasing costs and weak order $\precsim$, "the boundary between the sub-regions $\Gamma^{\precsim}_{\varrho}$ coincides with the points $\mu \in \Gamma^{\precsim}$ satisfying at least one of the linear equations $\sum_{h \in \mathcal{C}} \mu^h = \bar{\mu}$, where $\mathcal{C}$ is a cost class for $\precsim$ and $\bar{\mu}$ is a break point in the single-commodity game $\mathcal{G}_{\mathcal{C}}$."

**Observation.** The forward inclusion (every relative boundary point between sub-regions $\Gamma^{\precsim}_{\varrho}$ inside $\Gamma^{\precsim}$ satisfies $\sum_{h \in \mathcal{C}} \mu^h = \bar{\mu}$ for some cost class $\mathcal{C}$ and break point $\bar{\mu}$ of $\mathcal{G}_{\mathcal{C}}$) holds unconditionally. The reverse inclusion can fail when $\Gamma^{\precsim}$ constrains the set of demands so that aggregate class demands $\sum_{h \in \mathcal{C}} \mu'^h$ cannot vary locally into the lower-demand regimes of $\mathcal{G}_{\mathcal{C}}$ near $\bar{\mu}$.

**Formalization.**
- Counterexample (`Papers/arxiv_2308_00434/RegimesExamples.lean`): `Papers.arxiv_2308_00434.thm6CounterexampleGame` (two resources `c_0(x) = x + 1`, `c_1(x) = x + 2`, two commodities `S^0 = {{0}, {1}}`, `S^1 = {{1}}`) has `μ = ![1, 0] ∈ costOrderRegion allEquivRel` at the break point `∑ h, μ h = 1` of `G_C` (`isSingleBreakPoint_thm6CounterexampleGame`), yet `activeRegime` is constant across the entire region `costOrderRegion allEquivRel`, so `μ` is not a relative boundary point (`not_isSubregionBoundaryPoint_thm6CounterexampleGame`).
- Repaired statements (`Papers/arxiv_2308_00434/Regimes.lean`): `CongestionGame.exists_isSingleBreakPoint_of_isSubregionBoundaryPoint` proves the unconditional forward direction, and `CongestionGame.isSubregionBoundaryPoint_of_isSingleBreakPoint` proves the sharp converse under local variation of `∑ h ∈ C, μ' h` inside `G.costOrderRegion rel`.

---

### 3. Remark 28 (Braess' network routing conditions; Section 5, `MonoFlows20240107.tex:1781–1786`)

**Source statement.** Remark 28 states that "Braess' classical example in Figure 2 satisfies (ii) and (iii), but does not satisfy (i)."

**Observation.** In Braess' Wheatstone network (`braessCRG`), all routes share the common OD pair `(O, D)` and the graph has no parallel edges connecting the same pair of vertices, so condition (i) (`IsSeriesParallelGraph`) fails and condition (iii) (`HasEdgeExchangeClosure`) holds vacuously. However, the three routes `O → v₁ → v₂ → D`, `O → v₁ → D`, and `O → v₂ → D` visit different vertex sequences `[0, 1, 2, 3]`, `[0, 1, 3]`, and `[0, 2, 3]`, so condition (ii) (`HasFixedVertexSequence`) also fails.

**Formalization (`Papers/arxiv_2308_00434/ProductUnionExamples.lean`).**
- `Papers.arxiv_2308_00434.braessCRG_not_isSeriesParallelGraph` establishes $\neg$(i).
- `Papers.arxiv_2308_00434.braessCRG_not_hasFixedVertexSequence` establishes $\neg$(ii).
- `Papers.arxiv_2308_00434.braessCRG_hasEdgeExchangeClosure` establishes (iii).

---

### 4. Theorem 27 Converse (routing characterization of constrained series-parallel games; Section 5, `MonoFlows20240107.tex:1731–1779`)

**Source statement.** Theorem 27 proves that every constrained series-parallel (product-union) congestion game is equivalent to a common-OD constrained routing game satisfying conditions (i)–(iii), and asserts the converse: "Furthermore, every common-OD constrained routing game satisfying (i), (ii), (iii), is a constrained series-parallel congestion game."

**Observation.** The forward direction holds in full multi-commodity generality, and the converse holds in the single-commodity setting (`[Subsingleton H]`, where the single commodity's paths factor as a series product of parallel-link stages). In the multi-commodity setting (`|H| ≥ 2`), two commodities can share the same vertex sequence `[0, 1, 2]` on a series-parallel graph with independent edge-exchange closure while having overlapping allowed-edge sets (`HasCrossingPattern`) that cannot arise from product and union operations on singleton games.

**Formalization.**
- Forward direction (`Papers/arxiv_2308_00434/ProductUnionTheorem11.lean`): `Papers.arxiv_2308_00434.exists_commonOD_routing_equiv_of_isProductUnionGame` and `exists_commonOD_routing_equiv_of_isCarrierProductUnionGame`.
- Repaired single-commodity converse (`Papers/arxiv_2308_00434/ProductUnionTheorem11.lean`): `Papers.arxiv_2308_00434.isEquivalentGame_isProductUnionGame_of_subsingleton` and `hasMES_of_subsingleton_of_seriesParallel_of_fixed_and_exchange`.
- Multi-commodity counterexample (`Papers/arxiv_2308_00434/Theorem11Counterexample.lean`): `Papers.arxiv_2308_00434.thm11CounterexampleCRG` is a two-commodity common-OD constrained routing game on `chainSPGraph 1` satisfying conditions (i)–(iii) (`thm11CounterexampleCRG_isCommonOD`, `thm11CounterexampleCRG_isSeriesParallelGraph`, `thm11CounterexampleCRG_hasFixedVertexSequence`, `thm11CounterexampleCRG_hasEdgeExchangeClosure`, and `thm11CounterexampleCRG_hasPathSplicingClosure`), while `thm11CounterexampleCRG_not_gameEquiv_of_isProductUnionGame` proves that no product-union congestion game admits a `GameEquiv` from `thm11CounterexampleCRG.toCongestionGame`.
