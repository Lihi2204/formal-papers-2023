# Formalization of `arXiv:2310.17123`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `nofpp-submitted.tex` (`arXiv:2310.17123v1`, DOI
`10.1016/j.spa.2024.104413`, Alejandro F. Ramírez, Santiago Saglietti, and Lingyun Shao, *A
non-oriented first passage percolation model and statistical invariance by time reversal*). All
declarations below are verified under standard Lean axioms inside
`namespace Papers.arxiv_2310_17123`.

---

### Note 1: Remark 3.2 — Order-2 Dirichlet Beta Marginals

1. **Source location**: Section 3, Remark 3.2 (line 391 of `nofpp-submitted.tex`,
   `arXiv:2310.17123v1`):
   > "Whenever $M = 2$, we have that $U_i \sim \mathrm{Beta}(a_i, a_1 + a_2)$ and $U_2 = 1 - U_1$."
2. **Mathematical note**: For independent $W_1 \sim \Gamma(a_1, 1)$ and $W_2 \sim \Gamma(a_2, 1)$
   with $a_1, a_2 > 0$, the normalized ratio $U_1 = W_1 / (W_1 + W_2)$ has distribution
   $\mathrm{Beta}(a_1, a_2)$ with expectation $a_1 / (a_1 + a_2)$, whereas
   $\mathrm{Beta}(a_1, a_1 + a_2)$ has expectation $a_1 / (2 a_1 + a_2) \neq a_1 / (a_1 + a_2)$
   since $a_1 > 0$. Likewise, $U_2 = 1 - U_1 \sim \mathrm{Beta}(a_2, a_1)$ rather than
   $\mathrm{Beta}(a_2, a_1 + a_2)$. (In the proof of Proposition 3.3 on line 442, the manuscript
   uses the intended parameter pair $B^{(\varepsilon)} \sim \mathrm{Beta}(\varepsilon a_M,
   \varepsilon \sum_{j=1}^{M-1} a_j)$.)
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2310_17123.remark_3_2_counterexample` in
   `Papers/arxiv_2310_17123/BernoulliExp.lean` proves that for every $a_1 > 0$ and $a_2 > 0$,
   `(TauCeti.Probability.dirichletMeasure ![a₁, a₂]).map (fun u ↦ u 0) ≠ betaMeasure a₁ (a₁ + a₂)`.
4. **Formalized statement**:
   `Papers.arxiv_2310_17123.remark_3_2_repaired` in
   `Papers/arxiv_2310_17123/BernoulliExp.lean` proves that for all $a_1 > 0$ and $a_2 > 0$,
   $U_0 \sim \mathrm{Beta}(a_1, a_2)$, $U_1 \sim \mathrm{Beta}(a_2, a_1)$, and $U_1 = 1 - U_0$
   almost surely under $\mathcal{D}_2(a_1, a_2)$.

---

### Note 2: Section 5 — Divergence of the Example Edge-Weight Assignment

1. **Source location**: Section 5 (lines 548--560 of `nofpp-submitted.tex`, `arXiv:2310.17123v1`):
   > "Let us fix three parameters $a_1,a_2,a_3>0$. We give the weight $a_1+a_2+a_3$ to the edge
   > from $x^1_1$ to any vertex in layer $2$. ... given $j \in \{1,2,3\}$, for $2\le i \le 6$ we
   > give the weight $a_j$ to any outgoing edge from a vertex $x^i_k$ in layer $i$ to the $j$-th
   > vertex $x^{i+1}_j$ in layer $i+1$. Every outgoing edge from layer $7$ to $x^1_1$ or $y$ is
   > assigned the weight $(a_1+a_2+a_3)/2$. The edge from $y$ to $x^1_1$ has weight $a_1+a_2+a_3$,
   > while the edge from $x_1^1$ to $y$ has weight $(a_1+a_2+a_3)/2$. ... Notice that the
   > divergence condition $\text{div}({\bf a})=0$ is satisfied, where $\mathbf{a}$ denotes the
   > vector of all such edge weights."
2. **Mathematical note**: Let $S = a_1 + a_2 + a_3 > 0$. Under the weight assignment above,
   $\mathrm{div}(\mathbf{a})$ is non-zero at two sets of vertices:
   - **At $y$ and $x^1_1$ for every $a_1, a_2, a_3 > 0$**: vertex $y$ receives four incoming edges
     of weight $S / 2$ (three from $x^7_1, x^7_2, x^7_3$ and one from $x^1_1$), so its incoming
     weight sum is $4 \cdot (S / 2) = 2 S$, while its single outgoing edge $y \to x^1_1$ has weight
     $S$, giving $\mathrm{div}(\mathbf{a})(y) = 2 S - S = S > 0$ and
     $\mathrm{div}(\mathbf{a})(x^1_1) = (3 \cdot (S / 2) + S) - (3 S + S / 2) = -S < 0$.
   - **At layers $3, \dots, 7$ whenever $(a_1, a_2, a_3)$ is non-constant**: each vertex
     $x^{i+1}_j$ ($2 \le i \le 6$) receives weight $a_j$ along all three incoming edges from
     $x^i_1, x^i_2, x^i_3$ (incoming sum $3 a_j$), whereas its outgoing weight sum is
     $a_1 + a_2 + a_3 = S$, giving $\mathrm{div}(\mathbf{a})(x^{i+1}_j) = 3 a_j - S$.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2310_17123.literalSection5Weights_divergence_ne_zero` (together with
   `divergence_literalSection5Weights_y`, `divergence_literalSection5Weights_x1`, and
   `divergence_literalSection5Weights_layer_succ`) in `Papers/arxiv_2310_17123/LayeredGraph.lean`
   proves on the 20-vertex digraph of Figure 1 (`layeredReturnDigraph`) that for all
   $a_0, a_1, a_2 > 0$, `layeredReturnDigraph.divergence (literalSection5Weights a) .y ≠ 0` and
   `layeredReturnDigraph.divergence (literalSection5Weights a) .x1 ≠ 0`, and also
   `layeredReturnDigraph.divergence (literalSection5Weights a) (.layer 1 0) ≠ 0` whenever
   $3 a_0 \neq a_0 + a_1 + a_2$.
4. **Amended statements**:
   - **General theorem for arbitrary positive zero-divergence weights on Figure 1**:
     `Papers.arxiv_2310_17123.exists_layeredReturnDigraph_returnTime_coupling` and
     `Papers.arxiv_2310_17123.map_primalReturnTime_beEnvMeasure_eq` in
     `Papers/arxiv_2310_17123/LayeredReturnTime.lean` establish the Section 5 coupling and six-term
     minimum return-time formula (the dual return-time display in Section 5, lines 692--697) for
     every positive edge-weight family $\mathbf{a}$ on `layeredReturnDigraph` satisfying
     $\mathrm{div}(\mathbf{a}) = 0$.
   - **Explicit 3-parameter zero-divergence weight family**:
     `Papers.arxiv_2310_17123.balancedSection5Weights` in
     `Papers/arxiv_2310_17123/LayeredGraph.lean` assigns weight $2 S$ to $y \to x^1_1$ and cyclic
     Latin-square weights $a_{j + k}$ on $x^i_k \to x^{i+1}_j$ ($2 \le i \le 6$, which coincide with
     $a_j$ when $a_1 = a_2 = a_3$ via `balancedSection5Weights_layer_eq_of_const`), satisfies
     positivity and $\mathrm{div}(\mathbf{a}) = 0$ at all 20 vertices for all $a_1, a_2, a_3 > 0$
     (`divergence_balancedSection5Weights_eq_zero`), and instantiates the six-term return-time
     formula unconditionally in `exists_balancedSection5Weights_returnTime_coupling` and
     `map_primalReturnTime_balancedSection5Weights_eq`.

## Source & Attribution

- **Title**: *A non-oriented first passage percolation model and statistical invariance by time reversal*
- **Author(s)**: Alejandro F. Ramírez, Santiago Saglietti, Lingyun Shao
- **Copyright**: Copyright © 2024 Alejandro F. Ramírez, Santiago Saglietti, Lingyun Shao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.17123 (`arXiv:2310.17123`, `nofpp-submitted.tex`); DOI: https://doi.org/10.1016/j.spa.2024.104413 (*Stochastic Processes and their Applications*, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This directory formalizes every definition, remark, lemma, proposition, theorem, proof argument, and
example of `arXiv:2310.17123` in Lean 4 (`v4.36.0`, `module` system) strictly under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem`
axioms, and zero unproved external hypotheses (including direct proofs under standard Lean axioms of
both cited external results: Barraquand--Corwin `[BC17, Lemma 5.1]` and Sabot--Tournier
`[ST17, Lemma 3]`).

### Shared Prerequisite Modules (`PaperLib.Probability.RandomWalk.DirichletEnvironment`)

- `PaperLib/Probability/RandomWalk/DirichletEnvironment/Defs.lean`: directed edge bundles
  (`Digraph.Edge`, `Digraph.OutEdge`, `Digraph.InEdge`), reversal equivalences, vertex divergence
  (`Digraph.divergence`), quenched and annealed RWRE path laws (`ProbabilityTheory.quenchedLaw`,
  `ProbabilityTheory.annealedLaw`), and product Dirichlet environment measures
  (`ProbabilityTheory.dirichletEnvMeasure`).
- `PaperLib/Probability/RandomWalk/DirichletEnvironment/Basic.lean`: globally measurable
  Markov-Chain-Tree stationary vector (`ProbabilityTheory.stationaryVec`), Sabot--Tarrès
  time-reversed environment (`ProbabilityTheory.timeRevEnv`), walk reversal
  (`ProbabilityTheory.reverseArrowWalk`), and trajectory product telescoping.
- `PaperLib/Probability/RandomWalk/DirichletEnvironment/TimeReversal.lean`: proof under standard
  Lean axioms of Sabot--Tournier statistical reversibility (`[ST17, Lemma 3]`,
  `ProbabilityTheory.map_timeRevEnv_dirichletEnvMeasure` and
  `ProbabilityTheory.map_timeRevEnv_dirichletEnvMeasure_smul`), quenched and annealed
  closed-trajectory reversibility, and sharpness of the zero-divergence hypothesis.

### Paper Modules (`namespace Papers.arxiv_2310_17123`)

- `Papers/arxiv-2310.17123/BernoulliExp.lean`: Definition 2.1 ($\mathrm{Be}_M(\mathbf{p})$ and
  $\mathrm{Be\text{-}Exp}_M(\mathbf{a})$), Remark 3.2 marginal discrepancy and repair,
  Proposition 3.4 independence of Dirichlet vectors from total Gamma mass, and Lemma 3.5 exponential
  minimum/excess decomposition, additive reconstruction, and coordinate conditioning.
- `Papers/arxiv-2310.17123/DirichletLimit.lean`: Section 3 small-scale `-ε log` weak convergence of
  $\mathcal{D}_M(\varepsilon \mathbf{a})$ to $\mathrm{Be\text{-}Exp}_M(\mathbf{a})$
  (Proposition 3.3), `[BC17, Lemma 5.1]`, finite-scale Dirichlet stick-breaking block decomposition,
  and the recursive stick-breaking distributional identity for $\mathrm{Be\text{-}Exp}_M(\mathbf{a})$.
- `Papers/arxiv-2310.17123/Model.lean`: Section 2 generalized Bernoulli--Exponential FPP environment
  law $\mathbb{P}_{\mathrm{BE}}^{(\mathbf{a})}$, quenched walk and first passage times $T(x, y)$,
  bounded-length walk attainment, first-step Bellman equation, comparison with unrestricted walks,
  and measurability.
- `Papers/arxiv-2310.17123/ClosedLoop.lean`: closed-loop property, vertex-potential coboundary
  characterization under strong connectivity, closedness of the time-reversal balance locus,
  finite-$\varepsilon$ logarithmic balance, and deterministic closed-walk and return-time
  invariance.
- `Papers/arxiv-2310.17123/TimeReversalCoupling.lean`: Section 4 zero-temperature scaling,
  Lemma 4.1 sequential tightness, Prokhorov subsequential limit, Theorem 2.2 time-reversal coupling,
  distributional return-time invariance, non-degenerate asymmetric witness on `Fin 3`, and
  zero-divergence sharpness counterexample.
- `Papers/arxiv-2310.17123/LayeredGraph.lean`: Section 5 20-vertex seven-layer return digraph
  (Figure 1), strong connectivity, compiling counterexample showing non-zero divergence for the
  literal edge-weight assignment, and repaired 3-parameter zero-divergence weights.
- `Papers/arxiv-2310.17123/LayeredReturnWalks.lean`: Section 5 constrained primal and dual return
  walks and passage times $T_c(x^1_1, x^1_1)$, equivalence with return walks avoiding intermediate
  revisits to $x^1_1$, Bellman decompositions, measurability, and deterministic balance.
- `Papers/arxiv-2310.17123/LayeredReturnTime.lean`: almost-sure zero-weight dual paths from layer
  $7$ to $x^1_1$, agreement with the dual passage time to layer $7$ avoiding $x^1_1$, the explicit
  six-term minimum formula, and unconditional coupling and distributional identities.

## Source-to-Lean Correspondence

All paper declarations reside in `namespace Papers.arxiv_2310_17123` (abbreviated below by module).

| Paper Item | Source Location (`nofpp-submitted.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Generalized Bernoulli & Be-Exp laws (Def. 2.1) | Section 2, Definition 2.1 (ll. 284--303) | `genBernoulliMeasure`, `bernoulliExpMeasure`, `hasLaw_bernoulliExpMeasure` | `BernoulliExp.lean` |
| Be-Exp environment & FPP passage times $T(x,y)$ | Section 2 (ll. 306--322) | `beEnvMeasure`, `walkPassageTime`, `NonemptyWalk`, `firstPassageTime`, `sInf_walkPassageTime_arrowWalk`, `firstPassageTime_eq_inf'_outEdge` | `Model.lean` |
| Dual graph $\check{G}$, $\check{\mathbf{a}}$, and $\mathrm{div}$ | Section 2, reversed weights display (ll. 325--341) | `Digraph.reverse`, `Digraph.edgeRev`, `Digraph.revWeight`, `Digraph.divergence` | `DirichletEnvironment/Defs.lean` |
| Closed-loop property | Section 2 (ll. 341--347) | `edgeWalkSum`, `HasClosedLoopProperty`, `hasClosedLoopProperty_iff_exists_potential` | `ClosedLoop.lean` |
| Main coupling theorem (Thm. 2.2) | Section 2, Theorem 2.2 (ll. 351--368) | `exists_beEnvMeasure_timeRev_coupling`, `exists_beEnvMeasure_timeRev_coupling_of_reflTransGen`, `exists_hasLaw_beEnvMeasure_timeRev_coupling`, `walkPassageTime_reverseArrowWalk_eq`, `map_firstPassageTime_return_beEnvMeasure_eq` | `TimeReversalCoupling.lean`, `ClosedLoop.lean` |
| Dirichlet distribution $\mathcal{D}_M(\mathbf{a})$ | Section 3, Definition 3.1 (ll. 380--389) | `TauCeti.Probability.dirichletMeasure`, `TauCeti.Probability.dirichletNormalize` | `TauCeti` |
| Order-2 Beta marginals (Rem. 3.2) | Section 3, Remark 3.2 (l. 391) | `remark_3_2_counterexample`, `remark_3_2_repaired` | `BernoulliExp.lean` |
| Small-scale Dirichlet limit (Prop. 3.3 & `[BC17, Lem. 5.1]`) | Section 3, Proposition 3.3 (ll. 396--400, 434--464) | `tendsto_dirichletLogProbMeasure`, `tendsto_dirichletLogProbMeasure_seq`, `tendsto_betaLogProbMeasure`, `map_bernoulliExpStickCombine_prod` | `DirichletLimit.lean` |
| Independence of $U$ and $\sum W_j$ (Prop. 3.4) | Section 3, Proposition 3.4 (ll. 403--404) | `dirichletNormalize_indepFun_sum_of_hasLaw_gammaMeasure` | `BernoulliExp.lean` |
| Exponential min/excess & Be-Exp conditioning (Lem. 3.5) | Section 3, Lemma 3.5 (ll. 408--430) | `map_expMin_expExcess_pi_expMeasure`, `indepFun_expMin_expExcess`, `map_add_prod_expMeasure_bernoulliExpMeasure`, `cond_bernoulliExpMeasure_coord_eq_zero` | `BernoulliExp.lean` |
| RWRE / RWDE & Sabot--Tournier `[ST17, Lem. 3]` | Section 4, time-reversed environment display (ll. 475--497) | `ProbabilityTheory.quenchedLaw`, `ProbabilityTheory.annealedLaw`, `ProbabilityTheory.dirichletEnvMeasure`, `ProbabilityTheory.timeRevEnv`, `ProbabilityTheory.map_timeRevEnv_dirichletEnvMeasure_smul` | `DirichletEnvironment/{Defs,Basic,TimeReversal}.lean` |
| Rescaled environments & finite-$\varepsilon$ balance | Section 4, logarithmic balance display (ll. 499--516) | `envLogMap`, `upsilonPotential`, `upsilonTripleMap`, `upsilonMeasure`, `upsilonPotential_balance_of_mem_posSimplexEnv` | `TimeReversalCoupling.lean` |
| Tightness & Prokhorov limit (Lem. 4.1) | Section 4, Lemma 4.1 (ll. 519--540) | `isTightMeasureSet_upsilonMeasure_seq`, `exists_subseq_tendsto_upsilonProbMeasure` | `TimeReversalCoupling.lean` |
| 7-layer return graph & zero-divergence weights | Section 5, Fig. 1 (ll. 546--649) | `Section5Vertex`, `layeredReturnDigraph`, `transGen_layeredReturnDigraph`, `literalSection5Weights_divergence_ne_zero`, `balancedSection5Weights`, `divergence_balancedSection5Weights_eq_zero` | `LayeredGraph.lean` |
| Constrained return time $T_c(x^1_1, x^1_1)$ & 6-term formula | Section 5, dual return-time display (ll. 668--698) | `primalReturnTime`, `dualReturnTime`, `primalReturnTime_eq_sInf_isSimplePrimalReturnWalk`, `dualReturnTime_eq_sInf_isSimpleDualReturnWalk`, `ae_exists_zero_walk_layer5_to_x1_beEnvMeasure`, `dualSixTermMin`, `dualSixTermMin_eq_sInf_walk_layer5_avoiding_x1`, `ae_dualReturnTime_eq_dualSixTermMin_beEnvMeasure`, `exists_layeredReturnDigraph_returnTime_coupling`, `map_primalReturnTime_beEnvMeasure_eq`, `map_primalReturnTime_balancedSection5Weights_eq` | `LayeredReturnWalks.lean`, `LayeredReturnTime.lean` |

## Verification

```bash
lake build --no-ansi -q \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.Defs \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.Basic \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.TimeReversal \
  Papers.arxiv_2310_17123
lake exe runLinter --no-build \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.Defs \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.Basic \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.TimeReversal \
  Papers.arxiv_2310_17123
lake exe module-system \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.Defs \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.Basic \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.TimeReversal \
  Papers.arxiv_2310_17123
lake exe axioms --module \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.Defs \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.Basic \
  PaperLib.Probability.RandomWalk.DirichletEnvironment.TimeReversal \
  Papers.arxiv_2310_17123
```
