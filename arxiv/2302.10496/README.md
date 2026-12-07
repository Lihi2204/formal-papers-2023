# Spectra of Power Hypergraphs and Signed Graphs via Parity-Closed Walks (`arXiv:2302.10496v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, propositions, theorems, and corollaries of
`arXiv:2302.10496v1`, *"Spectra of power hypergraphs and signed graphs via parity-closed walks"*,
by Lixiang Chen, Edwin R. van Dam, and Changjiang Bu.

## Formalization Notes

### Source Notes and Boundary Clarifications for `arXiv:2302.10496v1`

This note records one literal boundary exception and three domain/representation clarifications
encountered while formalizing *"Spectra of power hypergraphs and signed graphs via parity-closed
walks"* (`arXiv:2302.10496v1`, `sp21feb.tex`) in Lean 4. All results across all 15 modules—including
invocations of `Hypermatrix.exists_hypermatrixDetPoly` and
`Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum` from `PaperLib.LinearAlgebra.NonnegativeTensor`—hold
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Proposition 6.1 (`sp21feb.tex`, lines 722–724) at $d = 0$

- **Paper statement**: *"Let $G$ be a graph and $d$ be even with $d \leq 2\varsigma$. Then the
  number of parity-closed walks of length $d$ in $G$ is
  $P_d(G) = \sum_{i=1}^{\varsigma} 2\mu_i(2)\sigma_i^d$."*
- **Issue at $d = 0$**: Because $0$ is even and $0 \leq 2\varsigma$ always holds, $d = 0$ falls
  within the literal hypotheses. However, $P_0(G) = |V(G)|$ counts trivial length-$0$ closed walks,
  whereas $\sum_{i=1}^{\varsigma} 2\mu_i(2)\sigma_i^0 = |V(G)| - \mu_0(2)$ omits the average
  multiplicity $\mu_0(2)$ of the eigenvalue $0$ across signed graphs on $G$. Whenever some signed
  graph on $G$ is singular (for example, $G = P_3$, where $|V| = 3$ and $\mu_0(2) = 1$), the two
  sides differ ($3 \neq 2$).
- **Resolution in Lean**:
  - `parityClosedWalkCount_eq_sum_pseudoMult_of_pos_even` in
    `Papers/arxiv_2302_10496/PseudoCharFun.lean` proves Proposition 6.1 unconditionally for all
    positive even walk lengths $d = 2\ell$ ($\ell \geq 1$, without needing the upper bound
    $2\ell \leq 2\varsigma$) under standard Lean axioms.
  - `parityClosedWalkCount_zero_eq_pseudoZeroMult_add` gives the exact $d = 0$ identity
    $P_0(G) = \mu_0(2) + \sum_{i=1}^{\varsigma} 2\mu_i(2)(\sigma_i^2)^0$, and
    `prop_6_1_counterexample_zero` formally verifies the $d = 0$ discrepancy on
    $P_3 = \mathrm{SimpleGraph.pathGraph}\ 3$.

### 2. Tacit Standing Positivity Hypotheses (Proposition 4.8 & Lemma 7.1)

- **Proposition 4.8 (`sp21feb.tex`, lines 640–645)**: Following Section 2.1 (`sp21feb.tex`,
  lines 138 and 161, where index sets are $[n] = \{1, \dots, n\}$ and traces $\mathrm{S}_d$ are
  indexed from $d \geq 1$), Proposition 4.8 is intended for nonempty graphs (`[Nonempty V]`) and
  positive moment orders (`1 ≤ d`), as formalized in `powerSpectralMoment_eq_powerMomentFormula`
  (`CoveringWalks.lean`). For completeness, `powerSpectralMoment_zero_ne_powerMomentFormula`
  records why $d = 0$ is excluded ($\mathcal{G}(0) = \emptyset$).
- **Lemma 7.1 (`sp21feb.tex`, lines 801–806)**: The ratio $P_{2\ell} / \rho(G)^{2\ell}$ divides by
  $\rho(G)^{2\ell}$; as used in the paper's proof (`sp21feb.tex`, line 809), positivity of $\rho(G)$
  requires the connected graph $G$ to have at least one edge (`[Nontrivial V]`), formalized in
  `tendsto_scaled_parityClosedWalkCount_spectralRadiusTotalMult` (`SpectralRadiusMult.lean`), with
  `lemma_7_1_counterexample_K1` witnessing failure on $K_1$ ($1 \neq 0$). Theorem 7.2
  (`algMultiplicity_powerSpectralRadius_eq`) and Proposition 7.3 part 1
  (`avgSignedMult_adjSpectralRadius_eq`) hold for all finite connected graphs $G$, including $K_1$.

### 3. Real Fractional Powers vs. Polynomial Identities (Theorem 6.2 & Corollary 6.3)

- **Theorem 6.2 (`sp21feb.tex`, lines 730–737) & Corollary 6.3 (`sp21feb.tex`, lines 755–757)**:
  In `ℝ[X]`, `pseudoCharPolyPow_eq_prod_signedCharpoly`, `pseudoCharPolyPow_cycleGraph`, and
  `pseudoCharPolyPow_of_iso_cycleGraph` formalize the exact polynomial identities
  $\beta(X)^{2^{|E|}} = \prod_{\pi \in \Pi} \phi_\pi(X)$ and
  $\beta(X)^{2^n} = \phi_G(X^2 - 2)^{2^{n-1}}$ unconditionally. For real-valued `pseudoCharFun`
  (defined via `Real.rpow`), `pseudoCharFun_eq_signedGeomMean_of_ge_spectralRadius`,
  `pseudoCharFun_of_iso_cycleGraph`, and `pseudoCharFun_cycleGraph` state the pointwise
  fractional-power and square-root identities on $[\rho(G), \infty)$ (resp. $[2, \infty)$), where all
  bases $x$, $x^2 - \sigma_i^2$, and $\phi_\pi(x)$ are nonnegative. Outside $[\rho(G), \infty)$,
  real fractional powers can differ under totalized `Real.rpow`, as witnessed by
  `pseudoCharFun_triangle_zero_ne_signedGeomMean` ($K_3$ at $x = 0$) and
  `pseudoCharFun_cycleGraph_four_neg_three` ($C_4$ at $x = -3$).

### 4. Lemma 2.3 Arc-Multiplicity Representation (`sp21feb.tex`, lines 252–257)

- **Labeled matrices and isomorphism classes**: `HypergraphMoments.lean` formalizes Lemma 2.3 over
  labeled Eulerian arc-multiplicity matrices `eulerianArcMults`
  (`hypergraphMomentCoeff_eq_sum_eulerianArcMults`, matching the fiber equations at
  `sp21feb.tex`, lines 609–620 in `CoveringWalks.lean`), and `BaseEulerianDigraphs.lean`
  additionally provides the equivalent digraph-isomorphism-class formulation
  `hypergraphMomentCoeff_eq_sum_eulerianDigraphClasses` over `eulerianDigraphClasses` (matching
  $D_f \cong D$ directly).

## Source & Attribution

- **Title**: *Spectra of power hypergraphs and signed graphs via parity-closed walks*
- **Author(s)**: Lixiang Chen, Edwin R. van Dam, Changjiang Bu
- **Copyright**: Copyright © 2024 Lixiang Chen, Edwin R. van Dam, Changjiang Bu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.10496 (`arXiv:2302.10496v1`); DOI: https://doi.org/10.1016/j.jcta.2024.105909; *Journal of Combinatorial Theory, Series A* **207** (2024), 105909.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2302_10496/Defs.lean` | Edge signings `EdgeSign`, vertex switching `switchSign`, `signedAdjMatrix`, `signedCharpoly`, `signedSpectralRadius`, squared signed-subgraph spectrum `signedSubgraphSqEigenvalues`, Vandermonde matrix `eigSqMatrix`. |
| `Papers/arxiv_2302_10496/WalkDefs.lean` | `ClosedWalkOfLength`, `IsParityClosedWalk`, `IsCoveringWalk`, counts $P_d(G)$, $c_d(G)$, $p_d(G)$, support subgraphs `ConnectedEdgeSubgraph`, isomorphism motifs `GraphMotif` ($\mathcal{G}(m)$), subgraph counts $N_G(\widehat{G})$. |
| `Papers/arxiv_2302_10496/PowerDefs.lean` | Power vertex set `PowerVert G k`, canonical `k`-power hypergraph `powerHypergraph G k`, normalized adjacency tensor `powerAdjTensor`/`powerAdjTensorC`, `powerCharpoly`, `powerSpectralMoment`, `powerSpectralRadius`, motif weight `powerMomentWeight`. |
| `Papers/arxiv_2302_10496/CharpolyDefs.lean` | Section 5 matrices `parityWalkMatrix` ($\mathrm{P}$), `motifCountVec` ($N$), `powerDiagMatrix` ($\mathrm{D}(k)$), multiplicity formulas `powerMultVec` ($\mu(k)$), `powerZeroMult` ($\mu_0(k)$), `pseudoMult` ($\mu(2)$), `pseudoZeroMult` ($\mu_0(2)$), linear systems. |
| `Papers/arxiv_2302_10496/HypergraphMoments.lean` | Lemma 2.1 (`shao_qi_hu_trace_formula_paper`), Lemma 2.2 (`best_theorem_paper`), hypergraph moment coefficient $c_d(\widehat{H})$, Lemma 2.3 (`hypergraphMomentCoeff_eq_sum_eulerianArcMults`), eq. (2.3) subgraph decomposition. |
| `Papers/arxiv_2302_10496/EulerianDigraphs.lean` | Base digraph map `D \mapsto D^*` (`restrictArcMult`, `liftArcMult`), Lemma 4.1 (`powerEulerian_arcMult_eq_of_mem_hyperedge`, `powerEulerian_core_arcMult`), injectivity, Lemma 4.2 (`isBalanced_restrictArcMult_of_mem_powerEulerianArcMults`, `outdeg_restrictArcMult_pos_of_mem_powerEulerianArcMults`). |
| `Papers/arxiv_2302_10496/BaseEulerianDigraphs.lean` | Digraph-isomorphism-class Lemma 2.3 (`hypergraphMomentCoeff_eq_sum_eulerianDigraphClasses`), Lemma 4.3 (`dvd_and_card_edgeFinset_le_of_mem_powerEulerianArcMults`, `powerEulerianArcMults_nonempty_iff`), spectral moment vanishing, eq. (2.5) (`powerSpectralMoment_eq_sum_graphMotif`), Lemma 4.4 (`coveringParityClosedWalkCount_eq_sum_baseEulerianArcMults`). |
| `Papers/arxiv_2302_10496/SpanningTrees.lean` | Core block determinant $\det(kI - J) = 2k^{k-3}$ (`det_sub_allOnes_core`) and Lemma 4.5 (`spanningTreeCount_ofArcMult_powerEulerian`) via block Schur complement. |
| `Papers/arxiv_2302_10496/CoveringWalks.lean` | Fiber cardinality & outdegree product (`sp21feb.tex`:609–620; `card_rootedFamiliesWithArcMult_powerEulerian`, `prod_outdeg_powerEulerian`), Lemma 4.6 (`hypergraphMomentCoeff_powerHypergraph_tree`), Lemma 4.7 (`hypergraphMomentCoeff_powerHypergraph_eq`), Proposition 4.8 (`powerSpectralMoment_eq_powerMomentFormula`). |
| `Papers/arxiv_2302_10496/PowerEigenvalues.lean` | Lemma 2.4 (`isEigenvalue_powerAdjTensorC_three_iff`, `isEigenvalue_powerAdjTensorC_of_four_le_iff`), containment $\mu^k \in \Sigma$ (`pow_mem_signedSubgraphSqEigenvalues_of_isEigenvalue`), $\rho(G^{(k)})^k = \rho(G)^2$ (`powerSpectralRadius_pow_eq_adjSpectralRadius_sq`). |
| `Papers/arxiv_2302_10496/PowerCharpoly.lean` | Theorem 5.1 (`powerMultVec_eq_orbitMultiplicity`, `powerZeroMult_eq_algMultiplicity_zero`, `powerCharpoly_eq_pow_mul_prod_orbitMultiplicity`, `exists_nat_eq_powerMultVec_and_powerCharpoly`, `powerCharpoly_eq_prod_natFloor`). |
| `Papers/arxiv_2302_10496/SignedWalks.lean` | Godsil–Gutman theorem (`matchingPoly_eq_avg_signedCharpoly`), Lemma 2.5 (`exists_balanced_spanning_subgraph_maxEigenvalue_le`), Lemma 2.6 (`signedSpectralRadius_le_adjSpectralRadius`, `signedSpectralRadius_eq_adjSpectralRadius_iff`), Theorem 3.1 (`parityClosedWalkCount_eq_avg_signedSpectralMoment`), `powerMomentFormula`. |
| `Papers/arxiv_2302_10496/PseudoCharFun.lean` | `pseudoCharFun` ($\beta(\lambda)$), `pseudoCharPolyPow`, Proposition 6.1 (`parityClosedWalkCount_eq_sum_pseudoMult_of_pos_even`, `prop_6_1_counterexample_zero`, `parityClosedWalkCount_zero_eq_pseudoZeroMult_add`), Theorem 6.2 (`pseudoCharPolyPow_eq_prod_signedCharpoly`, `pseudoCharFun_eq_signedGeomMean_of_ge_spectralRadius`, `pseudoCharFun_triangle_zero_ne_signedGeomMean`, `pseudoCharFun_eq_charpoly_iff_isAcyclic`), Corollary 6.4 (`signedGeomMean_le_matchingPoly`). |
| `Papers/arxiv_2302_10496/CyclePseudoChar.lean` | Corollary 6.3 (`signedCharpoly_pos_mul_negOneEdgeSign_cycleGraph`, `pseudoCharPolyPow_of_iso_cycleGraph`, `pseudoCharFun_of_iso_cycleGraph`, `pseudoCharFun_cycleGraph`, `pseudoCharFun_cycleGraph_four_neg_three`). |
| `Papers/arxiv_2302_10496/SpectralRadiusMult.lean` | Lemma 7.1 (`tendsto_scaled_parityClosedWalkCount_spectralRadiusTotalMult`, `lemma_7_1_counterexample_K1`), Theorem 7.2 (`algMultiplicity_powerSpectralRadius_eq`, `spectralRadiusTotalMult_eq`), Proposition 7.3 (`avgSignedMult_adjSpectralRadius_eq`, `exists_eigSqIdx_adjSpectralRadius_sq_and_pseudoMult_eq`). |

## Complete TeX-to-Lean Correspondence Table (23 / 23 Items)

| Paper Item | TeX Location | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Lemma 2.1 | `sp21feb.tex`:161–166 | `shao_qi_hu_trace_formula_paper`, `spectralMoment_eq_shaoQiHuTraceSum_paper` | `HypergraphMoments.lean` |
| Lemma 2.2 | `sp21feb.tex`:238–244 | `best_theorem_paper` (`DirectedMultigraph.IsBalanced.card_multiEulerianWalk_cast_eq`) | `HypergraphMoments.lean`, `Best.lean` |
| Lemma 2.3 | `sp21feb.tex`:252–257 | `hypergraphMomentCoeff_eq_sum_eulerianArcMults`, `hypergraphMomentCoeff_eq_sum_eulerianDigraphClasses` | `HypergraphMoments.lean`, `BaseEulerianDigraphs.lean` |
| Lemma 2.4 | `sp21feb.tex`:278–282 | `isEigenvalue_powerAdjTensorC_three_iff`, `isEigenvalue_powerAdjTensorC_of_four_le_iff` | `PowerEigenvalues.lean` |
| Lemma 2.5 | `sp21feb.tex`:288–290 | `exists_balanced_spanning_subgraph_maxEigenvalue_le` | `SignedWalks.lean` |
| Lemma 2.6 | `sp21feb.tex`:294–298 | `signedSpectralRadius_le_adjSpectralRadius`, `signedSpectralRadius_eq_adjSpectralRadius_iff` | `SignedWalks.lean` |
| Theorem 3.1 | `sp21feb.tex`:317–323 | `parityClosedWalkCount_eq_avg_signedSpectralMoment` | `SignedWalks.lean` |
| Lemma 4.1 | `sp21feb.tex`:389–393 | `powerEulerian_arcMult_eq_of_mem_hyperedge`, `powerEulerian_core_arcMult` | `EulerianDigraphs.lean` |
| Lemma 4.2 | `sp21feb.tex`:420–424 | `isBalanced_restrictArcMult_of_mem_powerEulerianArcMults`, `outdeg_restrictArcMult_pos_of_mem_powerEulerianArcMults` | `EulerianDigraphs.lean` |
| Lemma 4.3 | `sp21feb.tex`:445–447 | `dvd_and_card_edgeFinset_le_of_mem_powerEulerianArcMults`, `powerEulerianArcMults_nonempty_iff` | `BaseEulerianDigraphs.lean` |
| Lemma 4.4 | `sp21feb.tex`:492–495 | `coveringParityClosedWalkCount_eq_sum_baseEulerianArcMults` | `BaseEulerianDigraphs.lean` |
| Lemma 4.5 | `sp21feb.tex`:509–514 | `spanningTreeCount_ofArcMult_powerEulerian` | `SpanningTrees.lean` |
| Lemma 4.6 | `sp21feb.tex`:582–586 | `hypergraphMomentCoeff_powerHypergraph_tree` | `CoveringWalks.lean` |
| Lemma 4.7 | `sp21feb.tex`:595–600 | `hypergraphMomentCoeff_powerHypergraph_eq`, `motifHypergraphMomentCoeff_eq` | `CoveringWalks.lean` |
| Proposition 4.8 | `sp21feb.tex`:640–645 | `powerSpectralMoment_eq_powerMomentFormula` (plus `powerSpectralMoment_zero_ne_powerMomentFormula`) | `CoveringWalks.lean` |
| Theorem 5.1 | `sp21feb.tex`:698–705 | `powerCharpoly_eq_pow_mul_prod_orbitMultiplicity`, `exists_nat_eq_powerMultVec_and_powerCharpoly`, `powerCharpoly_eq_prod_natFloor` | `PowerCharpoly.lean` |
| Proposition 6.1 | `sp21feb.tex`:722–724 | `parityClosedWalkCount_eq_sum_pseudoMult_of_pos_even` (plus `prop_6_1_counterexample_zero`, `parityClosedWalkCount_zero_eq_pseudoZeroMult_add`) | `PseudoCharFun.lean` |
| Theorem 6.2 | `sp21feb.tex`:730–737 | `pseudoCharPolyPow_eq_prod_signedCharpoly`, `pseudoCharFun_eq_signedGeomMean_of_ge_spectralRadius`, `pseudoCharFun_triangle_zero_ne_signedGeomMean`, `pseudoCharPolyPow_eq_charpoly_pow_iff_isAcyclic`, `pseudoCharFun_eq_charpoly_iff_isAcyclic` | `PseudoCharFun.lean` |
| Corollary 6.3 | `sp21feb.tex`:755–757 | `pseudoCharPolyPow_of_iso_cycleGraph`, `pseudoCharFun_of_iso_cycleGraph`, `pseudoCharFun_cycleGraph`, `pseudoCharFun_cycleGraph_four_neg_three` | `CyclePseudoChar.lean` |
| Corollary 6.4 | `sp21feb.tex`:784–786 | `signedGeomMean_le_matchingPoly`, `pseudoCharFun_le_matchingPoly_of_ge_spectralRadius` | `PseudoCharFun.lean` |
| Lemma 7.1 | `sp21feb.tex`:801–806 | `tendsto_scaled_parityClosedWalkCount_spectralRadiusTotalMult` (plus `lemma_7_1_counterexample_K1`) | `SpectralRadiusMult.lean` |
| Theorem 7.2 | `sp21feb.tex`:851–854 | `algMultiplicity_powerSpectralRadius_eq`, `spectralRadiusTotalMult_eq` | `SpectralRadiusMult.lean` |
| Proposition 7.3 | `sp21feb.tex`:889–892 | `avgSignedMult_adjSpectralRadius_eq`, `exists_eigSqIdx_adjSpectralRadius_sq_and_pseudoMult_eq` | `SpectralRadiusMult.lean` |
