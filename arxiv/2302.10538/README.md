# Lasserre Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability

Lean 4 formalization of every compiled definition, construction, lemma, proposition, theorem, and corollary from *Lasserre Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability* (`arXiv:2302.10538`, published in *TheoretiCS*, 2024), all inside `namespace Papers.«arxiv-2302.10538»` and exported via [`Papers/arxiv-2302.10538.lean`](Papers/arxiv_2302_10538/).

## Source & Attribution

- **Title:** Lasserre Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability
- **Authors:** David E. Roberson, Tim Seppelt
- **Original copyright:** Copyright © 2024 the author(s)
- **Publication & source:** [arXiv:2302.10538](https://arxiv.org/abs/2302.10538) (`arXiv:2302.10538`), *TheoretiCS* (2024), DOI: [10.46298/theoretics.24.20](https://doi.org/10.46298/theoretics.24.20)
- **License:** Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer:** The original source paper is provided without warranties of any kind (CC BY 4.0 §5; see the [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapting and translating the mathematical definitions, statements, and proofs of the source paper into Lean 4.
- **Non-endorsement:** No endorsement by the original authors or publisher is implied.

## Formalization Notes

During formalization, four technical issues in `final-theoretics.tex` (`arXiv:2302.10538` / *TheoretiCS* 2024) were identified, witnessed with concrete counterexamples under standard Lean axioms, and proved in repaired form sufficient for all downstream theorems, alongside two minor typographic slips:

1. **Shifted PSD index bound in Appendix A (Lemma A.1 / `app:lasserre`, `final-theoretics.tex`):**
   Equations `(ao6)` and `(ao7)` print index bounds `|\alpha|, |\beta| \le 2t - 2`, under which $|\alpha + \beta + gh|$ can reach $4t - 3 > 2t$. Theorem `Papers.«arxiv-2302.10538».not_literal_ao6_counterexample` constructs an explicit level-$2$ Lasserre solution on $G = H = K_2$ failing the truncated `(ao6)` matrix with bound $2t - 2$. Restricting `(ao6)` and `(ao7)` to $|\alpha|, |\beta| \le t - 1$ yields the sharp equivalence `Papers.«arxiv-2302.10538».sharpMultisetLasserreEquiv_iff_lasserreEquiv` (Lemma A.1).
2. **Outer diagonal indices in label-lifting (`lem:inclusion-plus`, `final-theoretics.tex`):**
   The displayed permutation-lifting identity for $\widehat{\boldsymbol{F}^\sigma}$ writes outer diagonal series factors $\boldsymbol{I}^{t+1, s(\sigma(t))}$ and $\boldsymbol{I}^{2t+2, s(\sigma(2t))}$. Whenever $\sigma(t) \neq t$ (e.g., $t = 2$, $\boldsymbol{F} = \boldsymbol{J}_2$, $\sigma = (1\,2)$), those factors merge the repeated $(t+1)$-st label with an existing vertex, refuting the literal isomorphism (`Papers.«arxiv-2302.10538».not_literal_liftBilabelled_permAct_iso`). Using the intended diagonal factors $\boldsymbol{I}^{t+1, t}$ and $\boldsymbol{I}^{2t+2, 2t+1}$ (`diagLeft` and `diagRight`) restores the isomorphism (`Papers.«arxiv-2302.10538».liftBilabelled_permAct_iso`) and establishes `lem:inclusion-plus` and `lem:inclusion`.
3. **Self-loop guard in Minor Parallel Composition (Lemma 4.12 (1) / `lem:mppl`, `final-theoretics.tex`):**
   The unguarded statement $\boldsymbol{M}_1 \le \boldsymbol{P}_1 \land \boldsymbol{M}_2 \le \boldsymbol{P}_2 \implies \boldsymbol{M}_1 \odot \boldsymbol{M}_2 \le \boldsymbol{P}_1 \odot \boldsymbol{P}_2$ fails when contracting an edge collapses distinct labels onto an adjacent pair of the other factor, creating a self-loop while $\boldsymbol{P}_1 \odot \boldsymbol{P}_2$ is simple (`Papers.«arxiv-2302.10538».not_isMinor_atomicI_parallel_atomicA` shows $\boldsymbol{I}^{1,2} \odot \boldsymbol{A}^{1,2} \not\le \boldsymbol{A}^{1,2} \odot \boldsymbol{A}^{1,2}$). Assuming `(M₁.parallel M₂).IsSimple` gives the sharp repaired statement `Papers.«arxiv-2302.10538».isMinor_parallel_of_isMinor`, which suffices for Lemma 4.14 (`cl:bilabelled-minor-closed`) and Lemma 4.8 (`lem:minor-closed`).
4. **Self-loop guard in Minor Series Composition (Lemma 4.13 (1) / `lem:mpl`, `final-theoretics.tex`):**
   Analogously, unguarded series composition fails when gluing maps a contracted adjacent pair onto an edge of the other factor (`Papers.«arxiv-2302.10538».not_isMinor_series_contract_selfLoop`). Assuming `(M₁.series M₂).IsSimple` yields `Papers.«arxiv-2302.10538».isMinor_series_of_isMinor`, which suffices for all downstream results.
5. **Minor typographic slips and direct lower-bound construction:**
   In `final-theoretics.tex` (Section 2.4), $\rel_H(h',h')$ intends $\rel_H(h,h')$; in the proof of Lemma 4.17 (`lem:twt`), $\boldsymbol{F}$ intends $\boldsymbol{F}_i$ inside $\boldsymbol{I}^{j_i, t+j_i} \odot (\boldsymbol{K}_{j_i} \cdot \boldsymbol{F}_i \cdot \boldsymbol{K}_{j_i})$. For Theorem 4.7 (`thm:lower-bound`), rather than relying on an external homomorphism-distinguishing closure citation for $\mathcal{TW}_{3t-2}$, `LowerBoundCFI.lean` gives an explicit self-contained proof via untwisted and singly-twisted CFI graphs over $K_{3t}$.

## Module Overview

| Module | Summary |
| :--- | :--- |
| [`Papers/arxiv-2302.10538.lean`](Papers/arxiv_2302_10538/) | Thin root umbrella importing all 23 submodules |
| [`Bilabelled.lean`](Papers/arxiv_2302_10538/Bilabelled.lean) | Loop graphs, $(k,\ell)$-bilabelled graphs, series/parallel/permutation/swap/trace ops, homomorphism tensors, atomic graphs $\mathcal{A}_t$, classes $\mathcal{L}_t, \mathcal{L}_t^+$, `UnderlyingSimple` |
| [`Defs.lean`](Papers/arxiv_2302_10538/Defs.lean) | `clique3t_mem_underlyingLasserre` (`obs:lt-clique`), `SameRelType`, `IsPartialIso`, `LasserreSol`, `LasserreEquiv`, `LasserrePlusEquiv`, `SheraliAdamsSol`, `SheraliAdamsEquiv`, `IsSPlus`, `IsDNN`, `KIsomorphismMatrix`, `KIsomorphic`, `rem:complements` |
| [`LasserreSystems.lean`](Papers/arxiv_2302_10538/LasserreSystems.lean) | Appendix A multiset Lasserre system (`app:lasserre`), `not_literal_ao6_counterexample`, `KIsomorphismMatrix.card_eq_card`, `thm:lasserre-s+-iso`, `thm:lasserre-dnn-iso` |
| [`LinearMaps.lean`](Papers/arxiv_2302_10538/LinearMaps.lean) | Choi matrices, complete $\mathcal{K}$-preservation, `lem:mg-4.4`, `lem:mg-4.5`, `lem:mg-4.9`, `IsKIsomorphismMap`, `thm4.7`, `rem:num-vertices` |
| [`MatrixAlgebras.lean`](Papers/arxiv_2302_10538/MatrixAlgebras.lean) | Partially coherent algebras $\widehat{\mathcal{A}}_G^t$, $t$-adjacency algebras $\mathcal{A}_G^t$, `lem:mg-A.1`, `thm:partially-equivalent`, `thm:equivalent` |
| [`HomIndist.lean`](Papers/arxiv_2302_10538/HomIndist.lean) | Inner-product compatibility (`lem:ipc`), `thm:ipc`, `thm:hi-l`, `thm:hi-l-pos`, `thm:summary`, `thm:summary-pos` |
| [`SheraliAdamsLogic.lean`](Papers/arxiv_2302_10538/SheraliAdamsLogic.lean) | Counting logic $\mathsf{C}^t$, folklore $(t-1)$-WL refinement, Sherali–Adams ↔ WL ↔ $\mathsf{C}^t$ equivalence |
| [`SheraliAdamsTreewidth.lean`](Papers/arxiv_2302_10538/SheraliAdamsTreewidth.lean) | Treewidth span characterization, Dvořák's theorem, and full 4-way `thm:sa` (`sheraliAdamsEquiv_tfae`) |
| [`Bodlaender.lean`](Papers/arxiv_2302_10538/Bodlaender.lean) | `lem:bodlaender8`, `lem:bodlaender8pw`, treewidth $3t - 1$ bound for $\mathcal{L}_t^+$ (`lem:tw3t`), label-lifting `lem:inclusion-plus` & `lem:inclusion` |
| [`BilabelledMinors.lean`](Papers/arxiv_2302_10538/BilabelledMinors.lean) | Bilabelled minors (`def:bminor`), `ex:atomic-minor`, `lem:mul`, `lem:mll`, `lem:mppl` + `not_isMinor_atomicI_parallel_atomicA` |
| [`LasserreMinors.lean`](Papers/arxiv_2302_10538/LasserreMinors.lean) | `lem:mpl` + `not_isMinor_series_contract_selfLoop`, bilabelled minor closure of $\mathcal{L}_t$ and $\mathcal{L}_t^+$ (`cl:bilabelled-minor-closed`) |
| [`UnderlyingMinors.lean`](Papers/arxiv_2302_10538/UnderlyingMinors.lean) | Disjoint union and graph-minor closure of unlabelled graphs underlying $\mathcal{L}_t$ and $\mathcal{L}_t^+$ (`lem:minor-closed`) |
| [`OuterplanarClosure.lean`](Papers/arxiv_2302_10538/OuterplanarClosure.lean) | Forbidden-minor outerplanarity, expansion $\mathcal{OP}$ (`def:op`), closure properties (`lem:closure`), $\mathcal{L}_1 \subseteq \mathcal{OP}$ |
| [`OuterplanarGeneration.lean`](Papers/arxiv_2302_10538/OuterplanarGeneration.lean) | Edge subdivision (`lem:op-helper`), decomposition of $\mathcal{OP}$ (`lem:generation`), $\mathcal{L}_1 = \mathcal{OP}$ (`cor:op`, `lem:op`) |
| [`TreewidthInclusions.lean`](Papers/arxiv_2302_10538/TreewidthInclusions.lean) | `lem:pw`, `lem:tw2t`, `lem:twt`, `thm:main2`, `thm:main3`, and `fig:relationship` / `thm:main` upper-bound implications |
| [`LowerBoundCFI.lean`](Papers/arxiv_2302_10538/LowerBoundCFI.lean) | Self-contained CFI construction over $K_{3t}$ proving `thm:lower-bound` (`exists_nonempty_sheraliAdamsEquiv_not_lasserreEquiv`) |
| [`MTLogic.lean`](Papers/arxiv_2302_10538/MTLogic.lean) | $3t$-variable counting logic fragment $\mathsf{M}^t$ (`def:logicmt`) and sentence equivalence `MTEquiv` |
| [`MWLAlgorithm.lean`](Papers/arxiv_2302_10538/MWLAlgorithm.lean) | $t$-dimensional $\mathsf{mwl}$ refinement (`def:alg-mwl`), stabilization, and `MWLEquiv` |
| [`LPlusQuantumGraphs.lean`](Papers/arxiv_2302_10538/LPlusQuantumGraphs.lean) | $\mathcal{L}_t^+$-quantum graphs and `lem:dvo6` (`exists_lPlusQuantumGraph_of_mtFormula`) |
| [`MWLAndLogic.lean`](Papers/arxiv_2302_10538/MWLAndLogic.lean) | Local (`thm:l+logic`) and global (`thm:l+logic-global`) three-way equivalences between $\mathsf{mwl}$, $\mathcal{L}_t^+$, and $\mathsf{M}^t$ |
| [`PolyTimeMWL.lean`](Papers/arxiv_2302_10538/PolyTimeMWL.lean) | Boolean equivalence-matrix refinement implementing $\mathsf{mwl}$ (`mwlMatrixRun_correct`) |
| [`PolyTimeDecider.lean`](Papers/arxiv_2302_10538/PolyTimeDecider.lean) | Polynomial-time computability of `mwlDecider` and `thm:main5` (`lasserrePlusEquiv_inP`) |
| [`LevelOneCharacterization.lean`](Papers/arxiv_2302_10538/LevelOneCharacterization.lean) | `prop:l1plus`, `lem:connected`, `thm:main4`, `thm:main`, remaining `fig:relationship` inclusions, and non-degenerate witnesses on $K_3, K_4$ |

## Correspondence with Source Claims

| Source Label | Compiled Ref. (`final-theoretics.tex`) | Lean 4 Declaration(s) |
| :--- | :--- | :--- |
| `thm:main` | Theorem 1.1 | `lasserre_sheraliAdams_sandwiched_and_sharp` (`LevelOneCharacterization.lean`), `sheraliAdamsEquiv_3t_implies_lasserreEquiv`, `lasserreEquiv_implies_sheraliAdamsEquiv` |
| `thm:main2` | Theorem 1.2 | `minorClosed_lasserre_treewidth`, `homIndist_lasserre_equiv`, `treewidth_le_of_underlyingLasserre` (`TreewidthInclusions.lean`) |
| `thm:main3` | Theorem 1.3 | `minorClosed_lasserrePlus_treewidth`, `homIndist_lasserrePlus_equiv` (`TreewidthInclusions.lean`) |
| `fig:relationship` | Figure 1 (Section 1.1) | `underlyingLasserre_of_isOuterplanar`, `underlyingLasserrePlus_of_hasTreewidthLe_max`, `underlyingLasserre_of_hasPathwidthLe`, `underlyingLasserrePlus_of_hasTreewidthLe`, `underlyingLasserre_of_hasTreewidthLe`, `underlyingLasserrePlus_of_underlyingLasserre`, `hasTreewidthLe_of_underlyingLasserrePlus` |
| `thm:main5` | Theorem 1.4 | `lasserrePlusEquiv_inP` (`PolyTimeDecider.lean`) |
| `thm:main4` | Theorem 1.5 | `lasserreEquiv_one_iff_homIndist_isOuterplanar` (`LevelOneCharacterization.lean`) |
| `def:definition` | Section 2.3 | `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth` (`PaperLib.Combinatorics.GraphMinor.Treewidth`); `SimpleGraph.HasPathwidthLe` (`PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`) |
| `def:lasserre` (`lassere1`–`5`) | Section 2.4 | `LasserreSol`, `LasserreEquiv`, `LasserrePlusEquiv` (`Defs.lean`) |
| `thm:sa` | Theorem 2.8 | `sheraliAdamsEquiv_tfae`, `countingEquiv_iff_homIndistSimple_treewidth` (`SheraliAdamsTreewidth.lean`) |
| `thm:summary` | Theorem 3.1 | `lasserreEquiv_tfae`, `lasserreEquiv_simple_tfae` (`HomIndist.lean`) |
| `thm:summary-pos` | Theorem 3.2 | `lasserrePlusEquiv_tfae`, `lasserrePlusEquiv_simple_tfae` (`HomIndist.lean`) |
| `def:K-isomorphic` (`m1`–`m4`) | Section 3.1 | `KIsomorphismMatrix`, `KIsomorphic` (`Defs.lean`) |
| `rem:complements` | Section 3.1 | `kIsomorphic_compl_iff` (`Defs.lean`) |
| `def:atomic`, `obs:atomic` | Section 3.2 | `IsAtomic`, `atomicJ`, `atomicA`, `atomicI`, `isAtomic_atomicJ`, `isAtomic_atomicA`, `isAtomic_atomicI`, `isAtomic_parallel` (`Bilabelled.lean`) |
| `thm4.7` (`i1`–`i4`) | Theorem 3.5 | `IsKIsomorphismMap`, `isKIsomorphismMap_tfae` (`LinearMaps.lean`) |
| `rem:num-vertices` | Section 3.2 | `hsAdjoint_allOnes_eq_iff_isSumPreserving`, `isKIsomorphismMap_card_eq` (`LinearMaps.lean`), `KIsomorphismMatrix.card_eq_card` (`LasserreSystems.lean`) |
| `thm:lasserre-s+-iso` | Theorem 3.6 | `lasserreEquiv_iff_kIsomorphic_sPlus` (`LasserreSystems.lean`) |
| `thm:lasserre-dnn-iso` | Theorem 3.7 | `lasserrePlusEquiv_iff_kIsomorphic_dnn` (`LasserreSystems.lean`) |
| `def:pce`, `thm:partially-equivalent` | Section 3.4.1 / Theorem 3.9 | `partialCoherentAlgebra`, `PartialTEquiv`, `PartiallyTEquivalent`, `partiallyTEquivalent_iff_exists_isSPlusIsoMap` (`MatrixAlgebras.lean`) |
| `def:ce`, `thm:equivalent` | Section 3.4.2 / Theorem 3.11 | `adjacencyCoherentAlgebra`, `TEquiv`, `TEquivalent`, `tEquivalent_iff_exists_isDNNIsoMap` (`MatrixAlgebras.lean`) |
| `def:l-lplus` | Section 4 | `InLasserre`, `InLasserrePlus`, `UnderlyingSimple` (`Bilabelled.lean`) |
| `obs:lt-clique` | Section 4 | `clique3t_mem_underlyingLasserre` (`Defs.lean`) |
| `thm:hi-l`, `thm:hi-l-pos` | Theorems 4.2, 4.3 | `homIndistBilabelled_inLasserre_iff_partiallyTEquivalent`, `homIndistBilabelled_inLasserrePlus_iff_tEquivalent` (`HomIndist.lean`) |
| `lem:ipc`, `thm:ipc` | Lemma 4.4, Theorem 4.5 | `innerProductCompatible_inLasserre`, `innerProductCompatible_inLasserrePlus`, `homIndistBilabelled_iff_exists_sumPreserving_linearEquiv` (`HomIndist.lean`) |
| `lem:tw3t` | Lemma 4.6 | `hasTreewidthLe_of_inLasserrePlus`, `hasTreewidthLe_of_underlyingLasserrePlus`, `treewidth_le_of_underlyingLasserrePlus` (`Bodlaender.lean`) |
| `thm:lower-bound` | Theorem 4.7 | `exists_sheraliAdamsEquiv_not_lasserreEquiv`, `exists_nonempty_sheraliAdamsEquiv_not_lasserreEquiv` (`LowerBoundCFI.lean`) |
| `lem:minor-closed` | Lemma 4.8 | `underlyingLasserre_sum`, `underlyingLasserrePlus_sum`, `isMinorClosedPred_underlyingLasserre`, `isMinorClosedPred_underlyingLasserrePlus` (`UnderlyingMinors.lean`) |
| `lem:pw`, `lem:tw2t`, `lem:twt` | Lemmas 4.15, 4.16, 4.17 | `underlyingLasserre_of_hasPathwidthLe`, `underlyingLasserrePlus_of_hasTreewidthLe`, `underlyingLasserre_of_hasTreewidthLe` (`TreewidthInclusions.lean`) |
| `prop:l1plus` | Theorem 4.18 | `underlyingLasserrePlus_one_iff_hasTreewidthLe_two`, `underlyingLasserrePlus_one_iff_treewidth_le_two` (`LevelOneCharacterization.lean`) |
| `lem:op` | Theorem 4.19 | `underlyingLasserre_one_iff_isOuterplanar` (`OuterplanarGeneration.lean`) |
| `lem:connected` | Corollary 1 | `connected_iff_of_homIndist_lasserre_one`, `connected_iff_of_lasserreEquiv_one` (`LevelOneCharacterization.lean`) |
| `def:alg-mwl` | Section 5 | `mwlColor`, `mwlColorInf`, `MWLEquiv` (`MWLAlgorithm.lean`) |
| `def:logicmt` | Section 5 | `MTFormula`, `MTFormula.Eval`, `MTEquiv` (`MTLogic.lean`) |
| `thm:l+logic-global` | Theorem 5.3 | `mwlEquiv_homIndist_mtEquiv_tfae`, `lasserrePlusEquiv_mwl_mt_tfae` (`MWLAndLogic.lean`) |
| `app:lasserre` (`ao1`–`ao8`, Lemma) | Appendix A / Lemma A.1 | `SharpMultisetLasserreSol`, `SharpMultisetLasserreEquiv`, `sharpMultisetLasserreEquiv_iff_lasserreEquiv`, `not_literal_ao6_counterexample` (`LasserreSystems.lean`) |
| `lem:mg-4.4`, `lem:mg-4.9`, `lem:mg-4.5` | Lemmas 2.1, 2.2, 2.4 | `completely_kPreserving_tfae`, `mul_eq_of_cp_tp_unital_adjoint`, `mulVec_hadamard_eq_iff` (`LinearMaps.lean`) |
| `lem:mg-A.1` | Lemma 2.3 | `exists_unitary_conj_of_trace_preserving_starAlgEquiv` (`MatrixAlgebras.lean`) |
| `lem:bodlaender8`, `lem:bodlaender8pw` | Lemma 2.6 | `exists_treeDecomposition_card_eq_of_treewidth_le`, `exists_pathDecomposition_card_eq_of_pathwidth_le` (`Bodlaender.lean`) |
| `lem:inclusion-plus`, `lem:inclusion` | Appendix C | `liftBilabelled_permAct_iso`, `not_literal_liftBilabelled_permAct_iso`, `inLasserrePlus_liftBilabelled`, `inLasserre_liftBilabelled`, `underlyingLasserrePlus_mono`, `underlyingLasserre_mono` (`Bodlaender.lean`) |
| `def:bminor`, `ex:atomic-minor`, `lem:mul`, `lem:mll`, `lem:mppl` | Section 4.3 / Lemmas 4.10, 4.11, 4.12 | `BilabelledGraph.IsMinor`, `isAtomic_of_isMinor`, `isMinor_toSimpleGraph_of_bilabelledMinor`, `exists_bilabelledMinor_of_simpleGraph_isMinor`, `isMinor_parallel_of_isMinor`, `exists_parallel_iso_of_isMinor_parallel`, `not_isMinor_atomicI_parallel_atomicA` (`BilabelledMinors.lean`) |
| `lem:mpl`, `cl:bilabelled-minor-closed` | Lemmas 4.13, 4.14 | `isMinor_series_of_isMinor`, `exists_series_iso_of_isMinor_series`, `not_isMinor_series_contract_selfLoop`, `inLasserre_of_isMinor`, `inLasserrePlus_of_isMinor` (`LasserreMinors.lean`) |
| `def:op`, `lem:closure` | Appendix D / Lemma 4.21 | `expansion`, `InOP`, `InOP.swap`, `InOP.parallel_atomicI`, `InOP.parallel_atomicA`, `InOP.series` (`OuterplanarClosure.lean`) |
| `lem:op-helper`, `lem:generation`, `cor:op` | Lemmas 4.22, 4.23, Theorem 4.24 | `exists_subdivideEdge_isOuterplanar`, `op_generation`, `inLasserre_one_iff_inOP` (`OuterplanarGeneration.lean`) |
| `thm:l+logic`, `lem:dvo6` | Theorem 5.4, Lemma 5.5 | `mwlColorInf_eq_tfae` (`MWLAndLogic.lean`), `LPlusQuantumGraph`, `exists_lPlusQuantumGraph_of_mtFormula` (`LPlusQuantumGraphs.lean`) |
| Joint non-vacuity witnesses | — | `lasserrePlusEquiv_refl_completeGraph`, `nondegenerate_hierarchy_witnesses` (`LevelOneCharacterization.lean`), `exists_nonempty_sheraliAdamsEquiv_not_lasserreEquiv` (`LowerBoundCFI.lean`) |
