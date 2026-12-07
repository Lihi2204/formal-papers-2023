# Lasserre Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, construction, lemma, proposition, theorem, and corollary from *Lasserre Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability* (`arXiv:2302.10538v3`, published in *TheoretiCS*, 2024), all inside `namespace Papers.arxiv_2302_10538` across the 23 modules in [`Papers/arxiv_2302_10538/`](Papers/arxiv_2302_10538/).

## Source & Attribution

- **Title:** Lasserre Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability
- **Authors:** David E. Roberson, Tim Seppelt
- **Original copyright:** Copyright © 2024 the author(s)
- **Publication & source:** [arXiv:2302.10538v3](https://arxiv.org/abs/2302.10538v3) (`arXiv:2302.10538v3`), *TheoretiCS* (2024), DOI: [10.46298/theoretics.24.20](https://doi.org/10.46298/theoretics.24.20)
- **License:** Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer:** The original source paper is provided without warranties of any kind (CC BY 4.0 §5; see the [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / adaptation notice:** This directory contains an AI-generated Lean 4 formalization adapting and translating the mathematical definitions, statements, and proofs of the source paper into Lean 4.
- **Non-endorsement:** No endorsement by the original authors or publisher is implied.

## Formalization Notes

During formalization, three localized technical issues in `final-theoretics.tex` (`arXiv:2302.10538v3` / *TheoretiCS* 2024) were identified, witnessed with concrete counterexamples under standard Lean axioms, and proved in repaired form sufficient for all downstream theorems, alongside one minor subscript slip and a self-contained CFI lower-bound proof:

1. **Shifted PSD index bound in Appendix A (Lemma A.1 / `app:lasserre`, `final-theoretics.tex`):**
   Equations `(ao6)` and `(ao7)` (`final-theoretics.tex:1866-1869`) print index bounds $|\alpha|, |\beta| \le 2t - 2$, under which $|\alpha + \beta + gh|$ can reach $4t - 3 > 2t$. Theorem `Papers.arxiv_2302_10538.not_literal_ao6_counterexample` constructs an explicit level-$2$ Lasserre solution on $G = H = K_2$ failing the truncated `(ao6)` matrix with bound $2t - 2$. Restricting `(ao6)` and `(ao7)` to $|\alpha|, |\beta| \le t - 1$ yields the sharp equivalence `Papers.arxiv_2302_10538.sharpMultisetLasserreEquiv_iff_lasserreEquiv` (Lemma A.1).
2. **Self-loop guard in Minor Parallel Composition (Lemma 4.14 (1) / `lem:mppl`, `final-theoretics.tex`):**
   The unguarded statement $\boldsymbol{M}_1 \le \boldsymbol{P}_1 \land \boldsymbol{M}_2 \le \boldsymbol{P}_2 \implies \boldsymbol{M}_1 \odot \boldsymbol{M}_2 \le \boldsymbol{P}_1 \odot \boldsymbol{P}_2$ (`final-theoretics.tex:1177-1182`) fails when contracting an edge collapses distinct labels onto an adjacent pair of the other factor, creating a self-loop while $\boldsymbol{P}_1 \odot \boldsymbol{P}_2$ is simple (`Papers.arxiv_2302_10538.not_isMinor_atomicI_parallel_atomicA` shows $\boldsymbol{I}^{1,2} \odot \boldsymbol{A}^{1,2} \not\le \boldsymbol{A}^{1,2} \odot \boldsymbol{A}^{1,2}$). Assuming `(M₁.parallel M₂).IsSimple` gives the sharp repaired statement `Papers.arxiv_2302_10538.isMinor_parallel_of_isMinor`, which suffices for Lemma 4.16 (`cl:bilabelled-minor-closed`) and Lemma 4.9 (`lem:minor-closed`).
3. **Self-loop guard in Minor Series Composition (Lemma 4.15 (1) / `lem:mpl`, `final-theoretics.tex`):**
   Analogously, unguarded series composition (`final-theoretics.tex:1220-1225`) fails when gluing maps a contracted adjacent pair onto an edge of the other factor (`Papers.arxiv_2302_10538.not_isMinor_series_contract_selfLoop`). Assuming `(M₁.series M₂).IsSimple` yields `Papers.arxiv_2302_10538.isMinor_series_of_isMinor`, which suffices for all downstream results.
4. **Minor subscript slip and direct lower-bound construction:**
   In the proof of Lemma 4.19 (`lem:twt`, `final-theoretics.tex:1376`), $\boldsymbol{F}$ intends $\boldsymbol{F}_i$ inside $\boldsymbol{I}^{j_i, t+j_i} \odot (\boldsymbol{K}_{j_i} \cdot \boldsymbol{F}_i \cdot \boldsymbol{K}_{j_i})$. For Theorem 4.8 (`thm:lower-bound`), rather than relying on an external homomorphism-distinguishing closure citation for $\mathcal{TW}_{3t-2}$, `LowerBoundCFI.lean` gives an explicit self-contained proof via untwisted and singly-twisted CFI graphs over $K_{3t}$.

## Module Overview

| Module | Summary |
| :--- | :--- |
| [`Bilabelled.lean`](Papers/arxiv_2302_10538/Bilabelled.lean) | Loop graphs, $(k,\ell)$-bilabelled graphs, series/parallel/permutation/swap/trace ops, homomorphism tensors, atomic graphs $\mathcal{A}_t$ (Definition 3.5), classes $\mathcal{L}_t, \mathcal{L}_t^+$ (Definition 4.1), `UnderlyingSimple` |
| [`Defs.lean`](Papers/arxiv_2302_10538/Defs.lean) | `clique3t_mem_underlyingLasserre` (Observation 4.2), `SameRelType`, `IsPartialIso`, `LasserreSol`, `LasserreEquiv`, `LasserrePlusEquiv` (Definition 2.7), `SheraliAdamsSol`, `SheraliAdamsEquiv`, `IsSPlus`, `IsDNN`, `KIsomorphismMatrix`, `KIsomorphic` (Definition 3.3), complement invariance (Remark 3.4) |
| [`LasserreSystems.lean`](Papers/arxiv_2302_10538/LasserreSystems.lean) | Appendix A multiset Lasserre system (Lemma A.1), `not_literal_ao6_counterexample`, `KIsomorphismMatrix.card_eq_card` (Remark 3.7), Theorems 3.8 and 3.9 |
| [`LinearMaps.lean`](Papers/arxiv_2302_10538/LinearMaps.lean) | Choi matrices, complete $\mathcal{K}$-preservation, Lemmas 2.1, 2.2, 2.4, `IsKIsomorphismMap`, Theorem 3.6, Remark 3.7 |
| [`MatrixAlgebras.lean`](Papers/arxiv_2302_10538/MatrixAlgebras.lean) | Partially coherent algebras $\widehat{\mathcal{A}}_G^t$ (Definition 3.10), $t$-adjacency algebras $\mathcal{A}_G^t$ (Definition 3.12), Lemma 2.3, Theorems 3.11 and 3.13 |
| [`HomIndist.lean`](Papers/arxiv_2302_10538/HomIndist.lean) | Inner-product compatibility (Lemma 4.5), Theorem 4.6, Theorems 4.3 and 4.4, Theorems 3.1 and 3.2 |
| [`SheraliAdamsLogic.lean`](Papers/arxiv_2302_10538/SheraliAdamsLogic.lean) | Counting logic $\mathsf{C}^t$, folklore $(t-1)$-WL refinement, Sherali–Adams ↔ WL ↔ $\mathsf{C}^t$ equivalence (Theorem 2.8) |
| [`SheraliAdamsTreewidth.lean`](Papers/arxiv_2302_10538/SheraliAdamsTreewidth.lean) | Treewidth span characterization, Dvořák's theorem, and full 4-way Theorem 2.8 (`sheraliAdamsEquiv_tfae`) |
| [`Bodlaender.lean`](Papers/arxiv_2302_10538/Bodlaender.lean) | Lemma 2.6 (treewidth and pathwidth), treewidth $3t - 1$ bound for $\mathcal{L}_t^+$ (Lemma 4.7), auxiliary level-monotonicity lemmas supporting Figure 1 |
| [`BilabelledMinors.lean`](Papers/arxiv_2302_10538/BilabelledMinors.lean) | Bilabelled minors (Definition 4.10), Example 4.11, Lemmas 4.12, 4.13, 4.14 + `not_isMinor_atomicI_parallel_atomicA` |
| [`LasserreMinors.lean`](Papers/arxiv_2302_10538/LasserreMinors.lean) | Lemma 4.15 + `not_isMinor_series_contract_selfLoop`, bilabelled minor closure of $\mathcal{L}_t$ and $\mathcal{L}_t^+$ (Lemma 4.16) |
| [`UnderlyingMinors.lean`](Papers/arxiv_2302_10538/UnderlyingMinors.lean) | Disjoint union and graph-minor closure of unlabelled graphs underlying $\mathcal{L}_t$ and $\mathcal{L}_t^+$ (Lemma 4.9) |
| [`OuterplanarClosure.lean`](Papers/arxiv_2302_10538/OuterplanarClosure.lean) | Forbidden-minor outerplanarity, expansion $\mathcal{OP}$ (Definition 4.23), closure properties (Lemma 4.24), $\mathcal{L}_1 \subseteq \mathcal{OP}$ |
| [`OuterplanarGeneration.lean`](Papers/arxiv_2302_10538/OuterplanarGeneration.lean) | Edge subdivision (Lemma 4.25), decomposition of $\mathcal{OP}$ (Lemma 4.26), $\mathcal{L}_1 = \mathcal{OP}$ (Theorems 4.21 and 4.27) |
| [`TreewidthInclusions.lean`](Papers/arxiv_2302_10538/TreewidthInclusions.lean) | Lemmas 4.17, 4.18, 4.19, Theorems 1.2 and 1.3, and Figure 1 / Theorem 1.1 upper-bound implications |
| [`LowerBoundCFI.lean`](Papers/arxiv_2302_10538/LowerBoundCFI.lean) | Self-contained CFI construction over $K_{3t}$ proving Theorem 4.8 (`exists_nonempty_sheraliAdamsEquiv_not_lasserreEquiv`) |
| [`MTLogic.lean`](Papers/arxiv_2302_10538/MTLogic.lean) | $3t$-variable counting logic fragment $\mathsf{M}^t$ (Definition 5.2) and sentence equivalence `MTEquiv` |
| [`MWLAlgorithm.lean`](Papers/arxiv_2302_10538/MWLAlgorithm.lean) | $t$-dimensional $\mathsf{mwl}$ refinement (Definition 5.1), stabilization, and `MWLEquiv` |
| [`LPlusQuantumGraphs.lean`](Papers/arxiv_2302_10538/LPlusQuantumGraphs.lean) | $\mathcal{L}_t^+$-quantum graphs and Lemma 5.5 (`exists_lPlusQuantumGraph_of_mtFormula`) |
| [`MWLAndLogic.lean`](Papers/arxiv_2302_10538/MWLAndLogic.lean) | Local (Theorem 5.4) and global (Theorem 5.3) three-way equivalences between $\mathsf{mwl}$, $\mathcal{L}_t^+$, and $\mathsf{M}^t$ |
| [`PolyTimeMWL.lean`](Papers/arxiv_2302_10538/PolyTimeMWL.lean) | Boolean equivalence-matrix refinement implementing $\mathsf{mwl}$ (`mwlMatrixRun_correct`) |
| [`PolyTimeDecider.lean`](Papers/arxiv_2302_10538/PolyTimeDecider.lean) | Polynomial-time computability of `mwlDecider` and Theorem 1.4 (`lasserrePlusEquiv_inP`) |
| [`LevelOneCharacterization.lean`](Papers/arxiv_2302_10538/LevelOneCharacterization.lean) | Theorem 4.20, Corollary 4.22, Theorem 1.5, Theorem 1.1, remaining Figure 1 inclusions, and non-degenerate witnesses on $K_3, K_4$ |

## Correspondence with Source Claims

| Source Label | Compiled Ref. (`final-theoretics.tex`) | Lean 4 Declaration(s) |
| :--- | :--- | :--- |
| `thm:main` | Theorem 1.1 | `lasserre_sheraliAdams_sandwiched_and_sharp` (`LevelOneCharacterization.lean`), `sheraliAdamsEquiv_3t_implies_lasserreEquiv`, `lasserreEquiv_implies_sheraliAdamsEquiv` |
| `thm:main2` | Theorem 1.2 | `minorClosed_lasserre_treewidth`, `homIndist_lasserre_equiv`, `treewidth_le_of_underlyingLasserre` (`TreewidthInclusions.lean`) |
| `thm:main3` | Theorem 1.3 | `minorClosed_lasserrePlus_treewidth`, `homIndist_lasserrePlus_equiv` (`TreewidthInclusions.lean`) |
| `fig:relationship` | Figure 1 (Section 1.1) | `underlyingLasserre_of_isOuterplanar`, `underlyingLasserrePlus_of_hasTreewidthLe_max`, `underlyingLasserre_of_hasPathwidthLe`, `underlyingLasserrePlus_of_hasTreewidthLe`, `underlyingLasserre_of_hasTreewidthLe`, `underlyingLasserrePlus_of_underlyingLasserre`, `hasTreewidthLe_of_underlyingLasserrePlus`, `underlyingLasserre_mono`, `underlyingLasserrePlus_mono` |
| `thm:main5` | Theorem 1.4 | `lasserrePlusEquiv_inP` (`PolyTimeDecider.lean`) |
| `thm:main4` | Theorem 1.5 | `lasserreEquiv_one_iff_homIndist_isOuterplanar` (`LevelOneCharacterization.lean`) |
| `lem:mg-4.4`, `lem:mg-4.9`, `lem:mg-4.5` | Lemmas 2.1, 2.2, 2.4 | `completely_kPreserving_tfae`, `mul_eq_of_cp_tp_unital_adjoint`, `mulVec_hadamard_eq_iff` (`LinearMaps.lean`) |
| `lem:mg-A.1` | Lemma 2.3 | `exists_unitary_conj_of_trace_preserving_starAlgEquiv` (`MatrixAlgebras.lean`) |
| `def:definition` | Definition 2.5 (Section 2.3) | `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.HasTreewidthLe`, `SimpleGraph.treewidth` (`PaperLib.Combinatorics.GraphMinor.Treewidth`); `SimpleGraph.HasPathwidthLe` (`PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`) |
| `lem:bodlaender8`, `lem:bodlaender8pw` | Lemma 2.6 (Section 2.3) | `exists_treeDecomposition_card_eq_of_treewidth_le`, `exists_pathDecomposition_card_eq_of_pathwidth_le` (`Bodlaender.lean`) |
| `def:lasserre` (`lassere1`–`5`) | Definition 2.7 (Section 2.4) | `LasserreSol`, `LasserreEquiv`, `LasserrePlusEquiv` (`Defs.lean`) |
| `thm:sa` | Theorem 2.8 (Section 2.4) | `sheraliAdamsEquiv_tfae`, `countingEquiv_iff_homIndistSimple_treewidth` (`SheraliAdamsTreewidth.lean`) |
| `thm:summary` | Theorem 3.1 | `lasserreEquiv_tfae`, `lasserreEquiv_simple_tfae` (`HomIndist.lean`) |
| `thm:summary-pos` | Theorem 3.2 | `lasserrePlusEquiv_tfae`, `lasserrePlusEquiv_simple_tfae` (`HomIndist.lean`) |
| `def:K-isomorphic` (`m1`–`m4`) | Definition 3.3 (Section 3.1) | `KIsomorphismMatrix`, `KIsomorphic` (`Defs.lean`) |
| `rem:complements` | Remark 3.4 (Section 3.1) | `kIsomorphic_compl_iff` (`Defs.lean`) |
| `def:atomic`, `obs:atomic` | Definition 3.5 (Section 3.2) | `IsAtomic`, `atomicJ`, `atomicA`, `atomicI`, `isAtomic_atomicJ`, `isAtomic_atomicA`, `isAtomic_atomicI`, `isAtomic_parallel` (`Bilabelled.lean`) |
| `thm4.7` (`i1`–`i4`) | Theorem 3.6 (Section 3.2) | `IsKIsomorphismMap`, `isKIsomorphismMap_tfae` (`LinearMaps.lean`) |
| `rem:num-vertices` | Remark 3.7 (Section 3.2) | `hsAdjoint_allOnes_eq_iff_isSumPreserving`, `isKIsomorphismMap_card_eq` (`LinearMaps.lean`), `KIsomorphismMatrix.card_eq_card` (`LasserreSystems.lean`) |
| `thm:lasserre-s+-iso` | Theorem 3.8 (Section 3.3) | `lasserreEquiv_iff_kIsomorphic_sPlus` (`LasserreSystems.lean`) |
| `thm:lasserre-dnn-iso` | Theorem 3.9 (Section 3.3) | `lasserrePlusEquiv_iff_kIsomorphic_dnn` (`LasserreSystems.lean`) |
| `def:pce`, `thm:partially-equivalent` | Definition 3.10, Theorem 3.11 (Section 3.4.1) | `partialCoherentAlgebra`, `PartialTEquiv`, `PartiallyTEquivalent`, `partiallyTEquivalent_iff_exists_isSPlusIsoMap` (`MatrixAlgebras.lean`) |
| `def:ce`, `thm:equivalent` | Definition 3.12, Theorem 3.13 (Section 3.4.2) | `adjacencyCoherentAlgebra`, `TEquiv`, `TEquivalent`, `tEquivalent_iff_exists_isDNNIsoMap` (`MatrixAlgebras.lean`) |
| `def:l-lplus` | Definition 4.1 (Section 4) | `InLasserre`, `InLasserrePlus`, `UnderlyingSimple` (`Bilabelled.lean`) |
| `obs:lt-clique` | Observation 4.2 (Section 4) | `clique3t_mem_underlyingLasserre` (`Defs.lean`) |
| `thm:hi-l`, `thm:hi-l-pos` | Theorems 4.3, 4.4 (Section 4) | `homIndistBilabelled_inLasserre_iff_partiallyTEquivalent`, `homIndistBilabelled_inLasserrePlus_iff_tEquivalent` (`HomIndist.lean`) |
| `lem:ipc`, `thm:ipc` | Lemma 4.5, Theorem 4.6 (Section 4) | `innerProductCompatible_inLasserre`, `innerProductCompatible_inLasserrePlus`, `homIndistBilabelled_iff_exists_sumPreserving_linearEquiv` (`HomIndist.lean`) |
| `lem:tw3t` | Lemma 4.7 (Section 4.1) | `hasTreewidthLe_of_inLasserrePlus`, `hasTreewidthLe_of_underlyingLasserrePlus`, `treewidth_le_of_underlyingLasserrePlus` (`Bodlaender.lean`) |
| `thm:lower-bound` | Theorem 4.8 (Section 4.1) | `exists_sheraliAdamsEquiv_not_lasserreEquiv`, `exists_nonempty_sheraliAdamsEquiv_not_lasserreEquiv` (`LowerBoundCFI.lean`) |
| `lem:minor-closed` | Lemma 4.9 (Section 4.2) | `underlyingLasserre_sum`, `underlyingLasserrePlus_sum`, `isMinorClosedPred_underlyingLasserre`, `isMinorClosedPred_underlyingLasserrePlus` (`UnderlyingMinors.lean`) |
| `def:bminor`, `ex:atomic-minor`, `lem:mul`, `lem:mll`, `lem:mppl` | Definition 4.10, Example 4.11, Lemmas 4.12, 4.13, 4.14 (Section 4.2) | `BilabelledGraph.IsMinor`, `isAtomic_of_isMinor`, `isMinor_toSimpleGraph_of_bilabelledMinor`, `exists_bilabelledMinor_of_simpleGraph_isMinor`, `isMinor_parallel_of_isMinor`, `exists_parallel_iso_of_isMinor_parallel`, `not_isMinor_atomicI_parallel_atomicA` (`BilabelledMinors.lean`) |
| `lem:mpl`, `cl:bilabelled-minor-closed` | Lemmas 4.15, 4.16 (Section 4.2) | `isMinor_series_of_isMinor`, `exists_series_iso_of_isMinor_series`, `not_isMinor_series_contract_selfLoop`, `inLasserre_of_isMinor`, `inLasserrePlus_of_isMinor` (`LasserreMinors.lean`) |
| `lem:pw`, `lem:tw2t`, `lem:twt` | Lemmas 4.17, 4.18, 4.19 (Section 4.3) | `underlyingLasserre_of_hasPathwidthLe`, `underlyingLasserrePlus_of_hasTreewidthLe`, `underlyingLasserre_of_hasTreewidthLe` (`TreewidthInclusions.lean`) |
| `prop:l1plus` | Theorem 4.20 (Section 4.4) | `underlyingLasserrePlus_one_iff_hasTreewidthLe_two`, `underlyingLasserrePlus_one_iff_treewidth_le_two` (`LevelOneCharacterization.lean`) |
| `lem:op` | Theorem 4.21 (Section 4.4) | `underlyingLasserre_one_iff_isOuterplanar` (`OuterplanarGeneration.lean`) |
| `lem:connected` | Corollary 4.22 (Section 4.4) | `connected_iff_of_homIndist_lasserre_one`, `connected_iff_of_lasserreEquiv_one` (`LevelOneCharacterization.lean`) |
| `def:op`, `lem:closure` | Definition 4.23, Lemma 4.24 (Section 4.4) | `expansion`, `InOP`, `InOP.swap`, `InOP.parallel_atomicI`, `InOP.parallel_atomicA`, `InOP.series` (`OuterplanarClosure.lean`) |
| `lem:op-helper`, `lem:generation`, `cor:op` | Lemmas 4.25, 4.26, Theorem 4.27 (Section 4.4) | `exists_subdivideEdge_isOuterplanar`, `op_generation`, `inLasserre_one_iff_inOP` (`OuterplanarGeneration.lean`) |
| `def:alg-mwl` | Definition 5.1 (Section 5) | `mwlColor`, `mwlColorInf`, `MWLEquiv` (`MWLAlgorithm.lean`) |
| `def:logicmt` | Definition 5.2 (Section 5) | `MTFormula`, `MTFormula.Eval`, `MTEquiv` (`MTLogic.lean`) |
| `thm:l+logic-global` | Theorem 5.3 (Section 5) | `mwlEquiv_homIndist_mtEquiv_tfae`, `lasserrePlusEquiv_mwl_mt_tfae` (`MWLAndLogic.lean`) |
| `thm:l+logic`, `lem:dvo6` | Theorem 5.4, Lemma 5.5 (Section 5) | `mwlColorInf_eq_tfae` (`MWLAndLogic.lean`), `LPlusQuantumGraph`, `exists_lPlusQuantumGraph_of_mtFormula` (`LPlusQuantumGraphs.lean`) |
| `app:lasserre` (`ao1`–`ao8`, `lem:systems`) | Appendix A / Lemma A.1 | `SharpMultisetLasserreSol`, `SharpMultisetLasserreEquiv`, `sharpMultisetLasserreEquiv_iff_lasserreEquiv`, `not_literal_ao6_counterexample` (`LasserreSystems.lean`) |
| Joint non-vacuity witnesses | — | `lasserrePlusEquiv_refl_completeGraph`, `nondegenerate_hierarchy_witnesses` (`LevelOneCharacterization.lean`), `exists_nonempty_sheraliAdamsEquiv_not_lasserreEquiv` (`LowerBoundCFI.lean`) |
