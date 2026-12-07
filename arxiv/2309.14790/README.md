# Bounds on Mixing Time for Time-Inhomogeneous Markov Chains (`arXiv:2309.14790v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Raphael Erb, *Bounds on Mixing Time for Time-Inhomogeneous Markov
Chains* (`arXiv:2309.14790v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no additional axioms or `sorry`.

## Source & Attribution

- **Title**: *Bounds on Mixing Time for Time-Inhomogeneous Markov Chains*
- **Author(s)**: Raphael Erb
- **Copyright**: Copyright © 2023 Raphael Erb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14790 (`arXiv:2309.14790v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, theorem, and corollary from Sections 2–5 and
Appendices A–B of `markovMixingBounds.tex` is formalized in Lean 4
under standard Lean axioms, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Matrix`, `SimpleGraph.binomialRandom`, `Measure.infinitePi`, `Martingale`,
`ProbabilityTheory.inhomogTransition`, `Matrix.dobrushinErgodicCoeff`,
`ProbabilityTheory.HasRankOneLimitAt`, `ProbabilityTheory.inhomogStationaryLaw`,
`ProbabilityTheory.inhomogMixingDist`, and `ProbabilityTheory.inhomogMixingTime`). All paper
declarations reside inside `namespace Papers.arxiv_2309_14790`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1, Prop. 2.1, Lemmas 2.2–2.4; Sec. 2.2, Def. 2.5, Lemma 2.6; App. A, Lemma A.1 | `Papers.arxiv_2309_14790.TargetDist` | `dobrushinCoeff_eq_sSup_sum_posPart`, `deltasubmult`, `convexityLemma`, `Lemmaexist`, `deterministicExistenceProp`, `matrixMultProp`, `stationaryChainLaw`, `mixingDist`, `mixingTime`, `lemma3` |
| Sec. 3.1, Eqs. (3.2)–(3.14), Lemma 3.1 | `Papers.arxiv_2309_14790.EvolvingSetsBasic` | `stationaryFlowPt`, `stationaryFlowSet`, `evolvingSetProcess`, `MartProp`, `MarkovMartProp`, `rateOfChange`, `piMin`, `evoPsi`, `evoPhi`, `bottleneckRatio`, `thetaSeq` |
| Sec. 3.2, Lemmas 3.3–3.4, Prop. 3.5 | `Papers.arxiv_2309_14790.EvolvingSetsGrowth` | `evoVarphi`, `lem33`, `psiestimate`, `Prop2` |
| Sec. 3.1–3.2, Theorem 3.2, Cor. 3.6 | `Papers.arxiv_2309_14790.EvolvingSetsMixing` | `hashSet`, `upperBoundMixingTheorem`, `MainThCor` |
| Sec. 4, Prop. 4.1, Cor. 4.2 | `Papers.arxiv_2309_14790.RandomEnvironment` | `stochasticMatrixSet`, `targetDistAt`, `piExistencePropRandom`, `probabilisticMainThCor` |
| Sec. 5 intro, Sec. 5.1 Lemma 5.2, Lemmas 5.3–5.4, App. B | `Papers.arxiv_2309_14790.DynamicERDefs` | `erEdgeProb`, `dynamicERMeasure`, `lazyGraphWalkMatrix`, `erTargetDist`, `ae_exists_hasRankOneLimitAt_dynamicER`, `halfBoundLemma`, `alpha1Seq`, `alpha2Seq`, `degreeLemma`, `connectedGraphLemma` |
| Sec. 5.1–5.3 cut/internal-edge concentration and reachability | `Papers.arxiv_2309_14790.DynamicERCuts` | `cutEdges`, `internalEdges`, `hasLaw_cutEdges_binomialRandom`, `binomialRandom_real_exists_largeSet_cutEdges_lt_le`, `binomialRandom_real_exists_smallSet_internalEdges_gt_le`, `dynamicReachable` |
| Sec. 5.1, Lemmas 5.5–5.6, Prop. 5.2, Rem. 5.3 / Eq. (5.2) | `Papers.arxiv_2309_14790.DynamicERPiBounds` | `descentLemma_joint`, `descentLemma`, `ascentLemmaHelper`, `PiConcProp_explicit`, `PiConcProp`, `piconcequation2` |
| Sec. 5.2–5.3, Prop. 5.7, Theorem 5.1, Theorem 5.8 | `Papers.arxiv_2309_14790.DynamicERMixing` | `thetaBoundProp`, `logUpperBound`, `whp_exists_mixingDist_le`, `logLowerBound` |

## Shared Mathematical Foundations

General time-inhomogeneous finite-state Markov chain definitions and results (multi-step
propagators $P^{s, t}$, Dobrushin's ergodic coefficient $\delta(M)$, total-variation contraction,
backward rank-1 existence criteria, Kolmogorov projective-limit stationary law, and inhomogeneous
mixing distance and mixing time) are placed in the paper-independent module
`PaperLib.Probability.MarkovChain.InhomogeneousMixing`.

## Building

```bash
lake build
```
