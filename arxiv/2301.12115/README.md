# Computing expected moments of the Rényi parking problem on the circle

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski**, *"Computing expected moments of the Rényi parking problem on the circle"*, `arXiv:2301.12115v2` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Computing expected moments of the Rényi parking problem on the circle*
- **Author(s)**: Markus Hegland, Conrad J. Burden, Zbigniew Stachurski
- **Copyright**: Copyright © 2023 Markus Hegland, Conrad J. Burden, Zbigniew Stachurski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.12115 (`arXiv:2301.12115`, formalized from `arXiv:2301.12115v2`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All mathematical definitions, intermediate lemmas, propositions, delayed Volterra integral equations, block lower-triangular regularity theorems, and circular disk accretion moment formulas in `main.tex` (Sections 1–5) are formalized in `namespace Papers.arxiv_2301_12115`:

- **Planar disk packing geometry** (Section 2.2): `SO(2, ℝ)` rotation operator $Q(y)$, bijection $v : [0, 6) \to S^1 \subset \mathbb{R}^2$, and exact equivalence between non-overlapping unit-diameter disks touching a central unit-diameter disk (conditioned on an initial disk centred at $v(0) = (1, 0)^{\mathsf{T}}$) and disjoint unit-length intervals on $[1, 6)$.
- **Rényi parking point process** (Sections 1 & 2.1): sequential uniform-over-available-subset parking process $\alpha(a, b) = \{Y_1, \dots, Y_{K(a,b)}\} \subset [a, b - 1]$ over the canonical i.i.d. $\mathrm{Uniform}(0, 1]$ sequence space `(ℕ → ℝ, renyiSampleMeasure)`, proving Lemma 1 (translational invariance $\alpha(a + t, b + t) = t + \alpha(a, b)$), Lemma 2 (conditional splitting $\alpha(a, b \mid Y_1 = y) = \{y\} \cup \alpha_L \cup \alpha_R$ with independent marginals distributed as $\alpha(a, y)$ and $\alpha(y + 1, b)$), and random counting measure $N(a, b) = \sum_{y \in \alpha(a,b)} \delta_y$.
- **Circular packing features** (Section 2.2): permutation-invariant vector sum $F(a, b) = \sum_{i=1}^{K(a,b)} v(Y_i)$, centre of mass $((1, 0)^{\mathsf{T}} + F(1, 6)) / (1 + K(1, 6))$, squared norm $L^2(a, b) = \lVert F(a, b)\rVert^2$, pairwise cosine sum $E_2(a, b) = \sum_{Y_i < Y_j} v(Y_i)^{\mathsf{T}} v(Y_j)$, splitting identities for $F$ and $E_2$, rotational covariance $F(a + t, b + t) = Q(t) F(a, b)$, and $L^2(a, b) = K(a, b) + 2 E_2(a, b)$.
- **Delayed Volterra integral equations** (Section 3): integral equations for $u_1(x) = \mathbb{E}[K(0, x)]$, $u_2(x) = \mathbb{E}[F(0, x)]$, and $u_3(x) = \mathbb{E}[E_2(0, x)]$ for $x > 1$, mirror-symmetry vanishing $(Q(1) u_2(5))_1 = 0$, and closed-form analytic evaluations on $[0, 1)$, $[1, 2]$, and $[2, 3]$.
- **Block lower-triangular Volterra regularity & circular accretion moments** (Sections 4 & 5): abstract operator $\mathcal{L}$, unique solution by inductive substitution on integer blocks $[k, k + 1]$, continuity on $[1, \infty)$ and piecewise $C^\infty$ regularity, and exact formulas for $\mathbb{E}[1 + K(1, 6)]$, $\mathbb{E}[(1, 0)^{\mathsf{T}} + F(1, 6)]$, and $\mathbb{E}[I] = \mathbb{E}[\lVert (1, 0)^{\mathsf{T}} + F(1, 6)\rVert^2]$.

Numerical software experiments in Section 4 (the Julia/`ApproxFun` Chebyshev polynomial collocation implementation, the plots in Figure 2, and the 14-digit floating-point decimal outputs in Section 5) are outside formal proof scope. One boundary smoothness note at $j = 1$ ($[0, 1]$) in Section 4 is documented with formal counterexamples and the sharp repair under [Formalization Notes](#formalization-notes).

## Formalization Notes

- **Closed-interval smoothness at $j = 1$ ($[0, 1]$) (`main.tex:353`, `arXiv:2301.12115v2`)**: In Section 4 (`main.tex:353`), after defining $u(x) = 0$ for $x \in [0, 1)$ and $u(x) = (\mathcal{L} u)(x) + g(x)$ on $[1, \infty)$, the paper states that "$u$ is $C^\infty$ on each interval $[j - 1, j]$ for $j = 1, 2, \ldots$ and is continuous on $[1, \infty)$." While $u$ is continuous on $[1, \infty)$ and $C^\infty$ on every closed interval $[j - 1, j]$ for $j \ge 2$ (as well as on the half-open interval $[0, 1)$ for $j = 1$), both $u_1(x) = \mathbb{E}[K(0, x)]$ and $u_2(x) = \mathbb{E}[F(0, x)]$ have a jump discontinuity at $x = 1$: they vanish identically on $[0, 1)$, whereas $u_1(1) = 1$ and $u_2(1) = (1, 0)^{\mathsf{T}}$. Consequently, neither $u_1$ nor $u_2$ is continuous or $C^\infty$ on the closed interval $[0, 1]$. The formalization commits standard-Lean-axioms counterexample theorems `Papers.arxiv_2301_12115.not_continuousOn_expectedRenyiCount_Icc_zero_one`, `Papers.arxiv_2301_12115.not_contDiffOn_expectedRenyiCount_Icc_zero_one`, `Papers.arxiv_2301_12115.not_continuousOn_expectedRenyiVectorSum_Icc_zero_one`, and `Papers.arxiv_2301_12115.not_contDiffOn_expectedRenyiVectorSum_Icc_zero_one` in [Results.lean](Papers/arxiv_2301_12115/Results.lean), and proves the sharp repair on $[0, 1)$ (`contDiffOn_expectedRenyiCount_Ico_zero_one`, `contDiffOn_expectedRenyiVectorSum_Ico_zero_one`, `contDiffOn_expectedRenyiPairCosSum_Ico_zero_one`) and on every closed integer block $[k, k + 1]$ for $k \ge 1$ (`contDiffOn_expectedRenyiCount_Icc`, `contDiffOn_expectedRenyiVectorSum_Icc`, `contDiffOn_expectedRenyiPairCosSum_Icc`), as well as continuity on $[1, \infty)$ (`continuousOn_expectedRenyiCount_Ici_one`, `continuousOn_expectedRenyiVectorSum_Ici_one`, `continuousOn_expectedRenyiPairCosSum_Ici_one`), in [Results.lean](Papers/arxiv_2301_12115/Results.lean) and [Regularity.lean](Papers/arxiv_2301_12115/Regularity.lean).

*(Notation & standing-domain note: Section 2.2 `main.tex:169, 181` writes $S^2$ for the unit circle in $\mathbb{R}^2$, formalized as `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`; Section 3 Propositions 3–5 `main.tex:250–307` hold on the standing domain $x > 1$ stated explicitly in Section 4 `main.tex:337`.)*

## Module Structure

| Module | Lines | Mathematical Content |
| :--- | ---: | :--- |
| [CircleGeometry.lean](Papers/arxiv_2301_12115/CircleGeometry.lean) | 649 | Planar rotation $Q(y) \in \mathrm{SO}(2, \mathbb{R})$, circle map $v : [0, 6) \to S^1$, unit-diameter disk packing equivalence |
| [SequentialGap.lean](Papers/arxiv_2301_12115/SequentialGap.lean) | 1,395 | Deterministic gap-interval decomposition, uniform-over-available-locus step map `nextPoint`, translation and mirror lemmas |
| [SequentialProcess.lean](Papers/arxiv_2301_12115/SequentialProcess.lean) | 1,447 | Sequential Rényi parking process $\alpha(a, b)$ on `(ℕ → ℝ, renyiSampleMeasure)`, Lemma 1 (translational invariance), joint measurability |
| [SequentialSplitting.lean](Papers/arxiv_2301_12115/SequentialSplitting.lean) | 983 | Left/right sample subsequences, structural invariants of `renyiFinset`, diagonal measurability on `PointConfig ℝ`, and sequential splitting coupling |
| [PointProcess.lean](Papers/arxiv_2301_12115/PointProcess.lean) | 1,045 | Conditioning on $Y_1 = y$, Lemma 2 (distributional splitting & independence), disintegration, mirror symmetry, counting measure $N(a, b)$ |
| [Features.lean](Papers/arxiv_2301_12115/Features.lean) | 858 | Features $F(a, b)$, $L^2(a, b)$, $E_2(a, b)$, splitting properties, covariance, and $L^2 = K + 2 E_2$ |
| [IntegralEquations.lean](Papers/arxiv_2301_12115/IntegralEquations.lean) | 1,045 | Integral equations for $u_1, u_2, u_3$, reflection symmetry, closed forms on $[0, 3]$ |
| [BlockVolterra.lean](Papers/arxiv_2301_12115/BlockVolterra.lean) | 1,155 | Abstract delayed Volterra operator $\mathcal{L}$, unique block substitution, continuity on $[1, \infty)$, piecewise $C^\infty$ smoothness |
| [Results.lean](Papers/arxiv_2301_12115/Results.lean) | 732 | Volterra regularity of $u_1, u_2$, pathwise disk packing saturation, and Section 5 circular disk accretion moment formulas |
| [Regularity.lean](Papers/arxiv_2301_12115/Regularity.lean) | 709 | Continuity of $u_3(x) = \mathbb{E}[E_2(0, x)]$ on $[1, \infty)$ and piecewise $C^\infty$ smoothness on $[0, 1)$ and $[k, k + 1]$ ($k \ge 1$) |

## Source-to-Lean Correspondence

| Source (`main.tex`) | Lean Declaration (`Papers.arxiv_2301_12115.*`) |
| :--- | :--- |
| Section 2.1, $\alpha(a, b)$, $K(a, b)$ (lines 107–111) | `renyiFinset`, `renyiSet`, `renyiPointConfig`, `renyiCount` |
| Section 2.1, Lemma 1 (Translational Invariance, lines 114–121) | `renyiFinset_add_const`, `renyiSet_add_const`, `renyiPointConfig_add_const`, `renyiCount_add_const`, `renyiCount_add_right` |
| Section 2.1, Lemma 2 (Splitting Property, lines 128–136) | `renyiConditionRoot`, `renyiFinsetCond`, `renyiFinsetCond_splitting`, `renyiSetCond_splitting`, `map_renyiPointConfigCond_left_right`, `hasLaw_renyiPointConfig_left`, `hasLaw_renyiPointConfig_right`, `indepFun_renyiPointConfig_left_right` |
| Section 2.1, Counting measure $N(a, b)$ & Equation (2) (lines 138–162) | `renyiMeasure`, `renyiMeasure_apply`, `renyiMeasure_real_apply`, `support_renyiMeasure`, `renyiMeasure_Icc_eq_renyiCount`, `renyiMeasureCond`, `renyiMeasureCond_splitting` |
| Section 2.2, Circle map $v(y)$ & rotation $Q(y)$, Equations (3)–(4) (lines 169–181) | `circleRotMatrix`, `circleRotMatrix_mem_specialOrthogonalGroup`, `circleRot`, `circleVec`, `bijOn_circleVec_Ico_sphere`, `disjoint_unitDiamDisk_circleVec_iff_disjoint_Ico`, `saturated_circleDiskAccretion` |
| Section 2.2, Feature $F(a, b)$ & centre of mass, Equation (5) (lines 183–190) | `finsetCircleVecSum`, `finsetCircleVecSum_comp_equiv`, `renyiVectorSum`, `circleCenterOfMass` |
| Section 2.2, Splitting & translation of $F(a, b)$, Equations (6)–(7) (lines 191–196) | `renyiVectorSumCond`, `renyiVectorSumCond_splitting`, `renyiVectorSum_add_const`, `renyiVectorSum_add_right` |
| Section 2.2, Features $L^2(a, b)$ & $E_2(a, b)$, Equations (8)–(9) (lines 197–206) | `renyiNormSq`, `finsetCirclePairCosSum`, `renyiPairCosSum`, `renyiPairCosSum_eq_sum_cos`, `renyiPairCosSum_add_const` |
| Section 2.2, Proposition 1, Equation (10) (lines 208–220) | `renyiPairCosSumCond`, `renyiPairCosSumCond_splitting` |
| Section 2.2, Proposition 2 (lines 224–235) | `renyiNormSq_eq_count_add_two_mul_pairCosSum` |
| Section 3.1, Proposition 3, Equation (11) & $\mathbb{E}[K(a, b)] = u_1(b - a)$ (lines 250–269) | `expectedRenyiCount`, `expectedRenyiCount_integral_eq`, `integral_renyiCount_eq_expectedRenyiCount` |
| Section 3.2, Proposition 4, Equation (12) (lines 276–291) | `expectedRenyiVectorSum`, `expectedRenyiVectorSum_integral_eq`, `integral_renyiVectorSum_eq_circleRot_expected` |
| Section 3.3, Proposition 5, Equation (13) (lines 298–321) | `expectedRenyiPairCosSum`, `pairCosSourceTerm`, `expectedRenyiPairCosSum_integral_eq`, `integral_renyiPairCosSum_eq_expected` |
| Section 4, Delayed Volterra equation, Equation (14) & block regularity (lines 326–354) | `delayedVolterraOp`, `IsDelayedVolterraSol`, `isDelayedVolterraSol_eq_on_Icc_one_two`, `isDelayedVolterraSol_step_Ioc`, `existsUnique_isDelayedVolterraSol`, `isDelayedVolterraSol_continuousOn_Ici_one`, `isDelayedVolterraSol_contDiffOn_Ico_zero_one`, `isDelayedVolterraSol_contDiffOn_Icc`, `isDelayedVolterraSol_expectedRenyiCount`, `isDelayedVolterraSol_expectedRenyiVectorSum`, `isDelayedVolterraSol_expectedRenyiPairCosSum`, `continuousOn_expectedRenyiCount_Ici_one`, `continuousOn_expectedRenyiVectorSum_Ici_one`, `continuousOn_expectedRenyiPairCosSum_Ici_one`, `contDiffOn_expectedRenyiCount_Ico_zero_one`, `contDiffOn_expectedRenyiCount_Icc`, `contDiffOn_expectedRenyiCount_Icc_one_two`, `contDiffOn_expectedRenyiCount_Icc_two_three`, `contDiffOn_expectedRenyiVectorSum_Ico_zero_one`, `contDiffOn_expectedRenyiVectorSum_Icc`, `contDiffOn_expectedRenyiPairCosSum_Ico_zero_one`, `contDiffOn_expectedRenyiPairCosSum_Icc` |
| Section 4, Closed-form evaluations on $[0, 3]$ (line 357) | `expectedRenyiCount_eq_one_of_mem_Icc`, `expectedRenyiCount_eq_of_mem_Icc_two_three`, `expectedRenyiVectorSum_eq_of_mem_Ioc_one_two`, `expectedRenyiVectorSum_eq_of_mem_Icc_one_two`, `expectedRenyiPairCosSum_eq_zero_of_le_two` |
| Section 5, Expected total disk count $\mathbb{E}[1 + K(1, 6)] = 1 + u_1(5)$ (lines 372–375) | `circleTotalDiskCount`, `expected_circleTotalDiskCount` |
| Section 5, Expected centre sum $\mathbb{E}[(1, 0)^{\mathsf{T}} + F(1, 6)] = (1, 0)^{\mathsf{T}} + Q(1) u_2(5)$ & symmetry vanishing (lines 376–383) | `circleCenterSum`, `expected_circleCenterSum`, `expected_circleCenterSum_zero`, `expected_circleCenterSum_one`, `circleRot_one_expectedRenyiVectorSum_five_one` |
| Section 5, Mean square shift $I$ & $\mathbb{E}[I]$ (lines 384–393) | `circleMeanSquareShift`, `circleMeanSquareShift_eq`, `expected_circleMeanSquareShift` |
