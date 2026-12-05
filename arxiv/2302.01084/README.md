# Lean 4 Formalization of `arXiv:2302.01084`

## Formalization Notes

The notes below record a minor hypothesis omission identified during the Lean 4 formalization of
Takashi Satomi, *Inequality on the optimal constant of Young's convolution inequality for locally
compact groups and their closed subgroups* (`arXiv:2302.01084`, DOI:
`https://doi.org/10.1007/s10231-023-01382-3`), together with its exact repair and verification that
all main theorems and corollaries of the paper hold as stated.

---

### 1. Omitted Connectedness Hypothesis on $H \trianglelefteq G$ in Lemma 5.3(1)

- **Source location**: Section 5, Lemma 5.3(1), `Young-subgroup-English.tex`, lines 1010–1015
  (proof at lines 1038–1047).
- **Statement in the source text**:
  > Let $G$ be a connected Lie group. (1) One has $r(G) = r(H) + r(G / H)$ for any closed normal
  > subgroup $H \triangleleft G$.

  In the proof (lines 1039–1040), the paper cites Hilgert and Neeb, *Structure and Geometry of Lie
  Groups* (Springer, 2012), Theorem 14.3.13(i)(a), to assert that for a maximal compact subgroup
  $K \subset G$, both $K \cap H$ and $K / (K \cap H)$ are maximal compact subgroups of $H$ and
  $G / H$, respectively.

- **Mathematical issue**:
  Theorem 14.3.13(i)(a) of Hilgert–Neeb requires the closed normal subgroup $H \trianglelefteq G$
  to be **connected** (equivalently, an analytic closed normal subgroup) in order for the image of
  $K$ in $G / H$ to be maximal compact in $G / H$. (By contrast, $K \cap H$ is indeed maximal
  compact in $H$ for every closed normal subgroup $H \trianglelefteq G$, connected or not; see
  `TopologicalGroup.maxCompact_subgroupOf_normal`.) When $H$ is disconnected, $G / H$ can acquire
  positive-dimensional compact subgroups coming from discrete quotients of noncompact directions:
  take $G = (\mathbb{R}, +)$ and the closed discrete normal subgroup $H = \mathbb{Z}$. Both $G$ and
  $H$ have trivial maximal compact subgroups, so $r(\mathbb{R}) = 0$ and $r(\mathbb{Z}) = 0$,
  whereas $G / H = \mathbb{R} / \mathbb{Z} \cong \mathbb{T}$ is compact of dimension $1$, so
  $r(\mathbb{R} / \mathbb{Z}) = 1$ and
  $$r(\mathbb{R}) = 0 \;\neq\; 0 + 1 = r(\mathbb{Z}) + r(\mathbb{R} / \mathbb{Z}).$$

- **Formalized counterexample (under standard Lean axioms alone)**:
  - `TopologicalGroup.maxCompactDim_intSubgroupReal_counterexample` in
    `PaperLib/Topology/LocallyCompactGroupLie/SolvableRadical.lean`,
  - `Papers.arxiv_2302_01084.maxCompactDim_multiplicative_real_intSubgroupReal_ne` and
    `Papers.arxiv_2302_01084.maxCompactDim_additive_normal_counterexample` in
    `Papers/arxiv_2302_01084/LieDimensionBound.lean`.
  All of these counterexample theorems are proved unconditionally under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) without any external megatheorems.

- **Adjusted formulation and downstream impact (zero impact on main results)**:
  Adding `[ConnectedSpace H]` restores Lemma 5.3(1) in full generality, formalized as
  `Papers.arxiv_2302_01084.maxCompactDim_eq_add_quotient_of_connected` (wrapping
  `TopologicalGroup.maxCompactDim_eq_add_quotient`). In the paper, Lemma 5.3(1) is invoked solely
  in the proof of Lemma 5.1(1) (`Young-subgroup-English.tex`, line 1085), where $H \in \mathcal{A}$
  is by definition a **connected** closed normal subgroup of $G \in \mathcal{A}$. Consequently,
  Lemma 5.1, Example 5.2, Lemma 5.3(2)–(3), and **Corollary 1.3** (`youngConst_noncompact_dim_bound`)
  require no modification and hold exactly as stated in the paper.

---

### 2. Standard Topological-Measure Precision Notes

- **Second-countability / $\sigma$-compactness in global Fubini and Borel-section arguments**:
  Following standard harmonic analysis conventions on locally compact groups (e.g., Hewitt–Ross and
  Folland), global results using product-measure Fubini–Tonelli theorems or measurable Borel
  cross-sections of quotient projections (Theorem 1.2, Corollary 2.2, and the normal-quotient
  product inequality) include `[T2Space G]` and `[SecondCountableTopology G]` alongside
  `[LocallyCompactSpace G]` and `[BorelSpace G]`. Every connected finite-dimensional real Lie group
  satisfies both properties automatically (`IsFiniteDimRealLieGroup.t2Space` and
  `IsFiniteDimRealLieGroup.secondCountableTopology_of_connected`), so Corollary 1.3, Fact 2.5,
  Fact 2.6, and the $\mathrm{SL}_2(\mathbb{R})$ bounds require no extra topological assumptions.

## Source & Attribution

- **Title**: *Inequality on the optimal constant of Young's convolution inequality for locally compact groups and their closed subgroups*
- **Author(s)**: Takashi Satomi
- **Copyright**: Copyright © 2023 Takashi Satomi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.01084 (`arXiv:2302.01084v2`); DOI: https://doi.org/10.1007/s10231-023-01382-3; Annali di Matematica Pura ed Applicata
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory formalizes the complete mathematical content of `arXiv:2302.01084` (`Young-subgroup-English.tex`), establishing:

1. **Order-reversing monotonicity across closed subgroups (Theorem 1.2)**: for any locally compact Hausdorff second-countable Borel group $G$, any closed subgroup $H \le G$, and any admissible exponents $1 \le p_1, p_2 \le \infty$ with $1/p_1 + 1/p_2 \ge 1$,
   $$Y(p_1, p_2; G) \le Y(p_1, p_2; H),$$
   proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alone via a continuous equivariant modular extension $\delta : G \to \mathbb{R}_{>0}$, quotient disintegration over $H \backslash G$, and the multi-factor generalized Hölder inequality.
2. **Comparison with $\mathbb{R}$ (Corollary 2.2) and Beckner's sharp Euclidean constants (Fact 2.3)**: the eight-way equivalence characterizing $Y(p_1, p_2; G) \le Y(p_1, p_2; \mathbb{R})$ and $Y(p_1, p_2; G) \ne 1$ in the interior regime, together with Beckner's formula $Y(p_1, p_2; \mathbb{R}^n) = (B(p_1) B(p_2) / B(p))^{n/2}$.
3. **Non-compact Lie dimension upper bound (Corollary 1.3)**: for every connected finite-dimensional real Lie group $G$ whose semisimple quotient $G / R$ has finite center,
   $$Y(p_1, p_2; G) \le Y(p_1, p_2; \mathbb{R})^{\dim G - r(G)},$$
   where $r(G)$ is the smooth dimension of the maximal compact subgroups of $G$, specialized in particular to $Y(p_1, p_2; \mathrm{SL}_2(\mathbb{R})) \le Y(p_1, p_2; \mathbb{R})^2$.
4. **Nielsen's exact evaluation (Fact 2.5) and the local sharp Young inequality on Lie groups (Fact 2.6)**: exact equality $Y(p_1, p_2; G) = Y(p_1, p_2; \mathbb{R})^{\dim G - \mathrm{rank}(\ker(\tilde{G} \to G))}$ for simply connected solvable Lie groups and connected nilpotent Lie groups, the local open-neighborhood sharp bound on arbitrary finite-dimensional real Lie groups, and local optimality on every nonempty open subset.

---

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2302_01084.lean` | Umbrella module re-exporting all seven paper modules |
| `Papers/arxiv_2302_01084/Defs.lean` | Exponents, `modularFun`, `groupConv`, `twistedConv`, Definition 1.1 (`youngConst`), invariance, classical Young inequality $Y \le 1$, positivity, nonnegative reduction |
| `Papers/arxiv_2302_01084/Boundary.lean` | Lemma 3.2 (convolution reflection & $Y(p_1, p_2; G) = Y(p_2, p_1; G)$), Lemma 3.1 ($Y = 1$ on boundary), open and compact subgroup identities |
| `Papers/arxiv_2302_01084/SubgroupMeasure.lean` | Right-coset space $H \backslash G$, Lemma 4.1 (modular extension $\delta$ & quotient measure on $H \backslash G$), Example 4.2 ($L^p$ and convolution coset fiber identities) |
| `Papers/arxiv_2302_01084/OrderReversing.lean` | Fact 4.3 (generalized multi-factor Hölder), Example 4.4, **Theorem 1.2** (`youngConst_le_subgroup`), Example 2.1 |
| `Papers/arxiv_2302_01084/EuclideanComparison.lean` | Normal-quotient product inequality (`youngConst_le_mul_quotient`), Fact 2.3 (Beckner Euclidean constants), **Corollary 2.2** (`youngConst_real_tfae`) |
| `Papers/arxiv_2302_01084/LieDimensionBound.lean` | Class $\mathcal{A}$ (`IsFiniteSemisimpleCenterLieGroup`), Lemma 5.3 (counterexample + connected repair + solvable & Iwasawa $AN$ reductions), Lemma 5.1, Example 5.2, **Corollary 1.3** (`youngConst_noncompact_dim_bound`) |
| `Papers/arxiv_2302_01084/NielsenAndLocalYoung.lean` | Fact 2.6 (local Lie Young inequality & local optimality), global Lie lower bound, compact-normal quotient invariance, Fact 2.5 (Nielsen's formula), $r(G) < \dim G$ equivalence, $\mathrm{SL}_2(\mathbb{R})$ global and local bounds |

---

## Complete TeX-to-Lean Correspondence

| Paper Item | Section / Location | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Admissible exponents & target $p$ | Section 1, Definition 1.1 (L86–98) | `IsValidYoungExponents`, `holderConj`, `youngTargetExp` | `Defs.lean` |
| Modular function $\Delta$ | Section 1 (L76–84) | `modularFun`, `lintegral_mul_right_eq_div_modularFun`, `integral_inv_eq_integral_div_modularFun` | `Defs.lean` |
| **Definition 1.1** (Optimal constant $Y(p_1, p_2; G)$) | Section 1, Definition 1.1 (L92–109) | `groupConv`, `twistedConv`, `youngRatioSet`, `youngConst`, `eLpNorm_twistedConv_le_youngConst` | `Defs.lean` |
| Nonnegative reduction & invariance | Section 2.1 / Section 4 | `youngConst_eq_sSup_nonneg`, `youngConst_eq_sSup_of_isHaarMeasure`, `youngConst_congr`, `youngConst_pos` | `Defs.lean` |
| **Theorem 1.2** ($Y(p_1, p_2; G) \le Y(p_1, p_2; H)$) | Section 1, Theorem 1.2 (L113–119) | `youngConst_le_subgroup` | `OrderReversing.lean` |
| Normal-quotient product bound | Section 1 (L123–127) | `youngConst_le_mul_quotient` | `EuclideanComparison.lean` |
| **Corollary 1.3** ($Y(G) \le Y(\mathbb{R})^{\dim G - r(G)}$) | Section 1, Corollary 1.3 (L141–151) | `IsFiniteSemisimpleCenterLieGroup`, `youngConst_noncompact_dim_bound` | `LieDimensionBound.lean` |
| Global $\mathrm{SL}_2(\mathbb{R})$ bound | Section 1 (L155–158), Section 2.2 (L401) | `isFiniteSemisimpleCenterLieGroup_sl2_real`, `youngConst_sl2_real_le`, `youngConst_real_cube_le_sl2_real` | `NielsenAndLocalYoung.lean` |
| **Example 2.1(1)** (Trivial subgroup & $Y \le 1$) | Section 2.1, Example 2.1(1) (L183–220) | `youngConst_bot_eq_one`, `youngConst_le_one_of_bot`, `eLpNorm_twistedConv_le_mul`, `youngConst_le_one` | `OrderReversing.lean`, `Defs.lean` |
| **Example 2.1(2)** (Open identity component $G_0$) | Section 2.1, Example 2.1(2) (L222–226) | `youngConst_eq_connectedComponentOfOne_of_isOpen`, `youngConst_openSubgroup_le` | `OrderReversing.lean`, `Boundary.lean` |
| **Corollary 2.2** (8-way $\mathbb{R}$-comparison TFAE) | Section 2.1, Corollary 2.2 (L233–268) | `youngConst_real_tfae` | `EuclideanComparison.lean` |
| **Fact 2.3** (Beckner's sharp constant on $\mathbb{R}^n$) | Section 2.1, Fact 2.3 (L281–300) | `becknerB`, `becknerB_of_interior`, `youngConst_multiplicative_euclidean`, `youngConst_multiplicative_fin`, `youngConst_multiplicative_real`, `youngConst_multiplicative_euclidean_eq_pow`, `youngConst_multiplicative_real_lt_one` | `EuclideanComparison.lean` |
| **Remark 2.4** (Proofs of Fact 2.3 & Gaussian extremals on $\mathbb{R}^d$) | Section 2.1, Remark 2.4(1) (L302–332) | `MeasureTheory.exists_support_subset_ball_lt_conv_becknerEuclideanYoungConst` | `PaperLib/MeasureTheory/Integral/BecknerGaussian.lean` |
| Connected Lie $r(G) < \dim G$ equivalence | Section 2.2 (L341–342) | `maxCompactDim_lt_lieDim_iff_not_compactSpace`, `maxCompactDim_lt_lieDim_iff_youngConst_le_real` | `NielsenAndLocalYoung.lean` |
| **Fact 2.5** (Nielsen's formula on solvable / nilpotent Lie groups) | Section 2.2, Fact 2.5 (L346–360) | `youngConst_quotient_compact_normal_eq`, `youngConst_eq_of_simplyConnected_isSolvable`, `youngConst_eq_pow_sub_freeRank_of_simplyConnected_isSolvable`, `youngConst_eq_of_isNilpotent`, `youngConst_eq_pow_sub_freeRank_of_isNilpotent` | `NielsenAndLocalYoung.lean` |
| **Fact 2.6** (Local sharp Young inequality on Lie groups) | Section 2.2, Fact 2.6 (L384–397) | `exists_open_twistedConv_le_of_isFiniteDimRealLieGroup` | `NielsenAndLocalYoung.lean` |
| Local optimality & $\mathrm{SL}_2(\mathbb{R})$ local bound | Section 2.2 (L398–402) | `exists_normalized_twistedConv_gt_youngConst_real_pow`, `youngConst_real_pow_lieDim_le`, `exists_open_twistedConv_le_sl2_real` | `NielsenAndLocalYoung.lean` |
| **Lemma 3.1** ($Y(p_1, p_2; G) = 1$ on boundary) | Section 3, Lemma 3.1 (L410–425) | `youngConst_eq_one_of_boundary`, `youngConst_eq_one_of_compactSpace`, `youngConst_eq_one_of_open_compact_subgroup` | `Boundary.lean` |
| **Lemma 3.2** (Convolution reflection & symmetry) | Section 3, Lemma 3.2 (L430–491) | `twistedConv_transform_eq`, `twistedConv_transform_eq_twistedConv`, `youngConst_comm` | `Boundary.lean` |
| **Lemma 4.1(1)** (Equivariant modular extension $\delta$) | Section 4.1, Lemma 4.1(1) (L563–571) | `exists_modularExtension` | `SubgroupMeasure.lean` |
| **Lemma 4.1(2)** (Quotient measure on $H \backslash G$) | Section 4.1, Lemma 4.1(2) (L573–582) | `exists_rightCosetQuotientMeasure` | `SubgroupMeasure.lean` |
| **Example 4.2** (Coset integral representations) | Section 4.1, Example 4.2 (L668–794) | `cosetNormFiber`, `lintegral_cosetNormFiber_eq_eLpNorm_rpow`, `cosetShiftedNormFiber`, `cosetShiftedNormFiber_invariant`, `lintegral_cosetShiftedNormFiber_eq_eLpNorm_rpow`, `cosetConvInnerFiber`, `cosetConvOuterFiber_le`, `lintegral_cosetConvOuterFiber_eq_eLpNorm_twistedConv_rpow` | `SubgroupMeasure.lean` |
| **Fact 4.3** (Generalized multi-factor Hölder) | Section 4.2, Fact 4.3 (L801–817) | `generalized_holder_lintegral` | `OrderReversing.lean` |
| **Example 4.4** ($H$-fiber and $X$-base Hölder steps) | Section 4.2, Example 4.4 (L819–856) | `cosetRep_holder_H`, `cosetRep_holder_X` | `OrderReversing.lean` |
| **Lemma 5.1** (Inductive noncompact-dimension bound) | Section 5, Lemma 5.1 (L929–966) | `nonCompactDimIneq`, `nonCompactDimIneq_of_normal_quotient`, `nonCompactDimIneq_of_isSolvable`, `nonCompactDimIneq_of_order_reversing`, `nonCompactDimIneq_sub_of_order_reversing` | `LieDimensionBound.lean` |
| **Example 5.2(1)** (Equality case on solvable Lie groups) | Section 5, Example 5.2(1) (L975–980) | `nonCompactDimEq_of_isSolvable` | `LieDimensionBound.lean` |
| **Example 5.2(2)** ($r(G) = \mathrm{rank}(\ker(\tilde{G} \to G))$) | Section 5, Example 5.2(2) (L981–1000) | `maxCompactDim_eq_freeRank_ker_projHom_of_isSolvable`, `maxCompactDim_eq_freeRank_fundamentalGroup_of_isSolvable_via_bound` | `LieDimensionBound.lean` |
| **Lemma 5.3(1)** (Normal-quotient additivity of $r(G)$) | Section 5, Lemma 5.3(1) (L1013–1015) | `maxCompactDim_additive_normal_counterexample` (disconnected counterexample), `maxCompactDim_eq_add_quotient_of_connected` (repaired) | `LieDimensionBound.lean` |
| **Lemma 5.3(2)** (Solvable codimension-one reduction) | Section 5, Lemma 5.3(2) (L1016–1022) | `exists_closed_normal_inA_of_isSolvable` | `LieDimensionBound.lean` |
| **Lemma 5.3(3)** (Iwasawa $AN$ reduction in class $\mathcal{A}$) | Section 5, Lemma 5.3(3) (L1024–1030) | `exists_closed_iwasawa_subgroup_of_not_normal_factor` | `LieDimensionBound.lean` |

---
