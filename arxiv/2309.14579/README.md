# Lean 4 Formalization of `arXiv:2309.14579` (*Bounded orbits for 3 bodies in $\mathbb{R}^4$*)

## Source & Attribution

- **Title**: *Bounded orbits for 3 bodies in $\mathbb{R}^4$*
- **Author(s)**: Alain Albouy, Holger R. Dullin
- **Copyright**: Copyright © 2023 Alain Albouy, Holger R. Dullin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.14579 (`arXiv:2309.14579`); DOI: https://doi.org/10.1142/S2972458924500035; Geometric Mechanics, Vol. 1, No. 1 (2024) 2450003 (7 pages)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, propositions, lemmas, the main compactness theorem, and Section 3 critical-value
curve analyses from `CritPtsInfty4D_corrAA.tex` (and Figure 1
`hkl.pdf`) are formalized and proved with zero `sorry`s under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
axioms. A single sign typo in Section 3 (`CritPtsInfty4D_corrAA.tex:207`) is refuted under
standing positive-mass assumptions and proved in sharp repaired form; see
[Formalization Notes](#formalization-notes).

Two narrative references in the prose introduction and conclusion (`CritPtsInfty4D_corrAA.tex:61`,
a conjectural remark on topology changes at infinity motivating future work, and
`CritPtsInfty4D_corrAA.tex:159`, summarizing the second part of Theorem 9 in Albouy–Dullin 2020)
are expository context rather than proved results of the target paper.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2309_14579.lean`](Papers/arxiv_2309_14579/) | Public root module re-exporting all six component modules. |
| [`Defs.lean`](Papers/arxiv_2309_14579/Defs.lean) | 4D bivector inner product & wedge (`wedgeCLM`), Plücker quadratic form (`pluckerForm`), rank-2 cone (`rankTwoCone`), rank-4 predicate (`IsRankFourBivector`), skew matrix & eigenvalue bridge (`bivectorToMatrix`, `HasSkewEigenvalues`), Jacobi parameters (`threeBodyTree`), center-of-mass & collision-free phase spaces (`CenterOfMassSpace`, `PhaseSpace`, `AngularMomentumSubmanifold`), mechanical energy (`stateEnergy`), infimum (`energyInfimum`), and critical energies (`asymptoticEnergy`, `scaledCriticalEnergy`). |
| [`BivectorCone.lean`](Papers/arxiv_2309_14579/BivectorCone.lean) | Skew-adjoint Darboux normal form (`exists_orthonormalBasis_skewNormalForm`), Hodge star duality (`hodge2`), smooth 5-manifold structure on the rank-2 cone (`rankTwoConeSub`), `lem:Gauss` (`lemma_gauss_map`, `lemma_gauss`, `tangentSpace_rankTwoConeSub_eq_span_orthogonalFrame`), and `lem:below` (`lemma_below_cone`, `lemma_below`). |
| [`JacobiPhase.lean`](Papers/arxiv_2309_14579/JacobiPhase.lean) | Arbitrary-triple `(i, j, k)` three-body Jacobi decomposition (`threeBodyAngularMomentum_eq_jacobi`, `kineticEnergy_eq_jacobi`), rank-4 collision-freeness (`rankFour_implies_collisionFree`), regular-value 10-manifold structure on `AngularMomentumSubmanifold m L` (`isRegularValue_phaseAngularMomentum`, `isManifold_angularMomentumSubmanifold`), non-vacuity (`nonempty_angularMomentumSubmanifold`, `exists_state_lt_zero`), and `pro:sixvalues` (`proposition_sixvalues`). |
| [`CriticalValues.lean`](Papers/arxiv_2309_14579/CriticalValues.lean) | Section 3 scaling-invariant `(h, k)` curves (`scaledCurveEnergy`, `scaledCurveMomentum`), tangency at `χ = 1/2`, Figure 1 evaluation at `fig1Masses = ![1/2, 1/3, 1/6]`, disproofs of the line 207 sign typo (`criticalCurve_literal_l207_disproof`, `criticalCurve_literal_l207_asymptotic_disproof`), repaired exact formula and `O(k^3)` / `O(k)` asymptotics, and `hk^2` limit/derivative at `k = 0⁺`. |
| [`EnergyInfimum.lean`](Papers/arxiv_2309_14579/EnergyInfimum.lean) | `pro:bounded` (`proposition_bounded`), uniform sublevel distance and kinetic-energy bounds (`sublevel_dist_lower_bound`, `sublevel_kinetic_bdd`), and `pro:inf` (`proposition_inf`). |
| [`Compactness.lean`](Papers/arxiv_2309_14579/Compactness.lean) | `pro:realized` (`proposition_realized`), global minimum attainment (`exists_minimizer_angularMomentumSubmanifold`), `th:final` (`theorem_final`), and standing-hypothesis non-vacuity witness (`standing_hypotheses_nonvacuous`). |

## Source-to-Lean Correspondence

| Compiled TeX Item (`CritPtsInfty4D_corrAA.tex`) | Lean Declaration(s) (`Papers.arxiv_2309_14579.*`) |
| :--- | :--- |
| Section 2 bivectors, Jacobi vectors, $L, T, V, H$ (`L66-73`) | `wedgeCLM`, `norm_wedgeCLM_sq`, `threeBodyTree`, `jacobiPairReducedMass`, `jacobiThirdReducedMass`, `threeBodyAngularMomentum`, `threeBodyAngularMomentum_eq_jacobi`, `kineticEnergy_eq_jacobi`, `stateEnergy` |
| Rank-4 normal form & eigenvalues $\pm i l_1, \pm i l_2$ (`L70`) | `IsRankFourBivector`, `HasSkewEigenvalues`, `exists_orthonormalBasis_skewNormalForm`, `skewEigenvalues_unique` |
| Proposition `pro:bounded` (`L75-77`) | `proposition_bounded`, `isManifold_angularMomentumSubmanifold`, `energyInfimum_lt_zero` |
| Proposition `pro:inf` (`L83-99`) | `proposition_inf`, `kineticEnergy_le_of_scaling` |
| Lemma `lem:Gauss` (`L103-108`) | `rankTwoConeSub_isManifold`, `coneGaussMap`, `lemma_gauss_map`, `lemma_gauss`, `tangentSpace_rankTwoConeSub_eq_span_orthogonalFrame` |
| Lemma `lem:below` (`L114-119`) | `lemma_below_cone`, `lemma_below`, `lemma_below_nonvacuous` |
| Proposition `pro:sixvalues` (`L124-140`) | `proposition_sixvalues_of_skewNormalForm`, `proposition_sixvalues` |
| Proposition `pro:realized` (`L144-150`) | `proposition_realized`, `tendsto_sublevel_bounded`, `exists_minimizer_angularMomentumSubmanifold` |
| Theorem `th:final` (`L155-157`) | `level_set_nonempty_of_ge`, `exists_sublevel_isCompact`, `theorem_final`, `standing_hypotheses_nonvacuous` |
| Section 3 $(h, k)$ curves, $\chi = 1/2$, $\chi \to 1$ (`L178-200`) | `scaledMomentum`, `chiParam`, `scaledCurveEnergy`, `scaledCurveMomentum`, `scaledEnergyFromL`, `hasDerivAt_scaledCurveMomentum_half`, `hasDerivAt_scaledCurveEnergy_half`, `tendsto_scaledCurveEnergy_one` |
| Figure 1 masses $m = (1/2, 1/3, 1/6)$ (`L167-171`, `hkl.pdf`) | `fig1Masses`, `scaledCriticalEnergy_fig1Masses_01`, `scaledCriticalEnergy_fig1Masses_02`, `scaledCriticalEnergy_fig1Masses_12`, `scaledCurveEnergy_fig1Masses_01_half`, `scaledCurveEnergy_fig1Masses_02_half`, `scaledCurveEnergy_fig1Masses_12_half` |
| Section 3 `k → 0⁺` branch & expansion (`L204-212`) | `chiBranch`, `criticalCurve_literal_l207_disproof`, `criticalCurve_literal_l207_asymptotic_disproof`, `scaledCurveEnergy_chiBranch_eq`, `scaledCurveEnergy_chiBranch_mul_sq_asymptotics`, `scaledCurveEnergy_asymptotics`, `tendsto_scaledCurveEnergy_chiBranch_mul_sq`, `hasDerivWithinAt_scaledCurveEnergy_chiBranch_mul_sq` |

## Formalization Notes

This note documents discrepancies found when formalizing Alain Albouy and Holger R. Dullin,
*Bounded orbits for 3 bodies in $\mathbb{R}^4$* (`arXiv:2309.14579`, *Geometric Mechanics* **1**
(2024), no. 1, 2450003, DOI `10.1142/S2972458924500035`) against
`CritPtsInfty4D_corrAA.tex`.

### 1. Sign Discrepancy in the Small-`k` Expansion (`CritPtsInfty4D_corrAA.tex:207`, `arXiv:2309.14579`)

- **Source location**: `CritPtsInfty4D_corrAA.tex:207` (Section 3,
  *Critical values*, `arXiv:2309.14579`).
- **Compiled statement**: With $H_{ij} = -\frac{m_i^3 m_j^3}{2(m_i + m_j)}$
  (`CritPtsInfty4D_corrAA.tex:178`) and the parametric curve $(h, k) = (H_{ij}\chi^{-2}, \chi(1-\chi))$
  on the branch $\chi = \frac{1 - \sqrt{1 - 4k}}{2} \in (0, 1/2]$ (`CritPtsInfty4D_corrAA.tex:190,
  204`), the display on line 207 writes:
  $$h = -\frac{4 H_{ij}}{(\sqrt{1 - 4k} - 1)^2} = -\frac{H_{ij}}{k^2}(1 - 2k - k^2 + O(k^3)).$$
- **Mathematical discrepancy**: Because $m_1, m_2, m_3 > 0$, we have $H_{ij} < 0$, while
  $\chi^{-2} = \frac{4}{(\sqrt{1 - 4k} - 1)^2} > 0$ on $k \in (0, 1/4]$. Thus the actual curve
  ordinate $h = H_{ij}\chi^{-2}$ is strictly negative everywhere (consistent with Figure 1 in
  `hkl.pdf`, where all dashed critical-value curves lie in the region $h < 0$, and with lines
  182 and 190 of the same section). Both expressions on line 207 contain an extra leading minus
  sign before $H_{ij}$, making them strictly positive for positive masses.
- **Lean disproofs (standard Lean axioms only)**:
  - `Papers.arxiv_2309_14579.criticalCurve_literal_l207_disproof` disproves the literal exact
    formula $h(k) = -\frac{4 H_{ij}}{(\sqrt{1 - 4k} - 1)^2}$ under all standing positive-mass
    assumptions (`∀ a, 0 < m a`), witnessed on the Figure 1 masses
    `Papers.arxiv_2309_14579.fig1Masses` ($m = (1/2, 1/3, 1/6)$, `fig1Masses_pos`) at $k = 1/4$
    (where $h = -1/90 \neq 1/90$).
  - `Papers.arxiv_2309_14579.criticalCurve_literal_l207_asymptotic_disproof` and
    `Papers.arxiv_2309_14579.criticalCurve_literal_l207_remainder_disproof` disprove the
    corresponding literal asymptotic expansion $-\frac{H_{ij}}{k^2}(1 - 2k - k^2 + O(k^3))$ as
    $k \to 0^+$.
- **Sharp repair and downstream consistency**: Omitting the extraneous leading minus sign gives the
  repaired exact formulas and asymptotics proved in `Papers/arxiv_2309_14579/CriticalValues.lean`:
  - `Papers.arxiv_2309_14579.scaledCurveEnergy_chiBranch_eq`:
    $h(\chi(k)) = \frac{4 H_{ij}}{(\sqrt{1 - 4k} - 1)^2}$ for $k \in (0, 1/4]$;
  - `Papers.arxiv_2309_14579.scaledCurveEnergy_chiBranch_mul_sq_rem_bound` and
    `Papers.arxiv_2309_14579.scaledCurveEnergy_chiBranch_rem_bound`: explicit quantitative
    remainder bounds on $k \in (0, 1/8]$;
  - `Papers.arxiv_2309_14579.scaledCurveEnergy_chiBranch_mul_sq_asymptotics` and
    `Papers.arxiv_2309_14579.scaledCurveEnergy_asymptotics`:
    $h(\chi(k)) k^2 = H_{ij}(1 - 2k - k^2) + O(k^3)$ and
    $h(\chi(k)) = \frac{H_{ij}}{k^2}(1 - 2k - k^2) + O(k)$ as $k \to 0^+$;
  - `Papers.arxiv_2309_14579.tendsto_scaledCurveEnergy_chiBranch_mul_sq` and
    `Papers.arxiv_2309_14579.hasDerivWithinAt_scaledCurveEnergy_chiBranch_mul_sq`:
    $\lim_{k \to 0^+} h k^2 = H_{ij}$ and right-hand derivative $-2 H_{ij}$ at $k = 0$
    (`CritPtsInfty4D_corrAA.tex:210-211`).
- No Section 2 theorem depends on this Section 3 display typo.
