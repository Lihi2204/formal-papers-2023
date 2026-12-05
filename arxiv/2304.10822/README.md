# A topological perspective on singular canards for critical sets with transverse intersections

Lean 4 formalization of Riccardo Bonetto and Hildeberto Jardón-Kojakhmetov,
*"A topological perspective on singular canards for critical sets with transverse intersections"*
(`arXiv:2304.10822v2`).

## Source & Attribution

- **Title**: *A topological perspective on singular canards for critical sets with transverse intersections*
- **Author(s)**: Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov
- **Copyright**: Copyright © 2023 Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.10822 (`arXiv:2304.10822v2`, initial deposit `2023-04-21`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All modules build cleanly with zero `sorry`s and verify strictly **under standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external axiom
  pillars.
- All formalizable definitions, propositions, lemmas, worked blow-up examples, and discrete-time
  results in `arXiv:2304.10822v2` (Section 2, Subsection 2.1, Subsection 2.2, Subsection 3.1, and
  Appendices A–B.1) are formalized inside `namespace Papers.arxiv_2304_10822`.
- Where compiled statements in `arXiv:2304.10822v2` omit necessary hypotheses or contain minor
  calculation discrepancies (detailed with compiling counterexamples under `## Formalization Notes`
  below), the formalization provides both compiling counterexamples to the unguarded/printed
  statements and the corresponding sharp repaired theorems:
  - `SingularCanards.lm_condition_sharp` and `SingularCanards.prop_mult_sharp` supply the missing
    fast-foliation transversality hypothesis ($\mathrm{d}F_{i_0}(p_s)(w(p_s)) \neq 0$ for a smooth
    local fast-direction normalization $w$ of $(A_1, B_1)$) and $C^\infty$ regularity hypotheses.
  - `DiscreteMaps.abs_normalMultiplier_ne_one_iff` restricts the discrete unit-circle regularity
    criterion to the normal multiplier $1 + \delta \mu$ (since the tangential multiplier along
    critical curves is always $1$) under the small-step bound $|\delta \mu| < 2$.
  - Appendix B.1 sign, endpoint, and golden-ratio equilibrium discrepancies are documented and
    checked directly in `DegenerateTranscritical` and `DegeneratePitchfork`.

## Module Map

- [`Papers.arxiv_2304_10822`](Papers/arxiv_2304_10822/) — Umbrella module re-exporting the
  formalization.
- [`CriticalVariety.lean`](Papers/arxiv_2304_10822/CriticalVariety.lean) — Planar polynomial slow-fast vector fields
  `PlanarPolyVF`, critical varieties `zeroLocus`/`criticalVariety`, `HasCommonComponent`,
  `HasRealDimOne`, `IsSingularPerturbation`, singular-perturbation characterization
  (`isSingularPerturbation_iff`, `isSingularPerturbation_only_if`), exterior product `wedge2`,
  polynomial tangent lines `polyTangentLine`, pairwise transversality `IsPairwiseTransverseAt`,
  singular locus `singularLocus_finset_prod_inter`, and embedded submanifold regularity
  (`isEmbeddedSubmanifold_zeroLocus_inter_open`).
- [`WhitneyStratification.lean`](Papers/arxiv_2304_10822/WhitneyStratification.lean) — Smooth manifold partitions, smooth
  stratifications `IsSmoothStratification`, Grassmannian tangent maps `tangentGrassmannian` into
  `TauCeti.finiteGrassmannian`, Whitney regularity Conditions (A) and (B) (`SatisfiesWhitneyA`,
  `SatisfiesWhitneyB`, `IsWhitneyStratification`), and Grassmannian tangent/secant convergence along
  smooth algebraic curve sections (`tendsto_tangentGrassmannian_subCurve`,
  `secant_tendsto_polyTangentLine`).
- [`LocalChartStratification.lean`](Papers/arxiv_2304_10822/LocalChartStratification.lean) — Local transverse curve charts
  `LocalTransverseChart` (`exists_localTransverseChart`), canonical $(2N+1)$-stratum Whitney
  stratification `whitneyStrata` (`isWhitneyStratification_whitneyStrata`,
  `erratum_stratification_frontier_index_slip`), Jacobian rank constancy along 1-dimensional strata
  (`finrank_fderiv_eq_one_of_common_factor`), and $(2N-1)$-stratum relaxed stratification
  `relaxedStrata` together with its failure of Whitney Condition (A)
  (`not_satisfiesWhitneyA_relaxedStrata`).
- [`Desingularization.lean`](Papers/arxiv_2304_10822/Desingularization.lean) — Subsection 2.1 (`Desingularization`
  sub-namespace): algebraic odd-power rescaling `F ↦ F / F_i^{2k}` (`pderiv_rescaled_eq_mul`),
  weighted cylindrical blow-up of $\dot{x} = x^{2k+1} \pm \varepsilon$, $\dot{x} = x^{2k+1}$
  (`blowupCircleVF`, `blowup_simple_system_pullback`), hyperbolicity of boundary sinks $0, \pi$ and
  unique interior source `interiorEq k`, explicit circle conjugacies (`circleConjugacy`,
  `circleConjugacyMinus`), and the even-power root-count trichotomy (`even_pow_add_const_roots_*`).
- [`DegenerateTranscritical.lean`](Papers/arxiv_2304_10822/DegenerateTranscritical.lean) — Subsection 2.2 and Appendix B.1
  Example 1 (`DegenerateTranscritical` sub-namespace): four-line degenerate transcritical system,
  pairwise transversality, stability exchange along $y = x/2$, invariant canard curve `canardCurve`,
  spherical blow-up `thetaDot`/`phiDot`, ten equatorial equilibria, invariant canard meridian
  $\theta = -\pi + \arctan(1/2)$, and endpoint discrepancy check
  (`erratum_appendix_b1_endpoints_mismatch`).
- [`DegeneratePitchfork.lean`](Papers/arxiv_2304_10822/DegeneratePitchfork.lean) — Subsection 2.2 and Appendix B.1 Example 2
  (`DegeneratePitchfork` sub-namespace): two-line-and-parabola degenerate pitchfork system, reduced
  parabola flow `reducedFlowParabola`, weighted spherical blow-up (`blowupMap`,
  `blowup_linear_system_minus_eps`), equatorial equilibria `arcsin φ⁻¹ = arctan (1 / √φ)`,
  time-reversing meridian reflection symmetry (`integralCurve_reflect_meridian`), and sign/equilibrium
  checks (`erratum_appendix_b1_sign_mismatch`, `erratum_equatorDot_arctan_inv_goldenRatio_pos`).
- [`SingularCanards.lean`](Papers/arxiv_2304_10822/SingularCanards.lean) — Appendix A and Section 2: oblique fast-fiber
  projection `fastFiberProj`, `IsStratifiedVectorField`, `IsSingularCanard`, existence of singular
  canards on relaxed stratifications (`prop_singular_canards`), sharp repaired forms of
  `lm:condition` and `prop:mult` (`lm_condition_sharp`, `prop_mult_sharp`), counterexamples
  without fast-foliation transversality (`erratum_fig_connection1`,
  `erratum_fig_connection2_blowup`, `erratum_lm_condition_fold_vanishing`), and bridges/witnesses
  (`transcritical_exists_singularCanard`, `transcritical_exists_stratified_canard`,
  `twoBranch_exists_lm_condition_sharp`, `pitchfork_exists_singularCanard_parabola`).
- [`DiscreteMaps.lean`](Papers/arxiv_2304_10822/DiscreteMaps.lean) — Subsection 3.1: Euler discretization `eulerMap`,
  critical fixed set `fixedSetEuler`, tangential multiplier $1$ (`fderiv_eulerMap_zero_tangent`) and
  normal multiplier `normalMultiplier`, small-step hyperbolicity equivalence
  (`abs_normalMultiplier_ne_one_iff`, `positive_normalMultiplier_witness`), period-doubling
  counterexample (`erratum_discrete_unit_circle_period_doubling`), chart reduced map `chartReducedMap`,
  discrete singular canards `IsDiscreteSingularCanard`, `prop_singular_canards_discrete`,
  `prop_mult_discrete_sharp`, `lm_condition_discrete`, and concrete witnesses
  (`twoBranch_exists_discrete_singularCanard`, `transcritical_exists_discrete_singularCanard`).

## Formalization Notes

Every discrepancy, omitted hypothesis, and typographical slip identified while formalizing
`arXiv:2304.10822v2` is verified by a compiling counterexample and sharp repair under standard
Lean axioms:

1. **Fast-foliation transversality and regularity in `\label{lm:condition}`,
   and `\label{fig:connections}` (`sections/stratification.tex:101-137, 196-198`, `arXiv:2304.10822v2`)**:
   Pairwise transversality of the critical branches together with $X_1(p_s) \neq 0$,
   $X_1(p_s) \wedge T_{p_s} V(F_i) = 0$, and nonvanishing reduced flow away from $p_s$ does not
   alone ensure continuity (or existence of a singular canard) for the oblique fast-fiber
   projection $\rho \circ X_1$ when the normalized fast-foliation direction $w(p_s)$ of $(A_1, B_1)$
   becomes tangent to $V(F_i)$ at $p_s$ (note that at an intersection $p_s$ of $N \ge 2$ branches,
   raw $(A_1(p_s), B_1(p_s)) = (0, 0)$ identically):
   - *Blow-up obstruction*: For $X_0(x, y) = (x y, x^3 y)$ and $X_1(x, y) = (1, x + y)$ along
     $F_0 = y$, `erratum_fig_connection2_blowup` shows $\rho \circ X_1(x, 0) = (1 - 1/x, 0)$
     diverges at $(0, 0)$ (and `erratum_fig_connection1` verifies the obstruction of
     `fig:connection1` when $X_1(p_s) \notin T_{p_s} V(F_i)$).
   - *Fold-vanishing counterexample*: For $X_0(x, y) = (x(y - x^2), 0)$ and
     $X_1(x, y) = (1, x^2 + y)$ with $F_1 = x$ and $F_0 = y - x^2$,
     `erratum_lm_condition_fold_vanishing` shows the branches are pairwise transverse at $(0, 0)$
     with $X_1(0, 0) = (1, 0) \neq 0$ tangent to $V(F_0)$, yet $\rho \circ X_1$ jumps from
     $(x, 2x^2)$ to $(1, 0)$ and its smooth extension $(x, 2x^2)$ vanishes at $(0, 0)$ without
     admitting a singular canard.
   - *Section 2.2 Example 2 behavior*: In the degenerate pitchfork system
     $X_0 = ((x + y/2)(x - y/2)(y - x^2), 0)$, $X_1 = -(1, x)$, the horizontal fast direction
     $(1, 0)$ is tangent to $y = x^2$ at $(0, 0)$, so raw $\rho \circ X_1$ equals $(-1/2, -x)$ for
     $x \neq 0$ and jumps to $(-1, 0)$ at $(0, 0)$; here the smooth extension $q \mapsto (-1/2, -q_1)$
     is nonzero at $(0, 0)$ and yields the singular canard
     (`pitchfork_fastTangent_at_origin`, `pitchfork_exists_singularCanard_parabola`).
   - *Sharp repair*: Assuming $C^\infty$ regularity of $w$ and $X_1$ near $p_s$ and fast-foliation
     transversality $\mathrm{d}F_{i_0}(p_s)(w(p_s)) \neq 0$ for a smooth local normalization $w$ of
     $(A_1, B_1)$ along $(U_0 \cap V(F_{i_0})) \setminus \{p_s\}$ (alongside $X_1(p_s) \neq 0$ and
     $X_1(p_s) \wedge T_{p_s} V(F_{i_0}) = 0$), `prop_mult_sharp`, `prop_mult_sharp_of_contDiffAt`,
     `lm_condition_sharp`, and `lm_condition_sharp_contDiffOn` establish smoothness of the oblique
     projection near $p_s$ and existence of a singular canard (and similarly `prop_mult_discrete_sharp`
     and `lm_condition_discrete` in the discrete-time setting).

2. **Stratification frontier-condition index slip (`sections/stratification.tex:53`,
   `arXiv:2304.10822v2`)**:
   Item (2) prints $\{ \mathcal{S}' \in \mathfrak{X} \mid \dim(\mathcal{S}) = 0 \}$ in place of
   $\dim(\mathcal{S}') < \dim(\mathcal{S})$ (for 1-dimensional strata, $\dim(\mathcal{S}') = 0$
   with $\mathcal{S}' \subseteq \overline{\mathcal{S}}$).
   `LocalTransverseChart.erratum_stratification_frontier_index_slip` provides a compiling
   counterexample showing that for any `1 ≤ N`, the canonical `(2N + 1)`-stratum Whitney
   stratification `C.whitneyStrata` violates the literal printed condition, while
   `IsSmoothStratification` implements the standard lower-dimensional frontier condition, verified on
   `C.whitneyStrata` in `LocalTransverseChart.isSmoothStratification_whitneyStrata`.

3. **Degenerate transcritical blow-up endpoints (`sections/appendix.tex:38`, Appendix B.1,
   `arXiv:2304.10822v2`)**:
   Setting $\theta = -\pi + \arctan(1/2)$ gives the minus-sign endpoint $-(\pi - \arctan(1/2))$ on
   the invariant canard meridian (`DegenerateTranscritical.thetaDot_neg_pi_add_arctan_half`),
   congruent mod $2\pi$ to $\pi + \arctan(1/2)$ (`stratification.tex:269`), whereas the plus-sign
   angle $\pi - \arctan(1/2)$ is not invariant (`DegenerateTranscritical.thetaDot_pi_sub_arctan_half_ne_zero`);
   the antipodal endpoint connected across $\varphi = 0$ is $\theta = \arctan(1/2)$
   (`DegenerateTranscritical.erratum_appendix_b1_endpoints_mismatch`).

4. **Sign convention in Appendix B.1 degenerate pitchfork equations (`sections/appendix.tex:43-44`,
   `arXiv:2304.10822v2`)**:
   The unnumbered Appendix B.1 system prints $+\epsilon$ and $+\epsilon x$, whereas Section 2.2
   (`stratification.tex:228-231`) defines $X_1 = -(1, x)$ giving
   $-\epsilon$ and $-\epsilon x$, which reproduces `\label{eq:bu_pitchfork}` (`appendix.tex:49-62`)
   upon weighted spherical blow-up (`DegeneratePitchfork.blowup_linear_system_minus_eps`), while
   $+\epsilon, +\epsilon x$ gives a strictly different blow-up field at $(\theta, \phi) = (0, \pi/4)$
   (`DegeneratePitchfork.erratum_appendix_b1_sign_mismatch`).

5. **Equatorial equilibria for the degenerate pitchfork blow-up (`sections/stratification.tex:269`,
   `sections/appendix.tex:67`, `arXiv:2304.10822v2`)**:
   Factoring the numerator of `\label{eq:equatorial_pitchfork}` gives
   $2 \sin\theta \cos^2\theta (\cos^2\theta - \sin\theta) = 0$, so the non-axial equilibria on
   $(0, \pi)$ satisfy $\sin\theta = 1/\varphi$, i.e., $\theta = \arcsin(1/\varphi) = \arctan(1/\sqrt{\varphi})$
   and $\theta = \pi - \arcsin(1/\varphi) = \pi - \arctan(1/\sqrt{\varphi})$, rather than the
   printed $\arctan(1/\varphi)$ and $\pi - \arctan(1/\varphi)$ where `equatorDot` is strictly
   positive (`DegeneratePitchfork.equatorDot_eq_zero_iff_Ioo`,
   `DegeneratePitchfork.arcsin_inv_goldenRatio_eq_arctan`,
   `DegeneratePitchfork.erratum_equatorDot_arctan_inv_goldenRatio_pos`).

6. **Discrete-time unit-circle multiplier and step-size qualification (`sections/discussion.tex:22`,
   `arXiv:2304.10822v2`)**:
   Along every 1-dimensional critical stratum $V(F_i)$, `Id + δ D X₀` fixes $T_q V(F_i)$ so the
   tangential multiplier is always $1 \in S^1$ (`fderiv_eulerMap_zero_tangent`). Thus the
   non-unit-circle condition applies to the normal multiplier $1 + \delta \mu$
   (`normalMultiplier`), and $\delta \neq 0$ additionally requires $|\delta \mu| < 2$ to rule out
   the period-doubling multiplier $-1$ (`erratum_discrete_unit_circle_period_doubling`,
   `abs_normalMultiplier_ne_one_iff`).
