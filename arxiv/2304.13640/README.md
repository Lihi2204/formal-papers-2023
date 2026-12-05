# Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive Molecular Communication Channels

Lean 4 formalization of Fardad Vakilipoor, Abdulhamid N. M. Ansari, and Maurizio Magarini,
*Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive Molecular Communication
Channels* (`arXiv:2304.13640v1`), proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Scope & Foundations

Every mathematical definition, PDE identity, coupled Volterra convolution system and Laplace
derivation, closed-form infinite series, analytical limit derivation (Appendix A), and 3D spatial
barycenter formula in Sections II, III, V, and Appendix A of `arXiv:2304.13640v1` is formalized
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical
shared carriers from Mathlib and PaperLib (`TauCeti.Real.erfc`, `EuclideanSpace ℝ (Fin 3)`,
`Metric.closedBall`, `Metric.sphere`, `Matrix (Fin p) (Fin p) ℝ`, `MeasureTheory.integral`, and
`intervalIntegral`). In Section III-A (Eq. 24), the unit-interval bound `|γ(d, t)| < 1` is proved
on the separated/diffusive regime `2 R ≤ d`, `d + R ≤ 2 √(D t)`, `400 R (d + R) < d √(D t)`
(together with a counterexample on `R < d < √2 R` logged in `## Formalization Notes`).
Section IV reports stochastic particle-based Monte Carlo simulation (PBS) curves and empirical
curve comparisons (Figs. 2–3, 5–10, Table I); its concrete 3D multi-receiver benchmark topologies
(Figs. 4, 7, and 9) are instantiated in `BarycenterGeometry.lean` to verify joint satisfiability of
the analytical hypotheses, while raw Monte Carlo particle trajectories and numerical plots are
empirical simulations rather than mathematical theorems.

## Module Map

All declarations reside in `namespace Papers.arxiv_2304_13640` and are re-exported by
`Papers/arxiv_2304_13640.lean`:

| Module | Paper Section & Equations | Main Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2304_13640/SISOChannel.lean` | Sec. II-A, Eqs. (1)–(5) | 3D radial Fick's second law (`radialLaplacian`, `absorbingSphereConc_satisfies_fick`, `absorbingSphereConc_at_boundary`), SISO hitting rate and absorption rate (`sisoHittingRate`, `sisoAbsorptionRate`), cumulative absorbed molecule count via `TauCeti.Real.erfc` (`sisoCumulativeAbsorbed`), improper time-integral identity `∫ u in Set.Ioc 0 t, n(u) = N(t)` (`sisoCumulativeAbsorbed_eq_integral`), and exact Laplace transforms (`laplaceHittingRate`, `integrableOn_exp_mul_sisoHittingRate`, `sisoHittingRate_laplace`, `sisoCumulativeAbsorbed_laplace`). |
| `Papers/arxiv_2304_13640/MultiReceiverChannel.lean` | Sec. II-B & II-C, Eqs. (6)–(12) | SITO coupled Volterra convolution system and exact Laplace-domain derivation (`causalConvolution`, `SitoVolterraSystem`, `laplace_setIntegral_Ioc_eq`, `laplace_causalConvolution_eq`, `SitoVolterraSystem.toSitoLaplaceSystem`), Laplace-domain `2 × 2` matrix system and explicit inverse (`sitoLaplaceMatrix`, `sitoLaplaceMatrix_mulVec_iff`, `sitoLaplaceDet_pos`, `sitoLaplaceMatrix_mulVec_sol`, `sitoLaplaceMatrix_inv_mulVec`), summability and exact Laplace equivalence of the time-domain `erfc` infinite series `N₁(t)` (`sitoCumulativeAbsorbed₁`, `summable_sitoDirectTerm`, `summable_sitoCrossTerm`, `sitoCumulativeAbsorbed₁_laplace_eq_sol₁`), and SIMO `p × p` Laplace system with strict diagonal-dominance nonsingularity and high-frequency invertibility (`simoLaplaceMatrix`, `simoLaplaceMatrix_mulVec_iff`, `simoLaplaceMatrix_isUnit_det`, `simoLaplaceMatrix_mulVec_eq_iff_inv`, `eventually_simoLaplaceMatrix_isUnit_det_atTop`, `simoLaplaceMatrix_two_eq_sito`). |
| `Papers/arxiv_2304_13640/BarycenterAnalysis.lean` | Sec. III-A & Appendix A, Eqs. (19)–(24), (32)–(38) | Spherical ring-decomposition parameters `α, β, k, m` (`ringSqDist`, `ringBeta`, `ringDiffParam`, `surfaceReactionParam`), scaled complementary error function `erfcx` and its large-argument asymptotic `x * erfcx(x) → 1 / √π` (`erfc_eq_exp_neg_sq_mul_erfcx`, `tendsto_mul_erfcx_atTop`), complete Appendix A `w → ∞` reaction-rate limit `Y(θ, t; w) → Y_∞(θ, t)` (`finiteReactionTermB_eq_erfcx`, `tendsto_finiteReactionTermA_atTop`, `tendsto_finiteReactionTermB_atTop`, `tendsto_finiteReactionKernel_atTop`), analytical barycenter parameter `γ(d, t)` with regime positivity and `\|γ(d, t)\| < 1` (`analyticalGamma`, `absorbingRingKernel_pos_of_regime`, `abs_analyticalGamma_lt_one`, `analyticalGamma_denominator_integrand_neg_counterexample`), large-time convergence `γ(d, t) → γ_stat(d, R)` as `t → ∞` (`tendsto_analyticalGamma_atTop_time`), and far-field vanishing `γ_stat(d, R) → 0` as `d → ∞` (`stationaryGamma`, `tendsto_stationaryGamma_atTop`). |
| `Papers/arxiv_2304_13640/BarycenterGeometry.lean` | Sec. III-A, III-B, IV & V, Eqs. (13)–(14), (25)–(35) | Closest surface point on `Metric.sphere C R` and nearest-point optimality on `Metric.closedBall C R` (`closestSurfacePoint`, `closestSurfacePoint_mem_sphere`, `dist_closestSurfacePoint_le`), positive-source attraction and negative-source repulsion barycenters (`attractionBarycenter`, `repulsionBarycenter`), Newton-inspired gravitational coupling weights and partition of unity (`gravitationalCoupling`, `simoSelfWeight`, `simoMutualWeight`, `simoWeights_sum_eq_one`), composite SIMO and SITO barycenters (`simoBarycenter`, `sitoBarycenter₁`, `sitoBarycenter₂`, `analyticalSitoBarycenter₁`, `analyticalSimoBarycenter`), receiver-ball containment `B_i ∈ Metric.closedBall C_i R_i` (`simoBarycenter_mem_closedBall`, `analyticalSimoBarycenter_mem_closedBall`), `p = 2` reduction (`simoBarycenter_two_eq_sitoBarycenter₁`, `simoBarycenter_two_eq_sitoBarycenter₂`), large-time and far-field centered-barycenter limits (`tendsto_analyticalSimoBarycenter_atTop_time`, `simoBarycenter_eq_center_of_gamma_zero`), receiver-separation Laplace determinant bridge (`dist_center_barycenter_gt_radius`, `sitoLaplaceDet_pos_of_barycenter`), and concrete Section IV benchmark instantiations for Figs. 4, 7, and 9 (`equalRadiusSitoBenchmark_barycenter_mem_closedBall`, `touchingSitoBenchmark_barycenter_mem_closedBall`, `fiveReceiverSimoBenchmark_barycenter_mem_closedBall`). |

## Formalization Notes

1. **Section III-A, Eq. (24) (`MAIN.tex`, lines 494–500): Positivity of the ring weight integrand and unit-interval bound `0 ≤ γ(d, t) ≤ 1`**

   - **Compiled claim in `arXiv:2304.13640v1`**: After defining the analytical barycenter parameter `γ(d, t)` in Eq. (24) as the `R cos θ`-weighted average over `θ ∈ [0, π]` with respect to the asymptotic `w → ∞` ring reaction-rate kernel
     $$Y_\infty(\theta, t) = \frac{\alpha R + \beta R^2}{2\alpha^{3/2}}\,\mathrm{erfc}\!\left(\frac{k}{2\sqrt{t}}\right) + \frac{R^2 e^{-k^2/(4t)}}{2\sqrt{\pi}}\left(\frac{k\sqrt{D} + \beta}{\alpha\sqrt{Dt}}\right),$$
     where $\alpha = d^2 + R^2 - 2dR\cos\theta$, $\beta = -R + d\cos\theta - d\sin\theta$, and $k = \sqrt{\alpha / D}$, the paper states (`MAIN.tex`, line 499): *"Hence we take the integral of all rings as weights of their centers on the diameter. The denominator acts as a normalizing factor because we want that the value of $\gamma$ stays between one and zero."* Under the paper's standing geometric assumption $0 < R < d$ (a point source strictly outside the receiver sphere of radius $R$), the ring weights $Y_\infty(\theta, t)$ are implicitly treated as positive on $\theta \in [0, \pi]$ so that the normalized average satisfies $|\gamma(d, t)| \le 1$.
   - **Mathematical issue**: Under the standing assumptions $0 < R < d$, $D > 0$, and $t > 0$ alone, the kernel $Y_\infty(\theta, t)$ is **not** everywhere non-negative when $R < d < \sqrt{2}\,R$. Specifically, for $d = \frac{6}{5}$, $R = 1$ (so $0 < R < d$) and $\theta = \frac{\pi}{4}$, we have $\beta(\pi/4) = -1 < 0$ and $\alpha(\pi/4) = \frac{61}{25} - \frac{6\sqrt{2}}{5} < 1$, whence $\alpha R + \beta R^2 = \alpha - 1 < 0$ and $k\sqrt{D} + \beta = \sqrt{\alpha} - 1 < 0$. Because both $\mathrm{erfc}(k / (2\sqrt{t})) > 0$ and $\exp(-k^2 / (4t)) / (\alpha\sqrt{Dt}) > 0$ hold for every $D > 0$ and $t > 0$, both terms of $Y_\infty(\pi/4, t)$ are strictly negative ($Y_\infty(\pi/4, t) < 0$ for all $D, t > 0$), so $Y_\infty(\theta, t)$ cannot serve as a positive weight density across the entire range $0 < R < d$.
   - **Formal counterexample**: Proved in `Papers/arxiv_2304_13640/BarycenterAnalysis.lean` as `Papers.arxiv_2304_13640.analyticalGamma_denominator_integrand_neg_counterexample`: for every $D > 0$ and $t > 0$, `absorbingRingKernel (6 / 5) 1 D t (Real.pi / 4) < 0`.
   - **Formalization**: When the source separation and observation time satisfy the separated/diffusive regime $2R \le d$, $d + R \le 2\sqrt{Dt}$, and $400\,R(d + R) < d\sqrt{Dt}$ (which requires diffusive length scales $\sqrt{Dt} > 400\,R(1 + R/d)$; note that at the Section IV $t = 2\,\mathrm{s}$ benchmarks with $R = 1\,\mu\mathrm{m}$, $d \in [2, 12]\,\mu\mathrm{m}$, and $D = 79.4\,\mu\mathrm{m}^2/\mathrm{s}$, we have $\sqrt{Dt} = \sqrt{158.8} \approx 12.60\,\mu\mathrm{m}$ and hence $d\sqrt{Dt} \le 151.2 < 1200 \le 400\,R(d + R) \le 5200$, so those $t = 2\,\mathrm{s}$ parameters do not satisfy this sufficient bound), `Papers.arxiv_2304_13640.absorbingRingKernel_pos_of_regime` proves $Y_\infty(\theta, t) > 0$ for all $\theta \in \mathbb{R}$, and `Papers.arxiv_2304_13640.abs_analyticalGamma_lt_one` establishes strictly positive normalizing denominator and $|\gamma(d, t)| < 1$.

## Source & Attribution

- **Title**: *Heuristic Barycenter Modeling of Fully Absorbing Receivers in Diffusive Molecular Communication Channels*
- **Author(s)**: Fardad Vakilipoor, Abdulhamid N. M. Ansari, Maurizio Magarini
- **Copyright**: Copyright © 2023 Fardad Vakilipoor, Abdulhamid N. M. Ansari, Maurizio Magarini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.13640 (`arXiv:2304.13640v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
