# Lyapunov Exponents and Shear-Induced Chaos for a Hopf Bifurcation with Additive Noise

## Source & Attribution

- **Title**: *Lyapunov exponents and shear-induced chaos for a Hopf bifurcation with additive noise*
- **Author(s)**: Peter H. Baxendale
- **Copyright**: Copyright © 2023 Peter H. Baxendale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.03962 (`arXiv:2312.03962`, submitted 2024-07-26); DOI: https://doi.org/10.1007/s00440-024-01301-4; *Probability Theory and Related Fields* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a complete, `sorry`-free Lean 4 formalization of `arXiv:2312.03962` inside
`namespace Papers.«arxiv-2312.03962»` (exported via `Papers/arxiv-2312.03962.lean`), verified
entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
additional axioms or open-conjecture hypotheses.

All results are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Planar state and tangent spaces on `EuclideanSpace ℝ (Fin 2)` and projective-polar state space
  `Set.Ioi (0 : ℝ) × AddCircle Real.pi`.
- Complementary error function `TauCeti.Real.erfc` for the stationary radial normalization and
  upper-bound stability threshold $\widehat{J}$.
- Diffusion generators, Bakry–Émery carré du champ, Foster–Lyapunov existence, ball-localized
  Hörmander hypoellipticity, Hopf strong positivity, bounded-ratio stationary uniqueness, and
  non-compact generator-adjoint criteria in `ProbabilityTheory` (`PaperLib/Probability/`).

## Mathematical Highlights

1. **Projective-polar diffusion, global stationary uniqueness, and Furstenberg–Khasminskii
   exponent (`HopfGenerator`, `HopfDiffusion`, `HopfDensity`, `HopfUniqueness`, `HopfLyapunov`)**:
   Formalizes the normal-form drift and linearized operator (Eqs. (1) and (2)), $SO(2)$
   and reflection equivariance, rotating-frame drift (`Remark 5.1`), tangent-norm integral identity
   (Eq. (30)), projective-polar generator $\mathcal{L}$ on $(0, \infty) \times
   \mathbb{R}/(\pi\mathbb{Z})$, Foster–Lyapunov existence of an invariant probability measure,
   smooth strictly positive stationary density via local Hörmander regularity and Hopf's strong
   minimum principle, global uniqueness of $\widetilde{\nu}$ (`existsUnique_isHopfInvariantProbMeasure`),
   canonical Furstenberg–Khasminskii top Lyapunov exponent $\lambda(\mu, a, b, \sigma)$
   (`hopfLyapunov`), reflection symmetry $\lambda(\mu, a, b, \sigma) = \lambda(\mu, a, -b, \sigma)$,
   and Proposition 3.1 space-time scaling (Eqs. (17)–(19)).
2. **Upper-bound stability criterion and Chemnitz–Engel threshold (`RadialBounds`, `UpperBoundJ`,
   `ImkellerLedererODE`, `ImkellerThreshold`)**:
   Proves Remark 2.1 (`K_{a, \alpha, \sigma}` normalization and `[DELR]` comparison), Remark 2.2
   (extremal properties of $Q(r, \psi)$ across $|b| \le \sqrt{3}\,a$), Proposition 2.1
   (`|b| \le a \widehat{J}(\mu / \sqrt{2 a \sigma^2}) \implies \lambda(\mu, a, b, \sigma) < 0`),
   Baxendale's cubic-potential integral formula (Eq. (16)) for the Imkeller–Lederer function
   $\Psi(\zeta)$, and existence and uniqueness of the Engel–Lamb–Rasmussen critical threshold
   $c_\ast > 0$ (`existsUnique_pos_imkellerPsi_eq_zero`) with full sign trichotomy.
3. **Large-shear $b^{2/3}$ asymptotics and DELR Conjecture D (`AiryShearODE`, `AiryShearAdjoint`,
   `RiccatiAlgebra`, `RescaledShearAlgebra`, `RiccatiAdjoint`, `ShearSecondAdjoint`, `LargeShear`)**:
   Proves smooth bounded solvability of the fast projective Airy–shear ODE $\mathcal{M}_0 G =
   \Phi - \gamma_0$ gluing across $w = \pm\infty$ (`Lemma 6.5`), the two-step Riccati and
   rescaled-shear adjoint method (`Proposition 6.1`, `Corollaries 6.1 & 6.2`, `Proposition 6.2`),
   pointwise and uniform large-shear asymptotics $\lambda(\mu, a, b, \sigma) / (2 b \sigma)^{2/3}
   \to \gamma_0 \int r^{2/3}\,d\nu$ (`Theorems 3.1 & 3.2`), `Corollary 3.1(i)–(iii)`, and
   confirmation of Doan–Engel–Lamb–Rasmussen Conjecture D (`Corollary 3.2`).
4. **Uniform and pointwise Chemnitz–Engel limits and large-$\mu$ cones (`ChemnitzEngelAdjoint`,
   `ChemnitzEngelLimit`, `StabilityDiagram`)**:
   Proves the uniform Chemnitz–Engel small-noise approximation
   $|\lambda(\mu, a, b, \sigma) - 2\mu \Psi(b^2 \sigma^2 / (2\mu^2 a))| < \varepsilon$ for
   $b\sigma \in D$ (`Theorem 3.4`), deduces the full Chemnitz–Engel limit (`Theorem 2.1`,
   including $b = 0$), and proves `Corollary 3.5(i)–(ii)` describing the subcritical stable and
   supercritical unstable cones in $(\mu, b)$ parameter space separated by
   $b / \mu = \sqrt{2 c_\ast}$.
5. **Small-noise $O(\sigma^4)$ expansion, stochastic bifurcation, and stability diagram
   (`RadialConcentration`, `SmallNoiseFlow`, `SmallNoiseAdjoint`, `SmallNoise`,
   `SmallNoiseTruncation`, `SmallNoiseTheorem`, `StabilityDiagram`)**:
   Constructs the noiseless projective-polar flow $\Xi_t$ and singular transport adjoints $F_0, F_2$
   solving $\mathcal{L}_0 F_0 = Q$ and $\mathcal{L}_0 F_2 + \mathcal{L}_2 F_0 = (a^2 + b^2)/(2\mu a)$,
   proves exponential concentration of $\widetilde{\nu}$ away from the hyperbolic saddle
   `(√(μ/a), ψ_*)` (`Lemma 9.2`) and Appendix A radial Gaussian/tail estimates (`Lemmas A.1–A.2`),
   and establishes `|\lambda(\mu, a, b, \sigma) + \frac{a^2 + b^2}{2\mu a}\sigma^2| \le K \sigma^4`
   (`Theorem 3.3`), quantitative separation from `[DNR]` when $2 b^2 \ne a^2$, negative-$\mu$ and
   zero-$\mu$ small-noise behavior, `Corollaries 3.3 & 3.4`, stochastic bifurcation destruction vs.
   two-transition sign change (`Section 3.4`), and the unified stability diagram (`Figures 1 & 2`,
   `stability_diagram_ce_cones_and_strip`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `AiryShearODE.lean` | `airyGamma0`, cubic-exponential integral ratio, `shearPhi`, and `shearM0` |
| `AiryShearAdjoint.lean` | Smooth bounded projective Airy–shear ODE solutions gluing across `±∞` (`Lemma 6.5`) |
| `ImkellerLedererODE.lean` | `imkellerPsi`, `imkellerPhi`, `imkellerM3`, and smooth bounded adjoint `imkellerAdjointG` (`Lemma 8.3`) |
| `ImkellerThreshold.lean` | Formula Eq. (16), monotonicity, and unique critical root `chemnitzEngelCrit` (`c_*`) |
| `RadialBounds.lean` | `hopfQ`, `radialDensity`, `radialMeasure`, Remarks 2.1 & 2.2, and radial moments |
| `RadialConcentration.lean` | Radial scaling, FKG monotonicity, Gaussian domination, and `Lemmas A.1–A.2` |
| `UpperBoundJ.lean` | `hopfJ`, `hopfJhat`, strict monotonicity, asymptotics, and Section 2.1 upper bound |
| `HopfGenerator.lean` | Planar drift, linearized flow, `hopfQHat`/`hopfHHat`, Eq. (30), and `hopfGenerator` |
| `HopfDiffusion.lean` | 1D radial marginal identification and Foster–Lyapunov existence of stationary measures |
| `HopfDensity.lean` | Isothermal chart, Hörmander bracket condition, and smooth strictly positive stationary density |
| `HopfUniqueness.lean` | Global uniqueness of `IsHopfInvariantProbMeasure` on `(0, ∞) × AddCircle π` |
| `HopfLyapunov.lean` | `hopfInvariantMeasure`, `hopfLyapunov`, Proposition 3.1 scaling, Proposition 2.1, `μ < 0` small noise, and Appendix B |
| `RiccatiAlgebra.lean` | Riccati-tangent operators `hopfLr`, `hopfLz`, `hopfLrz`, `hopfAdjointFz`, and `Proposition 6.1` |
| `RescaledShearAlgebra.lean` | Rescaled generator `shearM`, intertwining (`Lemma 6.4`), and Chemnitz–Engel hierarchy (`Lemma 8.2`) |
| `RiccatiAdjoint.lean` | Smooth polar lift `hopfAdjointFpolar`, non-compact vanishing `∫ L F dν = 0`, and `Corollaries 6.1 & 6.2` |
| `ShearSecondAdjoint.lean` | Polar–shear pullback, `Proposition 6.2`, and uniform large-shear kernel (`Theorem 3.2`) |
| `ChemnitzEngelAdjoint.lean` | `Lemma 8.1`, `Proposition 8.1`, and uniform Chemnitz–Engel kernel (`Theorem 3.4`) |
| `LargeShear.lean` | `Theorems 3.1 & 3.2`, `Corollaries 3.1 & 3.2` (DELR Conjecture D), `μ = 0` remark, and `|F|/V → 0` |
| `ChemnitzEngelLimit.lean` | `Theorem 3.4`, nonzero-shear `Theorem 2.1`, `Corollary 3.5(i)–(ii)`, and sign-change witnesses |
| `SmallNoiseFlow.lean` | Deterministic projective-polar flow `hopfDetFlow`, semigroup law, and saddle/node asymptotics |
| `SmallNoiseAdjoint.lean` | Singular transport adjoints `hopfSmallNoiseF1` (`F₀`) and `hopfSmallNoiseF2` (`F₂`) and exact PDEs |
| `SmallNoise.lean` | Uniform `C²` bounds (`Lemma 9.1`), saddle neighborhood decay (`Lemma 9.2`), and tail decay |
| `SmallNoiseTruncation.lean` | Smooth radial–angular cutoffs and truncated remainder bounds (`K₁, K₂, K₃`) |
| `SmallNoiseTheorem.lean` | `Theorem 3.3` (`O(σ⁴)` small-noise expansion), `[DNR]` comparison, and Remark 2.1 counterexample |
| `StabilityDiagram.lean` | Full `Theorem 2.1` (including `b = 0`), `Corollaries 3.3 & 3.4`, Section 3.4 stochastic bifurcation, gapless cone, and stability diagram |

See [Formalization Notes](#formalization-notes) for minor typographical discrepancies noted in `StocHopf_Bax.tex` and
their Lean counterexample witnesses.

## Formalization Notes

This file records minor typographical discrepancies observed in the compiled TeX source
`StocHopf_Bax.tex` of Peter H. Baxendale, *"Lyapunov exponents and
shear-induced chaos for a Hopf bifurcation with additive noise"*, `arXiv:2312.03962` (submitted
2024-07-26; DOI: `10.1007/s00440-024-01301-4`), together with the corresponding Lean 4 declarations
in `namespace Papers.«arxiv-2312.03962»`.

### Statement Discrepancies

1. **Section 2.1, Remark 2.1 (`StocHopf_Bax.tex` line 228) — Exponential sign
   in the denominator of the Cartesian normalizing constant $K_{a, \alpha, \sigma}$**
   - **Source text**: The rightmost expression on line 228 writes
     $K_{a, \alpha, \sigma} = \sqrt{2a / (\pi^3 \sigma^2)} / (\mathrm{erfc}(-\alpha / \sqrt{2a\sigma^2})\,e^{-\alpha^2 / (2a\sigma^2)})$,
     with a minus sign in $e^{-\alpha^2 / (2a\sigma^2)}$ in the denominator, whereas the preceding
     equality $1 / (\pi Z(\alpha, a, \sigma))$ evaluates to $e^{+\alpha^2 / (2a\sigma^2)}$ in the
     denominator upon completing the square $\frac{\alpha}{\sigma^2} r^2 - \frac{a}{2\sigma^2} r^4
     = \frac{\alpha^2}{2a\sigma^2} - \frac{a}{2\sigma^2}(r^2 - \frac{\alpha}{a})^2$.
   - **Formalization & counterexample**:
     `Papers.«arxiv-2312.03962».cartesianNormFactor_mul_integral_cartesianUnnorm`
     (`RadialBounds.lean`) proves that $K_{a, \alpha, \sigma}$ with $e^{+\alpha^2 / (2a\sigma^2)}$
     in the denominator normalizes $\int_{\mathbb{R}^2} \exp((\alpha \|x\|^2 - \frac{1}{2}a\|x\|^4)
     / \sigma^2)\,dx$ to $1$ for all $a > 0$, $\sigma > 0$, and $\alpha \in \mathbb{R}$ (and also
     establishes the `[DELR]` ratio identity and $\alpha \to \pm\infty$ limits).
     `Papers.«arxiv-2312.03962».delrNormTypo_mul_integral_cartesianUnnorm_ne_one`
     (`SmallNoiseTheorem.lean`) proves that using $e^{-\alpha^2 / (2a\sigma^2)}$ in the denominator
     multiplies the unnormalized planar integral to $e^{\alpha^2 / (a\sigma^2)} \ne 1$ for every
     $a > 0$, $\sigma > 0$, and $\alpha \ne 0$ (giving $e \ne 1$ at $a = \alpha = \sigma = 1$).

2. **Section 3.5, Corollary 3.5(ii) (`StocHopf_Bax.tex` line 471) —
   Repeated endpoint in the supercritical sector condition**
   - **Source text**: Under the hypothesis $\sqrt{2 c_\ast} < c_3 < c_4$, line 471 states that
     $\lambda(\mu, 1, b, 1) > 0$ whenever $\mu \ge \mu_0$ and $c_3 \le b / \mu \le c_3$, repeating
     $c_3$ in place of the upper endpoint $c_4$ (compare line 481, which explicitly chooses $c_4$
     equal to the large-shear threshold $k_2$ from Corollary 3.1).
   - **Formalization & counterexample**:
     `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_mem_Icc_div_mu`
     (`ChemnitzEngelLimit.lean`) proves $\lambda(\mu, 1, b, 1) > 0$ across the full supercritical
     sector $c_3 \le b / \mu \le c_4$ for $\mu \ge \mu_0$ (and
     `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_mem_Icc_scaled` proves the general
     dimensionless scaled version). `Papers.«arxiv-2312.03962».chemnitzEngel_cor_typo_omits_sector`
     (`ChemnitzEngelLimit.lean`) exhibits the interior ray $b = \frac{c_3 + c_4}{2}\mu$, where
     $c_3 < b / \mu < c_4$ and $\lambda(\mu, 1, b, 1) > 0$ hold for all $\mu \ge \mu_0$ while the
     literal inequality $c_3 \le b / \mu \le c_3$ fails.

### Proof-Text Typographical Notes

- **Section 3.1 (`StocHopf_Bax.tex` line 276)**: In the proof of Proposition 3.1,
  the specialization from Eq. (17) to Eq. (18) writes $A = \sigma\sqrt{a}$ instead
  of $A = 1 / (\sigma\sqrt{a})$ (with $B = \sqrt{A a}$); the statement of Eq. (18) itself is
  exact (`hopfLyapunov_scale_unit` in `HopfLyapunov.lean`).
- **Section 7 (`StocHopf_Bax.tex` lines 1075 and 1107)**: Line 1075 writes $k_1^{2/3}$ for
  $\kappa_1^{2/3}$ (`setIntegral_compl_Icc_two_thirds_radialMeasure_le` in
  `RadialConcentration.lean`), and line 1107 writes $0 < \sigma \le \sigma_0^2$ twice where the
  hypothesis is $0 < \sigma \le \sigma_0$ (`exists_k3_hopfLyapunov_pos_of_neg_mu` in
  `LargeShear.lean`).
- **Section 9 (`StocHopf_Bax.tex` lines 1323 and 1406)**: In the $\lambda_2$ formula (line 1323),
  $\mathcal{L}_2 F_0(\sqrt{\mu/a}, \psi_0)$ writes $\psi_0$ for the attracting projective fixed
  point $[\pi / 2] \in \mathbb{R} / (\pi\mathbb{Z})$ (`hopfGen2_hopfSmallNoiseF1_stable` in
  `SmallNoiseAdjoint.lean`), and in the Proof of Theorem 3.3 (line 1406),
  $\mathcal{L}_0 F_2 + \mathcal{L}_2 F_0 = -\lambda_1$ writes $-\lambda_1$ for
  $-\lambda_2 = (a^2 + b^2) / (2 \mu a)$ (`hopfGen0_hopfSmallNoiseF2_add_hopfGen2_hopfSmallNoiseF1`
  in `SmallNoiseAdjoint.lean`). Neither affects the statement of Theorem 3.3.
- **Section 9 (`StocHopf_Bax.tex` lines 1523 and 1571)**: In the proof of Lemma 9.2,
  line 1523 writes $|g''(\psi)| = |-2(b\sin 2\psi + a\sin 2\psi)|$ in place of
  $|-2(b\cos 2\psi + a\sin 2\psi)|$ (`SmallNoise.lean`), and line 1571 writes $\sqrt{c_2/\gamma}$
  for $\sqrt{c_4/\gamma}$ matching $c_4 - \gamma\delta^2$ on line 1578. Neither affects the bound
  $|g''(\psi)| \le 2\sqrt{a^2 + b^2}$ or Lemma 9.2.
