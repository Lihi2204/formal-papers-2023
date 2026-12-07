# Self-Similar Shock Dynamics for the Inviscid Burgers Equation (`arXiv:2311.09909v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matei Ioan Rădulescu, *"Self-similar shock dynamics satisfying the inviscid Burgers equation in planar, cylindrical and spherical problems"* (`arXiv:2311.09909v1`).

## Formalization Notes

Reference: Matei Ioan Rădulescu, *"Self-similar shock dynamics satisfying the inviscid Burgers equation in planar, cylindrical and spherical problems"*, `arXiv:2311.09909v1` (`BurgersSimilarity.tex`).

### Statement Discrepancies in Section 5

1. **Cylindrical sonic / saddle-point coordinate (`BurgersSimilarity.tex`, line 180)**:
   - **Preprint text**: *"The saddle point in the solution lies at $\zeta^* = 2^{1/2}$ for spherically imploding waves and at $\zeta^* = 2^{3/2}$ for cylindrically imploding waves."*
   - **Note**: For cylindrical implosion ($j = 1$, $\theta = -1/2$), the similarity profile satisfying $\phi(1) = 2$ is $\phi(\zeta) = 2 / \sqrt{\zeta}$ (`BurgersSimilarity.tex`, line 178). Solving the sonic condition $\phi(\zeta^*) = \zeta^*$ yields $(\zeta^*)^{3/2} = 2$, hence $\zeta^* = 2^{2/3}$ rather than $2^{3/2}$ (at $\zeta = 2^{3/2}$, $\phi(2^{3/2}) = 2 / 2^{3/4} = 2^{1/4} \ne 2^{3/2}$).
   - **Formalization**: `Papers.arxiv_2311_09909.not_isSonicPoint_implosionProfileCylindrical_two_rpow_three_halves` proves $\neg \mathrm{IsSonicPoint}\,\phi_{\mathrm{cyl}}\,(2^{3/2})$, and `Papers.arxiv_2311_09909.isSonicPoint_implosionProfileCylindrical_iff` establishes $\zeta^* = 2^{2/3}$ as the unique positive sonic coordinate.

2. **Spherical limiting characteristic coordinate (`BurgersSimilarity.tex`, line 206)**:
   - **Preprint text**: *"Fig. 2 shows the solution for the spherical implosion problem. The density field is given by $\rho = 2B/x$. The trajectory of characteristics are given by simple power laws by integrating $\mathrm{d}x/\mathrm{d}t = \rho$. The limiting characteristic is the one coincident with the $\zeta = 2^{3/2}$ curve."*
   - **Note**: In the spherical problem ($j = 2$), the similarity profile is $\phi(\zeta) = 2 / \zeta$ and the limiting characteristic coincides with $\zeta^* = 2^{1/2}$ (as correctly stated in line 180 and plotted in Figure 2 at $x = 2\sqrt{2}$ when $X(-2) = 2$), whereas $\phi(2^{3/2}) = 2^{-1/2} \ne 2^{3/2}$.
   - **Formalization**: `Papers.arxiv_2311_09909.not_isSonicPoint_implosionProfileSpherical_two_rpow_three_halves` proves $\neg \mathrm{IsSonicPoint}\,\phi_{\mathrm{sph}}\,(2^{3/2})$, and `Papers.arxiv_2311_09909.sphericalImplosionLimitingCharacteristic_eq` proves that $x^*(t) = 2^{1/2} X(t)$ is the limiting characteristic curve.

### Notation Conventions

- **Logarithmic differential notation (`BurgersSimilarity.tex`, line 90)**: The display equation writes $\frac{\mathrm{\ln \dot{X}}}{\mathrm{\ln X}}$ without the differential operator $\mathrm{d}$; this is formalized via time derivatives of $\ln \dot{X}(t)$ and $\ln X(t)$ in `Papers.arxiv_2311_09909.deriv_log_shockSpeed_eq`.
- **Mass subscripting (`BurgersSimilarity.tex`, lines 102–157)**: Line 102 denotes the planar, cylindrical, and spherical mass parameters by $m_1, m_2, m_3$, while lines 106–122 write $m_j$ indexed by $j \in \{0, 1, 2\}$.
- **Parenthesization (`BurgersSimilarity.tex`, line 151)**: The string `4/3\pi` denotes $(4/3)\pi$, formalized as `4 * Real.pi / 3` in `Papers.arxiv_2311_09909.similarityMassIntegral_explosionProfile_cylindrical`.

## Source & Attribution

- **Title**: *Self-similar shock dynamics satisfying the inviscid Burgers equation in planar, cylindrical and spherical problems*
- **Author(s)**: Matei Ioan Rădulescu
- **Copyright**: Copyright © 2023 Matei Ioan Rădulescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09909 (`arXiv:2311.09909v1`); arXiv physics.flu-dyn (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalizable definitions, derivations, and closed-form solutions across Sections 2–5 and Figures 1–2 of `BurgersSimilarity.tex` (`arXiv:2311.09909v1`) are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing the scalar Burgers flux and Rankine–Hugoniot framework from `PaperLib.Analysis.PDE.ConservationLaw`. See `## Formalization Notes` for two statement discrepancies in Section 5 concerning the sonic coordinate exponents (`2^{3/2}` vs. `2^{2/3}` and `2^{1/2}`), both disproved and repaired in `Papers/arxiv_2311_09909/Implosion.lean`.

## Module Map

- `Papers/arxiv_2311_09909/SimilarityODE.lean` — Planar ($j = 0$), cylindrical ($j = 1$), and spherical ($j = 2$) symmetry geometries, continuity and Burgers–Fickett PDEs (Eq. (3)), similarity coordinates (Eqs. (4)–(5)), partial-derivative chain rules, similarity ODE reduction (Eqs. (9)–(10)), power-law shock trajectories (Eq. (12)), and converse ODE integrations from constant $\theta$ and $X(0) = 0$ to $\dot{X} = B X^\theta$ and $X(t) = C t^N$.
- `Papers/arxiv_2311_09909/Explosion.lean` — Similarity solutions of the first kind (Section 4 and Figure 1): strong-shock Rankine–Hugoniot jump condition $\phi(1) = 2$, linear profile $\phi(\zeta) = 2\zeta$, engulfed mass integral (Eq. (15)), decay exponents $\theta = -(1 + j)$, mass constants $I_j = 2 k_j / (j + 2)$, shock trajectories $X(t) = C t^N$, mass-independent interior density $\rho(x, t) = \frac{2x}{(2 + j)t}$, PDE verification, and finite-time catch-up of interior characteristics.
- `Papers/arxiv_2311_09909/Implosion.lean` — Similarity solutions of the second kind (Section 5 and Figure 2): sonic regularity condition forcing $\theta = -j / 2$, implosion profiles $\phi(\zeta) = 2 / \zeta$ (spherical) and $\phi(\zeta) = 2 / \sqrt{\zeta}$ (cylindrical), characteristic vs. constant-$\zeta$ velocity coincidence (Eqs. (30) and (33)), time-independent interior densities $\rho = 2B / x$ and $\rho = 2B / \sqrt{x}$, exact sonic loci $\zeta^* = 2^{1/2}$ and $\zeta^* = 2^{2/3}$, separation of characteristics by the limiting characteristic, and disproofs of the two $\zeta^* = 2^{3/2}$ typos.
- `## Formalization Notes` — Factual record of Section 5 statement discrepancies and notation conventions.
