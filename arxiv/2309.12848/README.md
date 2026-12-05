# Chimeras in the Two-Community Kuramoto Model with an External Drive

Formalization in Lean 4 of the analytical derivations, Ott–Antonsen manifold reduction,
polar chimera equations, interior equilibrium existence, and saddle-focus bifurcation
criteria from Jens Grønborg, *Chimeras in the two-community Kuramoto model with an external
drive* (`arXiv:2309.12848v1`).

## Formalization Notes

The following minor typographical discrepancies appear in the compiled LaTeX source of Jens
Grønborg, *Chimeras in the two-community Kuramoto model with an external drive*
(`arXiv:2309.12848v1`). Each item is resolved in the formalization and accompanied by an
explicit counterexample in Lean.

1. **Factor of $2$ on the external drive inside the two-community sum (`oa.tex`, eq. `\label{kured}`, line 13)**:
   In `introduction.tex` (`\label{ku}`, line 15), the external drive enters each oscillator's
   velocity once as $+\Lambda \sin(\Omega t - \theta_{\sigma k})$. In `oa.tex` (`\label{kured}`,
   line 13), writing $\frac{1}{2i}\sum_{\sigma'=1}^2 (K_{\sigma\sigma'} r_{\sigma'} e^{-i\beta}
   + \Lambda) e^{-i\theta_\sigma} - \mathrm{c.c.}$ places $\Lambda$ inside the two-term sum
   $\sum_{\sigma'=1}^2$, which evaluates to $\sum_{\sigma'=1}^2 \Lambda = 2\Lambda$ and yields
   $2\Lambda\sin(\Omega t - \theta_\sigma)$ instead of $\Lambda\sin(\Omega t - \theta_\sigma)$
   whenever $\Lambda \neq 0$.
   - **Formal resolution**: `twoCommunityCouplingField` places $+\Lambda$ outside
     $\sum_{\sigma'=1}^2$, and `twoCommunityKuramotoRHS_eq_complex` proves exact equality with
     `\label{ku}` in co-rotating coordinates.

2. **Prose description of $\alpha_\sigma$ as a "real function" (`oa.tex`, line 25)**:
   Line 25 describes the Ott–Antonsen Fourier coefficient generator $\alpha_\sigma(\omega_\sigma, t)$
   as "a real function", whereas lines 46–48 take its complex conjugate ${\alpha_\sigma^n}^*$ and
   line 70 evaluates $r_\sigma = \alpha_\sigma(\omega_{\sigma 0} - i\Delta_\sigma, t)^*$. If
   $\alpha_\sigma$ were real-valued on $[0, 2\pi]$, the continuum order parameter $r_\sigma =
   \int \alpha_\sigma^* g_\sigma\,d\omega$ would always be real, contradicting complex order
   parameters with nontrivial phase ($\phi_1, \phi_2 \notin \pi\mathbb{Z}$).
   - **Formal resolution**: `ottAntonsenDensity` and `ottAntonsenRiccatiRHS` take $\alpha \in
     \mathbb{C}$ with $\|\alpha\| < 1$.

3. **Conjugation and sign typos in the Lorentzian complex ODE (`oa.tex`, eq. `\label{1f}`, lines 74–77)**:
   Evaluating `\label{1e}` at $\omega_\sigma = \omega_{\sigma 0} - i\Delta_\sigma$ and taking
   complex conjugates via $r_\sigma(t) = \overline{\alpha_\sigma(\omega_{\sigma 0} - i\Delta_\sigma, t)}$
   gives
   $$\frac{\partial r_\sigma}{\partial t} = \left(-\Delta_\sigma + i(\omega_{\sigma 0} - \Omega)\right) r_\sigma + \frac{1}{2}\sum_{\sigma'=1}^2 \left(K_{\sigma\sigma'} r_{\sigma'} e^{i\beta} + \Lambda - \left(K_{\sigma\sigma'} r_{\sigma'}^* e^{-i\beta} + \Lambda\right) r_\sigma^2\right).$$
   In `oa.tex` (`\label{1f}`, lines 75–77), the linear term is printed as $\Delta_\sigma +
   i(\omega_{\sigma 0} - \Omega) r_\sigma^*$ (missing $-r_\sigma$ on $\Delta_\sigma$ and
   conjugating $r_\sigma$), and the coupling terms have swapped conjugates/signs on $r_{\sigma'}^*
   e^{-i\beta}$ and $r_\sigma^2$. At $r_1 = r_2 = 0$, $\Delta_\sigma > 0$, $\Lambda = 0$, the
   printed formula gives $\partial r_\sigma/\partial t = \Delta_\sigma \neq 0$ rather than $0$.
   - **Formal resolution**: `twoCommunityComplexODE` states the exact conjugate ODE, proved in
     `ottAntonsen_lorentzian_reduces_to_complexODE`, and `twoCommunityComplexODE_erratum_counterexample`
     exhibits the discrepancy at $r = 0$, $\Delta = 1$, $\Lambda = 0$.

4. **Sine instead of cosine in the $\phi_2$ coupling term (`nr.tex`, eq. `\label{kuf}`, line 18)**:
   Taking the imaginary part of $\dot r_2 / r_2$ for $r_1 = e^{-i\phi_1}$, $r_2 = r e^{-i\phi_2}$
   under the shifted Sakaguchi angle $\beta_{\mathrm{OA}} = \pi/2 - \beta$ yields
   $$\frac{d\phi_2}{dt} = \omega_2 - \frac{1+r^2}{4r}\left((1-A)\cos(\phi_1 - \phi_2 + \beta) + (1+A)r\cos(\beta) + 2\Lambda\sin(\phi_2)\right).$$
   Line 18 of `nr.tex` prints $(1-A)\sin(\phi_1 - \phi_2 + \beta)$ in place of $(1-A)\cos(\phi_1 - \phi_2 + \beta)$ (whereas the corresponding term in $d\phi_1/dt$ on line 17 correctly uses $\cos$). At $r = 1$, $A = 0$, $\beta = 0$, $\Lambda = 0$, $\omega_2 = 0$, $\phi_1 = \pi/2$, $\phi_2 = 0$, the exact complex ODE gives $\dot\phi_2 = -\frac{1}{2}(\cos(\pi/2) + 1) = -1/2$, whereas the printed $\sin$ formula gives $-\frac{1}{2}(\sin(\pi/2) + 1) = -1 \neq -1/2$.
   - **Formal resolution**: `chimeraPolarVectorField` uses $\cos(\phi_1 - \phi_2 + \beta)$ in its
     third component, proved equivalent to the complex ODE in `complexODE_reduces_to_chimeraPolar`,
     and `chimeraPolar_dphi2_erratum_counterexample` verifies the discrepancy at $(r, \phi_1, \phi_2) = (1, \pi/2, 0)$.

## Source & Attribution

- **Title**: *Chimeras in the two-community Kuramoto model with an external drive*
- **Author(s)**: Jens Grønborg
- **Copyright**: Copyright © 2023 Jens Grønborg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.12848 (`arXiv:2309.12848v1`); arXiv nlin.AO / math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers/arxiv_2309_12848/` are proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`
and `PaperLib.Dynamics.PhaseReduction.PeriodicAverage`.

Every analytical derivation in the compiled preprint (`article.tex`, `introduction.tex`,
`oa.tex`, `nr.tex`) is formalized:
- The finite-$N$ two-community driven Kuramoto model and its co-rotating
  complex order-parameter reduction.
- The continuum Vlasov continuity equation, the Ott–Antonsen Poisson-kernel
  Fourier ansatz, mode-by-mode reduction, equivalence with the
  complex Riccati ODE, and invariance of the unit disk $\|\alpha_\sigma\| < 1$
  and unit circle $\|\alpha_\sigma\| = 1$.
- Exact evaluation of the continuum order parameter $r_\sigma(t) =
  \overline{\alpha_\sigma(\omega_{\sigma 0} - i\Delta_\sigma, t)}$ for a
  Lorentzian (Cauchy) frequency density via Cayley transformation to Cauchy's integral
  formula on the unit disk, and derivation of the coupled two-community complex ODE.
- Symmetry and polar reduction under normalized symmetric coupling
  $K_{11} = K_{22} = \frac{1+A}{2}$, $K_{12} = K_{21} = \frac{1-A}{2}$, shifted Sakaguchi
  parameter $\beta_{\mathrm{OA}} = \frac{\pi}{2} - \beta$, zero dispersion $\Delta_\sigma = 0$,
  and synchronized community 1 ($|r_1| = 1$).
- $2\pi$-periodicity on the solid torus $[0, 1] \times \mathbb{T}^2$, dynamical invariance of
  the completely synchronized boundary torus $r = 1$, existence of interior chimera equilibria
  with $0 < r < 1$, and algebraic linearization criteria for saddle-node, Bogdanov–Takens,
  zero-Hopf, and neutrally-divergent Shilnikov saddle-focus bifurcations ($\lambda_1 +
  \mathrm{Re}(\mu_1) + \mathrm{Re}(\mu_2) = 0 \iff \mathrm{tr}(Df) = 0$).

The numerical continuation curves and trajectories generated in the Numerical Analysis section
using `AUTO-07p`/`HomCont` and `XPPAUT` (Figures 1–2) are numerical bifurcation plots rather
than analytical theorems and are outside the scope of symbolic proof. Four minor typographical
discrepancies in `arXiv:2309.12848v1` are documented with counterexamples in
`## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2309_12848.lean`](Papers/arxiv_2309_12848/) — Top-level entry point importing all
  modules of the formalization.
- [`Papers/arxiv_2309_12848/KuramotoVlasov.lean`](Papers/arxiv_2309_12848/KuramotoVlasov.lean) — Finite-$N$ two-community
  driven Kuramoto model, co-rotating order-parameter reduction,
  continuum Vlasov continuity equation, Ott–Antonsen Poisson-kernel ansatz, Fourier mode reduction, complex Riccati ODE, and
  unit-disk/unit-circle invariance.
- [`Papers/arxiv_2309_12848/LorentzianReduction.lean`](Papers/arxiv_2309_12848/LorentzianReduction.lean) — Inner angular
  integral on the Ott–Antonsen manifold, Cayley–Cauchy evaluation of the Lorentzian frequency
  integral, coupled two-community complex ODE, and zero-dispersion
  unit-circle/unit-disk invariance.
- [`Papers/arxiv_2309_12848/ChimeraBifurcations.lean`](Papers/arxiv_2309_12848/ChimeraBifurcations.lean) — Symmetric
  coupling and 3D polar chimera ODE system, invariant synchronized torus $r = 1$,
  interior chimera fixed points, and $3 \times 3$ Jacobian bifurcation / Shilnikov trace criteria.
- `## Formalization Notes` — Statement discrepancies in
  `arXiv:2309.12848v1` with counterexamples and corrected formal statements.
