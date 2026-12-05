# Peaceman Well Block Problem For Time-Dependent Flows of Compressible Fluid

Lean 4 formalization of *Peaceman Well Block Problem For Time-Dependent Flows of Compressible
Fluid* (`arXiv:2309.05372v1`).

## Formalization Notes

The notes below record minor algebraic and differential discrepancies identified while formalizing
A. Ibraguimov, E. Zakirov, I. Indrupskiy, D. Anikeev, and A. Zhaglova, *Peaceman Well Block
Problem For Time-Dependent Flows of Compressible Fluid* (`arXiv:2309.05372v1`,
`Archive-RUDN-NNP.tex`). Section, equation, definition, proposition, lemma, theorem, and remark
numbers refer to the compiled paper numbering. Each item is witnessed by a compiling
counterexample in `Papers/arxiv_2309_05372/ErrataExamples.lean` and paired with its exact
mathematical form in the main modules.

### 1. Four-Directional Material Balance Accumulation Subscripts (Equations (1.3)–(1.6), Section 1)

- **Source statement**: In the four-directional algebraic material balance system
  (Equations (1.3)–(1.6)), the right-hand accumulation terms of the $+x$ balance (Equation (1.4))
  and the $-y$ balance (Equation (1.5)) are printed as
  $Q_x^+(p_{-r_0, 0}(s+\tau) - p_{-r_0, 0}(s))$ and
  $Q_y^-(p_{-r_0, 0}(s+\tau) - p_{-r_0, 0}(s))$, repeating the $-x$ pressure $p_{-r_0, 0}$ rather
  than using $p_{r_0, 0}$ and $p_{0, -r_0}$ respectively.
- **Note**: Each directional balance equation matches its flux term on the left-hand side with the
  corresponding directional well-block accumulation term on the right-hand side ($p_{r_0, 0}$ in
  Equation (1.4) and $p_{0, -r_0}$ in Equation (1.5)). With the verbatim $p_{-r_0, 0}$ subscript
  in Equation (1.5), summing Equations (1.5) and (1.6) under Definition 1 (Equations (1.9)–(1.13))
  produces a mixed $x$-direction increment unless $p_{r_0}^x$ and $p_{r_0}^y$ have equal time
  increments.
- **Formalization**: `IsDirectionalMaterialBalance` and `isDirectionalMaterialBalance_iff`
  (`Papers/arxiv_2309_05372/MaterialBalance.lean`) use `p_r0_posx` in Equation (1.4) and
  `p_r0_negy` in Equation (1.5), so `directional_balance_symmetric_x` and
  `directional_balance_symmetric_y` follow directly from `HasDirectionalSymmetry` without extra
  cross-axis hypotheses. `counterexample_directional_accumulation_subscript`
  (`Papers/arxiv_2309_05372/ErrataExamples.lean`) exhibits explicit symmetric and asymmetric
  solutions of `IsDirectionalMaterialBalance` for which the verbatim Equations (1.4)–(1.5) fail.

### 2. Symmetric Directional Compressibility Factor (Equations (1.14)–(1.17), Section 1)

- **Source statement**: Under Definition 1 ($Q_x^- = Q_x^+ = Q_x / 2$ and
  $Q_y^- = Q_y^+ = Q_y / 2$, Equation (1.11)), summing the $-x$ and $+x$ material balance equations
  (Equations (1.3)–(1.4)) is written in Equation (1.14) with right-hand storage term
  $Q_x \cdot 2 \cdot (p_{r_0}^x(s+\tau) - p_{r_0}^x(s))$ (and similarly $Q_y \cdot 2$ in
  Equation (1.15), $Q_x \cdot 2$ in Equation (1.16), and $Q(s) \cdot 4$ in Equation (1.17)).
- **Note**: Summing $Q_x^- + Q_x^+ = Q_x / 2 + Q_x / 2$ yields $Q_x$ (and $Q_x + Q_y = Q$ in the
  isotropic 2-D sum, consistent with Section 3, Equation (3.1), where no factor of $4$ appears in
  front of the storage term), rather than $2 Q_x$ or $4 Q$.
- **Formalization**: `directional_balance_symmetric_x`, `directional_balance_symmetric_y`, and
  `directional_balance_reduce_2d_isotropic` (`Papers/arxiv_2309_05372/MaterialBalance.lean`) prove
  the exact directional sums with coefficients `Q_x`, `Q_y`, and `Q_x + Q_y`, while
  `counterexample_symmetric_directional_factor` (`Papers/arxiv_2309_05372/ErrataExamples.lean`)
  exhibits an explicit solution where the extra factor of $2$ fails.

### 3. 1-D Pseudo-Steady-State Quadratic Root Chain (Equation (2.48), Section 2.3)

- **Source statement**: Following the quadratic equation
  $(R_0^{pss})^2 + 2 r_e R_0^{pss} - (r_e \Delta + \Delta^2) = 0$ (Equation (2.47) in the proof of
  Theorem 2), Equation (2.48) writes
  $$R_0^{pss} = \frac{-2r_e + \sqrt{4r_e^2 + 4\Delta r_e + 8\Delta^2}}{2}
  = \frac{\Delta}{1 + \sqrt{1 + \frac{\Delta}{r_e} + 2\frac{\Delta^2}{r_e^2}}} + \frac{2\Delta^2}{r_e}.$$
- **Note**: The positive root of Equation (2.47) is
  $-r_e + \sqrt{r_e^2 + \Delta r_e + \Delta^2} = \frac{\Delta + \Delta^2 / r_e}{1 + \sqrt{1 + \Delta/r_e + \Delta^2/r_e^2}}$
  (with $4\Delta^2$ rather than $8\Delta^2$ inside the radical), and when rationalizing the
  radical with $8\Delta^2$, the term $+ 2\Delta^2 / r_e$ belongs in the numerator over
  $1 + \sqrt{\cdots}$ rather than outside the fraction.
- **Formalization**: `peacemanRadiusPSS1D`, `peacemanRadiusPSS1D_solves_quadratic`,
  `peacemanRadiusPSS1D_unique_pos`, `peacemanRadiusPSS1D_rationalized`,
  `tendsto_peacemanRadiusPSS1D_atTop`, and `strictAntiOn_peacemanRadiusPSS1D`
  (`Papers/arxiv_2309_05372/OneDimRegimes.lean`) formalize the exact root of Equation (2.47) and
  prove both its convergence to $\Delta / 2$ as $r_e \to \infty$ and its strict decrease in $r_e$.
  `counterexample_pss1d_quadratic_chain` (`Papers/arxiv_2309_05372/ErrataExamples.lean`) verifies
  the numerical discrepancy at $\Delta = 1, r_e = 1$.

### 4. 1-D Boundary-Dominated Relative Time-Increment Constraint (Definition 6, Equation (2.51), Section 2.4)

- **Source statement**: Item 3 of Definition 6 (Equation (2.51)) writes
  $$\frac{p_0(s+\tau)}{p_0(s)} = \mathbf{P}_0(\Delta, r_e) \frac{e^{-C(K,r_e)\cdot \tau} - 1}{\tau}.$$
- **Note**: For the fundamental separable eigenmode $u_0(x,t) = e^{-K\lambda_0^2 t}\sin(\lambda_0 x)$
  of Proposition 1 with $\mathbf{P}_0 = 1$ and $C = K\lambda_0^2$, the ratio
  $p_0(s+\tau)/p_0(s)$ equals $e^{-C\tau}$ rather than $(e^{-C\tau} - 1)/\tau$. The intended
  left-hand side is the relative difference quotient $\frac{p_0(s+\tau) - p_0(s)}{\tau \cdot p_0(s)}$,
  which is used in Equation (2.69).
- **Formalization**: `IsBD1DConstraint` and `bd1DAnalyticalSol_satisfies_constraints`
  (`Papers/arxiv_2309_05372/OneDimRegimes.lean`) formalize the relative difference quotient
  constraint, and `counterexample_bd1d_constraint_ratio`
  (`Papers/arxiv_2309_05372/ErrataExamples.lean`) witnesses the discrepancy at
  $K = 1, r_e = 1, R_0 = 1/4, \Delta = 1/2$ ($0 < R_0 < \Delta < r_e$), proving that no
  $s$- and $\tau$-independent constant $P_0$ satisfies Definition 6 item 3 (Equation (2.51))
  verbatim for $s = 0$ and all $\tau \neq 0$.

### 5. 1-D Boundary-Dominated Eigenmode Decay Exponent (Proposition 1, Equation (2.57), Section 2.4)

- **Source statement**: Proposition 1 writes the analytical solution of the 1-D diffusion problem
  $\partial_x(K \partial_x u_0) = \partial_t u_0$ ($c_0 = 1$, Equation (2.52)) in Equation (2.57)
  as $u_0(x, t) = e^{-K \lambda_0 t} \sin(\lambda_0 x)$ with $\lambda_0 = \pi / (2 r_e)$
  (Equation (2.61)), whereas the proof of Lemma 1 (Equations (2.65)–(2.68)) uses
  $e^{-K \lambda_0^2 t} \sin(\lambda_0 x)$.
- **Note**: Because $\partial_{xx} \sin(\lambda_0 x) = -\lambda_0^2 \sin(\lambda_0 x)$,
  the PDE $K \partial_{xx} u_0 = \partial_t u_0$ holds when the temporal decay exponent is
  $-K \lambda_0^2 t$ rather than $-K \lambda_0 t$ whenever $\lambda_0 \neq 1$.
- **Formalization**: `bd1DAnalyticalSol` and `bd1DAnalyticalSol_pde`
  (`Papers/arxiv_2309_05372/OneDimRegimes.lean`) use the exact factor `-K * λ_0^2 * t` and verify
  all boundary conditions, initial conditions, and time-independence ratios of Proposition 1,
  while `counterexample_bd1d_eigenmode_exponent` (`Papers/arxiv_2309_05372/ErrataExamples.lean`)
  verifies the PDE failure of `-K * λ_0 * t` at $K = 1, r_e = 1$.

### 6. 1-D Boundary-Dominated Transcendental Equation Block-Size Factor (Lemma 1, Equation (2.62), Section 2.4)

- **Source statement**: Lemma 1 (Equation (2.62)) writes
  $$\sin(\lambda_0 R_0^{bd}) - \sin(\lambda_0 \cdot \Delta) + \frac{\lambda_0 \Delta}{2}
  = \sin(\lambda_0 \cdot R_0^{bd}) \cdot \frac{1}{2K} \cdot \frac{e^{-\lambda_0^2 \tau} - 1}{\tau}.$$
- **Note**: Dividing Equation (2.70) by $2K$ retains the grid-size factor $\Delta$ on the
  right-hand side ($\Delta / (2K)$ instead of $1 / (2K)$). Whenever $\Delta \neq 1$ (and
  $\sin(\lambda_0 R_0^{bd}) \neq 0$, $\tau > 0$), the unscaled Equation (2.62) and the
  material-balance Equation (2.70) have distinct roots.
- **Formalization**: Both `bd1DTranscendentalEq` (Equation (2.62)) and
  `bd1DTranscendentalEqScaled` (Equation (2.70) divided by $2K$), together with unique root
  existence and the $r_e \to \infty$ limit $\Delta / 2$, are formalized in
  `Papers/arxiv_2309_05372/OneDimRegimes.lean`, while `counterexample_bd1d_transcendental_delta`
  (`Papers/arxiv_2309_05372/ErrataExamples.lean`) exhibits $K = 1, r_e = 2, \Delta = 2, \tau = 1$
  where the unique solution of `bd1DTranscendentalEqScaled` does not solve `bd1DTranscendentalEq`.

### 7. 2-D Boundary-Dominated Asymptotic Remark Formula (Remark 15, Equation (4.20), Section 4)

- **Source statement**: Substituting $u_0(r, t) = e^{-\lambda_0 K t} \varphi_0(r)$
  (Equation (4.18)) into the 2-D material balance Equation (4.1) is summarized in Remark 15
  (Equation (4.20)) as
  $\varphi_0(R_0^{BD}(r_e, \Delta)) - \varphi_0(\Delta) = -\frac{2}{\pi} \ln \frac{\Delta}{R_0^{BD}(r_e, \Delta)}$.
- **Note**: Direct substitution of $p_0(s) = u_0(R_0, s)$, $p_1(s) = u_0(\Delta, s)$, and
  $q(s) = -2\pi r_w K \partial_r u_0(r_w, s)$ (Equation (4.19)) into Equation (4.1) ($h = 1$,
  $V_0 = \Delta^2$) in the $\tau \to 0$ limit yields
  $-4K(\varphi_0(R_0) - \varphi_0(\Delta)) - 2\pi r_w K \varphi_0'(r_w) = -\lambda_0 K \Delta^2 \varphi_0(R_0)$,
  retaining the wellbore flux $\varphi_0'(r_w)$ and block storage $\lambda_0 \Delta^2 \varphi_0(R_0)$.
- **Formalization**: `bd2DRadial_asymptotic_mb` (`Papers/arxiv_2309_05372/TwoDimBD.lean`) proves
  the exact $\tau \to 0$ asymptotic material balance identity, and
  `counterexample_bd2d_remark_formula` (`Papers/arxiv_2309_05372/ErrataExamples.lean`) constructs
  admissible annular eigenmode parameters $(r_w, r_e, \lambda, \Delta, R_0)$
  ($0 < r_w < \Delta < r_e$, $r_w < R_0 < r_e$, $\lambda > 0$ solving Equation (4.17),
  $\varphi_0(\Delta) \neq 0$, $\varphi_0(R_0) \neq 0$, $R_0 = \Delta$) where Remark 15
  (Equation (4.20)) holds as $0 = 0$ while `bd2DRadial_asymptotic_mb` fails.

## Source & Attribution

- **Title**: *Peaceman Well Block Problem For Time-Dependent Flows of Compressible Fluid*
- **Author(s)**: A. Ibraguimov, E. Zakirov, I. Indrupskiy, D. Anikeev, A. Zhaglova
- **Copyright**: Copyright © 2023 A. Ibraguimov, E. Zakirov, I. Indrupskiy, D. Anikeev, A. Zhaglova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.05372v1 (`arXiv:2309.05372v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, boundary-value verifications, transcendental well-block radius equations,
monotonicity theorems, and large-reservoir asymptotic convergence results in `arXiv:2309.05372v1`
are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), reusing the real Bessel and Neumann functions `Real.besselJ` and
`Real.besselYInt` from `PaperLib`.

- **1-D Steady-State, Pseudo-Steady-State, and Boundary-Dominated Regimes**: Complete proofs of
  well-block radius uniqueness, strict decrease with respect to exterior reservoir radius `r_e`,
  and asymptotic convergence to the classical 1-D Peaceman radius `Δ / 2` as `r_e → ∞`.
- **2-D Radial Pseudo-Steady-State Regime**: Complete proofs of radial velocity and pressure
  boundary-value solutions, existence and uniqueness of `R_0^{PSS}(r_e, Δ)` on `(0, r_e)`, strict
  decrease with respect to `r_e`, and convergence to the classical 2-D Peaceman radius
  `Δ * exp(-π / 2)` as `r_e → ∞`.
- **2-D Radial Boundary-Dominated Regime**: Verification of the radial Helmholtz Sturm–Liouville
  eigenmodes built from Bessel `J_0` and Neumann `Y_0` functions, determinant eigenvalue condition,
  time-independence ratios A-1–A-3, Sturm–Liouville Green flux identity, and asymptotic material
  balance relation (note that the source paper itself leaves existence and asymptotics of the
  2-D boundary-dominated radius to a future publication).

## Module Map

- `Papers/arxiv_2309_05372.lean` — Top-level umbrella importing all modules below.
- `Papers/arxiv_2309_05372/MaterialBalance.lean` — Four-directional algebraic material balance
  system, directional symmetry constraints (Definition 1), 1-D and isotropic 2-D reductions,
  parametric material balance, and 1-D finite-difference equivalence (Sections 1 and 2.1).
- `Papers/arxiv_2309_05372/OneDimRegimes.lean` — 1-D steady-state (`R_0 = Δ / 2`), 1-D
  pseudo-steady-state (`R_0^{pss}(Δ, r_e)` existence, uniqueness, monotonicity, and `r_e → ∞`
  limit), and 1-D boundary-dominated (`R_0^{bd}` transcendental equation, existence/uniqueness,
  and `r_e → ∞` limit via the Mean Value Theorem) regimes (Sections 2.2–2.4).
- `Papers/arxiv_2309_05372/TwoDimPSS.lean` — 2-D radial pseudo-steady-state material balance,
  radial velocity and pressure boundary value problems, exact transcendental equation for
  `R_0^{PSS}(r_e, Δ)`, existence/uniqueness, strict decrease in `r_e`, and convergence to
  `Δ * exp(-π / 2)` as `r_e → ∞` (Section 3).
- `Papers/arxiv_2309_05372/TwoDimBD.lean` — 2-D radial boundary-dominated material balance,
  time-independence conditions A-1–A-3, radial Helmholtz Sturm–Liouville eigenmodes built from
  `Real.besselJ 0` and `Real.besselYInt 0`, determinant eigenvalue equation, Green flux identity,
  and asymptotic material-balance relation (Section 4).
- `Papers/arxiv_2309_05372/ErrataExamples.lean` — Compiling counterexamples witnessing minor
  algebraic and differential discrepancies documented in `## Formalization Notes`.
- `## Formalization Notes` — Statement discrepancies and formalization notes.
