# Formalization of `arxiv-2302.00231`: *Projection constants for spaces of Dirichlet polynomials*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Andreas Defant, Daniel
Galicer, Martín Mansilla, Mieczysław Mastyło, and Santiago Muro, *Projection constants for spaces of
Dirichlet polynomials* (`main.tex`, `arXiv:2302.00231v2`, DOI:
`10.1007/s00208-023-02781-w`).

## Formalization Notes

*Paper*: Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, and Santiago Muro,
*Projection constants for spaces of Dirichlet polynomials*, `main.tex`.

Each entry below records the exact location in `main.tex`, a
mathematical explanation of the discrepancy, the compiling Lean counterexample satisfying all
remaining original hypotheses, and the sharp amended theorem alongside valid general cases.

---

### Note 1: Missing Factorwise Power-Injectivity in Product-Group Propositions

1. **Source location**: `main.tex`, Section 2.2.2, Proposition 2.6
   (lines 884–895) and Proposition 2.7 (lines 918–927).
2. **Mathematical explanation**: Given compact abelian groups $G_1, \dots, G_n$, an $n$-tuple of
   characters $(\gamma_1, \dots, \gamma_n) \in \widehat{G_1} \times \dots \times \widehat{G_n}$,
   and finite subsets $I_j \subseteq \mathbb{Z}$ (with $I_j = \{-m, \dots, m\}$ in Proposition
   2.6), the set $E = \{\gamma^\alpha: \alpha \in I_1 \times \dots \times I_n\} \subseteq
   \widehat{G}$ collapses distinct multi-indices $\alpha \ne \beta$ whenever $\gamma_j^k$ is not
   injective on $I_j$ (for instance when $\gamma_j$ has finite order $\le \mathrm{diam}(I_j)$, such
   as $\gamma_j = 1$). On $G = \mathbb{T}^1$ with $\gamma_1 = 1$ and $I_1 = \{-1, 0, 1\}$ ($m = 1$),
   $E = \{1\}$ spans the $1$-dimensional constant subspace of projection constant
   $\boldsymbol{\lambda}(\mathrm{Trig}_E(\mathbb{T}^1)) = 1$, whereas the uncollapsed integral
   formula evaluates to $\int_{\mathbb{T}} \lvert 1^{-1} + 1^0 + 1^1\rvert\,dz = 3 \ne 1$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2302_00231.prop_product_noninjective_counterexample`
     (`Papers/arxiv_2302_00231/TrigonometricPolynomials.lean`), matching the circle sharpness
     example in `PaperLib/Analysis/Fourier/CompactAbelianProjection/FourierProjection.lean`.
4. **Sharp amended theorems**:
   - `Papers.arxiv_2302_00231.projectionConstant_product_zpow_box` and
     `Papers.arxiv_2302_00231.projectionConstant_product_zpow_rect`
     (`Papers/arxiv_2302_00231/TrigonometricPolynomials.lean`), proving the exact product formula
     whenever `∀ j, Set.InjOn (fun k : ℤ ↦ γ j ^ k) (I j : Set ℤ)`, together with the general
     character-set product theorem
     `PaperLib.PontryaginDual.projectionConstant_trigPolySubmodule_piSpectrum`
     for arbitrary $E_j \subseteq \widehat{G_j}$ without any injectivity side-condition.

---

### Note 2: Missing Dimension Hypothesis $n \ge 2$ in the Spherical Babenko Corollary

1. **Source location**: `main.tex`, Section 2.2.3, Corollary 2.11
   (lines 1104–1109).
2. **Mathematical explanation**: Section 2.2.3 defines $J_2(\le m, n)$ for arbitrary
   $m, n \in \mathbb{N}$ (lines 1066–1069) and states without a dimension guard on $n$ that there
   exist positive constants $C_1 < C_2$ depending on $n$ such that
   $C_1 m^{(n-1)/2} \le \boldsymbol{\lambda}(\mathrm{Trig}_{J_2(\le m, n)}(\mathbb{T}^n)) \le
   C_2 m^{(n-1)/2}$ for all $m \in \mathbb{N}$. At $n = 1$, $J_2(\le m, 1) = \{-m, \dots, m\}$ so
   $\boldsymbol{\lambda}(\mathrm{Trig}_{J_2(\le m, 1)}(\mathbb{T})) = L_m >
   \frac{4}{\pi^2}\log(m + 1) \to \infty$ as $m \to \infty$, whereas $m^{(1-1)/2} = m^0 = 1$ is
   bounded; Babenko's power-law theorem holds only for $n \ge 2$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2302_00231.cor_spherical_dim_one_counterexample`
     (`Papers/arxiv_2302_00231/TrigonometricPolynomials.lean`) and
     `PontryaginDual.not_exists_spherical_upper_bound_dim_one`
     (`PaperLib/Analysis/CompactAbelianProjection/PolytorusAsymptotics.lean`).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2302_00231.projectionConstant_spherical_bounds`
     (`Papers/arxiv_2302_00231/TrigonometricPolynomials.lean`), proving the two-sided
     $m^{(n-1)/2}$ bounds for every $n \ge 2$, alongside the exact $n = 1$ identity with
     `Circle.lebesgueConst m` (`PontryaginDual.integral_norm_torusEuclideanBall_dim_one`).

---

### Note 3: Analytic Univariate Remainder Is $O(1)$ ($\not\to 0$), Not $o(1)$

1. **Source location**: `main.tex`, Introduction bullet 1 (line 365),
   Section 2.2.2 Eq. (18) (lines 873–877), and Section 3.2.1 Theorem 3.7
   (lines 1355–1359).
2. **Mathematical explanation**: In Section 2, $\mathrm{Trig}_{\le m}(\mathbb{T}) =
   \mathrm{Trig}_{\Lambda_1(\le m, 1)}(\mathbb{T})$ is defined as the analytic trigonometric
   polynomial space spanned by $\{z^k : 0 \le k \le m\}$ (line 579), isometric to
   $\mathcal{H}_\infty^{\le m}((n)_{n \in \mathbb{N}_0})$. Its projection constant is the analytic
   Lebesgue constant $L_m^+ = \frac{1}{2\pi}\int_0^{2\pi} \lvert \sum_{k=0}^m e^{-ikt}\rvert\,dt$.
   By Corollary 2.9(ii), $L_{2m}^+ = L_m$, where $L_m$ is the classical symmetric
   Lebesgue constant on $\{-m, \dots, m\}$ satisfying the Szegő–Fejér expansion
   $L_m = \frac{4}{\pi^2}\log(2m + 1) + c_{\mathrm{LW}} + o(1) =
   \frac{4}{\pi^2}\log(m + 1) + \bigl(\frac{4\log 2}{\pi^2} + c_{\mathrm{LW}}\bigr) + o(1)$.
   Explicitly, using the elementary odd-harmonic lower bound $L_m > \frac{4}{\pi^2}(1 + \log(m + 1))$
   for all $m \ge 1$, one has for every $m \ge 1$:
   \[
     L_{2m}^+ - \frac{4}{\pi^2}\log(2m + 1)
     = L_m - \frac{4}{\pi^2}\log(2m + 1)
     > \frac{4}{\pi^2}(1 - \log 2) > 0,
   \]
   so $L_x^+ - \frac{4}{\pi^2}\log(x + 1)$ does **not** tend to $0$ as $x \to \infty$ (the authors
   transferred the classical symmetric formula for $\mathrm{span}\{e^{ikt} : \lvert k\rvert \le m\}$
   without accounting for the additive $\pm O(1)$ shift between $L_x^+$ and $L_x$).
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2302_00231.analyticCircle_sub_log_bounded_and_not_tendsto_zero`
     (`Papers/arxiv_2302_00231/TrigonometricPolynomials.lean`),
   - `Papers.arxiv_2302_00231.thm_inte2_remainder_not_littleO`
     (`Papers/arxiv_2302_00231/DirichletPolynomials.lean`), and
   - `Circle.not_tendsto_analyticLebesgueConst_sub_log_zero`
     (`PaperLib/Analysis/CompactAbelianProjection/LebesgueConstant.lean`).
4. **Sharp amended theorems**:
   - `Papers.arxiv_2302_00231.projectionConstant_integerFreq_le_exact_and_asymptotic`
     (`Papers/arxiv_2302_00231/DirichletPolynomials.lean`), proving the exact identity
     $\boldsymbol{\lambda}(\mathcal{H}_\infty^{\le x}((n))) = L_x^+$, the explicit uniform $O(1)$
     remainder bound $\lvert L_x^+ - \frac{4}{\pi^2}\log(x + 1)\rvert \le 4$ for all $x \in \mathbb{N}$,
     and the exact asymptotic ratio $\lim_{x \to \infty} L_x^+ / \log(x + 1) = \frac{4}{\pi^2}$.

---

### Note 4: Binomial Index-Shift Typo $\binom{n + k + 1}{k}$ in Theorem 3.13

1. **Source location**: `main.tex`, Section 3.2.2, Theorem 3.13
   (lines 1513–1525).
2. **Mathematical explanation**: By Eq. (17) (line 861), the homogeneous simplex
   $\Lambda_1(k, n)$ has cardinality $\binom{n + k - 1}{k}$ for $n \ge 1$, so the degree-$\le m$
   simplex $\Lambda_1(\le m, n)$ (and hence $N_1(\le m, n)$) has cardinality
   $\sum_{k=0}^m \binom{n + k - 1}{k} = \binom{n + m}{m}$. Theorem 3.13 misprints $\binom{n + k - 1}{k}$
   as $\binom{n + k + 1}{k}$ inside both square roots. While inflating the upper bound keeps it
   true, inflating the lower bound makes the stated lower inequality false: at $m = 1, n = 1$,
   $N_1(\le 1, 1) = \{1, 2\}$ has $\boldsymbol{\lambda}(\mathcal{H}_\infty^{\{1, 2\}}((\log n))) =
   \frac{4}{\pi} \approx 1.2732$, whereas the misprinted lower bound equals
   $\frac{1}{\sqrt{2}}\sqrt{\binom{2}{0} + \binom{3}{1}} = \frac{1}{\sqrt{2}}\sqrt{4} = \sqrt{2}
   \approx 1.4142 > \frac{4}{\pi}$.
3. **Compiling Lean counterexample**:
   - `Papers.arxiv_2302_00231.lessm_binomial_index_shift_counterexample`
     (`Papers/arxiv_2302_00231/DirichletPolynomials.lean`).
4. **Sharp amended theorem**:
   - `Papers.arxiv_2302_00231.projectionConstant_ordinary_boundedSumExp_bounds`
     (`Papers/arxiv_2302_00231/DirichletPolynomials.lean`), proving for all $m \in \mathbb{N}$ and
     $n \ge 1$:
     \[
       \frac{1}{\sqrt{2^m}} \sqrt{\sum_{k=0}^m \binom{n + k - 1}{k}}
       = \frac{1}{\sqrt{2^m}} \sqrt{\binom{n + m}{m}}
       \le \boldsymbol{\lambda}\bigl(\mathcal{H}_\infty^{N_1(\le m, n)}((\log n))\bigr)
       \le \sqrt{\binom{n + m}{m}}
       = \sqrt{\sum_{k=0}^m \binom{n + k - 1}{k}}.
     \]

---

### Note 5: Degree-Shift Typo $\sqrt{\binom{n + m}{m}}$ at $m = 1$ in Section 4

1. **Source location**: `main.tex`, Section 4, lines 1705–1707 and
   lines 1735–1738 (surrounding the hypercontractive Sidon comparison display).
2. **Mathematical explanation**: Line 1706 states
   $\boldsymbol{\chi}_{\mathrm{mon}}(\mathrm{Trig}_{\le m}(\mathbb{T}^n)) \sim_{C^m}
   \sqrt{\binom{n + m}{m}}$ and lines 1736–1737 repeat
   $\boldsymbol{\chi}_{\mathrm{mon}}(\mathcal{H}_\infty^{N_1(\le m, n)}) \sim_{C^m}
   \boldsymbol{\lambda}(\mathcal{H}_\infty^{N_1(\le m - 1, n)}) \sim_{C^m} \sqrt{\binom{n + m}{m}}$
   (also writing $N_1(m, n)$ for $N_1(\le m, n)$). By Theorem 9.10 of Defant et al.\ (2019) — and
   as correctly reflected in the rightmost term $\bigl(\frac{n + m}{m}\bigr)^{(m-1)/2}$ of
   the hypercontractive comparison display (line 1716) — the hypercontractive Sidon constant of degree-$\le m$
   polytorus polynomials has exponent $\frac{m - 1}{2}$, matching
   $\sqrt{\binom{n + m - 1}{m - 1}} = \sqrt{\lvert \Lambda_1(\le m - 1, n)\rvert}$, **not**
   $\sqrt{\binom{n + m}{m}}$ (which has degree-$m$ growth $n^{m/2}$). At $m = 1$, every affine
   analytic polynomial $c_0 + \sum_{j=1}^n c_j z_j$ on $\mathbb{T}^n$ aligns phases to achieve
   $\boldsymbol{\chi}_{\mathrm{mon}}(\mathrm{Trig}_{\le 1}(\mathbb{T}^n)) = 1$ for all $n \ge 1$,
   whereas $\sqrt{\binom{n + 1}{1}} = \sqrt{n + 1} \to \infty$ as $n \to \infty$, so no constant
   $C^1$ can bound $\sqrt{\binom{n + 1}{1}} \le C^1 \cdot 1$ across all $n \ge 1$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2302_00231.sidon_polytorus_m_eq_one_refutation`
     (`Papers/arxiv_2302_00231/SidonConstants.lean`) and
     `PontryaginDual.not_exists_sqrt_choose_le_sidonConstant_torusAnalyticL1Ball_one`
     (`PaperLib/Analysis/CompactAbelianProjection/PolytorusAsymptotics.lean`).
4. **Sharp amended theorems**:
   - `Papers.arxiv_2302_00231.sidon_vs_pred_projection_polytorus_hypercontractive` and
     `Papers.arxiv_2302_00231.monomialBasisConstant_ordinary_boundedSumExp_equiv_pred`
     (`Papers/arxiv_2302_00231/SidonConstants.lean`), proving the exact hypercontractive
     equivalences ($m \ge 1, n \ge 1$):
     \[
       \boldsymbol{\chi}_{\mathrm{mon}}\bigl(\mathrm{Trig}_{\le m}(\mathbb{T}^n)\bigr)
       \sim_{C^m} \boldsymbol{\lambda}\bigl(\mathrm{Trig}_{\le m - 1}(\mathbb{T}^n)\bigr)
       \sim_{C^m} \sqrt{\binom{n + m - 1}{m - 1}}
       \sim_{C^m} \Bigl(\frac{n + m}{m}\Bigr)^{\frac{m - 1}{2}},
     \]
     and its Bohr counterpart on $\mathcal{H}_\infty^{N_1(\le m, n)}((\log n))$.

---

### Citation & Scope Note (Section 4 Univariate Analytic Sidon Display)

- **Source location**: `main.tex`, Section 4, lines 1682–1689.
- **Mathematical note**: The displayed inequality on lines 1682–1689 states
  $\sqrt{d} - O(\log d)^{\frac{2}{3} + \varepsilon} \le \boldsymbol{\chi}_{\mathrm{mon}}(\mathrm{Trig}_{\{k \colon 0 \le k \le d\}}(\mathbb{T})) \le \sqrt{d}$
  and cites Bombieri and Bourgain (*Int. Math. Res. Not.*
  2004(80):4307–4330). Bombieri–Bourgain (2004) establishes the $\frac{3}{2} + \varepsilon$
  exponent for Bohr's infinite-series majorant $m(r)$ as $r \to 1^-$ rather than
  $\frac{2}{3} + \varepsilon$ for finite-degree polynomials $\mathrm{Sid}(\{0, \dots, d\})$, so
  the stated $(\log d)^{\frac{2}{3} + \varepsilon}$ lower bound is not established by the cited
  reference and is omitted from the formalization. The formalization therefore establishes the
  unconditional two-sided bounds
  $\sqrt{d}/\sqrt{2} \le \mathrm{Sid}(\{0, \dots, d\}) \le \sqrt{d}$ for all $d \ge 1$ via
  Fejér–Zadoff–Chu and Szász's Fejér–Riesz argument
  (`Papers.arxiv_2302_00231.sidonConstant_analyticCircle_zero_to_d_bounds` in
  `Papers/arxiv_2302_00231/SidonConstants.lean` and
  `PontryaginDual.sidonConstant_analyticCircleSpectrumZero_le_sqrt` in
  `PaperLib/Analysis/CompactAbelianProjection/PolytorusAsymptotics.lean`).

## Source & Attribution

- **Title**: *Projection constants for spaces of Dirichlet polynomials*
- **Author(s)**: A. Defant, D. Galicer, M. Mansilla, M. Mastyło, S. Muro
- **Copyright**: Copyright © 2024 A. Defant, D. Galicer, M. Mansilla, M. Mastyło, S. Muro (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.00231 (`arXiv:2302.00231v2`); DOI:
  https://doi.org/10.1007/s00208-023-02781-w; *Mathematische Annalen*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes the paper's results on Rudin averaging, Berman–Marcinkiewicz–Rudin, Weissler
hypercontractivity, symmetric and analytic Lebesgue constants, Bessel $\ell_1^n(\mathbb{C})$
asymptotics, Bohr compactification, fixed-$m$ and uniform Sathe–Selberg $\Omega$-shell counting
bounds, Bondarenko–Seip's homogeneous Steinhaus lower bound, Szász's $\sqrt{d}$ Sidon bound on
$\{0, \dots, d\}$, the hypercontractive Bohnenblust–Hille polytorus Sidon bounds, the DFOOS
full-interval Dirichlet Sidon asymptotic, and Balasubramanian–Calado–Queffélec's homogeneous
Dirichlet Sidon bounds, together with the applications of Babenko's spherical Lebesgue-constant
bounds ($n \ge 2$) and Harper's full-interval Steinhaus first-moment bounds from `PaperLib`.
The univariate analytic Sidon display in Section 4 (lines 1682–1689) is formalized via the
unconditional Fejér–Zadoff–Chu lower bound $\sqrt{d}/\sqrt{2}$ and Szász upper bound $\sqrt{d}$
(`sidonConstant_analyticCircle_zero_to_d_bounds`) rather than the source's misquoted
Bombieri–Bourgain remainder claim (see `## Formalization Notes`).

## Architecture & Module Organization

### Supporting `PaperLib` Modules

1. **`PaperLib.Topology.Algebra.PontryaginDual.*`**:
   - Continuous character embeddings into $C(G, \mathbb{C})$ and $L^2(G, \mu_G)$, complete
     orthonormal `HilbertBasis`, Parseval's identity, Fourier uniqueness, closed-subgroup character
     extension, compact and discrete Pontryagin biduality, and dual classification of `Circle` and
     product tori `ι → Circle`.
2. **`PaperLib.Analysis.CompactAbelianProjection.*`**:
   - `RudinAveraging`: Banach–Steinhaus uniform bounds, Rudin's Haar-averaged retraction
     `ContRepresentation.rudinAverage`, norm minimality of unique equivariant retractions, and
     equality of absolute and relative projection constants in $C(K, \mathbb{K})$.
   - `PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection`: Peter–Weyl character
     density without `[T2Space G]`, Berman–Marcinkiewicz–Rudin formula
     $\lambda_{\mathbb{C}}(C_\Lambda(G)) = \int_G \|D_\Lambda\|\,d\mu_G$, Parseval
     $\sqrt{\lvert\Lambda\rvert}$ bound, and multiplicative product-group factorization.
   - `SidonMonomial`: $\Lambda(2)$, $N$-representation, and $B_2$ fourth-moment bounds, Rudin–
     Shapiro obstruction, `PontryaginDual.sidonConstant` multiplier duality, and Fejér–Zadoff–Chu
     $\sqrt{d/2}$ bounds.
   - `Weissler`: univariate and multivariate Weissler hypercontractive inequalities and polytorus
     multi-index ball/sphere combinatorics.
   - `LebesgueConstant`: symmetric and analytic Lebesgue constants $L_m$ and $L_m^+$, Fejér's
     quantitative bounds, non-convergence of $L_m^+ - \frac{4}{\pi^2}\log(m + 1)$ to $0$, exact
     $4 / \pi^2$ limits, and Lozinski–Kharshiladze polytorus box/cube formulas.
   - `BesselEllOne`: Jacobi–Anger Laurent expansions of $J_k(t)$ on `Circle`, Rutovitz's Bessel
     integral $\int_0^\infty \frac{1 - J_0(t)^n}{t^2}\,dt$ for $\lambda_{\mathbb{C}}(\ell_1^n)$,
     and the König–Schütt–Tomczak-Jaegermann $\frac{\sqrt{\pi}}{2}\sqrt{n}$ limit.
   - `PolytorusSidon`, `PolytorusSidonLower`, and `PolytorusAsymptotics`: Euclidean lattice balls,
     Babenko's spherical Lebesgue-constant pillar ($n \ge 2$) with $n = 1$ refutation, Szász's
     univariate $\sqrt{d}$ Sidon inequality via Fejér–Riesz factorization (under standard Lean
     axioms), and the DFOOS hypercontractive Bohnenblust–Hille polytorus Sidon bounds (proved
     unconditionally under standard Lean axioms).
3. **`PaperLib.Analysis.DirichletGroup.*`** (proved under standard Lean axioms):
   - `Polynomial`: boundary exponential characters, generalized and ordinary Dirichlet polynomial
     subspaces in `ℝ →ᵇ ℂ`, mean-value orthogonality, `UnconditionalSchauderBasis`, and
     Phragmén–Lindelöf half-plane norm equality.
   - `Ergodic`: `IsDirichletMap`, `IsAdaptedDirichletMap`, continuous character classification on
     $\mathbb{R}$, ergodic mean-value theorem, circle group, universal Bohr compactification
     `BohrReal`, Kronecker tori, and $\mathbb{Q}$-linear independence of prime logarithms.
   - `BohrProjection`: `bohrEquiv` linear isometric isomorphism, Haar and intrinsic ergodic
     projection-constant formulas, $\ell_1^{\lvert J\rvert}(\mathbb{C})$ identification under
     $\mathbb{Q}$-linear independence, and finite-prime polytorus Bohr reduction.
4. **`PaperLib.NumberTheory.SteinhausMultiplicative.*`**:
   - `Basic`: Steinhaus characters on `ℕ → Circle`, homogeneous shells `omegaShell`, finite-prime
     torus pushforward, exact evaluations $M_1(\{1\}) = 1$ and $M_1(\{1, 2\}) = 4/\pi$, Weissler
     bounded-$\Omega$ bounds, dyadic/logarithmic threshold obstructions, and prime-shell Sidon
     exactness.
   - `LandauShell` (proved under standard Lean axioms): Landau's fixed-$m$ counting asymptotic for
     `omegaShell m x` deduced from `SatheSelberg.lean`, fixed-$m$ Steinhaus shell growth, and the
     exact $m = 1$ limit $\frac{\sqrt{\pi}}{2}$.
   - `UniformShellLower` and `UniformSatheSelberg` (proved under standard Lean axioms): uniform
     Sathe–Selberg two-sided counting bounds on `omegaShell m x` for
     $1 \le m \le (2 - \delta)\log\log x$.
   - `HomogeneousSidonLower`, `HomogeneousSidonSlice`, and `HomogeneousSidon` (proved under
     standard Lean axioms): Balasubramanian–Calado–Queffélec $m$-homogeneous Dirichlet Sidon bounds
     $\Theta_m(x^{(m - 1)/(2 m)} / (\log x)^{(m - 1)/2})$.
   - `IntervalSidonLower`, `RoughOmegaShell`, `IntervalSidonSlice`, and `FullIntervalSidon` (proved
     under standard Lean axioms): DFOOS full-interval Dirichlet Sidon asymptotic
     $\log(\sqrt{x} / \mathrm{Sid}_{\mathrm{Dir}}(\{1, \dots, \lfloor x \rfloor\})) /
     \sqrt{\log x \log\log x} \to 1 / \sqrt{2}$.
   - `ShellReciprocalMoments`, `ShellReciprocalLower`, `SmoothRoughEnergy`, `HomogeneousLower`, and
     `AsymptoticPillars`: Bondarenko–Seip homogeneous Steinhaus lower bound and uniform synthesis
     up to $\frac{\log\log x}{2 e}$ under standard Lean axioms, together with re-exports (also
     proved under standard Lean axioms) of Selberg's uniform shell bounds, the DFOOS full-interval
     asymptotic, and Balasubramanian–Calado–Queffélec's homogeneous Sidon bounds, alongside
     Harper's full-interval first-moment pillar.

### Paper Modules (`Papers/arxiv_2302_00231/`)

All declarations in the paper modules reside in `namespace Papers.arxiv_2302_00231`.

| Module | Scope (`main.tex`) | Lines |
|:--- |:--- | ---: |
| `Papers/arxiv_2302_00231/TrigonometricPolynomials.lean` | Sections 1.1 & 2 (Eq. (4) through Corollary 2.11) | 709 |
| `Papers/arxiv_2302_00231/DirichletPolynomials.lean` | Introduction (supremum-norm identity) & Section 3 (Bohr's vision, Cases I–III) | 962 |
| `Papers/arxiv_2302_00231/SidonConstants.lean` | Section 4 (univariate, polytorus, and Dirichlet Sidon comparisons) | 531 |

## Source Correspondence Summary (`Papers.arxiv_2302_00231.*`)

- **Section 1.1 (Eq. (4), Eq. (8))**:
  `projectionConstant_complex_l1_eq_torus_and_bessel`,
  `tendsto_projectionConstant_complex_l1_div_sqrt`.
- **Section 2 & 2.1 (Theorem 2.1, Theorem 2.2)**:
  `trigPoly_fourierProjection_unique_and_minimal`, `rudin_averaging_projection`.
- **Section 2.2.1 (Corollary 2.3, Remark 2.4, Eq. (16), Corollary 2.5, Eq. (17))**:
  `projectionConstant_trigPoly_of_lambdaTwo`,
  `lambdaTwo_of_card_mul_fiber_le`, `lambdaTwo_of_isMulSidon`, `weissler_polytorus_inequality`,
  `projectionConstant_polytorus_formula`, `projectionConstant_polytorus_analytic_bounds`,
  `card_torusAnalyticL1Sphere_eq_and_le`.
- **Section 2.2.2 (Eq. (18), Proposition 2.6, Proposition 2.7, Eq. (19), Corollary 2.8,
  Corollary 2.9, Corollary 2.10)**:
  `analyticCircle_sub_log_bounded_and_not_tendsto_zero`, `prop_product_noninjective_counterexample`,
  `projectionConstant_product_zpow_box`, `projectionConstant_product_zpow_rect`,
  `lebesgueConst_standard_bounds`, `projectionConstant_torusSymBox_eq_prod`,
  `projectionConstant_torusAnalyticLInfBall_eq_pow`,
  `projectionConstant_torusAnalyticLInfBall_two_mul`,
  `projectionConstant_torusAnalyticLInfBall_two_mul_add_one_bounds`,
  `projectionConstant_torusAnalyticLInfBall_equiv`,
  `tendsto_projectionConstant_torusSymLInfBall_div_log_pow`,
  `tendsto_projectionConstant_torusAnalyticLInfBall_div_log_pow`.
- **Section 2.2.3 (Eq. (21), Corollary 2.11)**:
  `projectionConstant_spherical_le_sqrt_card`, `cor_spherical_dim_one_counterexample`,
  `projectionConstant_spherical_bounds`.
- **Introduction & Section 3.0–3.1 (supremum-norm identity, Theorem 3.1, Proposition 3.2,
  Proposition 3.5, Theorem 3.6)**: `dirichletPoly_halfPlane_norm_eq`, `dirichletGroup_ergodic_mean`,
  `bohrMap_isometry`, `projectionConstant_dirichletPoly_ergodic`,
  `projectionConstant_dirichletPoly_haar`.
- **Section 3.2 Case I (Theorem 3.7, Theorem 3.8, Theorem 3.9, Theorem 3.10, Corollary 3.11)**:
  `thm_inte2_remainder_not_littleO`,
  `projectionConstant_integerFreq_le_exact_and_asymptotic`,
  `projectionConstant_linearIndependent_torus_and_limit`,
  `projectionConstant_dirichletPoly_lambdaTwo_and_b2`,
  `projectionConstant_submodule_of_isAddSidon`, `projectionConstant_dirichletPoly_addSidon`,
  `projectionConstant_ordinaryLe_harper_bounds`, `ordinaryLeBohrEquiv`,
  `ordinaryLeSubmodule_bohr_cor`.
- **Section 3.2 Case II (Theorem 3.12, Theorem 3.13, Theorem 3.14)**:
  `smoothBoundedMaxExpFinset`, `projectionConstant_ordinary_boundedMaxExp_equiv`,
  `tendsto_projectionConstant_ordinary_boundedMaxExp_div_log_pow`, `smoothBoundedSumExpFinset`,
  `lessm_binomial_index_shift_counterexample`, `projectionConstant_ordinary_boundedSumExp_bounds`,
  `projectionConstant_ordinarySubmodule_pi_torus_and_weissler`.
- **Section 3.2 Case III (Theorem 3.15 and prime-shell $m = 1$ limit)**:
  `projectionConstant_ordinary_omegaShell_fixed_m` (under standard Lean axioms),
  `projectionConstant_ordinary_omegaShell_uniform` (under standard Lean axioms),
  `tendsto_projectionConstant_ordinary_omegaShell_one` (under standard Lean axioms).
- **Section 4 (Sidon and monomial unconditional basis constant comparisons)**:
  `sidonConstant_eq_monomialBasisConstant_trigPoly`,
  `sidonConstant_analyticCircle_one_to_d_bounds`,
  `sidonConstant_analyticCircle_zero_to_d_bounds`,
  `projectionConstant_analyticCircle_one_to_d_vs_zero_to_d`,
  `smoothBoundedSumExpFinset_one_two_witness`, `sidon_polytorus_m_eq_one_refutation`,
  `sidon_vs_pred_projection_polytorus_hypercontractive`,
  `monomialBasisConstant_ordinary_boundedSumExp_equiv_pred`,
  `ordinaryLe_sidon_asymptotic_vs_projection`, `ordinaryOmegaShell_sidon_vs_projection`.

## Formalization Context

Five statement discrepancies were identified, refuted by compiling Lean counterexamples, and
repaired at sharp generality — plus a citation/scope note for the univariate analytic Sidon display
in Section 4 (lines 1682–1689) — see `## Formalization Notes`.
