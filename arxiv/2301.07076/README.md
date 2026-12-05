# Properties of Moments of Density for Nonlocal Mean Field Game Equations with a Quadratic Cost Function

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the preprint:

- **Authors**: Olga S. Rozanova, Mikhail V. Inyakin
- **Title**: *Properties of moments of density for nonlocal mean field game equations with a quadratic cost function*
- **Preprint**: `arXiv:2301.07076v4` ([https://arxiv.org/abs/2301.07076](https://arxiv.org/abs/2301.07076), submitted 17 January 2023, updated 23 February 2023)

## Formalization Notes

The notes below document sign/transform conventions and statement discrepancies in the compiled
LaTeX source of Olga S. Rozanova and Mikhail V. Inyakin, *Properties of moments of density for
nonlocal mean field game equations with a quadratic cost function* (`arXiv:2301.07076v4`,
`main.tex`). Several display equations in the preprint carry one-dimensional (`n = 1`)
normalizations into general `ℝⁿ` statements, or contain typographical misprints in closed-form
examples. In each case below, the formalization retains the literal expression from the preprint
alongside the amended general-`ℝⁿ` statement, establishes compiling Lean counterexamples under the
paper's standing assumptions, and proves the amended statement in full `ℝⁿ` generality.

### 0. Sign and Fourier Transform Conventions

To reconcile an internal sign difference in `main.tex` between Eq. (1)–(2), Eq. (8), and
Sections 6–7 (where Eq. (8) writes $\dot{A} = 2A^2 - a$ while Section 7 Case i's explicit
formula $A(t) = \sqrt{a/2}\tan\theta(t, T)$ satisfies $\dot{A} = -a - 2A^2$), and to align with
Mathlib's characteristic-function conventions, the formalization uses four systematic sign
conventions throughout:

1. **HJB maximization vs minimization**: `main.tex` Eq. (1) writes the minimization HJB equation
   $-\partial_t \Phi + \frac{1}{2}|\nabla \Phi|^2 - \frac{\delta^2}{2}\Delta\Phi - \lambda(\int \Phi(t, x+z)p(z)\,dz - \Phi(t,x)) = g(t,x)$.
   The Lean predicate `IsClassicalHJBSolOn` uses the maximization/negated-value convention
   $\partial_t \Phi = -\left(\frac{1}{2}\|\nabla\Phi\|^2 + \frac{\delta^2}{2}\Delta\Phi + \lambda(\int \Phi(t,x+z)p(z)\,dz - \Phi(t,x)) + g(t,x)\right)$
   (corresponding to $\Phi_{\mathrm{Lean}} = -\Phi_{\mathrm{paper}}$).
2. **KFFP divergence sign (`+div` vs `-div`)**: `main.tex` Eq. (2) and Eq. (10) write
   $\partial_t m - \mathrm{div}(m\nabla\Phi) - \frac{\delta^2}{2}\Delta m - \lambda(\int m(t,x-z)p(z)\,dz - m) = 0$.
   The Lean predicates `IsClassicalKFFPSolOn` and `IsQuadDriftKFFPSolOn` use
   $\partial_t m = -\mathrm{div}(m\nabla\Phi) + \frac{\delta^2}{2}\Delta m + \lambda(\int m(t,x-z)p(z)\,dz - m)$,
   matching the optimal drift $+\nabla\Phi$ of the maximization HJB.
3. **Riccati ODE and characteristic exponent**: `main.tex` Eq. (8) writes $\dot{A} = 2A^2 - a$ and
   Eq. (13) defines $R(t, \eta) = -\int_\eta^t A(\tau)\,d\tau$. Under $\Phi_{\mathrm{Lean}} = -\Phi_{\mathrm{paper}}$
   ($A_{\mathrm{Lean}} = -A_{\mathrm{paper}}$, $B_{\mathrm{Lean}} = -B_{\mathrm{paper}}$),
   `IsQuadAnsatzODERepairedOn` uses $\dot{A} = -a - 2A^2$ and
   $\dot{B} = -2AB - 2\lambda\mathcal{M}_1 A - b$, and `riccatiExponent` uses
   $R(t, \eta) = +\int_\eta^t A(\tau)\,d\tau$, which agrees directly with the Section 7 explicit
   Riccati formulas.
4. **Fourier transform exponent ($e^{-i\langle x, \omega\rangle}$ vs $e^{+i\langle x, \omega\rangle}$)**:
   `main.tex` Eq. (12)–(13) uses $\hat{m}(t, \omega) = \int e^{+i\langle x, \omega\rangle} m(t, x)\,dx$
   with $\mathbb{E}(X_t) = -i\,\partial_\omega\hat{m}(t, 0)$. The Lean definitions `mfgFourier` and
   `measureMfgFourier` use $\hat{f}(\omega) = \int e^{-i\langle x, \omega\rangle} f(x)\,dx$
   (`MeasureTheory.charFun μ (-ω)`), so $\mathbb{E}(X_t) = +i\,\partial_\omega\hat{m}(t, 0)$ and
   the linear drift term in `mfgSymbol` / Theorem 1 carries $-i\langle \cdot, \cdot\rangle$ rather
   than $+i\langle \cdot, \cdot\rangle$.

### 1. Scalar Coefficient Equation (8) in Lemma 1 (`main.tex`, line 193, `arXiv:2301.07076v4`)

- **Source statement**: Substituting $\Phi(t, x) = A(t)\|x\|^2 + B(t)\cdot x + C(t)$ (Eq. (7))
  into the HJB equation (Eq. (1)) with running cost $g(t, x) = a(t)\|x\|^2 + b(t)\cdot x + c(t)$
  (Eq. (5)) yields Eq. (8):
  $$\dot{A} = 2A^2 - a, \quad \dot{B} - 2AB = 2\lambda\mathcal{M}_1 A - b, \quad \dot{C} = -\frac{1}{2} B^2 + \delta^2 A + \lambda (\mathcal{M}_2 A + \mathcal{M}_1 B).$$
- **Note**: Under the formalization's HJB sign convention (Note 0.1 and 0.3), evaluating the HJB
  equation at $x = 0$ produces two additional contributions in $\dot{C}$:
  1. On $\mathbb{R}^n$, $\Delta(\|x\|^2) = 2n$, so $\frac{\delta^2}{2}\Delta\Phi = n\delta^2 A$
     rather than $\delta^2 A$ when $n \ge 2$ (and $\langle \mathcal{M}_1, B\rangle$ is an inner product).
  2. Evaluating the HJB equation at $x = 0$, the running cost $g(t, x) = a(t)\|x\|^2 + \langle b(t), x\rangle + c(t)$
     contributes $-c(t)$ to $\dot{C}$.
- **Counterexamples & amended statement** (`Papers.arxiv_2301_07076.HJBReduction`):
  - `Papers.arxiv_2301_07076.not_isClassicalHJBSolOn_of_isQuadAnsatzODELiteralOn_const_c`: in dimension
    $n = 1$ with smooth Gaussian jump density $p = \mathrm{heatKernel}(1/2)$, $\delta = 1$,
    $\lambda = 0$, $a = b = 0$, $c \equiv 1$, and zero terminal data on $[0, 1]$, $(A, B, C) = 0$
    satisfies `IsQuadAnsatzODELiteralOn` while `quadValueFun 0 0 0` fails `IsClassicalHJBSolOn`.
  - `Papers.arxiv_2301_07076.not_isClassicalHJBSolOn_of_isQuadAnsatzODELiteralOn_dim_two`: in dimension
    $n = 2$ with $p = \mathrm{heatKernel}(1/2)$, $\delta = 1$, $\lambda = 0$, $a = b = c = 0$ on
    $[1, 2]$, $(A(t), B(t), C(t)) = ((2t)^{-1}, 0, -\frac{1}{2}\log t)$ satisfies
    `IsQuadAnsatzODELiteralOn` while `quadValueFun A B C` fails `IsClassicalHJBSolOn`.
  - `Papers.arxiv_2301_07076.isClassicalHJBSolOn_quadValueFun_iff`: proves exact equivalence between
    `IsClassicalHJBSolOn` and `IsQuadAnsatzODERepairedOn` with
    $\dot{C} = -\frac{1}{2}\|B\|^2 - n\delta^2 A - \lambda(\mathcal{M}_2 A + \langle\mathcal{M}_1, B\rangle) - c$.

### 2. Expanded KFFP Drift Term Eq. (10) (`main.tex`, line 214, `arXiv:2301.07076v4`)

- **Source statement**: Expanding $\mathrm{div}(m\nabla\Phi)$ for $\Phi = A(t)\|x\|^2 + B(t)\cdot x + C(t)$
  in Eq. (2) gives Eq. (10):
  $$\partial_t m - (2Ax + B)\cdot\nabla m - 2Am - \frac{\delta^2}{2}\Delta m - \lambda\left(\int m(t, x - z)p(z)\,dz - m\right) = 0.$$
- **Note**: Under the formalization's $+\mathrm{div}(m\nabla\Phi)$ convention (Note 0.2), on
  $\mathbb{R}^n$ we have $\mathrm{div}(2Ax + B) = 2nA$, so the zero-order reaction term
  is $2nAm$ rather than $2Am$ whenever $n \ge 2$ and $A \ne 0$. (The Fourier-transformed
  characteristic PDE Eq. (12) on line 232 is unaffected because integration by parts moves
  $\nabla\cdot((2Ax)m)$ onto $\pm 2A\omega\cdot\nabla_\omega\hat{m}$ without dimensional residual.)
- **Counterexample & amended statement** (`Papers.arxiv_2301_07076.FourierKFFP`):
  - `Papers.arxiv_2301_07076.not_isClassicalKFFPSolOn_of_isOneDimDriftKFFPSolOn_fin_two`: in dimension
    $n = 2$ with $A \equiv 1$, $B \equiv 0$, $C \equiv 0$, $\delta = 1$, $\lambda = 0$, and smooth
    Gaussian density $m(t, x) = \mathcal{G}_2(\frac{5}{4}e^{4t} - \frac{1}{4}, 0, x)$ on $[0, 1]$,
    $m$ satisfies both `IsClassicalKFFPSolOn` and `IsQuadDriftKFFPSolOn` ($2nAm$) while failing
    `IsOneDimDriftKFFPSolOn` ($2Am$).
  - `Papers.arxiv_2301_07076.isClassicalKFFPSolOn_quadValueFun_iff_isQuadDriftKFFPSolOn`: proves exact
    equivalence between `IsClassicalKFFPSolOn (quadValueFun A B C)` and `IsQuadDriftKFFPSolOn`.

### 3. Dimensional Diffusion Factor and Proof Typo in Lemma 2 and Theorem 2 (`main.tex`, lines 257–260, 278, 318–323, `arXiv:2301.07076v4`)

- **Source statement**: In `arXiv:2301.07076v4`, Lemma 2 (Eq. (14)–(15)) states that for an initial
  density $m_0$ with finite first and second moments,
  $$\mathbb{E}(X_t) = \int_0^t e^{-2\int_\eta^t A(\tau)\,d\tau}(B(\eta) + \lambda\mathcal{M}_1)\,d\eta + \mathbb{E}(X_0)e^{-2\int_0^t A(\tau)\,d\tau},$$
  $$\mathbb{V}(X_t) = (\delta^2 + \lambda\mathcal{M}_2)\int_0^t e^{-4\int_\eta^t A(\tau)\,d\tau}\,d\eta + \mathbb{V}(X_0)e^{-4\int_0^t A(\tau)\,d\tau},$$
  and Theorem 2 (Eq. (17)–(18)) asserts that these satisfy $\mathbb{E}'' + 2a\mathbb{E} = -b$ and
  $\mathbb{V}'' + 4a\mathbb{V} - ((\mathbb{V}')^2 - K^2)/(2\mathbb{V}) = 0$ with
  $K = \delta^2 + \lambda\mathcal{M}_2$ (while the proof line 278 writes $\mathbb{E}(X_t)^2$ in
  place of $\mathbb{E}(X_0)^2$ inside the $e^{-4\int_0^t A(\tau)\,d\tau}$ term).
- **Note**:
  1. For total trace variance $\mathbb{V}(X_t) = \mathbb{E}[\|X_t - \mathbb{E}X_t\|^2]$ in
     $\mathbb{R}^n$, isotropic Brownian noise $\delta\,dW_t$ contributes $n\delta^2$ rather than
     $\delta^2$, giving $K_n = n\delta^2 + \lambda\mathcal{M}_2$ in Eq. (15) and Eq. (18).
  2. Under the formalization's Riccati sign convention $R(t, \eta) = +\int_\eta^t A(\tau)\,d\tau$
     (Note 0.3), the exponential factors are $e^{2R(t,\eta)}$ and $e^{4R(t,\eta)}$, with
     $e^{2R(t,0)}$ on $\mathbb{E}(X_0)$ and $e^{4R(t,0)}$ on $\mathbb{V}(X_0)$. For completeness,
     the formalization also includes `literalMean` and `literalVar` (which omit the initial-moment
     exponential factors and the $n$ factor on $\delta^2$) and verifies that they fail the
     characteristic-function moment identities and moment ODEs when $E_0 \ne 0$ or $V_0 > 0$.
- **Counterexamples & amended statements** (`Papers.arxiv_2301_07076.CharacteristicMoments`,
  `MomentODEs`, `MomentsAndGaussian`):
  - `Papers.arxiv_2301_07076.not_literalMean_literalVar_eq_solCharFun_moments`,
    `Papers.arxiv_2301_07076.not_meanODE_literalMean_const_one`, and
    `Papers.arxiv_2301_07076.not_varODE_literalVar_nonconst_A`: verify necessity of the
    initial-moment exponential factors in `solMean` and `solVar`.
  - `Papers.arxiv_2301_07076.fderiv_solCharFun_zero`,
    `Papers.arxiv_2301_07076.solVar_eq_neg_laplacian_sub_norm_sq_solCharFun`,
    `Papers.arxiv_2301_07076.solMean_satisfies_meanODE`,
    `Papers.arxiv_2301_07076.solVar_satisfies_varODE_cleared`, and
    `Papers.arxiv_2301_07076.solVar_satisfies_varODE_div`: prove Lemma 2 and Theorem 2 for the
    dimension-consistent moments `solMean` and `solVar`.

### 4. Nonlocal Jump Remainder $\mathcal{Q}(t, w)$ in Theorem 1 and Per-Coordinate Variance in Corollary 1 (`main.tex`, lines 289–292, 309, `arXiv:2301.07076v4`)

- **Source statement**: Theorem 1 writes
  $$\psi(t, w, 0) = \exp\left\{-\frac{1}{2}|w|^2\bar{\mathbb{V}}(X_t) + iw\cdot\bar{\mathbb{E}}(X_t) + \lambda\mathcal{Q}(t, w)\right\}, \qquad \mathcal{Q}(t, w) = \int_0^t (\hat{p}(\mathcal{R}) - 1 - i\mathcal{M}_1\cdot\mathcal{R})\,d\eta,$$
  and Corollary 1 writes $\mathcal{G}(t, x, y) = (\sqrt{2\pi\bar{\mathbb{V}}(X_t)})^{-n}\exp(-|x - y\mathbb{K}(t) - \bar{\mathbb{E}}(X_t)|^2 / (2\bar{\mathbb{V}}(X_t)))$ for $\lambda = 0$.
- **Note**:
  1. Under the formalization's $e^{-i\langle x, \omega\rangle}$ Fourier convention (Note 0.4), the
     linear drift term is $-iw\cdot\bar{\mathbb{E}}(t)$ and the first-moment compensator in
     $\mathcal{Q}(t, w)$ is $+i\langle\mathcal{M}_1, \mathcal{R}\rangle$.
  2. In Theorem 1, $-\frac{1}{2}|w|^2\bar{\mathbb{V}}(t)$ already absorbs the quadratic jump-variance
     term $-\frac{\lambda\mathcal{M}_2}{2}|w|^2\int_0^t e^{4R(t,\eta)}\,d\eta$ (in $n = 1$; or
     divided by $n$ in $\mathbb{R}^n$ when $\bar{\mathbb{V}}$ is total trace variance). Because
     $\hat{p}(\mathcal{R}) - 1 = -i\langle\mathcal{M}_1, \mathcal{R}\rangle - \frac{1}{2}\mathcal{M}_2\|\mathcal{R}\|^2 + o(\|\mathcal{R}\|^2)$
     still contains $-\frac{1}{2}\mathcal{M}_2\|\mathcal{R}\|^2$, omitting $+\frac{\mathcal{M}_2}{2n}\|\mathcal{R}\|^2$
     from $\mathcal{Q}(t, w)$ double-counts the jump second moment whenever $\lambda > 0$ and
     $\mathcal{M}_2 > 0$.
  3. In $\mathbb{R}^n$, with $\bar{\mathbb{V}}(X_t) = n\delta^2\int_0^t e^{4R}\,d\eta$ denoting total
     trace variance, each coordinate of the isotropic Gaussian has variance
     $v(t) = \bar{\mathbb{V}}(X_t)/n$.
- **Counterexample & amended statements** (`Papers.arxiv_2301_07076.MomentsAndGaussian`):
  - `Papers.arxiv_2301_07076.not_fundCharFun_eq_literal_jumpRemainder`: in dimension $n = 1$ with
    $A \equiv 0$, $B \equiv 0$, $p = \mathrm{heatKernel}(1/2)$, $\delta = 0$, $\lambda = 1$, $t = 1$,
    and $w = e_0$, Eq. (9) holds while the literal formula using `literalJumpRemainder`
    differs in modulus from `fundCharFun` by $\exp(\mathcal{M}_2 / 2) > 1$.
  - `Papers.arxiv_2301_07076.fundCharFun_eq_exp_moments`,
    `Papers.arxiv_2301_07076.fundCharFun_eq_exp_moments_one`,
    `Papers.arxiv_2301_07076.corollary1_mfgFourier_gaussianFundSol`, and
    `Papers.arxiv_2301_07076.corollary1_gaussianFundSol_isClassicalKFFPSolOn`: prove Theorem 1 and
    Corollary 1 with `jumpRemainder` and per-coordinate variance `fundVar / n`.

### 5. Closed-Form Constant-Coefficient Expressions and Singularity Claims in Section 7 (`main.tex`, lines 349–351, 359, 361–362, 373, 377, `arXiv:2301.07076v4`)

- **Source statement**: For constant $a \ne 0$ and constant $b$:
  - Eq. (19) (line 349, $a > 0$): $\mathbb{E}(t) = C_1 \sin\sqrt{2t} + C_2 \cos\sqrt{2a}\,t - \frac{b}{2a}$.
  - Eq. (20) (lines 350–351, $a > 0$): $\mathbb{V}(t) = \pm\frac{1}{a}\sqrt{a((C_1^2 + C_2^2)a + \frac{K^2}{8})} + C_1\sin(2\sqrt{2at}) + C_2\cos(2\sqrt{2at})$.
  - Line 359 ($a > 0$): $B(t) = -\frac{b}{\sqrt{2a}}\tan\theta(t, T) + \frac{bA_T + aB_T}{\sqrt{a(a + 2A_T^2)}\cos\theta(t, T)}$.
  - Lines 361–362 ($a > 0$): *"Note that the solution of (8) may have singularities inside $(0, T)$, nevertheless condition (9) holds, so the singularities of $A$ do not interfere with the calculation of the boundary conditions."*
  - Eq. (21) (line 373, $a < 0$): $\mathbb{E}(t) = C_1\sinh\sqrt{2t} + C_2\cosh\sqrt{2a}\,t - \frac{b}{2a}$.
  - Line 377 ($a < 0$): *"Functions $A$ and $B$, necessary for boundary conditions, can be found from (8), the problem of singularities does not arise."*
- **Note**:
  1. In Eq. (19), $\sin\sqrt{2t}$ is a misprint for $\sin(\sqrt{2a}\,t)$.
  2. In Eq. (20), $2\sqrt{2at}$ places $t$ inside the square root instead of $2\sqrt{2a}\,t$,
     and $+K^2/8$ under the radical has the opposite sign from $-K^2/8$ required by
     $2\mathbb{V}(\mathbb{V}'' + 4a\mathbb{V}) - (\mathbb{V}')^2 + K^2 = 0$ (since
     $8a c_0^2 - 8a(C_1^2 + C_2^2) + K^2 = 0 \iff c_0^2 = C_1^2 + C_2^2 - \frac{K^2}{8a}$).
  3. On line 359, differentiating $-\frac{b}{\sqrt{2a}}\tan\theta(t, T)$ with $\theta'(t) = -\sqrt{2a}$
     yields $+b\sec^2\theta$, giving $\dot{B} + 2AB = +b$ rather than $-b$ (and omitting the
     nonlocal shift $-\lambda\mathcal{M}_1$ when $\lambda \ne 0$). Flipping the signs on $b$ gives
     $B(t) = -\lambda\mathcal{M}_1 + \frac{\tan\theta}{\sqrt{2a}}b + \frac{a(B_T + \lambda\mathcal{M}_1) - A_T b}{\sqrt{a(a + 2A_T^2)}\cos\theta}$.
  4. On lines 361–362 ($a > 0$), because $\partial_\tau\theta(\tau, T) = -\sqrt{2a}$, away from poles
     $2A(\tau) = \sqrt{2a}\tan\theta(\tau, T) = +\frac{d}{d\tau}\log|\cos\theta(\tau, T)|$, so
     $\exp(2\int_\eta^T A(\tau)\,d\tau) = \cos\theta(T, T)/\cos\theta(\eta, T)$ places
     $\cos\theta(\eta, T)$ in the denominator rather than the numerator. Thus condition
     Eq. (9) holds when $A$ is pole-free on $[0, T]$, whereas if an interior pole
     $t_0 \in (0, T)$ occurs (for example $a = 1/2, A_T = 0, T = \pi$ with $t_0 = \pi/2$), $A$ is
     not integrable on $[0, T]$, $\exp(2\int_\eta^T A(\tau)\,d\tau) \to +\infty$ as
     $\eta \downarrow t_0$, and both boundary integrands $\exp(4\int_\eta^T A)$ and
     $\exp(2\int_\eta^T A)B(\eta)$ fail integrability on $[t_0, T]$.
  5. In Eq. (21) ($a < 0$), $\sinh\sqrt{2t}$ and $\cosh(\sqrt{2a}\,t)$ (with $2a < 0$) are
     misprints for $\sinh(\sqrt{-2a}\,t)$ and $\cosh(\sqrt{-2a}\,t)$.
  6. On line 377 ($a < 0$), backward pole-free existence of $A$ on $(-\infty, T]$ holds under
     the terminal threshold $A_T \le \sqrt{-a/2}$; whenever $A_T > \sqrt{-a/2}$, the solution of
     $\dot{A} = -a - 2A^2$ blows up in finite backward time at
     $t_0 = T - \frac{1}{2\sqrt{-a/2}}\mathrm{artanh}\!\left(\frac{\sqrt{-a/2}}{A_T}\right) < T$,
     so no Riccati solution exists on any interval $[t_1, T]$ with $t_1 \le t_0$.
- **Counterexamples & amended statements** (`Papers.arxiv_2301_07076.ExplicitSolutionsPos`,
  `ExplicitSolutionsNonPos`):
  - Compiling counterexamples refuting each literal formula and unguarded singularity claim:
    `Papers.arxiv_2301_07076.literalMeanPos_not_solves_ode`,
    `Papers.arxiv_2301_07076.literalVarPos_not_solves_ode`,
    `Papers.arxiv_2301_07076.literalVarPosPlusSignOnly_not_solves_ode`,
    `Papers.arxiv_2301_07076.riccatiBPosLiteral_not_solves_ode`,
    `Papers.arxiv_2301_07076.not_isBoundedRiccatiCond_riccatiAPos_interior_pole`,
    `Papers.arxiv_2301_07076.literalMeanNeg_firstTerm_not_solves_ode`,
    `Papers.arxiv_2301_07076.literalMeanNeg_secondTerm_not_solves_ode`, and
    `Papers.arxiv_2301_07076.not_exists_riccatiNeg_of_gt`.
  - Repaired closed-form solutions, pole-free integrability, and ODE verifications:
    `Papers.arxiv_2301_07076.explicitMeanPos_solves_ode`, `Papers.arxiv_2301_07076.isMeanODESol_pos_iff`,
    `Papers.arxiv_2301_07076.explicitVarPos_solves_bilinear_ode`,
    `Papers.arxiv_2301_07076.explicitVarPos_solves_quotient_ode`,
    `Papers.arxiv_2301_07076.hasDerivWithinAt_riccatiBPosRepaired`,
    `Papers.arxiv_2301_07076.riccatiBPosRepaired_self`,
    `Papers.arxiv_2301_07076.isBoundedRiccatiCond_pos_of_poleFree`,
    `Papers.arxiv_2301_07076.exp_two_mul_riccatiExponent_riccatiAPos`,
    `Papers.arxiv_2301_07076.explicitMeanNeg_solves_ode`, `Papers.arxiv_2301_07076.isMeanODESol_neg_iff`,
    `Papers.arxiv_2301_07076.riccatiNeg_solves_terminal_Iic`, and
    `Papers.arxiv_2301_07076.isQuadAnsatzODERepairedOn_neg_Iic`.

## Source & Attribution

- **Original work**: *Properties of moments of density for nonlocal mean field game equations with a quadratic cost function*, by Olga S. Rozanova and Mikhail V. Inyakin (`arXiv:2301.07076v4`, [https://arxiv.org/abs/2301.07076](https://arxiv.org/abs/2301.07076)).
- **Copyright**: Copyright © 2023 Olga S. Rozanova, Mikhail V. Inyakin. Retained under the source license.
- **Source license**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: As set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work is provided "as-is" and "as-available", without warranties or representations of any kind.
- **Adaptation / modification notice**: The Lean 4 modules under `Papers/arxiv_2301_07076/`, `Papers/arxiv_2301_07076.lean`, and the accompanying documentation files `README.md` constitute an AI-generated formalization adapted from `arXiv:2301.07076v4` by translating its mathematical definitions, statements, and proofs into Lean 4 (with formalization-level sign, dimensional, and scaling adjustments documented in `## Formalization Notes`), distributed under the repository's Apache-2.0 license.
- **Non-endorsement**: Nothing in this formalization implies that Olga S. Rozanova, Mikhail V. Inyakin, or any attribution party endorses this adaptation or its use.

## Mathematical Scope

This formalization covers all mathematical results of the compiled source (`arXiv:2301.07076v4`,
Sections 1–9) in arbitrary Euclidean state dimension `EuclideanSpace ℝ (Fin n)` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or imported
megatheorems:

1. **Quadratic Hamiltonian and HJB reduction (Sections 1–2, Lemma 1, Eq. (1), Eq. (7), Eq. (8))**:
   Pointwise completion of squares for the quadratic control Hamiltonian, pathwise HJB verification
   and deterministic (`δ = 0`, `λ = 0`) feedback optimality for `quadValueFun A B C`, equivalence
   between classical nonlocal HJB solutions `IsClassicalHJBSolOn` of quadratic form and the
   terminal Riccati-linear ODE system `IsQuadAnsatzODERepairedOn`
   (`isClassicalHJBSolOn_quadValueFun_iff`), and backward uniqueness on `[t₀, t₁]` via Grönwall's
   inequality (`eqOn_of_isQuadAnsatzODERepairedOn`, `eqOn_quadValueFun_of_isClassicalHJBSolOn`).
2. **Nonlocal KFFP equation and Fourier characteristic problem (Section 3, Eq. (2), Eq. (10)–(13))**:
   Divergence expansion $\mathrm{div}(m\nabla\Phi) = (2Ax + B)\cdot\nabla m + 2n A m$
   (`isClassicalKFFPSolOn_quadValueFun_iff_isQuadDriftKFFPSolOn`), derivation of the first-order
   nonlocal characteristic PDE `IsCharFunPDESolOn` for `mfgFourier` under decay hypotheses
   (`isCharFunPDESolOn_mfgFourier_of_isQuadDriftKFFPSolOn`), verification of the explicit
   characteristic-flow solutions `fundCharFun` and `solCharFun` (`isCharFunPDESolOn_fundCharFun`,
   `isCharFunPDESolOn_solCharFun`), and uniqueness along characteristics
   (`eqOn_solCharFun_of_isCharFunPDESolOn`).
3. **Expectation and variance from characteristic functions (Section 4, Lemma 2, Eq. (14)–(15))**:
   Extraction of first moments and total trace variance from Fréchet derivatives and the Laplacian
   at zero frequency (`fderiv_measureMfgFourier_zero`,
   `variance_eq_neg_laplacian_sub_norm_sq_measureMfgFourier`), yielding exact integral formulas
   `fundMean`, `fundVar`, `solMean`, and `solVar` for both fundamental and general initial-measure
   characteristic functions (`fderiv_fundCharFun_zero`,
   `fundVar_eq_neg_laplacian_sub_norm_sq_fundCharFun`, `fderiv_solCharFun_zero`,
   `solVar_eq_neg_laplacian_sub_norm_sq_solCharFun`).
4. **Characteristic factorization, moment determinacy, and Gaussian fundamental solution (Section 5, Theorem 1, Corollary 1, Eq. (16), and Section 8)**:
   Factorization of `fundCharFun` into `fundMean`, `fundVar / n`, and the quadratic-centered jump
   remainder `jumpRemainder` under Eq. (9) (`fundCharFun_eq_exp_moments`), distribution
   uniqueness as a Gaussian or Dirac measure when $\lambda = 0$
   (`eq_gaussianMeasure_or_dirac_of_measureMfgFourier_eq_fundCharFun`), determinacy of all
   multilinear moments of arbitrary order from `fundMean` and `fundVar` when $\lambda = 0$
   (`integral_prod_inner_eq_of_measureMfgFourier_eq_fundCharFun`), verification that the isotropic
   Gaussian `gaussianFundSol` has Fourier transform `fundCharFun` and solves both
   `IsQuadDriftKFFPSolOn` and `IsClassicalKFFPSolOn` on `(0, T]`
   (`corollary1_mfgFourier_gaussianFundSol`, `corollary1_gaussianFundSol_isQuadDriftKFFPSolOn`,
   `corollary1_gaussianFundSol_isClassicalKFFPSolOn`), and global maximization of `gaussianFundSol`
   at its mean (`gaussianFundSol_le_at_mean`, `gaussianFundSol_eq_at_mean_iff`) contrasted with a
   smooth coupled jump-diffusion HJB–KFFP solution ($\delta = 1, \lambda = 1$) whose expectation
   does not maximize the density (`exists_jumpDiffusion_kffp_mode_ne_mean`).
5. **Second-order boundary value problems for moments (Section 6, Theorem 2, Eq. (17), Eq. (18))**:
   Derivation of the linear second-order BVP `IsMeanBVPSolOn` for `solMean`
   (`solMean_satisfies_meanODE`) and both the polynomial-cleared BVP `IsVarBVPClearedSolOn` on
   `[0, T]` and quotient BVP `IsVarBVPDivSolOn` on the nonvanishing locus (including all of `[0, T]`
   when $V_0 > 0$ and `(0, T]` when $V_0 \ge 0$ and $n\delta^2 + \lambda\mathcal{M}_2 > 0$) for
   `solVar` (`solVar_satisfies_varODE_cleared`, `solVar_satisfies_varODE_div`,
   `solVar_satisfies_varODE_div_of_pos`, `solVar_satisfies_varODE_div_Ioc`), together with an
   end-to-end `n = 2` joint witness (`exists_end_to_end_mfg_witness_fin_two`).
6. **Explicit closed-form solutions and parameter recovery (Sections 7 & 9, Corollary 2, Eq. (19)–(22))**:
   Reduction of linear state-derivative feedback $b(t) = b_0 + b_1\mathbb{E}(t) + b_2\mathbb{E}'(t)$
   to constant-coefficient second-order ODEs with complete root-discriminant classification,
   closed-form trigonometric (`a > 0`), hyperbolic (`a < 0`), and quadratic-polynomial (`a = 0`)
   solutions for `(E, V, A, B)` (including pole-free validity of `IsBoundedRiccatiCond` for
   `a > 0` versus divergence of boundary integrals at interior Riccati poles, smoothness of `E`
   across Riccati poles, continuity without differentiability of `|V|` at simple zeros when
   $K \ne 0$, and the sharp terminal bound $A_T \le \sqrt{-a/2}$ for backward pole-free existence
   when $a < 0$), unique closed-form
   recovery of constant cost parameters `(a, b)` from two distinct expectation observations
   (`recoverCostParams_of_isMeanBVPSolOn`, `eq_costParams_of_isMeanBVPSolOn`) and of `(a, K²)` from
   two variance observations (`recoverVarParams_of_isVarBVPClearedSolOn`), and the oscillatory
   (`periodic_explicitMeanPos`, `periodic_explicitVarPos`) versus non-oscillatory
   (`not_periodic_explicitMeanNeg`) periodicity dichotomy.

At the PDE/SDE level, Section 1 motivates Eq. (1)–(2) from a jump-diffusion optimal control
problem on a filtered probability space; following the analytical formulation of Sections 2–9 in the
paper, the formalization works directly with classical PDE solutions (`IsClassicalHJBSolOn`,
`IsClassicalKFFPSolOn`, `IsQuadDriftKFFPSolOn`), Fourier characteristic PDEs (`IsCharFunPDESolOn`),
Bochner characteristic functions of probability measures, and ODE boundary value problems (stating
both the polynomial-cleared variance BVP `IsVarBVPClearedSolOn` on all of `[0, T]`, including
$V_0 = 0$, and the divided form `IsVarBVPDivSolOn` on the nonvanishing locus $\mathbb{V}(t) \ne 0$).

Where display equations in `arXiv:2301.07076v4` omit dimension factors $n$ in $\mathbb{R}^n$ or
contain typographical misprints in closed-form examples, both the literal formulas and their
repaired counterparts are formalized, with compiling counterexamples and sign/transform conventions
documented in `## Formalization Notes`.

## Module Map

| Module | Sections in `arXiv:2301.07076v4` | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2301_07076.Defs` | Sections 1–6 | Jump densities (`IsJumpDensity`, `jumpMeasure`, `jumpFirstMoment`, `jumpSecondMoment`), Fourier/characteristic transforms (`mfgFourier`, `measureMfgFourier`), classical HJB/KFFP/characteristic PDE and ODE predicates, `fundCharFun`, `solCharFun`, moment formulas (`fundMean`, `fundVar`, `solMean`, `solVar`, and literal counterparts), and `gaussianFundSol`. |
| `Papers.arxiv_2301_07076.HJBReduction` | Sections 1–2 (Eq. (1), Lemma 1, Eq. (7), Eq. (8)) | Quadratic control optimality, Lemma 1 equivalence between `IsClassicalHJBSolOn` and `IsQuadAnsatzODERepairedOn`, Grönwall uniqueness on `[t₀, t₁]`, counterexamples to literal Eq. (8), and `n = 2` joint witness. |
| `Papers.arxiv_2301_07076.FourierKFFP` | Section 3 (Eq. (10)–(13)) | Divergence identity for `quadValueFun`, `n = 2` counterexample to 1D drift Eq. (10), Fourier PDE derivation, characteristic-flow solution (`fundCharFun`, `solCharFun`), uniqueness along characteristics, and `n = 2` attenuation witness. |
| `Papers.arxiv_2301_07076.CharacteristicMoments` | Section 4 (Lemma 2, Eq. (14)–(15)) | Fréchet derivative and Laplacian moment identities at $\omega = 0$ for finite/probability measures, jump densities, `fundCharFun`, and `solCharFun`. |
| `Papers.arxiv_2301_07076.MomentODEs` | Sections 2 & 6 (Eq. (9), Theorem 2, Eq. (17)–(18)) | Bounded-exponent condition `IsBoundedRiccatiCond`, derivatives and positivity of `fundVar`/`solVar`, second-order mean and variance BVPs (`IsMeanBVPSolOn`, `IsVarBVPClearedSolOn`, `IsVarBVPDivSolOn`), literal `E₀ = 0` / `V₀ = 0` specializations, counterexamples for `E₀ ≠ 0` and `V₀ > 0`, and `n = 2` BVP witness. |
| `Papers.arxiv_2301_07076.MomentsAndGaussian` | Sections 5 & 8 (Theorem 1, Corollary 1, Eq. (16)) | Characteristic function factorization, Gaussian/Dirac uniqueness and arbitrary-order moment determinacy at $\lambda = 0$, KFFP PDE verification and global maximizer at the mean for `gaussianFundSol`, jump-diffusion mode-vs-mean non-coincidence (`exists_jumpDiffusion_kffp_mode_ne_mean`), counterexamples for literal Lemma 2 and Theorem 1 formulas, and end-to-end `n = 2` MFG witness. |
| `Papers.arxiv_2301_07076.FeedbackLinearization` | Section 7 (Corollary 2) | Linear state-derivative feedback reduction to constant-coefficient second-order ODEs and complete root-discriminant classification, plus shared moment-BVP helpers. |
| `Papers.arxiv_2301_07076.ExplicitSolutionsPos` | Section 7 Case i (`a > 0`, Eq. (19)–(20)) | Oscillatory trigonometric closed-form solutions for `(E, V, A, B)`, pole-free `IsBoundedRiccatiCond` versus interior-pole blowup (`not_isBoundedRiccatiCond_riccatiAPos_interior_pole`), smoothness of `E` across Riccati poles, continuity without differentiability of `|V|` at simple zeros, and literal Section 7 Case i counterexamples. |
| `Papers.arxiv_2301_07076.ExplicitSolutionsNonPos` | Section 7 Cases ii–iii (`a ≤ 0`, Eq. (21)–(22)) | Hyperbolic (`a < 0`) and quadratic-polynomial (`a = 0`) closed-form solutions for `(E, V, A, B)`, sharp `a < 0` Riccati threshold (`A_T ≤ √(-a/2)` vs `not_exists_riccatiNeg_of_gt`), and literal Section 7 Case ii counterexamples. |
| `Papers.arxiv_2301_07076.ParameterRecovery` | Section 9 | Closed-form expectation and variance parameter recovery `(a, b)` and `(a, K²)`, plus the oscillatory (`a > 0`) vs non-oscillatory (`a < 0`) periodicity dichotomy. |
