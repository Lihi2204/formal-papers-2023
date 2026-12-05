# Path-Integral Formula for Computing Koopman Eigenfunctions

Lean 4 formalization of Shankar A. Deka, Sriram S. K. S. Narayanan, and Umesh Vaidya,
*"Path-Integral Formula for Computing Koopman Eigenfunctions"*, arXiv:2307.06805v1 (2023-07-13).

## Formalization Notes

The notes below record minor statement discrepancies, typographical slips, and formalization
conventions encountered while formalizing Shankar A. Deka, Sriram S. K. S. Narayanan, and
Umesh Vaidya, *"Path-Integral Formula for Computing Koopman Eigenfunctions"*, arXiv:2307.06805v1
(2023-07-13). Every statement discrepancy in items 1–5 is accompanied by a compiling counterexample
on a genuine $C^2$ hyperbolic dynamical system in `Papers/arxiv_2307_06805/Counterexamples.lean` or
`Papers/arxiv_2307_06805/Examples.lean`, and has its amended statement proved in
`Papers/arxiv_2307_06805/PathIntegral.lean` or `Papers/arxiv_2307_06805/Examples.lean`.

### 1. Theorem 1 (Section III-A, Equation (10))

- **Printed statement**: Equation (10) writes the finite-horizon method-of-characteristics
  formula with $e^{-\lambda t}$ inside the $d\tau$ integral:
  $$h_\lambda(\mathbf{x}) = e^{-\lambda t} h_\lambda(\mathbf{s}_t(\mathbf{x})) + \int_0^t e^{-\lambda t} \mathbf{w}_\lambda^\top \mathbf{f}_n(\mathbf{s}_\tau(\mathbf{x}))\,d\tau.$$
- **Note**: As confirmed by the final displayed equation of the paper's own proof of
  Theorem 1, the integrating factor inside the $d\tau$ integral is
  $e^{-\lambda \tau}$, not $e^{-\lambda t}$.
- **Counterexample and formalization**:
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem1_integrand`
  (`Papers/arxiv_2307_06805/Counterexamples.lean`) shows on the $C^2$ Hurwitz hyperbolic system
  $\dot{x} = -(x - x^3)$ on $(-1, 1)$ ($\lambda = -1$) at $x = 1/2$, $t = 1$ that the literal
  $e^{-\lambda t}$ integrand strictly violates equality. The amended formula with
  $e^{-\lambda \tau}$ is proved in
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_characteristics_formula`
  (`Papers/arxiv_2307_06805/PathIntegral.lean`).

### 2. Theorem 2 (Section III-A, Equations (12)–(13))

- **Printed statement**: Theorem 2 states that
  $\lim_{t \to \infty} e^{-\lambda t} h_\lambda(\mathbf{s}_t(\mathbf{x})) = 0$ for all
  $\mathbf{x} \in \mathcal{D}$ whenever $h_\lambda(\mathbf{x})$ solves PDE (9) and is purely
  nonlinear ($\frac{\partial h_\lambda}{\partial \mathbf{x}}(0) = 0$), where Definition 2 requires
  only $C^1$ regularity of eigenfunctions.
- **Note**: The proof of Theorem 2 bounds the Hessian
  $\sup_{\|\mathbf{x}\| \le \varepsilon} \|\nabla_{\mathbf{x}}^2 h_\lambda(\mathbf{x})\|$ to obtain
  the quadratic bound $\|h_\lambda(\mathbf{x})\| \le c_\varepsilon \|\mathbf{x}\|^2$, which requires
  $C^2$ regularity of $h_\lambda$ near the origin rather than $C^1$. (Note that $h_\lambda(0) = 0$
  does follow automatically from PDE (9) at $\mathbf{x} = 0$ whenever $\lambda \neq 0$, as proved
  in `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsPrincipalPDE.map_zero_eq_zero`; our Theorem 2
  formalization
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_exp_neg_mul_zero_of_isPurelyNonlinear`
  generalizes the statement by assuming `IsPurelyNonlinear h` directly without requiring PDE (9)
  or $\lambda \in \sigma(\mathbf{A})$. In addition, the informal proof invokes a $C^2$
  near-identity Hartman–Grobman coordinate change; because classical Hartman–Grobman for general
  Hurwitz equilibria without non-resonance assumptions yields only a $C^0$ homeomorphism, our proof
  in `Papers/arxiv_2307_06805/SharpDecay.lean` establishes the sharp decay rate directly via
  variation of constants and Grönwall's inequality.) Because the representation theorems for
  Theorem 3 (`eq_forwardPathIntegral_of_hurwitz`) and Corollary 1
  (`eq_backwardPathIntegral_of_antiStable`) invoke Theorem 2, this $C^2$ hypothesis on $h$
  (`ContDiffOn ℝ 2 h X`) propagates directly to both representation theorems.
- **Counterexample and formalization**:
  - `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem2_c1_not_c2` shows on the
    2D $C^2$ Hurwitz hyperbolic system $\dot{x}_1 = -2 x_1$, $\dot{x}_2 = -3 x_2$
    ($\lambda_{\max} = -2$, eigenvalue $\lambda = -3$ with
    $-\mathrm{Re}(-3) + 2\,\mathrm{Re}(-2) = -1 < 0$ and left eigenvector $w(x) = x_2$) that the
    $C^1$ (non-$C^2$) principal Koopman eigenfunction $\varphi(x) = x_2 + |x_1|^{3/2}$ satisfies
    every standing and local hypothesis of Theorem 2 (including `ContDiffOn ℝ 1 h univ`, PDE (9),
    $h(0) = 0$, $Dh(0) = 0$, and $(1, 0) \in \mathcal{D}$), yet
    $e^{3t} h(s_t(1, 0)) = 1 \not\to 0$.
  - The amended Theorem 2 assuming `ContDiffOn ℝ 2 h X` and `IsPurelyNonlinear h` is proved in
    `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_exp_neg_mul_zero_of_isPurelyNonlinear`.

### 3. Corollary 1 (Section III-A, Equations (16)–(17))

- **Printed statement**: For a system whose linearization $\mathbf{A}$ has all eigenvalues in the
  strict right half-plane, Corollary 1 states condition (16) as
  $\mathrm{Re}(\lambda) - 2\,\mathrm{Re}(\lambda_{\max}) < 0$ and gives the backward path-integral
  formula (17) as
  $$\phi_\lambda(\mathbf{x}) = \mathbf{w}_\lambda^\top \mathbf{x} + \int_0^\infty e^{\lambda t} \mathbf{w}_\lambda^\top \mathbf{f}(\mathbf{s}_{-t}(\mathbf{x}))\,dt.$$
- **Note**: Applying Theorem 3 to the time-reversed system $\dot{\mathbf{x}} = -\mathbf{f}(\mathbf{x})$
  (which has linearization $-\mathbf{A}$, eigenvalues $-\mu$, nonlinear part $-\mathbf{f}_n$, and
  principal eigenvalue $-\lambda$):
  1. The eigenvalue of $-\mathbf{A}$ closest to the imaginary axis in the open left half-plane is
     $-\lambda_{\min}$, where $\lambda_{\min}$ is the eigenvalue of $\mathbf{A}$ with **minimal**
     positive real part (closest to the imaginary axis in the right half-plane), giving the sharp
     spectral condition $\mathrm{Re}(\lambda) - 2\,\mathrm{Re}(\lambda_{\min}) < 0$.
  2. In the integrand of (17), the nonlinear remainder $\mathbf{f}_n$ is required rather than the
     full vector field $\mathbf{f}$ (whose linear part $\mathbf{A}\mathbf{s}_{-t}(\mathbf{x})$ keeps
     $e^{\lambda t} \mathbf{w}_\lambda^\top \mathbf{f}(\mathbf{s}_{-t}(\mathbf{x}))$ bounded away
     from zero as $t \to \infty$), and time reversal $\mathbf{f}_n \mapsto -\mathbf{f}_n$ introduces
     a minus sign:
     $$\phi_\lambda(\mathbf{x}) = \mathbf{w}_\lambda^\top \mathbf{x} - \int_0^\infty e^{\lambda t} \mathbf{w}_\lambda^\top \mathbf{f}_n(\mathbf{s}_{-t}(\mathbf{x}))\,dt.$$
- **Counterexample and formalization**:
  - `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_corollary1_spectral_gap` proves on
    the 2D $C^2$ anti-stable hyperbolic system $\dot{x}_1 = x_1$, $\dot{x}_2 = 3 x_2 + x_1^2$ on
    $\mathbb{R}^2$ ($\mathbf{A} = \mathrm{diag}(1, 3)$, $\lambda_{\min} = 1$, $\lambda_{\max} = 3$,
    eigenvalue $\lambda = 3$, $w(x) = x_2$, $h(x) = x_1^2$, principal eigenfunction
    $\varphi(x) = x_2 + x_1^2$, $x_0 = (1, 0) \in \bar{\mathcal{D}}$) that the literal condition
    (16) using $\lambda_{\max}$ holds ($\mathrm{Re}(3) - 2\,\mathrm{Re}(3) = -3 < 0$), yet
    $e^{3t} h(s_{-t}(x_0)) = e^t \not\to 0$ and the backward path integrand
    $e^{3t} w(f_n(s_{-t}(x_0))) = e^t$ is not Bochner-integrable on $[0, \infty)$.
  - `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_corollary1_formula` proves on
    Analytical Example 1 with $\alpha = 1$ ($\dot{x} = x - x^3$ on $(-1, 1)$, $\lambda = 1$) at
    $x = 1/2 \in \bar{\mathcal{D}}$ that (i) $e^t w(f(s_{-t}(1/2)))$ is not Bochner-integrable on
    $[0, \infty)$, and (ii) adding rather than subtracting
    $\int_0^\infty e^t w(f_n(s_{-t}(1/2)))\,dt$ strictly disagrees with $\varphi(1/2) = 1/\sqrt{3}$.
  - The amended Corollary 1 is proved in
    `Papers.arxiv_2307_06805.KoopmanPathIntegral.integrableOn_backwardPathIntegrand`,
    `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_backwardPathIntegral_zero`,
    `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanEigenfunction_backwardPathIntegral_of_antiStable`,
    and `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_backwardPathIntegral_of_antiStable`, and
    verified on Analytical Example 1 ($\alpha = 1$) in
    `Papers.arxiv_2307_06805.KoopmanPathIntegral.cubicEigenfun_eq_backwardPathIntegral`.

### 4. Theorem 4 (Section III-A, Equations (18)–(19))

- **Printed statement**: Theorem 4 assumes $\lim_{t \to \infty} |h_\lambda(\mathbf{s}_t(\mathbf{x}))| \le M$
  and writes the path-integral formula (19) with the full vector field $\mathbf{f}$:
  $$\phi_\lambda(\mathbf{x}) = \mathbf{w}_\lambda^\top \mathbf{x} + \int_0^\infty e^{-\lambda t} \mathbf{w}_\lambda^\top \mathbf{f}(\mathbf{s}_t(\mathbf{x}))\,dt.$$
- **Note**: As in Corollary 1, substituting Equation (7) into Theorem 1 (Equation (10))
  yields the nonlinear part $\mathbf{f}_n(\mathbf{s}_t(\mathbf{x}))$ inside the integral, not the
  full vector field $\mathbf{f}(\mathbf{s}_t(\mathbf{x}))$ (whose linear component contributes a
  non-decaying term $\lambda \mathbf{w}_\lambda^\top \mathbf{x}$ along the unstable mode). Moreover,
  expressing (18) as eventual boundedness ($\exists M,\; \forall^\infty t,\; \|h_\lambda(\mathbf{s}_t(\mathbf{x}))\| \le M$)
  avoids requiring $\lim_{t \to \infty} |h_\lambda(\mathbf{s}_t(\mathbf{x}))|$ to exist when
  trajectories are oscillatory.
- **Counterexample and formalization**:
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.counterexample_theorem4_vectorField` proves on the
  2D $C^2$ hyperbolic saddle system $\dot{x}_1 = -x_1$, $\dot{x}_2 = 2 x_2 + x_1^2$
  ($\lambda_1 = -1$, $\lambda_2 = 2$, $\varphi(x) = x_2 + x_1^2/4$) at $x_0 = (2, 1)$ that
  $|h(s_t(x_0))| = e^{-2t} \le 1$ (with limit $0$), the amended formula using $\mathbf{f}_n$
  converges to $\varphi(2, 1) = 2$, and the literal integrand $e^{-2t} w(f(s_t(x_0))) = 4 + 2 e^{-4t}$
  fails integrability on $[0, \infty)$. The amended Theorem 4 is proved in
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.tendsto_forwardPathIntegral_of_eventuallyBounded`
  and `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_forwardPathIntegral_of_saddle`.

### 5. Analytical Example 2 (Section IV)

- **Printed statement**: The second component of the 2D system from Bollt et al. (2018) is printed
  as
  $$\dot{x}_2 = 2 \lambda_1 (x_1 - x_2^2)^2 - \lambda_2 (x_1^2 x_2 - 2 x_1 x_2^2 + x_2^4).$$
- **Note**: In the second parenthesis, $x_1^2 x_2$ is a typographical slip for $x_1^2 - x_2$
  (without the linear $-\lambda_2 (-x_2) = \lambda_2 x_2$ term, the Jacobian at the origin has
  second row $(0, 0)$ rather than eigenvalue $\lambda_2$, and
  $\phi_{\lambda_2}(x) = -x_1^2 + x_2 + 2 x_1 x_2^2 - x_2^4$ is not an eigenfunction).
- **Counterexample and formalization**:
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.not_isKoopmanGenEigenfunction_bolltSaddlePaperVecField`
  (`Papers/arxiv_2307_06805/Examples.lean`) proves that at $\lambda_1 = -1, \lambda_2 = 3$,
  $\phi_{\lambda_2}$ is not a Koopman generator eigenfunction of the literally printed vector field,
  and `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanGenEigenfunction_bolltPhi1` /
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanGenEigenfunction_bolltPhi2` prove that
  both $\phi_{\lambda_1}$ and $\phi_{\lambda_2}$ are exact global Koopman eigenfunctions of the
  repaired system $\dot{x}_2 = 2 \lambda_1 (x_1 - x_2^2)^2 - \lambda_2 (x_1^2 - x_2 - 2 x_1 x_2^2 + x_2^4)$.

### 6. Eigenfunction Regularity and Representation Conventions (Definition 2, Theorem 3, and Corollary 1)

- **Flow-equivariance vs. $C^1$ regularity in Definition 2**:
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.IsKoopmanEigenfunction` formalizes the semigroup
  flow-equivariance law $\phi(\mathbf{s}_t(\mathbf{x})) = e^{\lambda t}\phi(\mathbf{x})$ ($t \ge 0$)
  without building in Definition 2's $C^1$ regularity or nontriviality ($\phi \not\equiv 0$)
  conditions ($C^1$ regularity is carried instead by `IsKoopmanGenEigenfunction` and assumed in the
  equivalence `isKoopmanEigenfunction_iff_isKoopmanGenEigenfunction`). Accordingly, the
  constructive theorems
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanEigenfunction_forwardPathIntegral_of_hurwitz`
  (Theorem 3) and
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.isKoopmanEigenfunction_backwardPathIntegral_of_antiStable`
  (Corollary 1) prove semigroup (and, for Corollary 1, two-sided) flow-equivariance on $\mathcal{D}$
  and $\bar{\mathcal{D}}$ rather than global $C^1$ regularity on the entire domain of attraction.
  To certify the principal linear part and nontriviality of the path-integral construction,
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_forwardPathIntegral_zero` and
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.hasFDerivAt_backwardPathIntegral_zero` additionally
  prove that both constructed path integrals vanish at $0$ and are Fréchet differentiable at $0$
  with derivative $\mathbf{w}$ (hence non-vanishing whenever $\mathbf{w} \neq 0$).
- **Propagation of Theorem 2's $C^2$ hypothesis**:
  As noted in item 2 above, the representation theorems
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_forwardPathIntegral_of_hurwitz` (Theorem 3) and
  `Papers.arxiv_2307_06805.KoopmanPathIntegral.eq_backwardPathIntegral_of_antiStable` (Corollary 1)
  inherit Theorem 2's $C^2$ regularity hypothesis `ContDiffOn ℝ 2 h X` on the nonlinear remainder
  $h_\lambda$.

## Source & Attribution

- **Title**: Path-Integral Formula for Computing Koopman Eigenfunctions
- **Authors**: Shankar A. Deka, Sriram S. K. S. Narayanan, and Umesh Vaidya
- **Copyright**: Copyright © 2023 Shankar A. Deka, Sriram S. K. S. Narayanan, and Umesh Vaidya (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2307.06805 (`arXiv:2307.06805v1`, submitted `2023-07-13`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided as-is and as-available, without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2307_06805.lean` and `Papers/arxiv_2307_06805/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the arXiv:2307.06805v1 preprint, translating the paper's definitions, theorems, proofs, and analytical examples into Lean 4 and documenting minor typographical repairs and formalization conventions in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axiomatic foundation**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero unproved hypotheses.
- **Analytic proof of Theorem 2 without Hartman–Grobman**: Whereas the informal proof sketch of Theorem 2 invokes a $C^2$ near-identity Hartman–Grobman coordinate change on a small ball around a Hurwitz equilibrium (classical $C^0$ Hartman–Grobman yields only a homeomorphism unless non-resonance or Sternberg conditions hold), `Papers/arxiv_2307_06805/SharpDecay.lean` proves the sharp nonlinear trajectory bound $\|s_t(x_0)\| \le C e^{\gamma t}$ for every $\gamma \in (\mathrm{Re}(\lambda_{\max}), 0)$ and every $x_0 \in \mathcal{D}$ directly under standard Lean axioms via variation of constants and Grönwall's inequality.
- **Coverage of Sections**:
  - **Section II (Preliminaries and Notations)**: Continuous-time autonomous systems $\dot{x} = f(x)$ on an open subset $X$ of a finite-dimensional real normed space $E$, $C^2$ hyperbolic equilibria (Assumption 1), forward and backward domains of attraction $\mathcal{D}$ and $\bar{\mathcal{D}}$, Koopman composition operators and infinitesimal generators (Definition 1), global and generator Koopman eigenfunctions and their equivalence (Definition 2), and open Koopman eigenfunctions (Definition 3).
  - **Section III-A (Path-Integral Approach for Computation)**: Linear/nonlinear decomposition of principal Koopman eigenfunctions and the associated first-order linear PDE (including `IsPrincipalPDE.map_zero_eq_zero`), the finite-horizon method-of-characteristics solution formula (Theorem 1), asymptotic vanishing of $e^{-\lambda t} h_\lambda(s_t(x))$ on $\mathcal{D}$ under $-\mathrm{Re}(\lambda) + 2\,\mathrm{Re}(\lambda_{\max}) < 0$ (Theorem 2), Bochner integrability, Fréchet differentiability at the origin with derivative $w$, unconditional flow-equivariance, and $C^2$ uniqueness/representation of the forward path-integral formula for Hurwitz-stable equilibria (Theorem 3), the time-reversed constructive two-sided flow-equivariance, origin Fréchet derivative, and $C^2$ backward path-integral representation for anti-stable equilibria (Corollary 1), and the forward path-integral representation for unstable eigenvalues at saddle equilibria (Theorem 4).
  - **Section III-B (Deep Neural Network Framework)**: Supervised path-integral loss functional, physics-informed PDE residual and regularization loss functional, absence of the trivial zero solution when $w_\lambda^\top f_n \not\equiv 0$, and vanishing of the PDE regularization loss on exact PDE solutions.
  - **Section IV (Simulation Results)**: Complete analytical verification of Analytical Example 1 ($\dot{x} = \alpha(x - x^3)$ on $(-1, 1)$ for both $\alpha = -1$ and $\alpha = 1$), global polynomial Koopman eigenfunctions for Analytical Example 2 (the 2D polynomial saddle system of Bollt et al. 2018), and strict orbital decrease of quadratic Lyapunov functions $V(x) = \Phi(x)^\top P \Phi(x)$ built from Koopman eigenfunctions satisfying $\Lambda^\top P + P \Lambda \prec 0$. Empirical neural-network training experiments and numerical trajectory plots for the Duffing oscillator and two-link manipulator are numerical illustrations rather than mathematical theorem statements.

## Section-to-Module Mapping

All declarations live in the namespace `Papers.arxiv_2307_06805.KoopmanPathIntegral`.

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Assumption 1, Definitions 1–3) & Section III opening (Equations (6)–(9)) | `Papers/arxiv_2307_06805/Defs.lean` | `IsHyperbolicSystem`, `IsForwardFlowOf`, `IsFlowOf`, `koopmanGenerator`, `tendsto_koopmanOp_sub_div_eq_koopmanGenerator`, `isKoopmanEigenfunction_iff_isKoopmanGenEigenfunction`, `IsOpenKoopmanEigenfunction`, `IsPrincipalPDE.map_zero_eq_zero`, `isKoopmanGenEigenfunction_add_iff` |
| Sharp Hurwitz decay & $C^2$ Taylor bounds (supporting Theorems 2–3) | `Papers/arxiv_2307_06805/SharpDecay.lean` | `exists_norm_exp_smul_le_of_re_le`, `exists_ball_sharpExpDecay_of_hasFDerivAt`, `exists_exp_decay_on_domainOfAttraction`, `exists_norm_le_const_mul_norm_sq_of_contDiffOn` |
| Section III-A (Theorems 1–4 & Corollary 1) | `Papers/arxiv_2307_06805/PathIntegral.lean` | `eq_characteristics_formula`, `tendsto_exp_neg_mul_zero_of_isPurelyNonlinear`, `integrableOn_forwardPathIntegrand`, `hasFDerivAt_forwardPathIntegral_zero`, `isKoopmanEigenfunction_forwardPathIntegral_of_hurwitz`, `eq_forwardPathIntegral_of_hurwitz`, `integrableOn_backwardPathIntegrand`, `hasFDerivAt_backwardPathIntegral_zero`, `isKoopmanEigenfunction_backwardPathIntegral_of_antiStable`, `eq_backwardPathIntegral_of_antiStable`, `tendsto_forwardPathIntegral_of_eventuallyBounded`, `eq_forwardPathIntegral_of_saddle` |
| Section III-B (DNN losses) & Section IV (Analytical Examples 1–2, Lyapunov construction) | `Papers/arxiv_2307_06805/Examples.lean` | `supervisedPathLoss`, `pdeRegularizationLoss`, `koopmanLyapunov`, `hasDerivWithinAt_koopmanLyapunov`, `deriv_koopmanLyapunov_neg`, `cubicEigenfun_eq_forwardPathIntegral`, `cubicEigenfun_eq_backwardPathIntegral`, `isKoopmanGenEigenfunction_bolltPhi1`, `isKoopmanGenEigenfunction_bolltPhi2` |
| Statement-discrepancy counterexamples (`## Formalization Notes`) | `Papers/arxiv_2307_06805/Counterexamples.lean` | `counterexample_theorem1_integrand`, `counterexample_theorem2_c1_not_c2`, `counterexample_corollary1_spectral_gap`, `counterexample_corollary1_formula`, `counterexample_theorem4_vectorField` |
