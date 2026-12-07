# Simple Blow-Up Solutions of Singular Liouville Equations (`arXiv:2305.07264v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lina Wu, *"Simple blow-up solutions of singular Liouville equations"* (`arXiv:2305.07264v1`, *Proceedings of the American Mathematical Society*, 2023, DOI `https://doi.org/10.1090/proc/16639`).

## Source & Attribution

- **Title**: *Simple blow-up solutions of singular Liouville equations*
- **Author(s)**: Lina Wu
- **Copyright**: Copyright © 2023 Lina Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.07264v1 (`arXiv:2305.07264v1`); DOI: https://doi.org/10.1090/proc/16639; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, constructions, estimates, and main theorems of `main.tex` are formalized inside `namespace Papers.arxiv_2305_07264` on genuine canonical carriers (`ℂ`, `Metric.ball`, `Metric.closedBall`, `Metric.sphere`, `InnerProductSpace.Laplacian.laplacian`, `gradient`, `ContDiffOn`, `HarmonicOnNhd`, `HolderOnWith`, `TendstoUniformlyOn`, test functions `𝓓(U, ℝ)`, and `TauCeti` planar Newtonian potential, Poisson integral, and Schauder regularity APIs).
  - **Theorem 1.1**: `Papers.arxiv_2305_07264.theorem_1_1` and the full rescaled convergence theorem `Papers.arxiv_2305_07264.exists_nonQuantized_blowUp_with_convergence` (system (2.1), $C^0_{\mathrm{loc}} \cap C^\beta_{\mathrm{loc}}$ convergence for all $\beta \in (0, 1)$, spherical Harnack, boundary oscillation, uniform energy, and non-vanishing gradient/Laplacian bounds).
  - **Theorem 1.2 & Theorem 3.1**: `Papers.arxiv_2305_07264.theorem_1_2`, `Papers.arxiv_2305_07264.theorem_3_1`, and `Papers.arxiv_2305_07264.exists_quantized_blowUp_with_uniform_convergence`.
  - **Intermediate-step repairs**: Four intermediate calculations in `main.tex` have literal discrepancies that are disproved by genuine-carrier counterexamples in `Errata.lean` and documented with their sharp repairs in [Formalization Notes](#formalization-notes); all main theorems remain true and are proved in full.
  - **Minor notation disambiguation**: `main.tex` uses the letter $c_1$ both for the $C^3$ coefficient bound in (1.3) (`main.tex:93`) and for the lower bound on $|\nabla \log h_k(0) + \nabla \psi_k(0)|$ and $|\Delta \log h_k(0)|$ in (1.7) (`main.tex:128`). Following `main.tex:141–142`, `theorem_1_1` exposes distinct existential constants `c₁` (for `isC3CoeffBound h c₁`) and `c₂` (for `hasNonVanishingCoeffAndEliminator h ψ c₂`), realized explicitly by `3 / 32`.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2305_07264/Defs.lean) | Singular Liouville equation (1.2) (classical and distributional), `$C^3$` bounds (1.3), boundary oscillation (1.4), uniform energy (1.5), harmonic eliminator (1.6), non-vanishing (1.7), simple blow-up, standard bubble $U_\alpha$, and rescaling bridges. |
| [PolarCalculus.lean](Papers/arxiv_2305_07264/PolarCalculus.lean) | Angular Fourier modes `cosMode`/`sinMode`, polar Laplacian identities, radial $C^2$ regularity at $0$, Green's second identity, and continuous removable-point lemma for distributional Laplacians. |
| [BubbleModeZeroODE.lean](Papers/arxiv_2305_07264/BubbleModeZeroODE.lean) | Standard bubble ODE and planar PDE, mode-0 fundamental solutions $u_1, u_2$, Wronskian, Green's operator `modeZeroGreen`, $C^2$ regularity up to $r = 0$ for $\alpha \ge 0$, and weighted bounds (`rhsWeight`, `solWeight`, quantized log-power bound, `c_0^k` bound). |
| [ModeLODE.lean](Papers/arxiv_2305_07264/ModeLODE.lean) | Mode-$l$ ($l \ge 1$) fundamental solutions $F_1, F_2$ ((2.5)), Wronskian, variation-of-parameters Green's operator `modeLGreen` across both $1 - 2\alpha < l$ and $l \le 1 - 2\alpha$, $C^2$ ODE identity, and continuity on $[0, R]$. |
| [ModeLBounds.lean](Papers/arxiv_2305_07264/ModeLBounds.lean) | Uniform $O(M / l^2)$ `solWeight` estimates for `modeLGreen` ($\alpha \notin \mathbb{N}$), explicit mode-1 profile `g1Profile` ((2.4)), and finite-ball mode-2 profile `w2Profile` ((2.18)). |
| [PlanarPoissonRegularity.lean](Papers/arxiv_2305_07264/PlanarPoissonRegularity.lean) | Poisson-integral construction `unitDiscHarmonicEliminator` ((1.6)), origin gradient bound $\|\nabla \psi(0)\| \le 2 B$, and planar distributional-to-$C^1$/$C^2$ Schauder regularity. |
| [Quantized.lean](Papers/arxiv_2305_07264/Quantized.lean) | Section 3 quantized construction ($h_k(x) = 8(N+1)^2 + \|x\|^2$), `quantizedCorr`, `quantizedResidual`, Picard contraction on $C([0, \varepsilon^{-1}], \mathbb{R})$ for $b_k$, `theorem_3_1` (Theorem 3.1), and `theorem_1_2` (Theorem 1.2). |
| [NonQuantizedApprox.lean](Papers/arxiv_2305_07264/NonQuantizedApprox.lean) | Section 2 non-quantized coefficient $h_\alpha(x) = (1+\alpha)^2(8 + \mathrm{Re}\,x + \|x\|^2)$, corrections `nqCorr1`, `nqCorr2`, `nqCorr0`, residual `nqResidual`, and uniform/weighted/boundary oscillation estimates. |
| [Errata.lean](Papers/arxiv_2305_07264/Errata.lean) | Formal standard-Lean-axioms counterexamples for the four intermediate proof-step discrepancies documented in [Formalization Notes](#formalization-notes). |
| [FourierGreen.lean](Papers/arxiv_2305_07264/FourierGreen.lean) | Angular Fourier projections `radProj0`, `cosProj`, `sinProj` ($\pi^{-1}$ normalization for $l \ge 1$) and uniformly convergent mode-summed Green's operator `fourierGreenOp` with `solWeight` bounds. |
| [FourierGreenPDE.lean](Papers/arxiv_2305_07264/FourierGreenPDE.lean) | Circle-map Fourier convergence for smooth test functions and distributional linearized PDE for `fourierGreenOp` on punctured discs. |
| [NonQuantizedFixedPoint.lean](Papers/arxiv_2305_07264/NonQuantizedFixedPoint.lean) | Fixed-point contraction on weighted ball for the non-quantized remainder $d_k$ and interior distributional/$C^2$ regularity for $v_k = U_\alpha + c_k + d_k$. |
| [NonQuantizedHolder.lean](Papers/arxiv_2305_07264/NonQuantizedHolder.lean) | Distributional PDE for `standardBubble` across $0$, planar Newtonian potential $L^\infty$ and $C^\beta$ estimates for $\|y\|^s$ bounds ($-1 < s \le 0$), and interior harmonic Lipschitz estimate. |
| [NonQuantizedTheorem.lean](Papers/arxiv_2305_07264/NonQuantizedTheorem.lean) | Compact $C^0_{\mathrm{loc}}$ and $C^\beta_{\mathrm{loc}}$ ($\beta \in (0, 1)$) convergence for (2.1), boundary oscillation decay for `ψ_k`, `exists_nonQuantized_blowUp_with_convergence`, and `theorem_1_1` (Theorem 1.1). |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2305_07264.*`) | Notes |
| :--- | :--- | :--- |
| (1.2) (`main.tex:88–90`) | `isClassicalSingularLiouvilleSol`, `isDistributionalSingularLiouvilleSol`, `isSingularLiouvilleSol` | Classical $C^2$ away from $0$, continuous on $\overline{B_1}$, and distributional on $B_1$ |
| (1.3) (`main.tex:92–94`) | `isC3CoeffBound` | Positive lower/upper bound and derivative bounds up to order $3$ on $B_1$ |
| (1.4) (`main.tex:97–99`) | `hasBoundedBoundaryOscillation` | Uniform oscillation bound on $\partial B_1$ |
| (1.5) (`main.tex:101–103`) | `hasUniformEnergyBound` | Uniform $L^1(B_1)$ bound on $\|x\|^{2\alpha} h_k(x) e^{u_k(x)}$ |
| (1.6) (`main.tex:110–112`) | `isHarmonicOscillationEliminator`, `unitDiscHarmonicEliminator` | Constructed via Poisson integral (`TauCeti.planarPoissonIntegral`) |
| Theorem 1.1 (`main.tex:125–132`) & (1.7) | `theorem_1_1`, `exists_nonQuantized_blowUp_with_convergence`, `hasNonVanishingCoeffAndEliminator` | Non-quantized $\alpha > -1$, $\alpha \notin \mathbb{N}$; proves full blow-up properties and non-vanishing bounds |
| Theorem 1.2 (`main.tex:140–143`) | `theorem_1_2` | Quantized $\alpha \in \mathbb{N}$ via Section 3 (`theorem_3_1`) |
| (2.1) & (2.2) (`main.tex:164–180`) | `standardBubble`, `blowUpScale`, `rescaledSol`, `exists_nonQuantizedRescaledSol`, `exists_nonQuantized_blowUp_with_convergence` | Includes compact $C^0_{\mathrm{loc}} \cap C^\beta_{\mathrm{loc}}$ convergence for every $\beta \in (0, 1)$ |
| §2 ((2.3), (2.4), (2.5), (2.7), (2.9), (2.11)) | `nonQuantizedCoeff`, `nqCorr1`, `nqCorr2`, `nqCorr0`, `nqCorr`, `nqResidual`, `nqNonlin`, `fourierGreenOp`, `exists_nonQuantizedFixedPoint` | Finite-ball repairs applied for `w_2`, (2.18) projection factor, and `nqNonlin` sign |
| Theorem 3.1 (`main.tex:428–429`) & §3 ((3.1)–(3.5)) | `theorem_3_1`, `exists_quantized_blowUp_with_uniform_convergence`, `quantizedCoeff`, `quantizedCorr`, `quantizedIterMap` | Proved uniformly in $N \in \mathbb{N}$ using sharp $O(\varepsilon^2 (\log(2 + r))^2)$ radial bound and corrected `quantizedNonlin` sign |

## Formalization Notes

### Mathematical Errata and Repairs for `arXiv:2305.07264v1`

Formal audit of `main.tex` (Lina Wu, *"Simple blow-up solutions of singular Liouville equations"*, `arXiv:2305.07264v1`, *Proc. Amer. Math. Soc.*, 2023, DOI `https://doi.org/10.1090/proc/16639`) identified four intermediate proof-step discrepancies. Each is refuted by a compiling counterexample theorem on the paper's genuine carriers in [Errata.lean](Papers/arxiv_2305_07264/Errata.lean) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired on the rescaled domain so that all main theorems (Theorem 1.1, Theorem 1.2, and Theorem 3.1) hold and are proved in full.

---

### 1. Radial decay estimate (3.1) at $N = 1$ (`main.tex:481–485`)

- **Source passage (`main.tex:481–485`, `arXiv:2305.07264v1`)**:
  For $h_k(x) = 8(N + 1)^2 + |x|^2$ and the radial solution $c_k$ of
  $$c_k''(r) + \frac{1}{r} c_k'(r) + 8(N + 1)^2 r^{2N} e^{U_k(r)} c_k(r) = -\varepsilon_k^2 r^{2N+2} e^{U_k(r)}, \quad c_k(0) = c_k'(0) = 0,$$
  (3.1) asserts $|c_k(r)| \le C \varepsilon_k^2 (1 + r)^{-2N} \log(2 + r)$ for $0 < r < \varepsilon_k^{-1}$.
- **Discrepancy**: At $N = 1$, the variation-of-parameters formula gives
  $$c_k(r) = -u_1(r) \int_0^r t g(t) u_2(t)\,dt + u_2(r) \int_0^r t g(t) u_1(t)\,dt,$$
  where $u_1(r) = (1 - r^4)/(1 + r^4)$, $u_2(r) = u_1(r)\log r + (1 + r^4)^{-1}$, and $g(t) = -\varepsilon_k^2 t^4 (1 + t^4)^{-2}$. While the first term is bounded by $6 \varepsilon_k^2$, the second integral satisfies $\int_0^r t g(t) u_1(t)\,dt = -\varepsilon_k^2 \int_0^r \frac{t^5(1 - t^4)}{(1 + t^4)^3}\,dt \ge \frac{1}{512}\varepsilon_k^2$ for all $r \ge 4$. Since $u_2(r) \le -\frac{1}{4}\log r$ for $r \ge e^{24576}$, we obtain $c_k(r) \le -\frac{1}{4096} \varepsilon_k^2 \log r$ and hence $|c_k(r)| \ge \frac{1}{4096} \varepsilon_k^2 \log r$ for large $r < \varepsilon_k^{-1}$, contradicting $O(\varepsilon_k^2 (1 + r)^{-2} \log(2 + r))$.
- **Formal counterexamples (`Papers/arxiv_2305_07264/Errata.lean`)**:
  - `Papers.arxiv_2305_07264.erratum_est_c0_q_false_at_one`
  - `Papers.arxiv_2305_07264.erratum_est_c0_q_false_at_one_seq`
- **Repair & downstream proofs**: Replaced in `BubbleModeZeroODE.lean` (`exists_modeZeroGreen_bound_logPow`) and `Quantized.lean` (`exists_quantizedCorr_bound`) by the sharp radial bound $|c_\varepsilon(r)| \le C_1 \varepsilon^2 (\log(2 + r))^2$ for $r \in [0, \varepsilon^{-1}]$. This still gives $|E_\varepsilon(r)| \le C \varepsilon^3 (1 + r)^{-1 - 2N}$ (`exists_quantizedResidual_bound_rpow`, (3.3)) and completes the fixed-point proof of `theorem_3_1` (Theorem 3.1) and `theorem_1_2` (Theorem 1.2).

---

### 2. Sign of the higher-order nonlinearity in (2.14) and $\hat{f}(b_k)$ (`main.tex:325–328`, `506`)

- **Source passages (`main.tex:325–328` and `main.tex:506`, `arXiv:2305.07264v1`)**:
  Subtracting (2.10) from (2.12) (and (3.2) from (3.4)), the paper writes $\Delta d_k + 8(1+\alpha)^2 |y|^{2\alpha} e^{U_k} d_k = -E_k - f(d_k)$ and $\Delta b_k + 8(N+1)^2 |y|^{2N} e^{U_k} b_k = -E_k - \hat{f}(b_k)$ with a leading minus sign:
  $$f(d_k) = -|y|^{2\alpha} h_k(\varepsilon_k y) e^{U_k + c_k}(e^{d_k} - 1 - d_k) + |y|^{2\alpha} e^{U_k}(h_k(\varepsilon_k y) e^{c_k} - h_k(0)) d_k$$
  (and similarly for $\hat{f}(b_k)$ with $N$ in place of $\alpha$ and $b_k$ in place of $d_k$).
- **Discrepancy**: Expanding $h_k(\varepsilon_k y) e^{U_k + c_k + d_k} = h_k(\varepsilon_k y) e^{U_k + c_k}(1 + d_k + (e^{d_k} - 1 - d_k))$ gives $+ |y|^{2\alpha} h_k(\varepsilon_k y) e^{U_k + c_k}(e^{d_k} - 1 - d_k)$ in $f(d_k)$ (and in $\hat{f}(b_k)$). Solving the linearized equation with the printed minus sign (`printedNonlin`) leaves the strictly positive PDE residual $2 |y|^{2\alpha} h(\varepsilon y) e^{U + c}(e^d - 1 - d)$ whenever $d(y) \ne 0$.
- **Formal counterexamples (`Papers/arxiv_2305_07264/Errata.lean`)**:
  - `Papers.arxiv_2305_07264.printedNonlin`
  - `Papers.arxiv_2305_07264.erratum_itera_3_printed_nonlin_residual`
  - `Papers.arxiv_2305_07264.erratum_hat_f_quantized_counterexample`
  - `Papers.arxiv_2305_07264.erratum_hat_f_quantized_norm_sq_mismatch`
- **Repair & downstream proofs**: Both `quantizedNonlin` (`Quantized.lean`) and `nqNonlin` (`NonQuantizedFixedPoint.lean`) use the corrected `+` sign on $(e^d - 1 - d)$, yielding exact PDE solutions for `theorem_3_1`, `theorem_1_2`, and `theorem_1_1`.

---

### 3. Global boundedness claims for $w_1$ and $w_2$ on $(0, \infty)$ (`main.tex:275–279`)

- **Source passage (`main.tex:275–279`, `arXiv:2305.07264v1`)**:
  The paper introduces mode-2 solutions $w_1$ and $w_2$ of
  $$w_1'' + \frac{1}{r} w_1' + \Bigl(8(1+\alpha)^2 r^{2\alpha} e^{U_k} - \frac{4}{r^2}\Bigr) w_1 = r^{2+2\alpha} e^{U_k},$$
  $$w_2'' + \frac{1}{r} w_2' + \Bigl(8(1+\alpha)^2 r^{2\alpha} e^{U_k} - \frac{4}{r^2}\Bigr) w_2 = r^{2\alpha} e^{U_k}\bigl(4(1+\alpha)^2 g_k^2 + g_k r\bigr),$$
  asserting $|w_1(r)| \le C$ and $|w_2(r)| \le C$ for all $r > 0$.
- **Discrepancy**: For $-1 < \alpha < 1$, the mode-2 homogeneous solutions grow/decay as $u_1(r) \asymp r^2$ and $u_2(r) \asymp r^{-2}$ with negative Wronskian constant $W = 4(1 - 4/(1+\alpha)^2) < 0$. When $\alpha = -1/2$ (for $w_1$) or $\alpha = -3/4$ (for $w_2$), the inhomogeneous source behaves like $c r^{-1}$ as $r \to \infty$, forcing $\int_1^r t g(t) u_1(t)\,dt \asymp r^3$ and hence linear growth $|w_j(r)| \gtrsim r$ for every $C^2$ solution on $(0, \infty)$.
- **Formal counterexamples (`Papers/arxiv_2305_07264/Errata.lean`)**:
  - `Papers.arxiv_2305_07264.erratum_w2_unbounded_at_neg_three_fourths`
  - `Papers.arxiv_2305_07264.erratum_w1_unbounded_at_neg_one_half`
- **Repair & downstream proofs**: In `ModeLBounds.lean` (`w2Profile`, `exists_w2Profile_bound`, `exists_modeLGreen_bound`), $w_1$ and $w_2$ are constructed on $[0, R]$ ($R = \varepsilon_k^{-1}$) using `modeLGreen α 2` with the sharp finite-ball bound $|w_j(r)| \le C (1 + r)^{\max(0, 1 - 2\alpha)} (\log(2 + r))^2$. In `NonQuantizedApprox.lean` (`exists_nqCorr2_bound`, `exists_nqCorr_uniform_decay`), this retains $\varepsilon_k^2 |w_j(r)| \to 0$ uniformly on $[0, \varepsilon_k^{-1}]$ and preserves all bounds needed for `theorem_1_1`.

---

### 4. Factor-of-2 discrepancies in $\Delta(\log h_k)(0)$ and cosine Fourier projection (`main.tex:392, 435`)

- **Source passages (`main.tex:435` and `main.tex:392`, `arXiv:2305.07264v1`)**:
  1. For $h_k(x) = 8(N + 1)^2 + |x|^2$, `main.tex:435` writes $\Delta(\log h_k)(0) = \frac{\Delta h_k(0)}{h_k(0)} = \frac{1}{4(1+N)^2}$.
  2. Preceding (2.18), `main.tex:392` writes $E_{2,k}^l(r) = \frac{1}{2\pi} \int_0^{2\pi} E_k \cos(l\theta)\,d\theta$ for $l \ge 1$.
- **Discrepancy**: In $\mathbb{R}^2$, $\Delta(|x|^2) = 4$, giving $\Delta(\log h_k)(0) = \frac{4}{8(N + 1)^2} = \frac{1}{2(N + 1)^2} \ne \frac{1}{4(1 + N)^2}$. For $l \ge 1$, $\int_0^{2\pi} \cos^2(l\theta)\,d\theta = \pi$, so the normalizing prefactor in the Fourier expansion is $\pi^{-1}$ rather than $(2\pi)^{-1}$ (which yields $1/2$ on $\cos(l\theta)$).
- **Formal counterexamples (`Papers/arxiv_2305_07264/Errata.lean`)**:
  - `Papers.arxiv_2305_07264.erratum_laplacian_log_quantizedCoeff_zero_ne`
  - `Papers.arxiv_2305_07264.erratum_fourier_cos_proj_half`
  - `Papers.arxiv_2305_07264.erratum_fourier_cos_proj_pi_inv`
- **Repair & downstream proofs**: `Quantized.lean` proves `laplacian_log_quantizedCoeff_zero` with $(2((N : \mathbb{R}) + 1)^2)^{-1}$ (taking $c = (2(N+1)^2)^{-1}$ in `theorem_3_1` and `theorem_1_2`), and `FourierGreen.lean` defines `cosProj` and `sinProj` with $\pi^{-1}$ (`FourierGreenPDE.lean` verifies the distributional linearized identity).
