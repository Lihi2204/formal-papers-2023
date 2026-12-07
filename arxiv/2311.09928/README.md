# Super-resolved Lasso (`arXiv:2311.09928v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Clarice Poon and Gabriel Peyré, *Super-resolved Lasso*
(`arXiv:2311.09928v1`).

## Scope

This formalization covers all compiled mathematical definitions, lemmas, propositions, theorems,
corollaries, and remarks of `arXiv:2311.09928v1` (Sections 1–6 and Appendix A) on canonical
infinite-dimensional Hilbert space carriers (`NormedAddCommGroup H`, `InnerProductSpace ℝ H`,
`CompleteSpace H`, and `MeasureTheory.Lp ℝ 2 MeasureTheory.volume` for Gaussian deconvolution).
Section 6.2 (numerical comparison figures and empirical experiments), the unnumbered Conclusion
section (prose), and the uncompiled orphan file `sections/applications.tex` contain no mathematical
theorems and are not formalized.

Compiled source discrepancies and minor formulation adjustments encountered during formalization are
documented with formal counterexamples and amended formulations in
[Formalization Notes](#formalization-notes).

## Module Map

All declarations live in `namespace Papers.arxiv_2311_09928` across the 17 modules under
`Papers/arxiv_2311_09928/`.

| Module | Contents | Paper Reference |
| --- | --- | --- |
| `Defs.lean` | Group-Lasso, dual problem, `(N)`, `(IC)`, discretized operators, dual certificate `f_0`, SR-Lasso, Definition 1 (`StableSupportRecovery`, `StableSupportRecoveryAt`), normalized kernels `κ̃_j`, `K_0, K_1, K_2`, single-spike approximants `g_i, G_i` | Sections 2, 3.1–3.2, 4.1, 5.1 |
| `GroupLassoDuality.lean` | Remark 1: strong duality, primal–dual KKT equivalence, minimal-norm certificate characterization `p_0`, strong convergence `p_λ → p_0` | Section 3.3, Remark 1 |
| `GroupLassoSparsistency.lean` | Proposition 1 (`prop:group_spp_stab1`): small-noise support stability and non-degeneracy of the linearized KKT operator | Section 3.3, Proposition 1 |
| `GroupLassoWoodbury.lean` | Woodbury factorization via `S_z = D_z^{1/2}` and existence of derivative limits `∂_w g` and `∂_λ g` | Section 3.3, unnumbered Lemma |
| `GroupLassoIFT.lean` | Theorem 1 (`thm:group_IFT`, repaired conic domain), Section 3.3 derivative-limit lemma (`lem_group_IFT_deriv_limits`), and Section 4.3 maximal star-shaped ray continuation `V̄` | Section 3.3 (Theorem 1, unnumbered Lemma), Section 4.3 |
| `DiscretizedCertPerturbation.lean` | Lemma `lem:lipschitz_p` (repaired derivative perturbation bounds) and discretized dual-certificate stability | Section 4.3, Lemma 2 (`lem:lipschitz_p`) |
| `DiscretizedSparsistency.lean` | Proposition 2 (`thm:stability1`), Theorem 2 (`thm:nondegen`, repaired `min` radius), and Remark 2 (on-grid zero-gradient identity) | Section 4.2–4.3, Theorem 2, Proposition 2, Remark 2 |
| `TranslationInvariantCalculus.lean` | Lemma `lem:property_G` (`G_i` values and derivatives at `0`) and Remark 4 (`K_0, K_1, K_2` values and derivatives at `0`) | Section 5.2, Remark 4, Lemma 3 (`lem:property_G`) |
| `AppendixCoeffBounds.lean` | Lemma `lem:coeffs` (invertibility of `Υ_I` and coefficient bounds on `u, v`) | Appendix A, Lemma 6 (`lem:coeffs`) |
| `AppendixCertificateBounds.lean` | Lemmas `lem:approx_kernel`, `lem:close` (repaired scaling), `lem:hessian`, and `lem:far` | Appendix A, Lemmas 7–10 (`lem:approx_kernel`, `lem:close`, `lem:hessian`, `lem:far`) |
| `TranslationInvariantCertificate.lean` | Shift-independent uniform KKT derivative bounds, SR-Lasso operator-norm bounds `B₀, B₁, B₂`, explicit decay threshold `thmGDeltaThreshold`, and certificate verification (`thm_G_certificate`) | Section 5.2, Proof of Theorem 3 |
| `TranslationInvariantMain.lean` | Uniform scale-invariant Theorem 3 (`thm_G_uniform`, `thm_G`) and its on-grid corollary (`thm_G_on_grid`) | Section 5.2, Theorem 3 |
| `GaussianKernel.lean` | `L²(ℝ)` Gaussian atom `φ(x)`, kernel identity `⟪φ(x), φ(x')⟫ = exp(-(x-x')²/(2σ²))`, `C⁴` regularity, and uniform derivative bounds | Section 5.3 |
| `GaussianKernelBounds.lean` | Lemma 4 (`lem:gauss1`), Lemma 5 (`lem:gauss2`, analytic proof on `τ ∈ [0.8, 1)`), and endpoint witness at `τ = 1` | Section 5.3, Lemmas 4–5 (`lem:gauss1`, `lem:gauss2`) |
| `GaussianDeconvolution.lean` | Uniform scale-invariant Theorem 4 (`thm:Gaussian` with `h ≤ c_h * σ`), its on-grid corollary (`thm_Gaussian_on_grid`), and joint two-spike non-vacuity witness (`thm_Gaussian_nonvacuous`) on `L²(ℝ)` | Section 5.3, Theorem 4 |
| `MultivariateAndCBP.lean` | Section 2 Taylor remainder bounds and multivariate metric identities; Section 6.1 Continuous Basis Pursuit reformulation and failure of `(IC_h)` | Sections 2.2–2.3, 6.1 |
| `ErrataAndWitnesses.lean` | Formal counterexamples for compiled discrepancies in `## Formalization Notes` and non-injective `ker(Γ_I) ≠ ⊥` witness satisfying `(N)` and `(IC)` | Sections 3.3, 4.2–4.3, 5.2, 6.1, Appendix A |

## Formalization Notes

The following discrepancies and formulation refinements in the compiled LaTeX source of Clarice Poon
and Gabriel Peyré, *Super-resolved Lasso* (`arXiv:2311.09928v1`), were identified during
formalization. For each falsified claim, a formal counterexample (proved under standard Lean axioms)
and the sharp amended theorem used throughout downstream proofs are committed in
`Papers/arxiv_2311_09928/`.

---

### 1. Theorem 1 (`thm:group_IFT`, `sections/sparsitency-group-lasso.tex:142-145`) & Section 3.3 Woodbury Lemma (`sections/sparsitency-group-lasso.tex:183-243`)

- **Compiled statement**: Theorem 1 asserts the existence of a neighborhood $V$ of $(0, 0)$ in
  $\mathbb{R}_+ \times \mathcal{H}$ on which the group-Lasso problem with data $y = \Gamma z^* + w$
  has a unique solution $z_{\lambda, w}$ with support $I$ and Fréchet-differentiable parameterization
  $g : V \to \mathbb{R}^n$.
- **Note**: No full neighborhood of $(0, 0)$ in $\mathbb{R}_+ \times \mathcal{H}$ has this
  property: for any $\varepsilon > 0$, taking $\lambda = 0$ (or sufficiently small $\lambda > 0$ with
  $\|w\| / \lambda$ large) and small nonzero noise $w$ produces minimizers whose support strictly
  contains $I$ or is non-unique (at $\lambda = 0, w = 0$, uniqueness fails whenever
  $\ker(\Gamma_I) \neq \{0\}$). Indeed, the proof itself (line 153) restricts to the conic region
  $V = \{(\lambda, w) : 0 < \lambda \le c,\ \|w\|/\lambda \le c\} \cup \{(0, 0)\}$, and $g$ maps
  into the support subspace $\mathbb{R}^m$ (`GroupSubspace n I`) rather than $\mathbb{R}^n$.
  In the proof of the unnumbered derivative-limit lemma (`sections/sparsitency-group-lasso.tex:190-243`),
  the Woodbury factorization uses $S_z = D_z^{1/2}$ (rather than $D_z$) with $Q_z^\perp$ and
  retains the minus signs in $\partial_w g$ and $\partial_\lambda g = -(\partial_z F)^{-1}\operatorname{sign}(z)$.
- **Formal counterexamples**: `Papers.arxiv_2311_09928.erratum_thm1_no_full_neighborhood` and
  `Papers.arxiv_2311_09928.exists_noninjective_nonunique_at_lambda_zero` (`ErrataAndWitnesses.lean`).
- **Amended formalization**: `Papers.arxiv_2311_09928.thm_group_IFT` (`GroupLassoIFT.lean`),
  stated on the conic region `conicRegion c` (with `λ > 0` and `‖w‖ ≤ c λ`, plus
  `HasFDerivWithinAt` at `(0, 0)` on `conicRegionZero c`), together with the square-root-scaled
  Woodbury formulas in `GroupLassoWoodbury.lean` and `lem_group_IFT_deriv_limits` (`GroupLassoIFT.lean`).

---

### 2. Theorem 2 (`thm:nondegen`, `sections/sparsitency-discretized.tex:103-121`) and Proposition 2 (`thm:stability1`, `sections/sparsitency-discretized.tex:175-184`) — `\max` instead of `\min` and stability-region guards

- **Compiled statement**: Equation `(eq:cond_w)` in Theorem 2 and the stability radius $R$ in
  Proposition 2 write
  $$
  \frac{\|w\|}{\lambda} + \bar{C}\lambda
  < \frac{1}{1 + 2\|p_0\|} \max\left(\frac{\mu}{B_0},\; \frac{\delta_2 M}{B_2},\;
    \frac{M(1 - \delta_2)h/2 - \epsilon_1}{B_1}\right),
  $$
  define $B_2 := \sup_x \|\bar\gamma^{(2)}(x)\|^2 + \|\bar\gamma^{(1)}(x)\|^2$ (line 86),
  and omit the local continuation box and cone bounds from the displayed set $V$.
- **Note**: All three certificate conditions (far-region bound, near-region curvature bound,
  and near-region gradient/Taylor bound) must hold simultaneously, so the radius requires $\min$
  rather than $\max$. Using $\max$ allows the binding constraint to be violated whenever one of the
  other ratios is large. In addition, the formalization incorporates the local continuation box
  `kktBox r_bar` ($0 < \lambda < \bar r$, $\|w\| < \bar r$), the cone condition $\|w\| \le \lambda$
  from the proof (line 140), the cap `min 1 ...` in `discretizedRadius` required for
  $\|p_{\lambda, w} - p_0\| \le 1$, the factor $4 C$ (rather than $2 C$) in `cBar` from
  $\|g(\lambda, w) - z^*_I\| \le C(\lambda + \|w\|) \le 2 C \lambda$ (proof line 189 drops the
  factor $2$), and the proof's norm $\|\bar\gamma(x)^* \bar\gamma^{(2)}(x)\| + \|\bar\gamma^{(1)}(x)\|^2$
  for $B_2$ (line 269).
- **Formal counterexample**: `Papers.arxiv_2311_09928.erratum_thm2_literal_max_fails`
  (`ErrataAndWitnesses.lean`).
- **Amended formalization**: `Papers.arxiv_2311_09928.discretizedRadius`,
  `Papers.arxiv_2311_09928.discretizedStabilityRegion`,
  `Papers.arxiv_2311_09928.prop_discretized_stability`, and
  `Papers.arxiv_2311_09928.thm_nondegen` (`DiscretizedSparsistency.lean`), using `min` (together
  with the factor-2 derivative constants from Note 3 below).

---

### 3. Lemma 2 (`lem:lipschitz_p`, `sections/sparsitency-discretized.tex:211-214`) — Missing factor of 2 in derivative perturbation bounds

- **Compiled statement**: Assuming $\|p_{\lambda, w} - p_0\| \le 1$, the lemma states
  $$
  |f_{\lambda, w}^{(j)}(x) - f_0^{(j)}(x)|
  \le B_j (1 + 2\|p_0\|) \frac{\|w\|}{\lambda} + \bar{C}\lambda
  $$
  for $j = 0, 1, 2$ (also omitting parentheses around $\|w\|/\lambda + \bar{C}\lambda$).
- **Note**: Differentiating $f(x) = \|\bar\gamma(x) p\|^2$ gives $f'(x) = 2\langle \bar\gamma(x) p,
  \bar\gamma^{(1)}(x) p\rangle$ and $f''(x) = 2\|\bar\gamma^{(1)}(x) p\|^2 + 2\langle \bar\gamma(x) p,
  \bar\gamma^{(2)}(x) p\rangle$. Both $f'$ and $f''$ carry a factor of $2$, so the sharp bounds for
  $j = 1, 2$ require $2 B_j (1 + 2\|p_0\|)(\|w\|/\lambda + \bar{C}\lambda)$ (with $B_2$ bounding
  $\|\bar\gamma(x)^* \bar\gamma^{(2)}(x)\| + \|\bar\gamma^{(1)}(x)\|^2$).
- **Formal counterexample**: `Papers.arxiv_2311_09928.erratum_lem_lipschitz_p_missing_factor_two`
  (`ErrataAndWitnesses.lean`).
- **Amended formalization**: `Papers.arxiv_2311_09928.abs_dualCertificateFn_sub_le_of_norm_le_one`,
  `Papers.arxiv_2311_09928.abs_deriv_dualCertificateFn_sub_le_of_norm_le_one`, and
  `Papers.arxiv_2311_09928.abs_iteratedDeriv_two_dualCertificateFn_sub_le_of_norm_le_one`
  (`DiscretizedCertPerturbation.lean`).

---

### 4. Remark 4 (`sections/trans-inv-kernels.tex:108`) — Typo `$K_1''(0) < 0$` instead of `$K_0''(0) < 0$`

- **Compiled statement**: The third bullet states "$K_1''(0) < 0$ and $K_2''(0) < 0$ and
  $K_1''(0) = 0$."
- **Note**: Because $K_1$ is odd for any even kernel $\kappa$, $K_1''(0) = 0$ identically,
  contradicting $K_1''(0) < 0$. The intended first inequality is $K_0''(0) < 0$ (which holds for
  $0 < \tau < 1$, and matches the prose on line 114).
- **Formal counterexample / proof**: `Papers.arxiv_2311_09928.erratum_remark4_K1_second_deriv`
  (`ErrataAndWitnesses.lean`) and `Papers.arxiv_2311_09928.iteratedDeriv_two_kernelK0_zero` /
  `iteratedDeriv_two_kernelK1_zero` / `iteratedDeriv_two_kernelK2_zero`
  (`TranslationInvariantCalculus.lean`).

---

### 5. Lemma 5 (`lem:gauss2`, `sections/trans-inv-kernels.tex:330-345`) — Closed endpoint $\tau = 1$

- **Compiled statement**: The lemma assumes $\tau \in [0.8, 1]$ and concludes
  $G_i''(x) < \frac{1}{10} G_i''(0) < 0$ for all $x \in [-r, r]$.
- **Note**: At the right endpoint $\tau = 1$ with zero shift ($t = 0$, so $s_{a, i} = 1,
  s_{b, i} = 0$), we have $G_i''(0) = K_0''(0) = 2(\tau^2 - 1)/\sigma^2 = 0$, so the strict
  inequality $\frac{1}{10} G_i''(0) < 0$ fails at $\tau = 1$. The strict curvature inequality holds
  on the half-open interval $\tau \in [0.8, 1)$ (which matches Theorem 4's hypothesis
  $\tau \in (0.8, 1)$).
- **Formal counterexample**: `Papers.arxiv_2311_09928.gaussian_approxCertFn_secondDeriv_zero_at_tau_one`
  (`GaussianKernelBounds.lean`).
- **Amended formalization**: `Papers.arxiv_2311_09928.gaussian_lemma8`
  (`GaussianKernelBounds.lean`), proved for all $\tau \in [4/5, 1)$.

---

### 6. Section 6.1 Continuous Basis Pursuit Taylor expansions (`sections/cBP.tex:32-36`) — Argument sign typo and reversed cubic signs

- **Compiled statement**: For $\eta_V(x_i) = 1$ and $\eta_V'(x_i) = 0$, lines 32–36 write
  $$
  \eta_V(x_i + h) - \frac{h}{2}\eta_V'(x_i + h) = 1 + \frac{h^3}{12}\eta_V'''(x_i) + O(h^4),
  \qquad
  \eta_V(x_i - h) + \frac{h}{2}\eta_V'(x_i + h) = 1 - \frac{h^3}{12}\eta_V'''(x_i) + O(h^4).
  $$
- **Note**: First, evaluating $\eta_V'(x_i + h)$ instead of $\eta_V'(x_i - h)$ in the second
  identity leaves a quadratic term $h^2 \eta_V''(x_i) \neq 0$, which is not $O(h^4)$ whenever
  $\eta_V''(x_i) \neq 0$. Second, after correcting the evaluation point to $\eta_V'(x_i - h)$, both
  cubic coefficients have the opposite signs: since $\eta_V(x_i \pm h) = 1 + \frac{h^2}{2}\eta_V''
  \pm \frac{h^3}{6}\eta_V''' + O(h^4)$ and $\mp\frac{h}{2}\eta_V'(x_i \pm h) = -\frac{h^2}{2}\eta_V''
  \mp \frac{h^3}{4}\eta_V''' + O(h^4)$, summing gives $\frac{1}{6} - \frac{1}{4} = -\frac{1}{12}$
  at $+h$ and $-\frac{1}{6} + \frac{1}{4} = +\frac{1}{12}$ at $-h$. The instability conclusion
  for C-BP whenever $\eta_V'''(x_i) \neq 0$ remains valid.
- **Formal counterexamples**: `Papers.arxiv_2311_09928.erratum_cbp_taylor_minus_arg` and
  `Papers.arxiv_2311_09928.erratum_cbp_taylor_cubic_signs` (`ErrataAndWitnesses.lean`).
- **Amended formalization**: `Papers.arxiv_2311_09928.cbp_taylor_plus_isBigO`,
  `Papers.arxiv_2311_09928.cbp_taylor_minus_isBigO`, and
  `Papers.arxiv_2311_09928.not_satisfiesCBPICh_of_iteratedDeriv_three_ne_zero`
  (`MultivariateAndCBP.lean`).

---

### 7. Lemma 8 (`lem:close`, `sections/appendix-bound-coefs.tex:166-176`) — Missing $|\kappa''(0)|^{1/2}$ scaling and evaluation point

- **Compiled statement**: The lemma states
  $$
  f_0'(x_1) = 2\frac{(s_b)_1}{\tau}\bigl((s_a)_1 + \tau^2 \eta''(0)\bigr)
  $$
  and omits the factor $|\kappa''(0)|^{1/2}$ from the displayed upper bound.
- **Note**: As shown in the paper's own proof (lines 182–184), the exact identity is
  $$
  f_0'(x_1) = 2\frac{(s_b)_1 |\kappa''(0)|^{1/2}}{\tau}\left((s_a)_1 +
    \frac{\tau^2}{|\kappa''(0)|}\eta''(x_1)\right),
  $$
  and the resulting upper bound carries the prefactor $|\kappa''(0)|^{1/2}$. Whenever
  $|\kappa''(0)| \neq 1$ (e.g., Gaussian kernel with $\sigma = 1/2$), the unscaled identity fails.
- **Formal counterexample**: `Papers.arxiv_2311_09928.erratum_lem_close_missing_scale`
  (`ErrataAndWitnesses.lean`).
- **Amended formalization**: `Papers.arxiv_2311_09928.deriv_dualCertificateFn_at_grid` and
  `Papers.arxiv_2311_09928.abs_deriv_dualCertificateFn_at_grid_le`
  (`AppendixCertificateBounds.lean`).

---

### 8. Section 5.1 Normalized kernel sign (`sections/trans-inv-kernels.tex:41`) — Sign of $\tilde{\kappa}_2(0)$

- **Compiled statement**: Line 41 defines $\tilde{\kappa}_j(x) = \kappa^{(j)}(x)|\kappa''(0)|^{-j/2}$
  and notes "$\tilde{\kappa}_2(0) = 1$."
- **Note**: Because $\kappa$ attains a local maximum at $0$ with $\kappa''(0) < 0$, evaluating at $0$
  gives $\tilde{\kappa}_2(0) = \kappa''(0) / |\kappa''(0)| = -1$ rather than $+1$.
- **Formal counterexample**: `Papers.arxiv_2311_09928.erratum_normKernel_two_zero`
  (`ErrataAndWitnesses.lean`).
- **Amended formalization**: `Papers.arxiv_2311_09928.normKernel_two_zero`
  (`TranslationInvariantCalculus.lean`).

---

### 9. Lemma 3 (`lem:property_G` (iii), `sections/trans-inv-kernels.tex:194-198`) — Closed interval endpoints for $G_i''(0) < 0$

- **Compiled statement**: Lemma `lem:property_G` (iii) concludes that for $G_i''(0)$ to be strictly
  negative, it is sufficient that $\tau^2 \in [\kappa''(0)^2 / \kappa''''(0), 1]$.
- **Note**: For a general unit vector $(s_{a,i}, s_{b,i})$, at the right endpoint $\tau^2 = 1$ with
  $s_{b,i} = 0$ and at the left endpoint $\tau^2 = \kappa''(0)^2 / \kappa''''(0)$ with $s_{a,i} = 0$,
  the exact formula gives $G_i''(0) = 0$, so strict negativity fails at both endpoints. On the closed
  interval $[\kappa''(0)^2 / \kappa''''(0), 1]$ one has $G_i''(0) \le 0$, while strict negativity
  $G_i''(0) < 0$ holds on the open interval $(\kappa''(0)^2 / \kappa''''(0), 1)$ (assuming
  $\kappa''(0)^2 < \kappa''''(0)$ and $s_{a,i}^2 + s_{b,i}^2 = 1$). In the Section 5.1 SR-Lasso
  specialization where $a_i \neq 0$, we automatically have $s_{a,i} \neq 0$, so
  $s_{a,i}^2(1 - \tau^2) > 0$ gives $G_i''(0) < 0$ at the left endpoint as well and strict
  negativity fails only at the right endpoint $\tau = 1$ with zero shift ($t_i = 0$).
- **Formal counterexample**: `Papers.arxiv_2311_09928.erratum_lem_property_G_endpoints`
  (`ErrataAndWitnesses.lean`).
- **Amended formalization**: `Papers.arxiv_2311_09928.iteratedDeriv_two_approxCertFn_zero_nonpos`
  and `Papers.arxiv_2311_09928.iteratedDeriv_two_approxCertFn_zero_neg`
  (`TranslationInvariantCalculus.lean`).

---

### 10. Sections 5.1–5.3 & Appendix A — Translation-invariant hypotheses, `γ` typo, and Appendix notation typos

- **Separation decay guard (`sections/trans-inv-kernels.tex:57`)**: `IsKernelDecayBound`
  (`Defs.lean`) requires both $|z_0 - z_i| \ge \Delta_{\min}/2$ and
  $\min_{i \neq j} |z_i - z_j| \ge \Delta_{\min}/2$ (preventing $z_0 = z_i$ from inserting
  $|\tilde\kappa_\ell(0)|$ into the tail sum).
- **Theorem 3 (`thm_G`, `sections/trans-inv-kernels.tex:78-98`) & Theorem 4 (`thm:Gaussian`, `sections/trans-inv-kernels.tex:269-276`)**:
  Line 89 prints a spurious extra factor $\gamma$ in
  $|K_0(x) - \frac{2 s_{b,i}}{\tau s_{a,i}} \gamma K_1(x)| \le 1 - \mu$ (where
  $\gamma = s_{b,i}/(\tau s_{a,i})$), which is omitted in `thm_G`
  (`|kernelK0 κ τ x - 2 * γ * kernelK1 κ τ x| ≤ 1 - μ` for `|γ| ≤ γ_max * (1 - τ ^ 2)`).
  For off-grid spikes ($t_i \neq 0$) with uniform constants $(c_t, c_{\lambda,\mathrm{lo}},
  c_{\lambda,\mathrm{hi}}, C)$, `thm_G` (`TranslationInvariantMain.lean`) and `thm_Gaussian`
  (`GaussianDeconvolution.lean`) make explicit the radius guard $r \le \Delta_{\min}/2$ and
  kernel/feature derivative bounds (for `thm_G`), the amplitude bounds $m_{\min} \le |a_i|$ and
  $\sum_{i \in I} |a_i| \le A_{\max}$, the grid-spacing upper bound
  $h\sqrt{|\kappa''(0)|} \le c_h$ ($h \le c_h \sigma$), and the two-sided $\lambda$-window
  `StableSupportRecoveryAt` (because a fixed nonzero off-grid Taylor remainder $w \neq 0$ precludes
  $\lambda \to 0^+$), while the on-grid corollaries `thm_G_on_grid` and `thm_Gaussian_on_grid`
  prove the literal Definition 1 `StableSupportRecovery`.
- **Appendix A (`sections/appendix-bound-coefs.tex:111, 151-154, 157, 279`)**: Minor notation
  typos in the TeX ($1 - 2\Delta$ and $2\Delta/(1 - 2\Delta)$ for $1 - 2\delta_{\min}$,
  $x = x_1, i = 1$ for $i = 0$, $\eta''(0)$ for $\eta''(x_1)$, and $C$ for $C_s$) are formalized
  with the consistent expressions in `AppendixCertificateBounds.lean`.

## Source & Attribution

- **Title**: *Super-resolved Lasso*
- **Author(s)**: Clarice Poon, Gabriel Peyré
- **Copyright**: Copyright © 2023 Clarice Poon, Gabriel Peyré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09928v1 (`arXiv:2311.09928v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
