# Clip21: Error Feedback for Gradient Clipping (`arXiv:2305.18929v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified in the compiled
source `Clip21-neurIPS.tex` of Sarit Khirirat, Eduard Gorbunov,
Samuel Horváth, Rustem Islamov, Fakhri Karray, and Peter Richtárik, *"Clip21: Error Feedback for
Gradient Clipping"* (`arXiv:2305.18929v1`). Each item below holds under the paper's standing
assumptions, is accompanied by a compile-verified counterexample in
`namespace Papers.arxiv_2305_18929`, and is paired with a repaired theorem proved under
standard Lean axioms.

---

### 1. Inner-Product Sign Reversal in Smoothness Display (Lemma D.2, Equation (19))

- **Source location**: Appendix D, Lemma D.2, Equation (19) (`Clip21-neurIPS.tex`, line 892).
- **Note**: For an $L$-smooth function $f : \mathbb{R}^d \to \mathbb{R}$, Equation (19) is
  printed as
  $$f(x) \le f(y) + \langle \nabla f(y), y - x \rangle + \frac{L}{2} \lVert x - y \rVert^2$$
  with $y - x$ in place of $x - y$ in the linear term. For $f(t) = t^2 / 2$ ($L = 1$) at $x = 2$,
  $y = 1$, the left-hand side equals $2$ whereas the printed right-hand side equals $0$. Later
  proofs use the standard sign $x - y$ implicitly.
- **Counterexample**: `Papers.arxiv_2305_18929.not_apply_le_add_inner_rev_add_div_norm_sq`
  (`Basic.lean`).
- **Formalized statement**: `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`.

---

### 2. Implicit $\gamma$-Dependent Stepsize Inequalities in Multi-Node `Clip21-GD`, `DP-Clip21-GD`, and `Press-Clip21-GD`

- **Source location**:
  - Section 5.2, Lemma 5.4, Equation (13) (`Clip21-neurIPS.tex`, lines 499–506); propagated to
    Proposition 5.5 and Theorem 5.6.
  - Appendix L, Theorem L.2 and Appendix M, Theorem M.1, stepsize display
    (`Clip21-neurIPS.tex`, lines 1796 and 1824).
  - Appendix Q, Theorem Q.1, stepsize display (`Clip21-neurIPS.tex`, lines 2267–2271).
- **Note**:
  - In multi-node `Clip21-GD`, the first stepsize condition in Equation (13) is written as
    $\gamma \le \phi_0 / (B - \tau)^2$, where
    $\phi_0 = (f(x_0) - f^{\inf}) + \frac{\gamma}{2(1 - (1 - \eta)(1 - \eta / 2))} D_0^2$ itself
    depends on $\gamma$. When $x_0$ already minimizes the average objective ($f(x_0) = f^{\inf}$)
    while heterogeneous client gradients exceed $\tau$ with $(B - \tau)^2 > c_\eta D_0^2$ (for
    instance $n = 2$, $\tau = 1$, $f_0(x) = (x - 2)^2 / 2$, $f_1(x) = (x + 2)^2 / 2$, $x_0 = 0$,
    where $B = 2 > \tau$ and $\phi_0(\gamma) = \frac{4}{5}\gamma < (B - \tau)^2 \gamma$), no
    $\gamma > 0$ satisfies the printed inequality.
  - In `DP-Clip21-GD`, the third branch of the stepsize display in Theorem L.2 and Theorem M.1
    reads $\gamma \le \phi_0 / (B - \tau / 2)^2$ with
    $\phi_0 = (f(x_0) - f_\star) + \frac{2\gamma}{\eta} \frac{1}{n} \sum_{i=1}^n \lVert \nabla f_i(x_0) - v_0^i \rVert^2$.
    When $f(x_0) = f_\star$ and only a subset of clients clip actively at $x_0$ (for instance
    $n = 10$, $\tau = 1$, $B = 2$), $\phi_0(\gamma) < (B - \tau / 2)^2 \gamma$ for every
    $\gamma > 0$, every admissible noise radius $\nu$, and every noise realization.
  - Similarly, in `Press-Clip21-GD` (Theorem Q.1, line 2268), the second stepsize branch reads
    $\gamma \le \phi_0 / (B - [1 - \sqrt{1 - \alpha}]\tau)^2$. When $F_0 = f(x_0) - f_{\inf} = 0$
    and only a subset of workers clip actively at $x_0$ (for instance $n = 10$, $\tau = 1$, $B = 2$,
    $\mathcal{C} = \mathrm{id}$, $\alpha = 1$), $\phi_0(\gamma) = \frac{4}{15}\gamma < \gamma = (B - [1 - \sqrt{1-\alpha}]\tau)^2\gamma$
    for every $\gamma > 0$.
- **Counterexamples**:
  - `Papers.arxiv_2305_18929.not_exists_pos_stepsize_multiNode_literal` (`MultiNodeLyapunov.lean`).
  - `Papers.arxiv_2305_18929.not_exists_pos_stepsize_dpClip21_literal` (`DPClipClaims.lean`).
  - `Papers.arxiv_2305_18929.not_exists_pos_stepsize_pressClip21_literal`
    (`CompressedClipCounterexamples.lean`).
- **Amended statements**:
  - Multi-node `Clip21-GD`: `Papers.arxiv_2305_18929.multiNodeClip21_descent` (guarded form
    $B \le \tau \lor \gamma (B - \tau)^2 \le \phi_0$),
    `Papers.arxiv_2305_18929.multiNodeClip21_descent_explicit` (closed-form $\gamma$-explicit
    condition), `Papers.arxiv_2305_18929.multiNodeClip21_convergence` (`MultiNode.lean`), and
    `Papers.arxiv_2305_18929.multiNodeClip21_complexity` (`MultiNodeComplexity.lean`).
  - `DP-Clip21-GD`: `Papers.arxiv_2305_18929.dpClip21_pathwise_descent`,
    `Papers.arxiv_2305_18929.dpClip21_pathwise_descent_explicit` (`DPClipLyapunov.lean`), and
    `Papers.arxiv_2305_18929.dpClip21_gaussian_step_descent`,
    `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_convergence`,
    `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin`,
    `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin_of_private` (`DPClipUtility.lean`).
  - `Press-Clip21-GD`: `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent`,
    `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent_of_F₀`,
    `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent_explicit`,
    `Papers.arxiv_2305_18929.pressClip21_convergence`,
    `Papers.arxiv_2305_18929.pressClip21_convergence_explicit` (`CompressedClip.lean`).

---

### 3. Omitted Shift-Error Term in Case (2) ($|\mathcal{I}_k| = 0$) of the `DP-Clip21-GD` Proof and Instantiation of $C$

- **Source location**: Appendix N.2, Case (2) (`Clip21-neurIPS.tex`, lines 2134–2147 and 2165);
  Theorem L.2 (`Clip21-neurIPS.tex`, lines 1791, 1804) and Theorem M.1 (`Clip21-neurIPS.tex`,
  lines 1821, 1830).
- **Note**:
  - When clipping is inactive for all clients at step $k$
    ($\lVert \nabla f_i(x_k) - v_{k-1}^i \rVert \le \tau$ for all $i$), line 2135 writes
    $\phi_{k+1} = f(x_{k+1}) - f_\star$, omitting the Lyapunov control-variate residual term
    $\frac{2\gamma}{\eta}\frac{1}{n}\sum_{i=1}^n \lVert \nabla f_i(x_{k+1}) - v_{k+1}^i \rVert^2$.
    Even when step $k + 1$ also remains clipping-free, $v_{k+1}^i = \nabla f_i(x_{k+1}) + z_k^i$
    leaves $\lVert \nabla f_i(x_{k+1}) - v_{k+1}^i \rVert^2 = \lVert z_k^i \rVert^2$, so
    $\phi_{k+1} = (f(x_{k+1}) - f_\star) + \frac{2\gamma}{\eta}\frac{1}{n}\sum_{i=1}^n \lVert z_k^i \rVert^2$
    can equal $2\gamma \nu^2 > \frac{\gamma}{2}\nu^2 = (1 - \gamma\mu)\phi_0 + \frac{\gamma}{2}\nu^2$,
    violating the stated Case (2) inactive-clipping descent inequality.
  - Theorems L.2 and M.1 leave the constant $C > 0$ in $\nu \le \tau / (2(\sqrt{2LC} + 2))$ and
    $\mathbb{E}[\phi_k] \le \dots + C\nu^2$ unspecified, while Appendix N.2 (line 2165)
    erroneously writes $C = 1 / (2\mu)$ from the flawed Case (2) display Eq. (83).
- **Counterexample**: `Papers.arxiv_2305_18929.dpClip21_case2_off_counterexample`
  (`DPClipLyapunov.lean`).
- **Formalized statement**: Carrying out the unified shift-residual contraction across both active
  and inactive clipping regimes (`Papers.arxiv_2305_18929.dpClip21_step_contraction_of_residual_le`
  and `Papers.arxiv_2305_18929.dpClip21_pathwise_descent` in `DPClipLyapunov.lean`) directly
  establishes the full $\frac{2\gamma}{\eta}(1 + \frac{2}{\eta})$ noise term stated in
  Theorem M.1, instantiating $C$ concretely to the unrolling constant
  $A_3 = \mathrm{dpClip21NoiseConst}(\eta, \mu) = \frac{2(1 + 2 / \eta)}{\eta\mu}$ across
  `DPClipDynamics.lean`, `DPClipLyapunov.lean`, and `DPClipUtility.lean`.

---

### 4. Contraction Parameter Formula and Active-Clipping Bound in `Press-Clip21-GD`

- **Source location**: Appendix Q, Theorem Q.1 (`Clip21-neurIPS.tex`, lines 2258–2281) and its
  proof in Appendix R (`Clip21-neurIPS.tex`, lines 2521–2543); Section 4 (`Clip21-neurIPS.tex`,
  line 972 for $\tau / 0 := +\infty$).
- **Note**: Theorem Q.1 defines
  $$B_1 = (1 - \alpha) + \Bigl(1 + \frac{1}{\theta_1}\Bigr)(1 + \theta_2)(1 - \alpha), \quad B_2 = (1 + \theta_1) + \Bigl(1 + \frac{1}{\theta_1}\Bigr)\Bigl(1 + \frac{1}{\theta_2}\Bigr)(1 - \alpha), \quad \beta = 1 - \max\bigl(B_1, B_2(1 - \eta)^2\bigr)$$
  with $\beta \in [0, \alpha]$ and $\theta_1, \theta_2 > 0$:
  1. For every $\alpha \le 1/2$ and $\theta_1, \theta_2 > 0$, $(1 + 1/\theta_1)(1 + \theta_2) > 1$
     implies $B_1 > 2(1 - \alpha) \ge 1$, so the formula always gives $\beta < 0$.
  2. Allowing the boundary value $\beta = 0$ makes the denominators $n\beta$, $\beta$, and
     $\sqrt{2\beta}\, L_{\max}$ in $\phi_k$, $\beta_1$, and $\beta_2$ vanish, leaving those
     quantities undefined by division by zero.
  3. In the active-clipping step (`Clip21-neurIPS.tex`, lines 2530–2534),
     $(1 + 1/\theta_1)(1 - \alpha)\lVert \mathrm{clip}_\tau(m) \rVert^2$ is bounded by
     $(1 + 1/\theta_1)(1 + 1/\theta_2)(1 - \alpha)\lVert m - \mathrm{clip}_\tau(m) \rVert^2$
     rather than retaining $\lVert \mathrm{clip}_\tau(m) \rVert = \eta_m \lVert m \rVert$. Taking the
     maximum rather than combining the clipping and compression errors underestimates
     $\lVert m - \mathcal{C}(\mathrm{clip}_\tau(m)) \rVert^2 / \lVert m \rVert^2$ when
     $\lVert m \rVert = \tau / \eta$, even in regimes where the printed formula gives $\beta > 0$.
- **Counterexamples**:
  - `Papers.arxiv_2305_18929.pressClip21_alpha_le_half_no_nonneg_beta`
  - `Papers.arxiv_2305_18929.pressClip21_beta_zero_counterexample`
  - `Papers.arxiv_2305_18929.pressClip21_active_contraction_counterexample`
  (`CompressedClipCounterexamples.lean`).
- **Amended statements**: Using the guarded clipping factor
  $\eta = \mathrm{pressClip21Eta}(\tau, B) := \mathbf{1}_{B \le \tau} + \frac{\tau}{B}\mathbf{1}_{B > \tau}$
  (evaluating to $1$ at $B = 0$ per $\tau / 0 := +\infty$) and applying the triangle inequality to
  $(m - \mathrm{clip}_\tau(m)) + (\mathrm{clip}_\tau(m) - \mathcal{C}(\mathrm{clip}_\tau(m)))$
  while retaining $\lVert \mathrm{clip}_\tau(m) \rVert = \eta_m \lVert m \rVert$ yields the sharp
  unconditional contraction parameter
  $$\beta = \mathrm{pressClip21Beta}(\alpha, \eta) := 1 - \bigl(1 - (1 - \sqrt{1 - \alpha})\,\eta\bigr)^2 \in (0, \alpha]$$
  for **all** $\alpha \in (0, 1]$ and $\eta \in (0, 1]$ (with no auxiliary parameter $\theta_1$ and
  no $\sqrt{1 - \alpha} < \eta$ domain restriction). Exactness is attained with equality by
  $\mathcal{C}(v) = (1 - \sqrt{1 - \alpha})v$ (`norm_sub_compress_clip_sq_eq_sharp`):
  - `Papers.arxiv_2305_18929.pressClip21Eta` (`CompressedClipLyapunov.lean`)
  - `Papers.arxiv_2305_18929.pressClip21Beta`,
    `Papers.arxiv_2305_18929.pressClip21Beta_pos`,
    `Papers.arxiv_2305_18929.pressClip21Beta_le_alpha`,
    `Papers.arxiv_2305_18929.norm_sub_compress_clip_sq_le`,
    `Papers.arxiv_2305_18929.norm_sub_compress_clip_sq_eq_sharp`,
    `Papers.arxiv_2305_18929.pressClip21_lyapunov_step` (`CompressedClipCounterexamples.lean`)
  - `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent`,
    `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent_of_F₀`,
    `Papers.arxiv_2305_18929.pressClip21_lyapunov_descent_explicit`,
    `Papers.arxiv_2305_18929.pressClip21_convergence`,
    `Papers.arxiv_2305_18929.pressClip21_convergence_explicit` (`CompressedClip.lean`).

---

### 5. Mechanism Support and Variance Range in `DP-Clip21-GD` Differential Privacy

- **Source location**: Appendix L, Theorem L.1 (minimum variance threshold $\sigma_{\min}^2(K)$,
  `Clip21-neurIPS.tex`, lines 1768–1783) and Theorem L.2 (`Clip21-neurIPS.tex`, lines 1787–1805),
  plus Appendix O (`Clip21-neurIPS.tex`, lines 2178–2216, the $(\varepsilon, \delta)$-DP
  guarantee).
- **Note**:
  1. **Additive clipped noise vs. bounded Gaussian mechanism**: Algorithm 3 (`DP-Clip21-GD`)
     updates each client message by adding bounded noise $\mathrm{clip}_\nu(\zeta_k^i)$ to
     $\mathrm{clip}_\tau(\nabla f_i(x_k) - v_{k-1}^i)$. Because the resulting support
     $\mathrm{clip}_\tau(u) + B(0, \nu)$ shifts with the private gradient $u$, adjacent datasets
     with $\tau = 6\nu$ can induce iterate distributions with disjoint supports (failing
     $(\varepsilon, \delta)$-DP for every $\delta < 1$). By contrast, the proof in Appendix O cites
     Theorem 3.4 of Chen, Choo, Kairouz, and Suresh (2022) for the **bounded Gaussian mechanism**,
     which projects onto the fixed inscribed hypercube $[a, b] = [-\tau / \sqrt{d}, \tau / \sqrt{d}]^d$
     and samples from the truncated Gaussian density proportional to $\exp(-\lVert x - y \rVert^2 / s^2)$
     on $[a, b]$.
  2. **Conflicting variance cap $\tau \ge 6\nu \ge 6\sigma$ and composition regime**: Theorem L.1
     simultaneously assumes the utility cap $\tau \ge 6\nu \ge 6\sigma$ and the privacy lower bound
     $\min(\nu^2, \sigma^2) \ge \sigma_{\min}^2(K)$ without imposing the advanced-composition range
     $\delta \le \exp(-\varepsilon / 8)$. Whenever $0 < \varepsilon < 1$, $0 \le \alpha < 1$,
     $K \ge 1$, and $0 < \delta \le \exp(-\varepsilon / 8)$, one has
     $\sigma_{\min}^2(K) > 6\tau^2 > (\tau / 4)^2 > (\tau / 6)^2$
     (`dpClip21SigmaMinSq_gt_six_mul_sq`, `dpClip21SigmaMinSq_gt_tau_div_six_sq`). Consequently,
     in Theorem L.1, $\tau \ge 6\nu \ge 6\sigma$ forces $s = \sqrt{\min(\nu^2, \sigma^2)} \le \tau / 6$
     and pushes $\delta$ into the regime $\delta > \exp(-\varepsilon / 8)$ where advanced composition
     does not apply and even the bounded Gaussian mechanism on $[-\tau / \sqrt{d}, \tau / \sqrt{d}]^d$
     fails $(\varepsilon, \delta)$-DP under 100% of the published hypotheses of Theorem L.1.
     Similarly, in Theorem L.2, the utility noise-radius cap
     $\nu \le \tau / (2(\sqrt{2LC} + 2)) \le \tau / 4$ guarantees
     $\min(\nu^2, \sigma^2) < \sigma_{\min}^2(K)$ (`dpClip21_utility_sigmaMin_eq_contradiction`)
     rather than equality when $\delta \le \exp(-\varepsilon / 8)$.
- **Counterexamples** (each satisfying every published hypothesis of Theorem L.1, plus
  incompatibility of equality in Theorem L.2):
  - `Papers.arxiv_2305_18929.not_isDifferentiallyPrivate_dpClip21_literal_additive`
  - `Papers.arxiv_2305_18929.not_isDifferentiallyPrivate_dpClip21BoxFinalIter_small_sigma_cap`
  - `Papers.arxiv_2305_18929.not_isDifferentiallyPrivate_dpClip21BoxTranscript_small_sigma_cap`
  (`DPClipPrivacy.lean`)
  - `Papers.arxiv_2305_18929.dpClip21_utility_sigmaMin_eq_contradiction` (`DPClipUtility.lean`)
- **Amended statements**: Because the paper's privacy proof (Appendix O) uses the bounded Gaussian
  mechanism while its utility proof (Appendices M–P) analyzes literal Algorithm 3, the repaired
  privacy and utility results in the formalization apply to two distinct mechanisms:
  - **Privacy (Theorem L.1, `DPClipPrivacy.lean`)** is proved for the **bounded Gaussian hypercube
    mechanism** `dpClip21BoxMeasure` on $[-\tau / \sqrt{d}, \tau / \sqrt{d}]^d$
    (`DPClipBoxMechanism.lean`) and its $K$-round adaptive transcript and final-iterate laws
    `dpClip21BoxTranscriptMeasure` and `dpClip21BoxFinalIterMeasure` (`DPClipComposition.lean`).
    Imposing $\delta \le \exp(-\varepsilon / 8)$ without the conflicting $\tau \ge 6\sigma$ cap
    yields $(\varepsilon, \delta)$-differential privacy under $s^2 \ge \sigma_{\min}^2(K)$:
    - `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxMeasure` (`DPClipBoxMechanism.lean`)
    - `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin`
    - `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin`
    - `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxTranscript_of_P1`
    - `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxFinalIter_of_P1`
    - `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin_unconditional`
    - `Papers.arxiv_2305_18929.isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin_unconditional`
    (`DPClipPrivacy.lean`).
  - **Utility (Theorem L.2, `DPClipUtility.lean`)** is proved for **literal Algorithm 3**
    (`dpClip21GaussianTrajMeasure`, with Euclidean ball clipping $\mathrm{clip}_\tau$ and
    clipped additive Gaussian noise $\mathrm{clip}_\nu$), not for `dpClip21BoxMeasure`. Replacing
    the impossible equality $\min(\nu^2, \sigma^2) = \sigma_{\min}^2(K)$ with
    $\min(\nu^2, \sigma^2) \le \sigma_{\min}^2(K)$ (which holds unconditionally when
    $\delta \le \exp(-\varepsilon / 8)$) yields the repaired utility bounds:
    - `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin`
    - `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin_explicit`
    - `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin_of_private`
    - `Papers.arxiv_2305_18929.dpClip21_gaussian_utility_sigmaMin_explicit_of_private`
    (`DPClipUtility.lean`).

---

### 6. Averaging Factor in Distributed `Clip-GD` Divergence Example (Section 1.4, Example 1.1)

- **Source location**: Section 1.4, Example 1.1 (`Clip21-neurIPS.tex`, lines 221–223).
- **Note**: For $n = 2$ clients $f_1(x) = \frac{\beta}{2} x^2$ and $f_2(x) = -\frac{\alpha}{2} x^2$,
  the printed text writes $f(x) = \frac{\beta - \alpha}{2} x^2$ and
  $\nabla f(x) = (\beta - \alpha) x$, omitting the averaging factor of $1 / 2$ from
  $f = \frac{1}{2}(f_1 + f_2)$. The exact average is $f(x) = \frac{\beta - \alpha}{4} x^2$ with
  $\nabla f(x) = \frac{\beta - \alpha}{2} x$ (so $f$ is $\frac{\beta - \alpha}{2}$-smooth, and
  hence $(\beta - \alpha)$-smooth).
- **Formalized statement**: `Papers.arxiv_2305_18929.clipGD_divergence_example` (`Basic.lean`)
  proves the exact values $f(x_0) = \frac{\beta - \alpha}{4} x_0^2$ and
  $\lVert \nabla f(x_0) \rVert = \frac{\beta - \alpha}{2} x_0$ while establishing that `Clip-GD`
  remains stationary at $x_0$ for all stepsizes $\gamma$ and all iterations $k$.

## Source & Attribution

- **Title**: *Clip21: Error Feedback for Gradient Clipping*
- **Author(s)**: Sarit Khirirat, Eduard Gorbunov, Samuel Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik
- **Copyright**: Copyright © 2023 Sarit Khirirat, Eduard Gorbunov, Samuel Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.18929 (`arXiv:2305.18929v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, algorithms, lemmas, propositions, theorems,
and proofs of `arXiv:2305.18929v1` (*Clip21: Error Feedback for Gradient Clipping*) inside
`namespace Papers.arxiv_2305_18929`, organized across 16 concrete leaf modules under
`Papers/arxiv_2305_18929/`.

- **Axiomatic foundation**: Verified under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`). Zero external `megatheorem` axioms and zero conditional conjecture or preprint
  hypotheses are used; in particular, both the bounded Gaussian mechanism on the inscribed
  hypercube `[-τ / √d, τ / √d]^d` (Chen, Choo, Kairouz, and Suresh, 2022, Theorem 3.4) and
  `K`-round adaptive concentrated differential privacy composition are proved from first principles
  under standard Lean axioms.
- **Statement & proof repairs**: Several compiled formulas and theorem hypotheses in
  `arXiv:2305.18929v1` require mathematical repair under the paper's standing assumptions (including
  implicit `γ`-dependent stepsize branches in multi-node `Clip21-GD`, `DP-Clip21-GD`, and
  `Press-Clip21-GD`, contraction parameter ranges and active-clipping bounds in `Press-Clip21-GD`,
  and additive clipped noise versus bounded Gaussian perturbation and variance caps in
  `DP-Clip21-GD` differential privacy). Every discrepancy is accompanied by a compile-verified
  counterexample on canonical carriers together with an amended theorem; see
  `## Formalization Notes`.
- **Empirical boundary**: Numerical experiments, hyperparameter sweeps, and empirical figures in
  Section 6 and Appendix B are experimental evaluations outside formal theorem scope.

## Canonical Shared Carriers

All optimization, probability, and differential-privacy statements are formulated on shared upstream
types:

- **Euclidean ball clipping**: `TauCeti.projClosedBall 0 τ` (`Papers.arxiv_2305_18929.clip` in
  `Basic.lean`).
- **Coordinate-free gradient Lipschitz smoothness**: `TauCeti.HasLipschitzGrad`
  (`PaperLib.Optimization.FirstOrder.Smoothness`).
- **Polyak–Łojasiewicz inequality**: `TauCeti.IsPolyakLojasiewicz`
  (`PaperLib.Optimization.FirstOrder.ProximalGradient`).
- **Uniform random iterate sampling**: `PMF` (`Papers.arxiv_2305_18929.uniformFinPMF` in
  `Basic.lean`).
- **Gaussian vector and trajectory laws**: `ProbabilityTheory.gaussianReal`,
  `MeasureTheory.Measure.pi`, `MeasureTheory.Measure.infinitePi`, and
  `TauCeti.Probability.integral_sq_gaussianReal`.
- **Approximate differential privacy**: `InformationTheory.AdjacentDatasets`,
  `InformationTheory.IsApproxIndistinguishable`, and `InformationTheory.IsDifferentiallyPrivate`
  (`PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability` and
  `PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2305_18929/Basic.lean` | Euclidean clipping operator `clip`, `clipFactor`, Lemma 4.1, distributed `Clip-GD` divergence example (Section 1.4, Example 1.1), `Clip21-Avg` (Algorithm 1, Lemma 4.2, Theorem 4.3), and Appendix D descent and stepsize inequalities (Lemma D.1, Lemma D.2 Equation (19) counterexample, Lemma D.3, Lemma D.4, Lemma D.5). |
| `Papers/arxiv_2305_18929/SingleNodeLyapunov.lean` | Single-node `Clip21-GD` state recursion, Lyapunov potential `singleNodeLyapunov`, theoretical stepsize bounds, and Appendix F.1 auxiliary claims (Claims F.1–F.4). |
| `Papers/arxiv_2305_18929/SingleNode.lean` | Single-node Lyapunov descent (Lemma 5.1), finite-time clipping deactivation (Proposition 5.2), `O(1 / K)` convergence and complexity bound (Theorem 5.3, Section 5.1 and Appendices F–H), and 2D non-vacuity witness. |
| `Papers/arxiv_2305_18929/MultiNodeLyapunov.lean` | Multi-node `Clip21-GD` state recursion, Lyapunov potential `multiNodeLyapunov`, Appendix I.1 auxiliary claims (Claims I.1–I.4), and counterexample `not_exists_pos_stepsize_multiNode_literal`. |
| `Papers/arxiv_2305_18929/MultiNode.lean` | Repaired multi-node Lyapunov descent (Lemma 5.4), per-client finite-time clipping deactivation (Proposition 5.5), and `O(1 / K)` stationarity convergence (Theorem 5.6, first bound, Section 5.2 and Appendices I–K). |
| `Papers/arxiv_2305_18929/MultiNodeComplexity.lean` | Explicit closed-form `O(1 / K)` multi-node complexity bound under the full repaired three-branch stepsize (Theorem 5.6, second bound, Section 5.2 and Appendix K) and heterogeneous 2-client 2D non-vacuity witness. |
| `Papers/arxiv_2305_18929/CompressedClipLyapunov.lean` | Contractive compression predicate `IsContractiveCompressor`, guarded clipping factor `pressClip21Eta`, `Press-Clip21-GD` state and Lyapunov potential (Appendix Q), and Appendix R.1 residual, velocity, and stepsize claims (Claims R.1–R.4). |
| `Papers/arxiv_2305_18929/CompressedClipCounterexamples.lean` | Counterexamples to the published `Press-Clip21-GD` contraction parameter range, active-clipping bound, and implicit stepsize bound (Appendices Q–R), sharp unconditional contraction factor `pressClip21Beta`, positivity and exactness (`pressClip21Beta_pos`, `norm_sub_compress_clip_sq_le`, `norm_sub_compress_clip_sq_eq_sharp`), and single-step Lyapunov decrease. |
| `Papers/arxiv_2305_18929/CompressedClip.lean` | Repaired multi-step Lyapunov descent (`pressClip21_lyapunov_descent`, `pressClip21_lyapunov_descent_of_F₀`, `pressClip21_lyapunov_descent_explicit`), `O(1 / K)` expected squared-gradient convergence (`pressClip21_convergence`, `pressClip21_convergence_explicit`, Theorem Q.1, Appendices Q–R), and 2-worker 2D / stationary / small-`η` non-vacuity witnesses for `Press-Clip21-GD`. |
| `Papers/arxiv_2305_18929/DPClipDynamics.lean` | `DP-Clip21-GD` iterate and control-variate recursion (Algorithm 3, Section 5.3 and Appendix L), noiseless reductions, Lyapunov sequence `dpClip21Lyapunov`, noise constant `dpClip21NoiseConst`, and minimum variance threshold `dpClip21SigmaMinSq`. |
| `Papers/arxiv_2305_18929/DPClipClaims.lean` | Appendix N.1 residual, velocity, and radical-stepsize claims (Claims N.1–N.4) and implicit-stepsize counterexample `not_exists_pos_stepsize_dpClip21_literal`. |
| `Papers/arxiv_2305_18929/DPClipLyapunov.lean` | One-step worker shift-residual contraction, inactive-clipping invariance, pathwise `DP-Clip21-GD` Lyapunov contraction (`dpClip21_pathwise_descent`, `dpClip21_pathwise_descent_explicit`), and Case (2) intermediate counterexample `dpClip21_case2_off_counterexample` (Appendix N.2). |
| `Papers/arxiv_2305_18929/DPClipUtility.lean` | Euclidean Gaussian vector and infinite-horizon trajectory measures (`dpClip21GaussianTrajMeasure`), clipped second-moment bounds, measurability/integrability of `dpClip21Lyapunov`, expected one-step descent (Theorem M.1, Appendix M), horizon utility bounds (Theorem L.2, Appendices L and P), and 2-worker 2D non-vacuity witness. |
| `Papers/arxiv_2305_18929/DPClipBoxMechanism.lean` | Inscribed hypercube `[-τ / √d, τ / √d]^d`, coordinate box projection, normalization constants, global optimality of corner shift `c⋆ = -a`, upper bound `log ΔC(s, c⋆) ≤ min(d log 2, 3 τ^2 / s^2)`, and pure `ε'`-DP of `dpClip21BoxMeasure` (Appendices L and O). |
| `Papers/arxiv_2305_18929/DPClipComposition.lean` | Deterministic transcript-to-state recovery, adaptive `K`-round transcript and final-iterate laws, hyperbolic-cosine moment bound `cosh_add_div_cosh_le_exp`, `K`-round Rényi moment induction, and `(ε, δ)`-DP under adaptive composition (Appendices L and O). |
| `Papers/arxiv_2305_18929/DPClipPrivacy.lean` | Scale antitonicity of `ΔC(s, c⋆)`, counterexamples under 100% of the published hypotheses of Theorem L.1, sharp repaired `(ε, δ)`-DP theorems for `dpClip21BoxTranscriptMeasure` and `dpClip21BoxFinalIterMeasure`, and 2-worker 2D non-vacuity witness (Appendices L and O). |

## Headline Result Correspondence

- **Distributed `Clip-GD` non-convergence** (Section 1.4, Example 1.1): `clipGD_divergence_example`.
- **`Clip21-Avg` exact vector-average estimation** (Section 4, Lemma 4.1, Lemma 4.2, Theorem 4.3):
  `clip_smul_eq_smul_clip`, `norm_clip_sub_eq_zero`, `norm_clip_sub_eq_sub`,
  `norm_clip21AvgWorker_sub_le`, `norm_clip21Avg_sub_le`, `clip21Avg_eq_of_forall_ceil_le`.
- **Single-node `Clip21-GD`** (Section 5.1, Lemma 5.1, Proposition 5.2, Theorem 5.3):
  `singleNodeLyapunov_descent`, `norm_grad_sub_singleNodePrevVel_le_of_lt`,
  `singleNode_expectation_grad_sq_le`, `singleNode_complexity_bound`.
- **Multi-node `Clip21-GD`** (Section 5.2, Lemma 5.4, Proposition 5.5, Theorem 5.6):
  `multiNodeClip21_descent`, `multiNodeClip21_descent_explicit`,
  `multiNodeClip21_finite_time_no_clipping`, `multiNodeClip21_convergence`,
  `multiNodeClip21_complexity`.
- **Compressed `Press-Clip21-GD`** (Appendix Q, Theorem Q.1):
  `pressClip21Beta_pos`, `norm_sub_compress_clip_sq_le`, `norm_sub_compress_clip_sq_eq_sharp`,
  `pressClip21_lyapunov_descent`, `pressClip21_lyapunov_descent_of_F₀`,
  `pressClip21_lyapunov_descent_explicit`, `pressClip21_convergence`,
  `pressClip21_convergence_explicit`.
- **Differentially private `DP-Clip21-GD` utility** (Appendices L–M, Theorem L.2, Theorem M.1):
  `dpClip21_gaussian_step_descent`, `dpClip21_gaussian_utility_convergence`,
  `dpClip21_gaussian_utility_sigmaMin`, `dpClip21_gaussian_utility_sigmaMin_of_private`.
- **Differentially private `DP-Clip21-GD` privacy** (Appendix L, Theorem L.1):
  `isDifferentiallyPrivate_dpClip21BoxMeasure`,
  `isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin`,
  `isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin`,
  `isDifferentiallyPrivate_dpClip21BoxTranscript_of_P1`,
  `isDifferentiallyPrivate_dpClip21BoxFinalIter_of_P1`,
  `isDifferentiallyPrivate_dpClip21BoxTranscript_sigmaMin_unconditional`,
  `isDifferentiallyPrivate_dpClip21BoxFinalIter_sigmaMin_unconditional`.
