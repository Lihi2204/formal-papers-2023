# Estimates of Partial Derivatives for Harmonic Functions on the Unit Disc

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Adel Khalfallah and Miodrag Mateljević**, *Estimates of partial derivatives for harmonic functions on the unit disc* (`arXiv:2302.09623v1`, math.CV, 2023).

## Source & Attribution

- **Title**: *Estimates of partial derivatives for harmonic functions on the unit disc*
- **Author(s)**: Adel Khalfallah, Miodrag Mateljević
- **Copyright**: Copyright © 2023 Adel Khalfallah, Miodrag Mateljević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.09623 (`arXiv:2302.09623v1`); arXiv math.CV (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence (`arXiv:2302.09623v1`)

| Source Reference (`main.tex`) | Mathematical Statement | Lean Declaration(s) (`namespace Papers.arxiv_2302_09623`) | Module |
| :--- | :--- | :--- | :--- |
| §1.1 (`main.tex:335-393`) | Harmonic Hardy $h^p(\mathbb{D})$, analytic Hardy $H^p(\mathbb{D})$, Bergman $\mathcal{B}^p(\mathbb{D})$, and $H^p(\mathbb{D}) \subseteq \mathcal{B}^p(\mathbb{D})$ ($1 \le p \le \infty$) | `MemHarmonicHardy`, `MemAnalyticHardy`, `MemBergman`, `MemAnalyticHardy.memBergman`, `memBergman_top_iff_memAnalyticHardy_top` | `Defs.lean` |
| §1.1 (`main.tex:379-381`) | Fatou radial limit theorem, Poisson $L^p(\mathbb{T}) \to h^p(\mathbb{D})$ norm isometry ($1 \le p \le \infty$), and Poisson characterization of $h^p(\mathbb{D})$ ($1 < p \le \infty$) and $H^p(\mathbb{D})$ ($1 \le p \le \infty$) | `ae_tendsto_complexPoissonIntegral_radial`, `hardyENorm_complexPoissonIntegral`, `hardyNorm_complexPoissonIntegral`, `memHarmonicHardy_complexPoissonIntegral`, `memHarmonicHardy_iff_exists_complexPoissonIntegral`, `exists_complexPoissonIntegral_of_memAnalyticHardy` | `PoissonFatou.lean`, `HardyBoundaryRep.lean` |
| §1.2, eqs. `(1.1)`–`(1.4)` (`main.tex:396-434`) | Harmonic conjugate $\tilde{f}$, Riesz projection $P_+$, conjugate Poisson integral $\tilde{P}[\phi]$, identity $P[\phi] + i\tilde{P}[\phi] = -P[\phi](0) + 2 P_+[\phi]$, and Hilbert transform $H(\phi)$ | `harmonicConjugate`, `rieszProjection`, `add_I_mul_harmonicConjugate`, `conjPoissonIntegral`, `boundaryRieszProj`, `rieszProjection_complexPoissonIntegral`, `complexPoissonIntegral_add_I_mul_conjPoissonIntegral`, `cong2_printed_sign_counterexample`, `circleHilbertTransform` | `Defs.lean` |
| §1.2 (`main.tex:427-433`) | Privalov radial limit $\lim_{r \to 1^-} \tilde{P}[\phi](r e^{i\theta}) = H(\phi)(e^{i\theta})$ a.e. and principal-value convergence | `ae_tendsto_conjPoissonIntegral_radial`, `ae_tendsto_circleHilbertTransformTrunc`, `aestronglyMeasurable_circleHilbertTransform` | `ConjugateBoundary.lean` |
| Theorem A (`main.tex:439-442`) | Mashreghi's theorem: $\phi, H(\phi) \in L^1(\mathbb{T}) \implies P[H(\phi)] = \tilde{P}[\phi]$ on $\mathbb{D}$ | `mashreghi_theoremA` | `ConjugateBoundary.lean` |
| Theorem 1.1 (`main.tex:449-461, 471`) | M. Riesz's theorem ($1 < p < \infty$): $P_+ : L^p(\mathbb{T}) \to H^p(\mathbb{D})$, $\|u + i\tilde{u}\|_p \le B_p \|u\|_p$ on $h^p(\mathbb{D})$, and $H : L^p(\mathbb{T}) \to L^p(\mathbb{T})$ | `rieszProjection_theorem`, `riesz_harmonicConjugate_bound`, `circleHilbertTransform_lp_bounded` | `RieszProjection.lean`, `HardyBoundaryRep.lean` |
| §1.2 (`main.tex:466-470`) | Endpoint counterexamples $f_1(z) = \frac{1+z}{1-z}$ ($p = 1$) and $f_2(z) = i\log(1-z)$ ($p = \infty$) | `riesz_counterexample_one`, `riesz_counterexample_top` | `RieszProjection.lean` |
| Theorem B (`main.tex:486-496`) | (1) $\dot{F} \in L^p(\mathbb{T}) \implies f_z, \overline{f_{\bar{z}}} \in \mathcal{B}^p(\mathbb{D})$ for $1 \le p < \infty$; (2) failure at $p = \infty$ | `zhu_cpw_theoremB_part1`, `zhu_cpw_theoremB_part2` | `ExampleAndBergman.lean` |
| Theorem C (`main.tex:500-504`) | For $1 \le p \le \infty$, $(K, K')$-elliptic $f = P[F]$ with absolutely continuous $F$ and $\dot{F} \in L^p(\mathbb{T}) \implies f_z, \overline{f_{\bar{z}}} \in H^p(\mathbb{D})$ | `zhu_cpw_theoremC` | `IntegralRepAndMain.lean` |
| Theorem 2.1 (`main.tex:512-526`) | (1) $1 < p < \infty$: $\dot{F} \in L^p \implies f_z, \overline{f_{\bar{z}}} \in H^p$ with norm bounds; (2) $p = 1, \infty$: $f_z, \overline{f_{\bar{z}}} \in H^p \iff H(\dot{F}) \in L^p$, with $2 i z f_z = P[\dot{F} + i H(\dot{F})]$ | `main1_part1`, `main1_part2_general`, `main1_part2` | `IntegralRepAndMain.lean` |
| §2 (`main.tex:528-540`) | Polar derivatives $f_\theta$, $f_r$, $r f_r$, identity $2 i z f_z = f_\theta + i r f_r$, and harmonic conjugacy of $r f_r$ to $f_\theta$ | `polarThetaDeriv`, `polarRadialDeriv`, `scaledPolarRadialDeriv`, `two_mul_I_mul_planarWirtingerDeriv_eq`, `harmonicOnNhd_polarThetaDeriv_and_conjugate` | `Defs.lean` |
| Lemma 2.1 (`main.tex:543-552`) | For $1 \le p \le \infty$, $\dot{F} \in L^p(\mathbb{T}) \implies f_\theta = P[\dot{F}]$ on $\mathbb{D}$, $f_\theta \in h^p(\mathbb{D})$, and $\|f_\theta\|_p = \|\dot{F}\|_{L^p}$ | `zhu_lemma_polarThetaDeriv` | `IntegralRepAndMain.lean` |
| Corollary 2.2 (`main.tex:557-565`) | Polar radial derivative $r f_r$: (1) $r f_r \in h^p(\mathbb{D})$ for $1 < p < \infty$; (2) $r f_r \in h^p(\mathbb{D}) \iff H(\dot{F}) \in L^p(\mathbb{T})$ for $p = 1, \infty$ | `main2_polarRadialDeriv` | `IntegralRepAndMain.lean` |
| Proposition 3.1 (`main.tex:574-587`) | Boundary Cauchy-type integral formulas for $f_z, f_{\bar{z}}$ and Riesz projection identities $i z f_z = P_+[\dot{F}]$, $i z \overline{f_{\bar{z}}} = P_+[\overline{\dot{F}}]$ | `prop_integral_rep_partials`, `prop_integ_f_zbar_printed_sign_counterexample` | `IntegralRepAndMain.lean` |
| Example 3.2 (`main.tex:636-652`) | Explicit $F(e^{i\theta}) = |\theta|$ on $[-\pi, \pi]$ with $\dot{F} \in L^\infty(\mathbb{T})$, $f_z, f_{\bar{z}} \notin H^\infty \cup \mathcal{B}^\infty$, and $H(\dot{F})(e^{i\theta}) = \frac{2}{\pi}\ln|\tan(\theta/2)|$ a.e. | `example32Boundary`, `example3_2_partials_and_hilbert`, `example3_2_printed_log_factor_counterexample` | `ExampleAndBergman.lean` |
| KMM inequality (`main.tex:694-696`) | $\int_{\mathbb{T}} \|1 - z\bar{w}\|^{-(a+1)}\,d\mu(w) \le \frac{\Gamma(a)}{\Gamma((a+1)/2)^2 (1 - \|z\|^2)^a}$ for $a > 0$ | `kmm_integral_bound` | `PointwiseAndHolder.lean` |
| Proposition 3.3 (`main.tex:675-699`) | Pointwise bounds on $\max(\|f_z(z)\|, \|f_{\bar{z}}(z)\|)$ and $\|Df(z)\|$ with $C_p = (\Gamma(q-1)/\Gamma(q/2)^2)^{1/q}$ | `prop_pointwise_partials_bound` | `PointwiseAndHolder.lean` |
| Proposition 3.4 (`main.tex:702-704`) | For $1 < p < \infty$ with conjugate $q$, $\dot{F} \in L^p(\mathbb{T}) \implies f = P[F]$ is $\frac{1}{q}$-Hölder continuous on $\mathbb{D}$ | `prop_poisson_holder` | `PointwiseAndHolder.lean` |
| Proposition 3.5 (`main.tex:707-711`) | Gehring–Martio radial-growth criterion for $\alpha$-Hölder continuity on $\mathbb{D}$ ($0 < \alpha \le 1$) | `gehring_martio_holder` | `PointwiseAndHolder.lean` |

## Minor Typographical Repairs

Four minor typographical slips in intermediate formulas of `arXiv:2302.09623v1` (`main.tex:424`, `main.tex:433`, `main.tex:582`, and `main.tex:646, 648`), none of which affect any main theorem statement in Section 2 or Section 3, are documented with explicit counterexamples or diagnostic theorems and exact repairs in [Formalization Notes](#formalization-notes).

## Formalization Notes

This document records minor typographical discrepancies observed during the Lean 4 formalization of **Adel Khalfallah and Miodrag Mateljević**, *Estimates of partial derivatives for harmonic functions on the unit disc*, `arXiv:2302.09623v1` (https://arxiv.org/abs/2302.09623, licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode; adapted without warranties or endorsement by the original authors).

All main theorems, lemmas, propositions, and corollaries of the paper hold with their intended mathematical conclusions; each typographical slip below is accompanied in `namespace Papers.arxiv_2302_09623` by both a concrete counterexample or diagnostic theorem for the literal printed formula and the exact repaired identity used in subsequent proofs.

---

### 1. Constant-Term Sign in Equation `(1.4)` (`main.tex:424`, `arXiv:2302.09623v1`)

- **Printed formula (`main.tex:424`)**:
  $$P[\phi] + i \tilde{P}[\phi] = P[\phi](0) + 2 P_+[\phi].$$
- **Discrepancy**: Because the kernel identity is $\frac{1 + z \bar{\zeta}}{1 - z \bar{\zeta}} = -1 + \frac{2}{1 - z \bar{\zeta}}$, integrating against $\phi(\zeta)\,d\mu(\zeta)$ gives a minus sign on $P[\phi](0)$, matching eq. `(1.2)` (`\label{harconj2}`, `main.tex:409`). Evaluating at $\phi \equiv 1$ and $z = 0$ gives $P[1](0) + i\tilde{P}[1](0) = 1$, whereas $P[1](0) + 2 P_+[1](0) = 3 \neq 1$. Notice that in the proof of Theorem 2.1 (`main.tex:615-618`) the authors apply this identity to $\dot{F}$, for which $P[\dot{F}](0) = \int_{\mathbb{T}} \dot{F}\,d\mu = 0$, so Theorem 2.1 is unaffected.
- **Counterexample theorem**: `Papers.arxiv_2302_09623.cong2_printed_sign_counterexample` (`Defs.lean`).
- **Repaired theorem**: `Papers.arxiv_2302_09623.complexPoissonIntegral_add_I_mul_conjPoissonIntegral` (`Defs.lean`), establishing
  $$P[\phi](z) + i \tilde{P}[\phi](z) = -P[\phi](0) + 2 P_+[\phi](z) \qquad (z \in \mathbb{D}).$$

---

### 2. Integration Variable in the Principal-Value Numerator (`main.tex:433`, `arXiv:2302.09623v1`)

- **Printed formula (`main.tex:433`)**:
  $$H(\phi)(e^{i\theta}) = \tilde{\phi}(e^{i\theta}) := \frac{1}{2\pi}\,\mathrm{p.v.} \int_{-\pi}^{\pi} \frac{\phi(e^{i\theta})}{\tan\!\left(\frac{\theta - t}{2}\right)}\,dt.$$
- **Discrepancy**: The numerator prints $\phi(e^{i\theta})$ at the fixed evaluation angle $\theta$ instead of the integration variable $\phi(e^{it})$. Holding the numerator constant with respect to $t$ (setting $u = \theta - t$) produces a symmetric principal-value integrand $c / \tan(u/2)$, whose integral over $\varepsilon < |u| \le \pi$ vanishes identically for every $\varepsilon > 0$ by oddness of $\cot(u/2)$. Replacing $\phi(e^{i\theta})$ with $\phi(e^{it})$ gives the intended circular Hilbert transform
  $$H(\phi)(e^{i\theta}) = \frac{1}{2\pi}\,\mathrm{p.v.} \int_{-\pi}^{\pi} \frac{\phi(e^{it})}{\tan\!\left(\frac{\theta - t}{2}\right)}\,dt = \lim_{\varepsilon \to 0^+} \frac{1}{2\pi} \int_{\varepsilon \le |u| \le \pi} \frac{\phi(e^{i(\theta - u)})}{\tan(u/2)}\,du$$
  (equivalently $\lim_{\varepsilon \to 0^+} \frac{1}{2\pi} \int_{\varepsilon \le |t - \theta| \le \pi} \frac{\phi(e^{i\theta}) - \phi(e^{it})}{\tan((t - \theta)/2)}\,dt$ by oddness of $\cot(u/2)$).
- **Diagnostic theorem**: `Papers.arxiv_2302_09623.hilbertTransform_printed_const_numerator_zero` (`Defs.lean`).
- **Repaired definition and radial limit**: `Papers.arxiv_2302_09623.circleHilbertTransform` (`Defs.lean`) and `Papers.arxiv_2302_09623.ae_tendsto_conjPoissonIntegral_radial` (`ConjugateBoundary.lean`).

---

### 3. Leading Sign in the $f_{\bar{z}}$ Integral Formula of Proposition 3.1 (`main.tex:582`, `arXiv:2302.09623v1`)

- **Printed formula (`main.tex:582`)**:
  $$f_{\bar{z}}(z) = \frac{1}{2\pi i} \int_{\mathbb{T}} \frac{\dot{F}(w)}{\bar{w} - \bar{z}}\,|dw|.$$
- **Discrepancy**: In the proof (`main.tex:600-603`), integrating by parts against $\frac{\partial}{\partial t}\!\left(\frac{1}{1 - e^{it}\bar{z}}\right) = \frac{i e^{it}\bar{z}}{(1 - e^{it}\bar{z})^2}$ introduces a minus sign from integration by parts together with $\frac{1}{i} = -i$, yielding $f_{\bar{z}}(z) = -\frac{1}{2\pi i}\int_{\mathbb{T}} \frac{\dot{F}(w)}{\bar{w} - \bar{z}}\,|dw|$ (consistent with $\overline{(P[F])_{\bar{z}}} = (P[\overline{F}])_z$ and $\overline{1/(2\pi i)} = -1/(2\pi i)$). Note that equation `(3.1)` (`\label{partialf}`, `main.tex:584-586`), $i z \overline{f_{\bar{z}}} = P_+[\overline{\dot{F}}]$, IS printed with the exact right sign. Testing $F(w) = \bar{w}$ at $z = 0$ gives $P[F](z) = \bar{z}$, so $f_{\bar{z}}(0) = 1$, whereas $\frac{1}{2\pi i}\int_{\mathbb{T}} \frac{-i\bar{w}}{\bar{w}}\,|dw| = -1 \neq 1$.
- **Counterexample theorem**: `Papers.arxiv_2302_09623.prop_integ_f_zbar_printed_sign_counterexample` (`IntegralRepAndMain.lean`).
- **Repaired theorem**: `Papers.arxiv_2302_09623.prop_integral_rep_partials` (`IntegralRepAndMain.lean`).

---

### 4. Factor of $\frac{1}{2}$ Between $\operatorname{arctanh}(z)$ and $\log\!\left(\frac{1+z}{1-z}\right)$ in Example 3.2 (`main.tex:646, 648`, `arXiv:2302.09623v1`)

- **Printed display (`main.tex:646, 648`)**:
  $$i z f_z(z) = -\frac{2i}{\pi} \sum_{n \ge 0} \frac{z^{2n+1}}{2n+1} = -\frac{2i}{\pi} \operatorname{arctanh}(z) = -\frac{2i}{\pi} \log\!\left(\frac{1+z}{1-z}\right),$$
  followed by $i z f_z = P[\dot{F} + i H(\dot{F})]$.
- **Discrepancy**: Since $\operatorname{arctanh}(z) = \sum_{n \ge 0} \frac{z^{2n+1}}{2n+1} = \frac{1}{2}\log\!\left(\frac{1+z}{1-z}\right)$ for $\|z\| < 1$, we have
  $$i z f_z(z) = -\frac{2i}{\pi}\sum_{n \ge 0} \frac{z^{2n+1}}{2n+1} = -\frac{i}{\pi}\log\!\left(\frac{1+z}{1-z}\right), \qquad 2 i z f_z(z) = -\frac{2i}{\pi}\log\!\left(\frac{1+z}{1-z}\right) = P[\dot{F} + i H(\dot{F})](z).$$
  Because `main.tex:648` simultaneously omitted the factor of $2$ from Theorem 2.1(2) ($2 i z f_z = P[\dot{F} + i H(\dot{F})]$), the two factors of $2$ cancel, so the paper's final Hilbert-transform formula $H(\dot{F})(e^{i\theta}) = \frac{2}{\pi}\ln|\tan(\theta/2)|$ in `main.tex:650` is exact as printed.
- **Counterexample theorem**: `Papers.arxiv_2302_09623.example3_2_printed_log_factor_counterexample` (`ExampleAndBergman.lean`).
- **Repaired theorem**: `Papers.arxiv_2302_09623.example3_2_partials_and_hilbert` (`ExampleAndBergman.lean`).
