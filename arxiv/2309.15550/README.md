# Arithmetic Bohr radius for the Minkowski space (`arXiv:2309.15550v3`)

Lean 4 formalization of *Arithmetic Bohr radius for the Minkowski space* by Vasudevarao Allu, Himadri Halder, and Subhadip Pal (`arXiv:2309.15550v3`, *Forum Mathematicum* 37 (2025), no. 3, 987–995). All formalized results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below document mathematical discrepancies identified in the compiled LaTeX source `AHP-Bohr-02.tex` (`arXiv:2309.15550v3`), together with their Lean 4 counterexamples and sharp amended formulations.

### 1. Constant in Proposition 2.1 for $p > 1$ (`AHP-Bohr-02.tex`, Sections 2–3)

- **Source statement**: Proposition 2.1 asserts that for a complete Reinhardt domain $\Omega \subseteq \mathbb{C}^n$ and $1 \le p < \infty$,
  $$\frac{1}{3^{1/p}} A_p\Bigl(\bigcup_{m=1}^\infty \mathcal{P}^m(\Omega)\Bigr) \le A_p(\mathcal{B}(\Omega)) \le A_p\Bigl(\bigcup_{m=1}^\infty \mathcal{P}^m(\Omega)\Bigr).$$
- **Note**: In the proof of Proposition 2.1, for $f \in \mathcal{B}(\Omega)$ the $m$-homogeneous Taylor polynomial $f_m$ satisfies $|f_m(z)| < 2$ on $\Omega$, so $g_m(z) = 1 + \frac{1}{2} f_m(z)$ belongs to $\mathcal{P}^m(\Omega)$ and has coefficients $c_\alpha(g_m) = \frac{1}{2} c_\alpha(f)$ for $|\alpha| = m$. Applying $\mathfrak{S}_p(g_m, r) \le 1$ yields $\sum_{|\alpha|=m} |c_\alpha(g_m) r^\alpha|^p \le 2^p - 1$, and multiplying by $2^p$ gives
  $$\sum_{|\alpha|=m} |c_\alpha(f) r^\alpha|^p = 2^p \sum_{|\alpha|=m} |c_\alpha(g_m) r^\alpha|^p \le 2^p (2^p - 1)$$
  rather than $2^p - 1$. Summing the geometric series $1 + 2^p(2^p - 1) \sum_{m=1}^\infty \lambda^{pm} = 2^p$ determines $\lambda = (2^p + 1)^{-1/p}$ rather than $3^{-1/p}$ (the two constants coincide at $p = 1$, where $(2^1 + 1)^{-1/1} = 1/3$).
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2309_15550.prop_2_1_proof_step_counterexample` constructs $f(z) = (1 + z)/(1 - z) \in \mathcal{B}(\mathbb{D})$ at $p = 2, m = 1$ and $r = (1)$, showing $\sum_{|\alpha|=1} |c_\alpha(f) r^\alpha|^2 = 4 > 3 = 2^2 - 1$.
  - `Papers.arxiv_2309_15550.one_div_two_pow_add_one_rpow_mul_iUnion_homogCaratheodoryClass_le` proves the sharp lower bound $(2^p + 1)^{-1/p} A_p(\bigcup_{m=1}^\infty \mathcal{P}^m(\Omega)) \le A_p(\mathcal{B}(\Omega))$ for all $0 < p < \infty$, and `Papers.arxiv_2309_15550.arithmeticBohrRadius_one_iUnion_homog_bounds` recovers the exact $1/3$ bound at $p = 1$.

### 2. Upper Bound in Theorem 2.1 (`AHP-Bohr-02.tex`, Sections 2–3)

- **Source statement**: Theorem 2.1 asserts that for every $1 \le p < \infty$, $1 \le q \le \infty$, and $n \in \mathbb{N}$,
  $$A_p(B_{\ell^n_q}) = \frac{H^n_p(B_{\ell^n_q})}{n^{1/q}}.$$
- **Note**: While the lower bound $A_p(B_{\ell^n_q}) \ge H^n_p(B_{\ell^n_q}) / n^{1/q}$ follows unconditionally from Lemma 2.4, the proof of the reverse inequality assumes that if $r \in \mathbb{R}^n_{\ge 0}$ satisfies $\mathfrak{S}_p(h, r) \le 1$ for all $h \in \mathcal{B}(B_{\ell^n_q})$, then any $u$ with $\|u\|_1 \le \|r\|_1$ also satisfies $\mathfrak{S}_p(f, (|u_j|)) \le 1$. This implication is unproved at $p = 1$ and false for $p > 1$: for $p > 1$, the $\ell^p$ power-series constraint is strictly weaker than an $\ell^1$ constraint, so concentrating the $\ell^1$ mass of $r$ into a single coordinate increases the $\ell^p$ sum and breaks admissibility. Consequently, equality fails for $p > 1$ (for instance at $n = 2, p = 2, q = 1$).
- **Lean counterexample & amended statements**:
  - `Papers.arxiv_2309_15550.thm_2_2_proof_step_counterexample` exhibits $r = (\sqrt{3/7}, \sqrt{3/7})$ admissible on $B_{\ell^2_\infty}$ at $p = 2$, $u = (9/10, 0)$ with $\|u\|_1 = 9/10 < 2\sqrt{3/7} = \|r\|_1$, and $f(z_1, z_2) = (1 + z_1)/(1 - z_1) \in \mathcal{B}(B_{\ell^2_\infty})$ with $\mathfrak{S}_2(f, (|u_j|)) > 1$.
  - `Papers.arxiv_2309_15550.thm_2_2_counterexample_p_two` proves at $n = 2, p = 2, q = 1$ that $A_2(B_{\ell^2_1}) \ge 34/100 > \sqrt{3/28} = H^2_2(B_{\ell^2_1}) / 2^{1/1}$.
  - `Papers.arxiv_2309_15550.arithmeticBohrRadius_lpUnitBall_ofReal_ge` and `arithmeticBohrRadius_lpUnitBall_top_ge` establish the unconditional lower bound for all $1 \le p < \infty$ and $1 \le q \le \infty$, while `arithmeticBohrRadius_lpUnitBall_fin_one_eq` and `arithmeticBohrRadius_lpUnitBall_top_of_two_le_eq` prove exact equality when $n = 1$ or when $q = \infty$ and $p \ge 2$.

### 3. Integrality of $q$ in Theorem 2.2 and Lower Bound in Theorem 2.3 (`AHP-Bohr-02.tex`, Sections 2–3)

- **Source statements**: Theorem 2.2 states the upper bound $A_p(B_{\ell^n_q}) \le (H^1_p(\mathbb{D}) / n^{1/p})^{1/q}$ for all real $1 \le q < \infty$, and Theorem 2.3 states
  $$\frac{H^1_p(\mathbb{D})}{n^{1 - (1/q)}} \le H^n_p(B_{\ell^n_q}) \le \Bigl(\frac{H^1_p(\mathbb{D})}{n^{(1/p) - 1}}\Bigr)^{1/q}$$
  for all $1 \le p, q < \infty$ and $n \in \mathbb{N}$.
- **Note**:
  1. In the proof of the upper bound of Theorem 2.2, the test map $v(z) = z_1^q + \dots + z_n^q$ and its multinomial expansion $v(z)^k = \sum_{|\alpha|=k} \frac{k!}{\alpha!} z^{q\alpha}$ require $q \in \mathbb{N}$ ($q \ge 1$) so that $v$ is holomorphic at the origin.
  2. The lower bound of Theorem 2.3 is deduced from Theorem 2.1 and Theorem 2.2 via $H^n_p(B_{\ell^n_q}) / n^{1/q} = A_p(B_{\ell^n_q}) \ge H^1_p(\mathbb{D}) / n$, which depends on the upper bound of Theorem 2.1 (whose proof step fails at $p = 1$ as well as $p > 1$, see Item 2). By contrast, the upper bound of Theorem 2.3 uses only the valid lower bound of Theorem 2.1 together with Theorem 2.2.
- **Lean amended statements**:
  - `Papers.arxiv_2309_15550.poweredBohrRadius_one_div_n_le_arithmeticBohrRadius_lpUnitBall` proves the lower bound of Theorem 2.2 for all real $1 \le q < \infty$, and `Papers.arxiv_2309_15550.arithmeticBohrRadius_lpUnitBall_le_of_nat` proves the upper bound of Theorem 2.2 for positive integer exponents $q \in \mathbb{N}$ ($q \ge 1$).
  - `Papers.arxiv_2309_15550.poweredBohrRadius_lpUnitBall_le_of_nat` proves the upper bound of Theorem 2.3 for all $1 \le p < \infty$ and $q \in \mathbb{N}$ ($q \ge 1$), while `poweredBohrRadius_lpUnitBall_of_two_le_bounds` and `poweredBohrRadius_lpUnitBall_fin_one_bounds` prove the full two-sided bounds of Theorem 2.3 in the regimes $2 \le p < \infty$ and $n = 1$.

### 4. Typo and Upper-Bound-Only Formalization in Corollary 2.5 for $n \ge 2$ (`AHP-Bohr-02.tex`, Section 2)

- **Source statement**: Corollary 2.5 states that for every $n \in \mathbb{N}$, $H^1_1(B_{\ell^n_1}) = H^1_1(\mathbb{D}) = 1/3$.
- **Note**:
  1. The left-hand side $H^1_1(B_{\ell^n_1})$ in the source statement is a typographical error for the $n$-dimensional powered Bohr radius $H^n_1(B_{\ell^n_1})$.
  2. Corollary 2.5 is deduced from Theorem 2.3 at $p = q = 1$. Because the $n \ge 2$ lower bound of Theorem 2.3 relies on the upper bound of Theorem 2.1, whose proof step also fails at $p = 1$ (see Item 2), the lower bound $H^n_1(B_{\ell^n_1}) \ge 1/3$ is not established for $n \ge 2$.
- **Lean amended statements**:
  - `Papers.arxiv_2309_15550.poweredBohrRadius_one_lpUnitBall_one_fin_one_eq` proves exact equality $H^1_1(B_{\ell^1_1}) = H^1_1(\mathbb{D}) = 1/3$ in dimension $n = 1$.
  - `Papers.arxiv_2309_15550.poweredBohrRadius_one_lpUnitBall_one_le` weakens the $n \ge 2$ claim to the upper bound $H^n_1(B_{\ell^n_1}) \le H^1_1(\mathbb{D}) = 1/3$ for all $1 \le n$.

## Source & Attribution

- **Title**: *Arithmetic Bohr radius for the Minkowski space*
- **Author(s)**: Vasudevarao Allu, Himadri Halder, Subhadip Pal
- **Copyright**: Copyright © 2023 Vasudevarao Allu, Himadri Halder, Subhadip Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.15550 (`arXiv:2309.15550v3`); DOI: https://doi.org/10.1515/forum-2023-0425; Forum Math. vol. 37, no. 3, 2025, pp. 987-995
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a complete Reinhardt domain $\Omega \subseteq \mathbb{C}^n$, let $\mathcal{B}(\Omega)$ denote the normalized Carathéodory class of holomorphic functions $f \colon \Omega \to \mathbb{C}$ satisfying $\operatorname{Re} f(z) > 0$ on $\Omega$ and $f(0) = 1$, and let $\mathcal{P}^m(\Omega)$ denote its $m$-homogeneous polynomial subclass. For $p \in [1, \infty)$ and $q \in [1, \infty]$, this formalization covers:

- **Background polydisc evaluation (Section 1)**: Das's exact evaluation $H^n_p(B_{\ell^n_\infty}) = ((2^p - 1)/(2^{p+1} - 1))^{1/p}$ for $n > 1$ and $p \ge 2$ (`das_polydisc_poweredBohrRadius_of_two_le`). The sub-quadratic asymptotic regime $p \in (0, 2)$ cited in the introduction as background motivation is not used in Sections 2–3 and is omitted.
- **Homogeneous polynomial comparison (Proposition 2.1)**: The upper bound $A_p(\mathcal{B}(\Omega)) \le A_p(\bigcup_{m=1}^\infty \mathcal{P}^m(\Omega))$, the sharp lower bound $(2^p + 1)^{-1/p} A_p(\bigcup_{m=1}^\infty \mathcal{P}^m(\Omega)) \le A_p(\mathcal{B}(\Omega))$ for all $0 < p < \infty$, the exact $p = 1$ specialization with factor $1/3$, and a counterexample on $\mathbb{D}$ at $p = 2$ to the intermediate $2^p - 1$ coefficient-sum bound in the proof (see `## Formalization Notes`).
- **Scaling, monotonicity, and general domain lower bound (Remark 2.1 and Lemma 2.4)**: Homogeneity $S(\Omega, t\Omega) = 1/t$, $S(t\Omega, \Omega) = t$, $A_p(t\Omega) = t A_p(\Omega)$ ($t > 0$), domain monotonicity $A_p(\Omega_1) \le A_p(\Omega_2)$ for $\Omega_1 \subseteq \Omega_2$, and the general lower bound $A_p(\Omega) \ge (S(\Omega, B_{\ell^n_1}) / n) H^n_p(\Omega)$ on bounded nonempty open complete Reinhardt sets.
- **Relations between $A_p(B_{\ell^n_q})$, $H^n_p(B_{\ell^n_q})$, and $H^1_p(\mathbb{D})$ (Theorems 2.1 and 2.2)**:
  - Unconditional lower bound $A_p(B_{\ell^n_q}) \ge H^n_p(B_{\ell^n_q}) / n^{1/q}$ for all $1 \le n$, $1 \le p < \infty$, and $1 \le q \le \infty$, together with exact equality in dimension $n = 1$ and for $q = \infty$, $p \ge 2$, and a counterexample at $n = 2, p = 2, q = 1$ showing strict inequality $A_2(B_{\ell^2_1}) \ge 34/100 > \sqrt{3/28} = H^2_2(B_{\ell^2_1}) / 2$ for $p > 1$ (see `## Formalization Notes`).
  - Lower bound $H^1_p(\mathbb{D}) / n \le A_p(B_{\ell^n_q})$ for all real $1 \le q < \infty$ and multinomial-power upper bound $A_p(B_{\ell^n_q}) \le (H^1_p(\mathbb{D}) / n^{1/p})^{1/q}$ for positive integer exponents $q \in \mathbb{N}$ ($q \ge 1$).
- **Bounds on $H^n_p(B_{\ell^n_q})$, Corollary 2.5, and Polydisc Arithmetic Bohr Radius (Theorems 2.3 and 2.4)**:
  - Upper bound $H^n_p(B_{\ell^n_q}) \le (H^1_p(\mathbb{D}) / n^{(1/p) - 1})^{1/q}$ for all $1 \le n$, $1 \le p < \infty$, and positive integer exponents $q \in \mathbb{N}$ ($q \ge 1$), plus full two-sided bounds in the regimes $2 \le p < \infty$ and $n = 1$ (see `## Formalization Notes` regarding the $1 \le p < 2$ lower bound).
  - Upper bound $H^n_1(B_{\ell^n_1}) \le H^1_1(\mathbb{D}) = 1/3$ for all $1 \le n$ and exact value $H^1_1(B_{\ell^1_1}) = H^1_1(\mathbb{D}) = 1/3$ (see `## Formalization Notes` regarding Corollary 2.5).
  - Two-sided polydisc bounds $H^1_p(\mathbb{D}) / n \le A_p(B_{\ell^n_\infty}) \le H^1_p(\mathbb{D}) / n^{(1/p) - 1}$ for all $1 \le n$ and $1 \le p < \infty$.

## Module Structure

| Source Section / Statement | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers/arxiv_2309_15550.lean` | Exports all paper formalization modules in `Papers.arxiv_2309_15550` |
| Section 1 (Theorem 1.1), Proposition 2.1, Remark 2.1, Lemma 2.4 | `Papers/arxiv_2309_15550/HomogeneousAndScaling.lean` | `das_polydisc_poweredBohrRadius_of_two_le`, `arithmeticBohrRadius_le_iUnion_homogCaratheodoryClass`, `one_div_two_pow_add_one_rpow_mul_iUnion_homogCaratheodoryClass_le`, `arithmeticBohrRadius_one_iUnion_homog_bounds`, `prop_2_1_proof_step_counterexample`, `remark_reinhardtScaling_smul`, `remark_arithmeticBohrRadius_smul`, `remark_arithmeticBohrRadius_mono`, `arithmeticBohrRadius_ge_reinhardtScaling_mul_poweredBohrRadius` |
| Section 2, Theorem 2.1 | `Papers/arxiv_2309_15550/MinkowskiBohrRelations.lean` | `arithmeticBohrRadius_lpUnitBall_ofReal_ge`, `arithmeticBohrRadius_lpUnitBall_top_ge`, `arithmeticBohrRadius_lpUnitBall_fin_one_eq`, `arithmeticBohrRadius_lpUnitBall_top_of_two_le_eq`, `thm_2_2_counterexample_p_two`, `thm_2_2_proof_step_counterexample` |
| Section 2, Theorem 2.2 | `Papers/arxiv_2309_15550/MinkowskiBohrMultinomial.lean` | `poweredBohrRadius_one_div_n_le_arithmeticBohrRadius_lpUnitBall`, `arithmeticBohrRadius_lpUnitBall_le_of_nat` |
| Section 2, Theorem 2.3, Corollary 2.5, Theorem 2.4 | `Papers/arxiv_2309_15550/MinkowskiBohrBounds.lean` | `poweredBohrRadius_lpUnitBall_le_of_nat`, `poweredBohrRadius_lpUnitBall_of_two_le_bounds`, `poweredBohrRadius_lpUnitBall_fin_one_bounds`, `poweredBohrRadius_one_lpUnitBall_one_le`, `poweredBohrRadius_one_lpUnitBall_one_fin_one_eq`, `arithmeticBohrRadius_lpUnitBall_top_bounds` |
| Shared Bohr radius & Carathéodory library | `PaperLib/Analysis/SeveralComplexVariables/BohrRadius/{Defs,CaratheodoryBounds}.lean` | `Complex.caratheodoryClass`, `Complex.homogCaratheodoryClass`, `Complex.lpUnitBall`, `Complex.poweredBohrRadius`, `Complex.arithmeticBohrRadius`, `Complex.reinhardtScaling`, `Complex.norm_homogTaylorPoly_lt_two`, `Complex.sum_norm_sq_holomorphicTaylorCoeff_le_four`, `Complex.poweredBohrRadius_lpUnitBall_top_one`, `Complex.poweredBohrRadius_lpUnitBall_of_two_le` |
