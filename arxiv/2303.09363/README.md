# Formalization of arXiv:2303.09363v1 — *Some asymptotic formulae involving Cohen-Ramanujan expansions*

## Formalization Notes

Seven statement discrepancies in `arXiv:2303.09363v1` are analyzed, refuted by compiling Lean 4 counterexamples on genuine arithmetic functions, and repaired in Lean 4 (see [Formalization Notes](#formalization-notes)):

1. **Lemma 2.2**: convergence claimed for $\mathrm{Re}(z) \ge 1$ fails at $z = 1$ (`Papers.arxiv_2303_09363.erratum_lemma_prod_zeta_at_one`), repaired on $\mathrm{Re}(z) > 1$ (`Papers.arxiv_2303_09363.riemannZeta_eulerProduct_of_one_lt_re`).
2. **Theorem 1.1**: diagonal index typo $\lvert \widehat{f}(k)\widehat{g}(k) \rvert$ in the double sum forces $\widehat{f}(k)\widehat{g}(k) = 0$ (`Papers.arxiv_2303_09363.erratum_theo1_diagonal_cond_forces_zero`), and `~` fails when the limiting sum is $0$ (`Papers.arxiv_2303_09363.erratum_theo1_isEquivalent_zero_counterexample`), repaired via $\lvert \widehat{f}(r)\widehat{g}(k) \rvert$ and a nonzero-limit guard (`Papers.arxiv_2303_09363.arithMeanValue_mul_of_cohenRamanujanExpansion`, `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_of_ne_zero`).
3. **Theorem 1.2**: `~` fails when the limiting sum is $0$ (`Papers.arxiv_2303_09363.erratum_thm_con_sum_isEquivalent_zero_counterexample`), repaired via `Papers.arxiv_2303_09363.arithMeanValue_mul_shift_of_cohenRamanujanExpansion` and `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_shift_of_ne_zero`.
4. **Theorem 1.3**: candidate series need not converge to $f(n+h)$ (`Papers.arxiv_2303_09363.erratum_th_fhexpansion_counterexample`, `Papers.arxiv_2303_09363.exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate`), while the mean-value identity and absolute convergence hold (`Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum`, `Papers.arxiv_2303_09363.summable_norm_shifted_candidate_expansion`).
5. **Line 450**: prefactor $\zeta(k+1)$ should be $\zeta((k+1)s)$ (`Papers.arxiv_2303_09363.erratum_line450_counterexample`), repaired in `Papers.arxiv_2303_09363.sigma_div_pow_eq_tsum_cohenRamanujanSum`.
6. **Corollary 3.4**: fails for $s \ge 2$ on $\sigma_{as}(n)/n^{as}$ and with $\zeta(a+1)\zeta(b+1)/\zeta(a+b+2)$ (`Papers.arxiv_2303_09363.erratum_cor_sigma_counterexample`), repaired for `powDivisorSigma` with $\zeta((a+1)s)\zeta((b+1)s)/\zeta((a+b+2)s)$ (`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powDivisorSigma_mul_shift_real`, specializing to $\sigma_a$ at $s = 1$).
7. **Corollary 3.6**: fails for $s > 1$ on $J_a(n)/n^a$ (`Papers.arxiv_2303_09363.erratum_cor_jordan_counterexample`), repaired for `powJordanFactor` (`Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powJordanFactor_mul_shift_real`, specializing to $J_a$ at $s = 1$).

Source: `main.tex` (`arXiv:2303.09363v1`; Arya Chandran and K Vishnu Namboothiri, *"Some asymptotic formulae involving Cohen-Ramanujan expansions"*, compiled LaTeX title *"Asymptotic formulas involving Cohen-Ramanujan expansions"*).

Every compiled-source statement discrepancy listed below is witnessed by a compiling Lean 4 counterexample on canonical arithmetic functions satisfying all standing assumptions of `arXiv:2303.09363v1`, alongside the repaired positive theorem in Lean 4. Non-breaking typographical and notational points are recorded separately under [Minor Notation & Exposition Notes](#minor-notation--exposition-notes).

---

### 1. Lemma 2.2 — Euler Product Convergence Domain at $z = 1$

1. **Source location**: `main.tex:154–156` (Section 2, Lemma 2.2, `arXiv:2303.09363v1`):
   *"$\zeta(z) = \prod_p \frac{1}{1 - p^{-z}}$. Further, $\zeta(z)$ converges for all $z$ with $\Re(z) \ge 1$."*
2. **Note**:
   - At $z = 1$, $\mathrm{Re}(1) = 1 \ge 1$, yet both the Dirichlet series $\sum_{n=1}^\infty n^{-1}$ (harmonic series) and the Euler product $\prod_p (1 - p^{-1})^{-1}$ diverge (and even the ordered partial products $\prod_{p < N} (1 - p^{-1})^{-1}$ tend to $+\infty$). The valid convergence half-plane is $\mathrm{Re}(z) > 1$.
3. **Compiled Lean counterexamples** (`Papers/arxiv_2303_09363/Errata.lean`, `Background.lean`):
   - `Papers.arxiv_2303_09363.erratum_lemma_prod_zeta_at_one`
   - `Papers.arxiv_2303_09363.not_summable_one_div_natCast_complex`
   - `Papers.arxiv_2303_09363.not_multipliable_riemannZeta_eulerProduct_one`
   - `Papers.arxiv_2303_09363.not_tendsto_prod_primesBelow_eulerProduct_one`
4. **Amended Lean theorems** (`Papers/arxiv_2303_09363/Background.lean`):
   - `Papers.arxiv_2303_09363.riemannZeta_eulerProduct_of_one_lt_re`
   - `Papers.arxiv_2303_09363.summable_norm_nat_cpow_neg_of_one_lt_re`
   - `Papers.arxiv_2303_09363.summable_nat_cpow_neg_of_one_lt_re`
   - `Papers.arxiv_2303_09363.tsum_nat_cpow_neg_of_one_lt_re`

---

### 2. Theorem 1.1 — Diagonal Index Condition Typo and Zero-Limit Equivalence

1. **Source location**: `main.tex:121–123` (Section 1, Theorem 1.1; proof `main.tex:361–408`, `arXiv:2303.09363v1`):
   *"Suppose that $\sum_{r, k} \lvert \widehat{f}(k)\widehat{g}(k) \rvert (r^s, k^s)_s \tau_s(r^s)\tau_s(k^s) < \infty$. Then as $N$ tends to infinity, $\sum_{n \le N} f(n)g(n) \sim N \sum_r \widehat{f}(r)\widehat{g}(r)\Phi_s(r^s)$."*
2. **Statement discrepancies**:
   - **Diagonal index typo**: The statement writes $\lvert \widehat{f}(k)\widehat{g}(k) \rvert$ instead of $\lvert \widehat{f}(r)\widehat{g}(k) \rvert$ (whereas line 384 of the proof uses $\lvert \widehat{f}(r) \rvert \lvert \widehat{g}(k) \rvert$). Because $(r^s, k^s)_s \tau_s(r^s)\tau_s(k^s) \ge 1$ for all $r, k \ge 1$, summability over $(r, k) \in \mathbb{Z}_{\ge 1}^2$ with $\lvert \widehat{f}(k)\widehat{g}(k) \rvert$ forces $\widehat{f}(k)\widehat{g}(k) = 0$ for every $k \ge 1$.
   - **Zero-limit asymptotic equivalence**: Under the standard definition $u(N) \sim v(N) \iff u(N) - v(N) = o(v(N))$, when the limiting sum $L = \sum_r \widehat{f}(r)\widehat{g}(r)\Phi_s(r^s)$ vanishes, $u(N) \sim N \cdot 0 = 0$ forces $u(N) = 0$ for all large $N$. However, for every $s \ge 1$, choosing $f(n) = c_1^s(n) = 1$ ($\widehat{f} = \mathbf{1}_{\{1\}}$) and $g(n) = c_2^s(n)$ ($\widehat{g} = \mathbf{1}_{\{2\}}$) satisfies all hypotheses with $L = 0$, while $\sum_{n=1}^{2^s q + 1} f(n)g(n) = c_2^s(1) = -1 \neq 0$ for every $q \in \mathbb{N}$ (using full-period vanishing $\sum_{n=1}^{2^s} c_2^s(n) = 0$).
3. **Compiled Lean counterexamples** (`Papers/arxiv_2303_09363/Errata.lean`):
   - `Papers.arxiv_2303_09363.erratum_theo1_diagonal_cond_forces_zero`
   - `Papers.arxiv_2303_09363.erratum_theo1_isEquivalent_zero_counterexample`
4. **Amended Lean theorems** (`Papers/arxiv_2303_09363/MainTheorems.lean`):
   - `Papers.arxiv_2303_09363.summable_norm_mul_kleeTotient_of_unshifted_cond`
   - `Papers.arxiv_2303_09363.arithMeanValue_mul_of_cohenRamanujanExpansion` (unconditional mean-value limit $M(f g) = \sum_r \widehat{f}(r)\widehat{g}(r)\Phi_s(r^s)$)
   - `Papers.arxiv_2303_09363.sum_Icc_mul_eq_mul_tsum_add_isLittleO` (unconditional error estimate $\sum_{n=1}^N f(n)g(n) - N L = o(N)$)
   - `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_of_ne_zero` (asymptotic equivalence $\sim$ when $L \neq 0$)

---

### 3. Theorem 1.2 — Zero-Limit Equivalence

1. **Source location**: `main.tex:125–128` (Section 1, Theorem 1.2; proof `main.tex:412–448`, `arXiv:2303.09363v1`):
   *"Then as $N$ tends to infinity, $\sum_{n \le N} f(n)g(n+h) \sim N \sum_r \widehat{f}(r)\widehat{g}(r) c_r^s(h)$."*
2. **Note**:
   - As in Theorem 1.1, the $\sim$ equivalence fails when $L = \sum_r \widehat{f}(r)\widehat{g}(r)c_r^s(h) = 0$ and partial sums remain nonzero infinitely often. For every $s \ge 1$, taking $f = c_1^s$, $g = c_2^s$, and $h = 1$ satisfies every hypothesis of Theorem 1.2 with $L = 0$, while $\sum_{n=1}^{2^s q + 1} f(n)g(n+1) = c_2^s(2) \in \{-1, 1\}$ for every $q \in \mathbb{N}$.
3. **Compiled Lean counterexample** (`Papers/arxiv_2303_09363/Errata.lean`):
   - `Papers.arxiv_2303_09363.erratum_thm_con_sum_isEquivalent_zero_counterexample`
4. **Amended Lean theorems** (`Papers/arxiv_2303_09363/MainTheorems.lean`):
   - `Papers.arxiv_2303_09363.summable_norm_mul_cohenRamanujanSum_of_shifted_cond`
   - `Papers.arxiv_2303_09363.arithMeanValue_mul_shift_of_cohenRamanujanExpansion` (unconditional mean-value limit $M(n \mapsto f(n)g(n+h)) = L$)
   - `Papers.arxiv_2303_09363.sum_Icc_mul_shift_eq_mul_tsum_add_isLittleO` (unconditional $o(N)$ error estimate)
   - `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_mul_shift_of_ne_zero` (asymptotic equivalence $\sim$ when $L \neq 0$)

---

### 4. Theorem 1.3 — Candidate Shifted Series Need Not Equal $f(n + h)$

1. **Source location**: `main.tex:132–134` (Section 1, Theorem 1.3; proof `main.tex:564–593`, `arXiv:2303.09363v1`):
   *"Suppose that $f$ has an absolutely convergent Cohen-Ramanujan expansion with coefficients $\widehat{f}(q)$ satisfying $\sum_{q=1}^\infty \lvert \widehat{f}(q) \rvert \tau(q) < \infty$. Then $f_h$ has an absolutely convergent Cohen-Ramanujan expansion with coefficients $\frac{\widehat{f}(r) c_r^s(h)}{\Phi_s(r^s)}$."*
2. **Note**:
   - The proof establishes the mean-value identity $M(f_h c_r^s) = \widehat{f}(r) c_r^s(h)$ and absolute convergence of the candidate series $\sum_{r=1}^\infty \frac{\widehat{f}(r)c_r^s(h)}{\Phi_s(r^s)} c_r^s(n)$. However, Cohen–Ramanujan sums $c_r^s(n)$ depend only on $(n, r^s)_s$ and are even modulo $r^s$, whereas shifting $n \mapsto n + h$ breaks this symmetry: the candidate series yields only the projection onto Cohen–Ramanujan sums and need not sum to $f(n + h)$.
   - Concrete counterexample for every $s \ge 1$: take $f(n) = c_3^s(n)$ ($\widehat{f} = \mathbf{1}_{\{3\}}$, $\sum_q \lvert \widehat{f}(q) \rvert \tau(q) = \tau(3) = 2 < \infty$) and $h = 1$. At $n = 1$, the candidate shifted series has a single nonzero term $r = 3$ evaluating to $\frac{c_3^s(1)^2}{\Phi_s(3^s)} = \frac{1}{3^s - 1} > 0$, whereas $f(1 + 1) = c_3^s(2) = -1 < 0$.
3. **Compiled Lean counterexamples** (`Papers/arxiv_2303_09363/Errata.lean`, `MainTheorems.lean`):
   - `Papers.arxiv_2303_09363.erratum_th_fhexpansion_counterexample`
   - `Papers.arxiv_2303_09363.exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate`
4. **Repaired / sound Lean theorems** (`Papers/arxiv_2303_09363/MainTheorems.lean`):
   - `Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum` ($M(f_h c_r^s) = \widehat{f}(r) c_r^s(h)$)
   - `Papers.arxiv_2303_09363.arithMeanValue_shift_mul_cohenRamanujanSum_div_kleeTotient` ($M(f_h c_r^s) / \Phi_s(r^s) = \widehat{f}(r) c_r^s(h) / \Phi_s(r^s)$)
   - `Papers.arxiv_2303_09363.summable_norm_shifted_candidate_expansion` and `Papers.arxiv_2303_09363.summable_shifted_candidate_expansion` (absolute convergence of the candidate series)
5. **Downstream scope**: Downstream results not formalized: None. (No downstream theorems in `main.tex` depend on Theorem 1.3.)

---

### 5. Section 3 Line 450 & Corollary 3.4 — Zeta Prefactor and $s$-Power Evaluation

1. **Source location**: Section 3 of `main.tex` (`arXiv:2303.09363v1`):
   - `main.tex:450` (`arXiv:2303.09363v1`): *"for $k, s \ge 1$, $\frac{\sigma_{ks}(n)}{n^{ks}} = \zeta(k+1) \sum_{r=1}^\infty \frac{c_r^{(s)}(n^s)}{r^{(k+1)s}}$"*
   - Corollary 3.4 (`main.tex:452–477`, `arXiv:2303.09363v1`): *"For $a, b > 1 + 1/2$, $s \ge 1$ and $h = m^s k$, where $k$ is an $s^{\text{th}}$ power free integer, we have $\sum_{n \le N} \frac{\sigma_{as}(n)}{n^{as}} \frac{\sigma_{bs}(n+h)}{(n+h)^{bs}} \sim N \frac{\zeta(a+1)\zeta(b+1)}{\zeta(a+b+2)} \sigma_{-(a+b+1)s}(m)$."*
2. **Statement discrepancies**:
   - **Zeta prefactor at line 450**: The Euler product $\sum_{q=1}^\infty \mu(q)/q^{(k+1)s}$ equals $1/\zeta((k+1)s)$, so the prefactor is $\zeta((k+1)s)$ rather than $\zeta(k+1)$. At $s = 2, k = 2, n = 1$, $\sigma_4(1)/1^4 = 1$, whereas $\zeta(3)\sum_{r=1}^\infty c_r^2(1^2)/r^6 = \zeta(3)/\zeta(6) > 1$ (since $\zeta(3) > 9/8$ and $\zeta(6) < 26/25$).
   - **Corollary 3.4 for $s \ge 2$**: Evaluating the series $\sum_{r=1}^\infty \frac{\zeta((a+1)s)}{r^{(a+1)s}} c_r^s(n)$ at $n$ rather than $n^s$ converges to `powDivisorSigma s (-a * s) n` $= \sum_{\ell^s \mid n} \ell^{-as}$, which equals $\sigma_{as}(n)/n^{as}$ when $s = 1$ or when $n$ is an $s$-th power, but is strictly smaller when $n$ has non-$s$-th-power divisors. Together with the $\zeta(a+1)\zeta(b+1)/\zeta(a+b+2)$ prefactor, at $s = 2, a = 2, b = 2, h = 1$ ($m = 1, k = 1$), the Cesàro averages satisfy $\frac{1}{N} \sum_{n=1}^N \frac{\sigma_4(n)}{n^4}\frac{\sigma_4(n+1)}{(n+1)^4} \le \zeta(5)^2 + \frac{\zeta(4)^2}{N} < \frac{6}{5}$ for all $N \ge 45$, whereas the stated limit $\frac{\zeta(3)^2}{\zeta(6)}\sigma_{-10}(1) > \frac{6}{5}$.
3. **Compiled Lean counterexamples** (`Papers/arxiv_2303_09363/Errata.lean`):
   - `Papers.arxiv_2303_09363.erratum_line450_counterexample`
   - `Papers.arxiv_2303_09363.erratum_cor_sigma_counterexample`
4. **Amended Lean theorems** (`Papers/arxiv_2303_09363/Expansions.lean`, `Corollaries.lean`):
   - `Papers.arxiv_2303_09363.realSigma_div_rpow_eq_tsum_cohenRamanujanSum`, `Papers.arxiv_2303_09363.sigma_div_pow_eq_tsum_cohenRamanujanSum`, `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powDivisorSigma`
   - `Papers.arxiv_2303_09363.arithMeanValue_powDivisorSigma_mul_shift`, `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powDivisorSigma_mul_shift`, `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powDivisorSigma_mul_shift_real`
   - $s = 1$ classical specializations: `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_realSigma_mul_shift_one`, `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_sigma_mul_shift_one`
5. **Downstream scope**: Downstream results not formalized: None. (No downstream theorems in `main.tex` depend on Corollary 3.4.)

---

### 6. Corollary 3.6 — $s$-Power Evaluation for Jordan Totients when $s > 1$

1. **Source location**: `main.tex:497–529` (Section 3, Corollary 3.6, `arXiv:2303.09363v1`):
   *"If $s > 1$, $a, b > 1 + \frac{s}{2}$ and $h = m^s k$, where $k$ is $s$-power free integer, then $\sum_{n \le N} \frac{J_a(n)}{n^a}\frac{J_b(n+h)}{(n+h)^b} \sim N \prod_{p \mid m} \bigl((1 - p^{-(s+a)})(1 - p^{-(s+b)}) + (p^s - 1)/p^{a+b+2s}\bigr) \prod_{p \nmid m} \bigl((1 - p^{-(s+a)})(1 - p^{-(s+b)}) - 1/p^{a+b+2s}\bigr)$."*
2. **Note**:
   - Theorem 3.5 expresses $J_a(n)/n^a$ as $\sum_q \frac{\mu(q)}{\zeta(s+a)J_{s+a}(q)} c_q^s(n^s)$. Replacing $c_q^s(n^s)$ by $c_q^s(n)$ gives the expansion of `powJordanFactor s a n` $= \prod_{p^s \mid n} (1 - p^{-a})$, which agrees with $J_a(n)/n^a = \prod_{p \mid n} (1 - p^{-a})$ at $s = 1$ or on $s$-th powers, but differs for $s > 1$.
   - Concrete counterexample at $s = 2, a = 3, b = 3, h = 1$ ($m = 1, k = 1$): since $2 \mid n(n+1)$ for every $n \ge 1$, every summand satisfies $\frac{J_3(n)}{n^3}\frac{J_3(n+1)}{(n+1)^3} \le 1 - 2^{-3} = \frac{7}{8}$, so every Cesàro average is $\le 7/8$. By contrast, the stated Euler product equals $\prod_p ((1 - p^{-5})^2 - p^{-10}) = \prod_p (1 - 2 p^{-5}) \ge 1 - \sum_p 2 p^{-5} \ge \frac{389}{432} > \frac{7}{8}$.
3. **Compiled Lean counterexample** (`Papers/arxiv_2303_09363/Errata.lean`):
   - `Papers.arxiv_2303_09363.erratum_cor_jordan_counterexample`
4. **Amended Lean theorems** (`Papers/arxiv_2303_09363/Expansions.lean`, `Corollaries.lean`):
   - `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powJordanFactor`
   - `Papers.arxiv_2303_09363.hasProd_powJordanFactor_eulerProduct`, `Papers.arxiv_2303_09363.powJordanFactor_eulerProduct_pos`, `Papers.arxiv_2303_09363.powJordanFactor_eulerProduct_split`
   - `Papers.arxiv_2303_09363.arithMeanValue_powJordanFactor_mul_shift`, `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powJordanFactor_mul_shift`, `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_powJordanFactor_mul_shift_real`
   - $s = 1$ classical specializations: `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_realJordanTotient_mul_shift_one`, `Papers.arxiv_2303_09363.isEquivalent_sum_Icc_jordanTotient_mul_shift_one`
5. **Downstream scope**: Downstream results not formalized: None. (No downstream theorems in `main.tex` depend on Corollary 3.6.)

---

### Minor Notation & Exposition Notes

These minor typographical or notational details in `main.tex` (`arXiv:2303.09363v1`) do not affect the formal statements once standard conventions are made explicit:

- **Section 1, line 108**: Writes $\lim_{n \longrightarrow \infty} \frac{1}{N} \sum_{n \le q N}$ in stating the Wiener–Khintchine theorem (historical motivation).
- **Lemma 3.1 proof, line 207**: Writes $d^s \mid k$ in place of $d^s \mid n$.
- **Lemma 3.2 proof**: Writes $1 \le a < r^s$ (line 246), omits the factor $2$ in $\frac{1}{2\Vert \cdot \Vert}$ (line 263), writes $b/(ks)$ (lines 266, 296), writes $t \le r^s k s$ (line 281), omits subscript $s$ on $(r_1^s, k_1^s) = 1$ (line 294), and writes $ak^s + br^s = 1$ as the summation lower bound (lines 277, 299). In `CorrelationLemmas.lean`, the factor $2$ in Korobov's bound and the midpoint split at $L / 2$ are handled rigorously (`3 r^s k^s \log(r^s k^s)`).
- **Theorem 1.1 proof, lines 377 and 399**: Writes $\lvert c_r^s(n) \rvert \le \sigma_{1,s}(n)$ (whereas $\sum_{r,k} \lvert \widehat{f}(r)\widehat{g}(k)\rvert < \infty$ already follows directly from the double-sum condition) and writes $r^2 < U$ in place of $r^2 \le U$ (line 399).
- **Theorem 1.2 proof, line 442**: Writes $\sum_r \widehat{f}(r)\widehat{g}(k)c_r^s(h)$ in place of $\sum_r \widehat{f}(r)\widehat{g}(r)c_r^s(h)$.
- **Corollary 3.4 proof, line 462**: Writes $(r^s, k^s)^{1/2}$ in place of $(r^s k^s)^{1/2}$.
- **Corollary 3.6 proof, lines 504 and 511**: Line 504 cites equation (4) ($c^k(n,r)$) rather than Theorem 3.5 ($c_r^s(n^s)$), and line 511 writes $(r^s, t^s)^{1/2}$ in place of $(r^s t^s)^{1/2}$.
- **Theorem 1.3 proof, line 574**: Omits the factor $\widehat{f}(r)$ in $N c_r^s(h)$ (restored on line 581).

## Source & Attribution

- **Title**: *Some asymptotic formulae involving Cohen-Ramanujan expansions* (compiled LaTeX title: *Asymptotic formulas involving Cohen-Ramanujan expansions*)
- **Authors**: Arya Chandran, K Vishnu Namboothiri
- **Copyright**: Copyright © 2023 the author(s), retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [arXiv:2303.09363](https://arxiv.org/abs/2303.09363) (`arXiv:2303.09363v1`, `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper and these derived files are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2303_09363.lean`, all submodules under `Papers/arxiv_2303_09363/`, and `README.md`) is an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4 (with statement discrepancies analyzed and repaired as documented in [Formalization Notes](#formalization-notes)). No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Umbrella module**: `Papers.arxiv_2303_09363` ([`Papers/arxiv_2303_09363.lean`](Papers/arxiv_2303_09363/))

## Overview

This formalization covers all sound mathematical definitions, lemmas, main correlation theorems, explicit Cohen–Ramanujan expansions, and corollaries of Sections 1–3 of `main.tex` (`arXiv:2303.09363v1`) in Lean 4 (`v4.36.0`, `module` system), compiling with `0` errors, `0` warnings, and `0` `sorry`s under standard Lean axioms and zero open-conjecture assumptions.

- **Upfront refutation & scope disclosure**: Seven compiled-source claims in `arXiv:2303.09363v1` fail as literally stated (see [Formalization Notes](#formalization-notes)). In particular, Theorem 1.3 and the literal $s \ge 2$ statements of Corollaries 3.4 and 3.6 are shown not to hold as stated via counterexample in `Errata.lean` (see [Refuted Key Results](#refuted-key-results) below). For every affected item, the formalization ships both the compiling Lean counterexamples (`Errata.lean`, `MainTheorems.lean`) and the sound intermediate or amended positive theorems (`Background.lean`, `Expansions.lean`, `MainTheorems.lean`, `Corollaries.lean`), including the $s = 1$ specializations to classical $\sigma_a$ and $J_a$. Historical remarks in Section 1 mentioning Cohen's $k$-vector sum $c^k(n, r)$ and Hardy's non-absolutely-convergent Ramanujan expansion for $(\varphi(n)/n)\Lambda(n)$ are background prose in the introduction rather than results of the paper.
- **Reused infrastructure**:
  - `Mathlib`: Riemann zeta Euler product and nonvanishing on $\mathrm{Re}(z) > 1$, Möbius arithmetic, general Euler products (`EulerProduct.eulerProduct_hasProd`), Tannery dominated convergence, asymptotic equivalence (`~[atTop]`) and little-$o$ / big-$O$ calculus.
  - `PaperLib`:
    - `PaperLib.NumberTheory.CohenRamanujan.Basic` & `Sums` (`Nat.genGcd`, `Nat.IsPowerFree`, `ArithmeticFunction.kleeTotient`, `ArithmeticFunction.powDivisorCount`, `Complex.cohenRamanujanSum`, `Int.cohenRamanujanSum`, Cohen–Kluyver expansion, bounds, orthogonality over a full period, and elementary interval/divisor counts).
    - `PaperLib.NumberTheory.ArithmeticFunction.JordanTotient` (`ArithmeticFunction.jordanTotient`).
    - `PaperLib.NumberTheory.DirichletCharacter.RamanujanSum` (`ZMod.ramanujanSum`, `ZMod.intRamanujanSum`).
    - `PaperLib.NumberTheory.Analytic.FareyArcs.Basic` (`CircleMethod.stdExp`, `Real.distInt`, `CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one`).
    - `PaperLib.NumberTheory.Harmonic.EulerConstant` & `LogarithmicBound` (`Real.genEulerSeq`, `Real.genEulerConstant`, `Real.sum_Icc_one_div_le_one_add_log`).

## Refuted Key Results

- **Theorem 1.3 (`main.tex:132–134`, `arXiv:2303.09363v1`)**: Refuted by `Papers.arxiv_2303_09363.erratum_th_fhexpansion_counterexample` and `Papers.arxiv_2303_09363.exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate` (see [Formalization Notes](#formalization-notes)); the valid intermediate mean-value identity and absolute convergence of the candidate series are proved in `MainTheorems.lean`. Downstream results not formalized (depend on refuted Theorem 1.3): None.
- **Corollary 3.4 (`main.tex:452–458`, `arXiv:2303.09363v1`)**: Literal statement for $s \ge 2$ on $\sigma_{as}(n)/n^{as}$ with prefactor $\zeta(a+1)\zeta(b+1)/\zeta(a+b+2)$ refuted by `Papers.arxiv_2303_09363.erratum_cor_sigma_counterexample` (and line 450 prefactor refuted by `Papers.arxiv_2303_09363.erratum_line450_counterexample`; see [Formalization Notes](#formalization-notes)); adjusted formulation for `powDivisorSigma` and classical $s = 1$ specialization for $\sigma_a$ are proved in `Corollaries.lean`. Downstream results not formalized (depend on refuted Corollary 3.4): None.
- **Corollary 3.6 (`main.tex:497–502`, `arXiv:2303.09363v1`)**: Literal statement for $s > 1$ on $J_a(n)/n^a$ refuted by `Papers.arxiv_2303_09363.erratum_cor_jordan_counterexample` (see [Formalization Notes](#formalization-notes)); adjusted formulation for `powJordanFactor` and classical $s = 1$ specialization for $J_a$ are proved in `Corollaries.lean`. Downstream results not formalized (depend on refuted Corollary 3.6): None.

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Papers.arxiv_2303_09363`](Papers/arxiv_2303_09363/) | 123 | Top-level paper umbrella re-exporting all 6 submodules |
| [`Background.lean`](Papers/arxiv_2303_09363/Background.lean) | 697 | Mean values (`ArithMeanValue`), harmonic asymptotic (`2/x` bound), $\zeta(z)$ Euler product ($\mathrm{Re}(z) > 1$) & $z = 1$ divergence, Korobov sum bound, Section 2 recalls |
| [`CorrelationLemmas.lean`](Papers/arxiv_2303_09363/CorrelationLemmas.lean) | 1,283 | Finite-interval correlation estimates (Lemmas 3.1–3.3 and Lemma 3.7), mean-square bounds, uniform $O(r^s k^s \log(r^s k^s))$ orthogonality, Section 3 orthogonality recall |
| [`Expansions.lean`](Papers/arxiv_2303_09363/Expansions.lean) | 1,305 | `HasAbsConvCohenRamanujanExpansion`, `realSigma`, `realJordanTotient`, `powDivisorSigma`, `powJordanFactor`, divisor-power & Jordan-totient expansions |
| [`MainTheorems.lean`](Papers/arxiv_2303_09363/MainTheorems.lean) | 910 | Amended Theorems 1.1–1.2 (mean value, $o(N)$, nonzero-limit `~`), Theorem 1.3 (mean value, convergence, non-equality counterexample), joint-hypothesis non-vacuity witnesses |
| [`Corollaries.lean`](Papers/arxiv_2303_09363/Corollaries.lean) | 1,247 | Amended Corollaries 3.4 and 3.6 on `powDivisorSigma` and `powJordanFactor`, Euler product positivity & splitting, and $s = 1$ classical $\sigma_a$ / $J_a$ specializations |
| [`Errata.lean`](Papers/arxiv_2303_09363/Errata.lean) | 1,382 | Formal Lean counterexamples witnessing all 7 compiled-source statement discrepancies of `arXiv:2303.09363v1` |

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Paper Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eq. (1)–(2), $(m,n)_s$, $c_r^s(0) = \Phi_s(r^s) = J_s(r)$ | Generalized GCD, Klee's totient, Jordan's totient, Cohen–Ramanujan sums | `PaperLib.NumberTheory.CohenRamanujan`: `Nat.genGcd`, `ArithmeticFunction.kleeTotient_pow_eq_jordanTotient`, `Complex.cohenRamanujanSum`, `Complex.cohenRamanujanSum_zero_arg`, `Complex.cohenRamanujanSum_one_order` |
| Sec. 1, Thm. 1.1 (L121–L123, L361–L408) | Unshifted product correlation asymptotic (repaired index typo & nonzero-limit guard) | `MainTheorems.lean`: `summable_norm_mul_kleeTotient_of_unshifted_cond`, `arithMeanValue_mul_of_cohenRamanujanExpansion`, `sum_Icc_mul_eq_mul_tsum_add_isLittleO`, `isEquivalent_sum_Icc_mul_of_ne_zero`, `witness_theo1_nonvacuous`; `Errata.lean`: `erratum_theo1_diagonal_cond_forces_zero`, `erratum_theo1_isEquivalent_zero_counterexample` |
| Sec. 1, Thm. 1.2 (L125–L128, L412–L448) | Shifted product correlation asymptotic (repaired nonzero-limit guard) | `MainTheorems.lean`: `summable_norm_mul_cohenRamanujanSum_of_shifted_cond`, `arithMeanValue_mul_shift_of_cohenRamanujanExpansion`, `sum_Icc_mul_shift_eq_mul_tsum_add_isLittleO`, `isEquivalent_sum_Icc_mul_shift_of_ne_zero`, `witness_con_sum_nonvacuous`; `Errata.lean`: `erratum_thm_con_sum_isEquivalent_zero_counterexample` |
| Sec. 1, Thm. 1.3 (L132–L134, L564–L593) | Shifted-function mean value, candidate coefficients, convergence, and non-equality | `MainTheorems.lean`: `arithMeanValue_shift_mul_cohenRamanujanSum`, `arithMeanValue_shift_mul_cohenRamanujanSum_div_kleeTotient`, `summable_norm_shifted_candidate_expansion`, `exists_not_hasAbsConvCohenRamanujanExpansion_shift_candidate`; `Errata.lean`: `erratum_th_fhexpansion_counterexample` |
| Sec. 2, Eq. (L139), Eq. (8) (L144–L147), $\tau_s$ (L148) | Generalized GCD–LCM law, $\sum_{d \mid n}\Phi_s(d^s) = n^s$, $\tau_s(n)$ | `PaperLib.NumberTheory.CohenRamanujan.Basic`: `Nat.genGcd_pow_mul_lcm`, `ArithmeticFunction.sum_divisors_kleeTotient_pow`, `ArithmeticFunction.powDivisorCount`; `Background.lean`: `genGcd_pow_mul_lcm`, `kleeTotient_pow_eq_jordanTotient`, `sum_divisors_kleeTotient_pow` |
| Sec. 2, Lemma 2.1 (L150–L152) | Harmonic asymptotic $\sum_{n \le x} 1/n = \log x + \gamma + O(1/x)$ | `Background.lean`: `abs_sum_Icc_one_div_natFloor_sub_log_le`, `sum_Icc_one_div_natFloor_sub_log_isBigO` |
| Sec. 2, Lemma 2.2 (L154–L156) | Riemann zeta Euler product (repaired to $\mathrm{Re}(z) > 1$) & $z = 1$ divergence | `Background.lean`: `riemannZeta_eulerProduct_of_one_lt_re`, `not_summable_one_div_natCast_complex`, `not_multipliable_riemannZeta_eulerProduct_one`; `Errata.lean`: `erratum_lemma_prod_zeta_at_one` |
| Sec. 2, Lemma 2.3 (L164–L166) | Korobov linear exponential sum bound | `Background.lean`: `norm_sum_Ioc_stdExp_le_min`, `norm_sum_Icc_stdExp_le_inv_two_distInt` |
| Sec. 2, Mean value $M(f)$ (L169) | Arithmetic mean value & asymptotic equivalence bridge | `Background.lean`: `ArithMeanValue`, `arithMeanValue_iff_tendsto_real`, `arithMeanValue_iff_isLittleO`, `isEquivalent_of_arithMeanValue` |
| Sec. 2, Lemma 2.4 (L172–L185) & Lemma 2.5 (L186–L193) | Common-multiple interval counts & divisors divisible by $\delta$ | `PaperLib.NumberTheory.CohenRamanujan.Basic`: `Nat.card_Icc_dvd_and_dvd`, `Nat.card_Icc_add_dvd_and_dvd_le`, `Nat.card_divisors_filter_dvd`; `Background.lean`: `card_Icc_dvd_and_dvd`, `card_Icc_add_dvd_and_dvd_le`, `card_divisors_filter_dvd` |
| Sec. 3, Lemma 3.1 (L200–L224) | Unshifted Cohen–Ramanujan correlation bound | `CorrelationLemmas.lean`: `abs_sum_Icc_cohenRamanujanSum_mul_le`, `sum_Icc_cohenRamanujanSum_mul_le` |
| Sec. 3, Lemma 3.2 (L227–L313) | Shifted orthogonality with $O(r^s k^s \log(r^s k^s))$ remainder | `CorrelationLemmas.lean`: `norm_sum_Icc_cohenRamanujanSum_mul_shift_sub_le`, `sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO`, `sum_Icc_cohenRamanujanSum_mul_shift_sub_isBigO_uniform` |
| Sec. 3, Lemma 3.3 (L314–L359) | Cauchy–Schwarz shifted correlation bound & mean-square bounds | `CorrelationLemmas.lean`: `sum_Icc_norm_cohenRamanujanSum_sq_le`, `sum_Icc_norm_cohenRamanujanSum_shift_sq_le`, `norm_sum_Icc_cohenRamanujanSum_mul_shift_le` |
| Sec. 3, L450 & Corollary 3.4 (L452–L477) | Divisor-power Cohen–Ramanujan expansion (repaired $\zeta((k+1)s)$) & shifted correlation asymptotic (repaired on `powDivisorSigma`, $s=1$ classical $\sigma_a$) | `Expansions.lean`: `hasAbsConvCohenRamanujanExpansion_powDivisorSigma`, `sigma_div_pow_eq_tsum_cohenRamanujanSum`; `Corollaries.lean`: `arithMeanValue_powDivisorSigma_mul_shift`, `isEquivalent_sum_Icc_powDivisorSigma_mul_shift_real`, `isEquivalent_sum_Icc_realSigma_mul_shift_one`, `isEquivalent_sum_Icc_sigma_mul_shift_one`; `Errata.lean`: `erratum_line450_counterexample`, `erratum_cor_sigma_counterexample` |
| Sec. 3, Theorem 3.5 (L480–L495) | Cohen–Ramanujan expansion for $J_k(n)/n^k$ at $c_q^s(n^s)$ and `powJordanFactor` | `Expansions.lean`: `jordanTotient_div_pow_eq_tsum_cohenRamanujanSum`, `realJordanTotient_div_rpow_eq_tsum_cohenRamanujanSum`, `hasAbsConvCohenRamanujanExpansion_powJordanFactor` |
| Sec. 3, Corollary 3.6 (L497–L529) | Jordan-totient shifted correlation asymptotic (repaired on `powJordanFactor`, $s=1$ classical $J_a$) | `Corollaries.lean`: `hasProd_powJordanFactor_eulerProduct`, `powJordanFactor_eulerProduct_pos`, `powJordanFactor_eulerProduct_split`, `isEquivalent_sum_Icc_powJordanFactor_mul_shift_real`, `isEquivalent_sum_Icc_realJordanTotient_mul_shift_one`, `isEquivalent_sum_Icc_jordanTotient_mul_shift_one`; `Errata.lean`: `erratum_cor_jordan_counterexample` |
| Sec. 3, Lemma 3.7 (L532–L547) & orthogonality (L548–L551) | Linear-in-$N$ bound ($h \le N$) & full-period orthogonality | `CorrelationLemmas.lean`: `norm_sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul`, `sum_Icc_cohenRamanujanSum_mul_shift_le_two_mul`, `inv_pow_mul_sum_Icc_cohenRamanujanSum_mul`; `PaperLib.NumberTheory.CohenRamanujan.Sums`: `Complex.inv_pow_mul_sum_Icc_cohenRamanujanSum_mul` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2303_09363
lake exe module-system Papers.arxiv_2303_09363
```
