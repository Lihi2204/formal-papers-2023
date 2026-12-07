# Series and Sums Involving the Floor Function (`arXiv:2303.15478v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kunle Adegoke, Robert Frontczak, and Taras Goy**, *"Series and sums
involving the floor function"*, `arXiv:2303.15478v1` (`math.CO`, 2023).

All declarations are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with `0` `sorry`s and `0` domain-specific axioms.

## Formalization Notes

The notes below record mathematical discrepancies and domain clarifications identified in the
compiled LaTeX source of Kunle Adegoke, Robert Frontczak, and Taras Goy, *"Series and sums involving
the floor function"*, `arXiv:2303.15478v1` (`main.tex`). For each repairable domain-boundary,
index-offset, sign-exponent, or typographical discrepancy (Notes 1–14), the formalization proves
both a concrete counterexample to the literal printed statement under the paper's standing
hypotheses and the sharp amended theorem under standard Lean axioms; Notes 15–17 document domain,
boundary non-degeneracy, and explicit summability adjustments.

---

### 1. Negative-step convergence condition in Theorems 1 and 2 (`main.tex:188`, `main.tex:240`)

- **Location**: Section 2, Theorem 1 (`main.tex:187–199`) and Theorem 2 (`main.tex:239–250`).
- **Printed statement**: Both theorems state convergence for any integer $s$ and real $p > \alpha^s$
  (where $\alpha = \varphi = (1 + \sqrt{5})/2$ and $\beta = \psi = (1 - \sqrt{5})/2$).
- **Analysis**: Applying the Binet decomposition requires convergence of both geometric floor series
  at $z = \alpha^s / p$ and $z = \beta^s / p$. When $s < 0$, $|\beta^s| = \varphi^{-s} > 1 > \alpha^s$,
  so $p > \alpha^s$ does not force $|\beta^s / p| < 1$. For instance, at $s = -1, p = 1, k = 1,
  m = 0$, $p = 1 > \varphi^{-1}$ holds, yet the terms grow exponentially and all four series diverge.
  The sharp convergence condition covering both signs of $s$ is $\varphi^{|s|} < p$.
- **Counterexamples**:
  - `Papers.arxiv_2303_15478.not_summable_nat_div_mul_intFib_neg_div_one_pow`
  - `Papers.arxiv_2303_15478.not_summable_nat_div_mul_intLucas_neg_div_one_pow`
  - `Papers.arxiv_2303_15478.not_summable_neg_one_zpow_mul_nat_div_mul_intFib_neg_div_one_pow`
  - `Papers.arxiv_2303_15478.not_summable_neg_one_zpow_mul_nat_div_mul_intLucas_neg_div_one_pow`
- **Amended theorems**:
  - `Papers.arxiv_2303_15478.hasSum_nat_div_mul_intFib_div_pow`,
    `Papers.arxiv_2303_15478.tsum_nat_div_mul_intFib_div_pow`
  - `Papers.arxiv_2303_15478.hasSum_nat_div_mul_intLucas_div_pow`,
    `Papers.arxiv_2303_15478.tsum_nat_div_mul_intLucas_div_pow`
  - `Papers.arxiv_2303_15478.hasSum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow`,
    `Papers.arxiv_2303_15478.tsum_neg_one_zpow_mul_nat_div_mul_intFib_div_pow`
  - `Papers.arxiv_2303_15478.hasSum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow`,
    `Papers.arxiv_2303_15478.tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_pow`
  (with $s \ge 0$ specializations `..._of_nonneg` in `FibonacciSeries.lean`).

---

### 2. Convergence threshold in Example 1 (`main.tex:233–235`)

- **Location**: Section 2, Example 1 (`main.tex:233–235`).
- **Printed statement**: Evaluates $\sum_{n=0}^\infty \lfloor n/k \rfloor F_{2sn+m} / F_p^{n+1}$
  under $F_p > \alpha^s$.
- **Analysis**: Because the index step in $F_{2sn+m}$ is $2s$ rather than $s$, convergence requires
  $\varphi^{2|s|} < F_p$. At $s = 1, p = 3, k = 1, m = 1$, $F_3 = 2 > \varphi^1$, yet
  $\varphi^2 = (3 + \sqrt{5})/2 > 2 = F_3$ and the series diverges.
- **Counterexample**:
  `Papers.arxiv_2303_15478.not_summable_nat_div_mul_intFib_two_mul_div_intFib_three_pow`.
- **Formalized statement**:
  `Papers.arxiv_2303_15478.tsum_nat_div_mul_intFib_two_mul_div_intFib_pow`.

---

### 3. Denominator exponent in Example 2 (`main.tex:256–257`)

- **Location**: Section 2, Example 2 (`main.tex:256–257`).
- **Printed statement**: Gives denominator $4^k - (-2)^{k+1} L_k + (-1)^k$ for
  $\sum_{n=0}^\infty (-1)^{n-k} \lfloor n/k \rfloor L_{n+m} / 2^{n+1}$.
- **Analysis**: Setting $p = 2, s = 1$ in Theorem 2 (`main.tex:249`) yields
  $2^{2k} - (-2)^k L_k + (-1)^k = 4^k - (-2)^k L_k + (-1)^k$, matching the companion Fibonacci
  identity immediately preceding it (`main.tex:254`). At $k = 1, m = 0$, the series sums to $-1/5$,
  whereas the printed formula with $(-2)^{k+1}$ evaluates to $1$.
- **Counterexample**:
  `Papers.arxiv_2303_15478.tsum_neg_one_zpow_mul_nat_div_mul_intLucas_div_two_pow_ne`.
- **Formalized statement**:
  `Papers.arxiv_2303_15478.tsum_neg_one_zpow_mul_nat_div_mul_intLucas_add_div_two_pow`.

---

### 4. Omitted finite Taylor prefix in Remark 3 (`main.tex:302`)

- **Location**: Section 2, Remark 3 (`main.tex:299–310`, citing Prudnikov–Brychkov–Marichev
  Formula 5.2.4).
- **Printed statement**: Displays
  $$\sum_{k=0}^\infty \frac{x^k}{2k+m} = \frac{1}{2 x^{m/2}} \bigl(-\log(1-\sqrt{x}) + (-1)^{m+1}\log(1+\sqrt{x})\bigr).$$
- **Analysis**: Subtracting initial Taylor terms of $-\log(1-\sqrt{x}) \pm \log(1+\sqrt{x})$ leaves
  $-\sum_{j=0}^{m-2} (1 + (-1)^{m+j+1}) (\sqrt{x})^{j+1}/(j+1)$ inside the parentheses. For
  $m \in \{1, 2\}$ (including the $m = 1, x = 1/5$ evaluation used in `main.tex:304–309`), this
  finite sum is identically zero; for $m \ge 3$ it is nonzero (at $m = 3, x = 1/5$ the two sides
  differ by $5$).
- **Counterexample**: `Papers.arxiv_2303_15478.tsum_one_fifth_pow_div_two_mul_add_three_ne`.
- **Amended theorems**: `Papers.arxiv_2303_15478.hasSum_pow_div_two_mul_add`,
  `Papers.arxiv_2303_15478.tsum_pow_div_two_mul_add`, and
  `Papers.arxiv_2303_15478.tsum_pow_div_two_mul_add_of_le_two`.

---

### 5. Boundary convergence on $|z| = 1$ for $m \le 1$ in Lemma 6 and Remark 4 (`main.tex:464–469`, `main.tex:496`)

- **Location**: Section 2, Lemma 6 (Equation (17), `main.tex:464–469`) and Remark 4
  (`main.tex:495–500`).
- **Printed statement**: Claims convergence of
  $\sum_{n=1}^\infty \lfloor n/k \rfloor (z^n/n^m - z^{n+1}/(n+1)^m) = \frac{1}{k^m}\operatorname{Li}_m(z^k)$
  (and its alternating counterpart) for any integer $m$ and $|z| \le 1$, and Remark 4 specializes to
  $z = e^{2\pi i} = 1$ without restricting $m$.
- **Analysis**: On the open unit disc $\|z\| < 1$, both identities converge absolutely for every
  $m \in \mathbb{Z}$. On the unit circle $|z| = 1$, convergence requires $m \ge 2$: at $k = 1,
  m = 1, z = 1$, the $n$-th summand equals $n(1/n - 1/(n+1)) = 1/(n+1)$, which diverges harmonically
  (and $\operatorname{Li}_1(1)$ has a logarithmic singularity).
- **Counterexamples**:
  - `Papers.arxiv_2303_15478.not_summable_div_one_mul_pow_div_zpow_sub_one`
  - `Papers.arxiv_2303_15478.not_summable_div_one_mul_pow_div_pow_sub_one`
  - `Papers.arxiv_2303_15478.tendsto_sum_range_div_one_mul_pow_div_pow_sub_one_atTop`
- **Amended theorems**:
  - Open unit disc ($\|z\| < 1$, all $m \in \mathbb{Z}$):
    `Papers.arxiv_2303_15478.hasSum_div_mul_pow_div_zpow_sub`,
    `Papers.arxiv_2303_15478.tsum_div_mul_pow_div_zpow_sub`,
    `Papers.arxiv_2303_15478.hasSum_neg_one_pow_mul_div_mul_pow_div_zpow_add`,
    `Papers.arxiv_2303_15478.tsum_neg_one_pow_mul_div_mul_pow_div_zpow_add`.
  - Closed interval / boundary ($m \ge 2$):
    `Papers.arxiv_2303_15478.tendsto_sum_range_div_mul_pow_div_pow_sub`,
    `Papers.arxiv_2303_15478.tendsto_sum_range_neg_one_pow_mul_div_mul_pow_div_pow_add`,
    `Papers.arxiv_2303_15478.hasSum_div_mul_pow_div_pow_sub_of_mem_Icc_zero_one`,
    `Papers.arxiv_2303_15478.hasSum_div_mul_pow_div_pow_sub_of_three_le`,
    `Papers.arxiv_2303_15478.riemannZeta_eq_pow_mul_tsum_div`.

---

### 6. Alternating floor series at $z = 1$ in Lemma 8 (`main.tex:534–537`)

- **Location**: Section 2, Lemma 8 (`main.tex:534–537`).
- **Printed statement**: Under a sequence $(a_n)_{n \ge 0}$ such that $\sum_{n=0}^\infty a_n z^{kn}$
  converges for $|z| < 1$ and positive even $k$, claims "In particular, for all convergent sequences
  $(a_n)_{n \ge 0}$, $\sum_{n=0}^\infty (-1)^n a_{\lfloor n/k \rfloor} = 0$."
- **Analysis**: Because $k$ is positive and even, adjacent pairs $(2j, 2j+1)$ lie in the same floor
  block $\lfloor 2j/k \rfloor = \lfloor (2j+1)/k \rfloor$, so every even partial sum
  $\sum_{n=0}^{2M-1} (-1)^n a_{\lfloor n/k \rfloor}$ vanishes identically, while every odd partial
  sum $\sum_{n=0}^{2M} (-1)^n a_{\lfloor n/k \rfloor}$ equals $a_{\lfloor 2M/k \rfloor}$. Thus the
  series converges to $0$ (in partial sums) if and only if $a_n \to 0$ as $n \to \infty$ (in
  particular whenever $\sum_{n=0}^\infty a_n$ converges). For the convergent constant sequence
  $a_n \equiv 1$ and $k = 2$ (where $\sum z^{2n}$ converges on $|z| < 1$), partial sums alternate
  between $0$ and $1$.
- **Counterexample**:
  `Papers.arxiv_2303_15478.not_tendsto_sum_range_neg_one_pow_const_one_div_two`.
- **Amended theorems**:
  `Papers.arxiv_2303_15478.sum_range_two_mul_neg_one_pow_mul_div`,
  `Papers.arxiv_2303_15478.sum_range_two_mul_add_one_neg_one_pow_mul_div`,
  `Papers.arxiv_2303_15478.tendsto_sum_range_neg_one_pow_mul_div_zero_iff`.

---

### 7. Omitted $n = 0$ term in the Lucas identities of Example 4 (`main.tex:545–550`)

- **Location**: Section 2, Example 4 (`main.tex:545–550`).
- **Printed statement**: States $\sum_{n=1}^\infty (1 - 3(-1)^n) L_{\lfloor n/(2k) \rfloor} / 2^n = 0$
  and $\sum_{n=1}^\infty (3 - 5(-1)^n) L_{k\lfloor n/(2k) \rfloor} / 4^n = 0$ for $k \ge 1$.
- **Analysis**: Lemma 8 (Equation (19), `main.tex:530`) sums from $n = 0$. For Fibonacci weights
  $F_0 = 0$, the $n = 0$ term vanishes so starting at $n = 1$ still yields $0$. For Lucas weights
  $L_0 = 2$, the $n = 0$ term equals $(1 - 3) L_0 = -4$ (and $(3 - 5) L_0 = -4$), so the $n \ge 1$
  series evaluate to $4 \ne 0$, whereas starting at $n = 0$ yields $0$.
- **Counterexamples**:
  - `Papers.arxiv_2303_15478.tsum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ_ne_zero`
  - `Papers.arxiv_2303_15478.tsum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ_ne_zero`
- **Amended theorems**:
  - `Papers.arxiv_2303_15478.hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas`,
    `Papers.arxiv_2303_15478.hasSum_one_sub_three_neg_one_pow_div_two_pow_lucas_succ`
  - `Papers.arxiv_2303_15478.hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas`,
    `Papers.arxiv_2303_15478.hasSum_three_sub_five_neg_one_pow_div_four_pow_lucas_succ`

---

### 8. Omitted $n = 0$ term in Theorem 11 (`main.tex:588–594`)

- **Location**: Section 2, Theorem 11 (`main.tex:588–594`).
- **Printed statement**: States that for positive even $k$, even $m$, and integer $r$,
  $\sum_{n=1}^\infty (a_{\lfloor n/k \rfloor} / L_m^n)(L_{mn+r-m} - (-1)^n(L_{mn+r}L_m + L_{m(n+1)+r})) = 0$
  and the analogous Fibonacci identity over $n \ge 1$ equal $0$.
- **Analysis**: Substituting $z = \alpha^m / L_m$ and $z = \beta^m / L_m$ into Equation (19) yields
  $0$ when summed from $n = 0$. Starting at $n = 1$ omits the $n = 0$ term, leaving
  $-a_0(L_{r-m} - (L_r L_m + L_{m+r}))$ and $-a_0(F_{r-m} - (F_r L_m + F_{m+r}))$ (which equal $6$
  and $2$ at $k = 2, m = 2, r = 0, a_0 = 1, a_{n \ge 1} = 0$).
- **Counterexamples**:
  - `Papers.arxiv_2303_15478.tsum_succ_div_lucas_pow_lucas_sub_ne_zero`
  - `Papers.arxiv_2303_15478.tsum_succ_div_lucas_pow_fib_sub_ne_zero`
- **Amended theorems**:
  - $n \ge 0$: `Papers.arxiv_2303_15478.hasSum_div_lucas_pow_lucas_sub_zero`,
    `Papers.arxiv_2303_15478.tsum_div_lucas_pow_lucas_sub_zero`,
    `Papers.arxiv_2303_15478.hasSum_div_lucas_pow_fib_sub_zero`,
    `Papers.arxiv_2303_15478.tsum_div_lucas_pow_fib_sub_zero`
  - Exact $n \ge 1$ value: `Papers.arxiv_2303_15478.tsum_succ_div_lucas_pow_lucas_sub`,
    `Papers.arxiv_2303_15478.tsum_succ_div_lucas_pow_fib_sub`.

---

### 9. Omitted $n = 0$ term when pairing $(2n - 1, 2n)$ in Theorem 12 (`main.tex:598–606`)

- **Location**: Section 2, Theorem 12 (`main.tex:598–606`).
- **Printed statement**: Pairs odd and positive even indices $(2n - 1, 2n)$ for $n \ge 1$ at
  $z = \alpha^m / (\sqrt{5} F_m)$ and $z = \beta^m / (\sqrt{5} F_m)$ ($m$ odd) and equates both sums
  to $0$.
- **Analysis**: Grouping $(2n - 1, 2n)$ over $n \ge 1$ covers $j \ge 1$ of Equation (19), leaving
  out the $j = 0$ term $a_0 F_{r+m}$ (respectively $a_0 L_{r+m}$). Hence the displayed $n \ge 1$
  series evaluate to $-a_0 F_{r+m}$ and $-a_0 L_{r+m}$ (giving $-1 \ne 0$ at $k = 2, m = 1, r = 0,
  a_0 = 1, a_{n \ge 1} = 0$), and vanish when $a_0 = 0$.
- **Counterexamples**:
  - `Papers.arxiv_2303_15478.tsum_odd_fib_parity_fib_ne_zero`
  - `Papers.arxiv_2303_15478.tsum_odd_fib_parity_lucas_ne_zero`
- **Amended theorems**:
  - `Papers.arxiv_2303_15478.hasSum_odd_fib_parity_fib`,
    `Papers.arxiv_2303_15478.tsum_odd_fib_parity_fib`,
    `Papers.arxiv_2303_15478.tsum_odd_fib_parity_fib_of_zero`
  - `Papers.arxiv_2303_15478.hasSum_odd_fib_parity_lucas`,
    `Papers.arxiv_2303_15478.tsum_odd_fib_parity_lucas`,
    `Papers.arxiv_2303_15478.tsum_odd_fib_parity_lucas_of_zero`

---

### 10. Omitted $s \ge 1$ hypothesis in Section 4 special-value identity (`main.tex:1118`)

- **Location**: Section 4, Corollary 30 special value (`main.tex:1118`).
- **Printed statement**: States
  $\sum_{j=1}^n (-1)^j \binom{n-2s+1}{j-s} \lfloor j/2 \rfloor^2 = 2^{n-2s-2} n$ for $n \ge 2s + 2$
  and non-negative integers $n, s$.
- **Analysis**: This identity specializes the preceding alternating shifted sum (`main.tex:1112`,
  which requires $n - 2 > r \ge s$) at $r = 2s - 1$. The condition $r \ge s$ requires $2s - 1 \ge s$,
  i.e. $s \ge 1$: when $s = 0$, the upper index is $n + 1$ and summing only to $j = n$ omits the
  $j = n + 1$ binomial term (at $s = 0, n = 2$, LHS $= 3 \ne 2 =$ RHS).
- **Counterexample**:
  `Papers.arxiv_2303_15478.sum_Icc_neg_one_pow_mul_intChoose_three_mul_div_two_sq_ne`.
- **Formalized statement**:
  `Papers.arxiv_2303_15478.sum_Icc_neg_one_pow_mul_intChoose_sub_two_mul_add_one_mul_div_two_sq`
  (under $1 \le s$ and $2s + 2 \le n$).

---

### 11. Sign exponent $(\operatorname{sgn} b)^n$ vs. $\operatorname{sgn} b$ in Section 5 polar forms (`main.tex:1211–1212`, `main.tex:1300–1301`)

- **Location**: Section 5, polar form of Theorem 34 (`main.tex:1211–1212`) and polar form of
  Corollary 36 (`main.tex:1300–1301`).
- **Printed statement**: Both real polar representations write a linear prefactor $\operatorname{sgn} b$
  in front of $(b^2 + c^2)^{n/2}$ (respectively $(b^2 + c^2)^{(n-r)/2}$).
- **Analysis**: For real $b \ne 0$, $b + i c = (\operatorname{sgn} b)\sqrt{b^2 + c^2}\,e^{i\arctan(c/b)}$
  (because $\arctan(c/b) \in (-\pi/2, \pi/2)$ has positive cosine). Raising $b + i c$ to the $n$-th
  power (or $(n - r)$-th power) raises $\operatorname{sgn} b$ to the same exponent:
  $(\operatorname{sgn} b)^n$ (respectively $(\operatorname{sgn} b)^{n-r}$). When $b < 0$ and $n$
  (or $n - r$) is even, $(\operatorname{sgn} b)^n = +1 \ne -1 = \operatorname{sgn} b$; e.g. at
  $n = 2, b = -1, c = 1$ (and $r = s = 0$), the sum equals $-2$ while the printed formula with
  $\operatorname{sgn}(-1) = -1$ gives $+2$.
- **Counterexamples**:
  - `Papers.arxiv_2303_15478.sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar_counterexample`
  - `Papers.arxiv_2303_15478.sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar_counterexample`
- **Amended theorems**:
  - `Papers.arxiv_2303_15478.sum_range_neg_one_pow_div_two_mul_choose_mul_pow_polar`
    (plus $b > 0$ specialization `..._polar_of_pos`)
  - `Papers.arxiv_2303_15478.sum_Icc_neg_one_pow_div_two_mul_intChoose_mul_zpow_polar`
    (plus $b > 0$ specialization `..._polar_of_pos`)

---

### 12. Lower summation limit $j = 0$ vs. $j = 1$ in Corollary 38 (Equation (41), `main.tex:1317`)

- **Location**: Section 5, Corollary 38 (Equation (41), `main.tex:1316–1317`).
- **Printed statement**: States that for $n \ge r \ge s$ and $b, c \ne 0$,
  $\sum_{j=1}^{\lfloor n/2 \rfloor} \binom{n-r}{2j+1-s} b^{n-2j-1-r+s} c^{2j+1-s} = \frac{1}{2}((b+c)^{n-r} - (-1)^s(b-c)^{n-r})$.
- **Analysis**: Splitting $k \in \{0, \dots, n\}$ into even $k = 2j$ and odd $k = 2j + 1$ begins at
  $j = 0$. At $j = 0$, the lower index $1 - s$ is non-negative when $s \in \{0, 1\}$ (for instance,
  at $n = 1, r = 0, s = 0, b = 1, c = 1$, starting at $j = 1$ gives $0$ while the right-hand side is
  $1$). Starting at $j = 0$ holds unconditionally for all $s \le r \le n$, and starting at $j = 1$
  holds whenever $s \ge 2$.
- **Counterexample**:
  `Papers.arxiv_2303_15478.sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_zpow_counterexample`.
- **Amended theorems**:
  - `Papers.arxiv_2303_15478.sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_zpow`
  - `Papers.arxiv_2303_15478.sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_zpow_of_two_le`

---

### 13. Parity of $s$ and $j = 0$ boundary term in Section 5, Example 7 (`main.tex:1323–1330`)

- **Location**: Section 5, Example 7 (`main.tex:1323–1330`).
- **Printed statement**: Substitutes $b = 1/2, c = \sqrt{5}/2$ into Equations (40) and (41) and
  states $\sum_{j=1}^{\lfloor n/2 \rfloor} \binom{n-r}{2j-s} 5^j = 2^{n-r-1} 5^{(s+1)/2} F_{n-r}$
  and $\sum_{j=1}^{\lfloor n/2 \rfloor} \binom{n-r}{2j+1-s} 5^j = 2^{n-r-1} 5^{(s-1)/2} L_{n-r}$
  without restricting the parity of $s$ or $s = 1$ in the second sum.
- **Analysis**: Because $(-1)^s$ switches $\varphi^{n-r} + (-1)^s \psi^{n-r}$ between $L_{n-r}$ (for
  even $s$) and $\sqrt{5} F_{n-r}$ (for odd $s$), just as in Theorem 24 and Section 4:
  - The first displayed formula holds for odd $s$; for even $s$ (summed from $j = 0$), the closed
    form is $2^{n-r-1} 5^{s/2} L_{n-r}$.
  - The second displayed formula holds for odd $s$ when summed from $j = 0$ (and from $j = 1$ when
    $s \ge 3$, whereas $s = 1$ has a nonzero $j = 0$ term); for even $s$ (summed from $j = 0$), the
    closed form is $2^{n-r-1} 5^{s/2} F_{n-r}$.
- **Counterexamples**:
  - `Papers.arxiv_2303_15478.sum_Icc_one_div_two_intChoose_two_mul_sub_mul_five_pow_counterexample`
  - `Papers.arxiv_2303_15478.sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_counterexample_odd_one`
  - `Papers.arxiv_2303_15478.sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_counterexample_even`
- **Amended theorems**:
  - `Papers.arxiv_2303_15478.sum_Icc_one_div_two_intChoose_two_mul_sub_mul_five_pow_of_odd`
  - `Papers.arxiv_2303_15478.sum_Icc_zero_div_two_intChoose_two_mul_sub_mul_five_pow_of_even`
  - `Papers.arxiv_2303_15478.sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_odd`
  - `Papers.arxiv_2303_15478.sum_Icc_one_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_odd_of_three_le`
  - `Papers.arxiv_2303_15478.sum_Icc_zero_div_two_intChoose_two_mul_add_one_sub_mul_five_pow_of_even`

---

### 14. Convergence condition $\varphi^{k+1} < p^k$ and third identity coefficients in Section 6, Theorem 39 (`main.tex:1354–1376`)

- **Location**: Section 6, Theorem 39 (`main.tex:1353–1376`).
- **Printed statement**:
  1. States convergence and closed-form evaluations of all four double-Fibonacci/Lucas series for
     integers $k \ge 1$, $p \ge 2$, and arbitrary integer $m$.
  2. In the third identity (`main.tex:1364–1369`) for
     $D_k(p)\sum_{n=0}^\infty L_{\lfloor n/k \rfloor} F_{n+m} / p^{n+1}$, writes $+ 3(-1)^k L_m$ in
     the $p^{2k+1}$ bracket (`main.tex:1366`) and $+ (-1)^k p^{k+1}(3(-1)^m F_{k-m} + F_{k+m})$
     (`main.tex:1368`).
- **Analysis**:
  1. Evaluating the floor-quotient generating functions $\sum F_{\lfloor n/k \rfloor} z^n$ and
     $\sum L_{\lfloor n/k \rfloor} z^n$ (whose radius of convergence in $z^k$ is $|\beta| = \varphi^{-1}$)
     at $z = \varphi / p$ requires $(\varphi / p)^k < \varphi^{-1}$, i.e. $\varphi^{k+1} < p^k$. For
     $p = 2$ and $k \in \{1, 2\}$, $\varphi^2 > 2$ and $\varphi^3 > 4$, so the series diverge; the
     condition $\varphi^{k+1} < p^k$ holds for all integers $k \ge 1, p \ge 3$ and all integers
     $k \ge 3, p \ge 2$.
  2. Subtracting the $z = \psi/p$ evaluation from the $z = \varphi/p$ evaluation of the Lucas floor
     generating function and dividing by $\sqrt{5}$ produces $+ 3(-1)^k F_m$ (matching `+ 3(-1)^k F_{m-1}`
     in the $p^{2k}$ bracket on the next line) and $- (-1)^k p^{k+1}(3(-1)^m F_{k-m} + F_{k+m})$.
     At the convergent parameter choice $(k, p, m) = (1, 3, 0)$, the left-hand side equals $80$,
     whereas the literal printed right-hand side evaluates to $-154$.
- **Counterexamples**:
  - `Papers.arxiv_2303_15478.not_summable_fib_div_one_mul_fib_div_two_pow`
  - `Papers.arxiv_2303_15478.not_summable_fib_div_two_mul_fib_div_two_pow`
  - `Papers.arxiv_2303_15478.doubleFloorDenom_mul_tsum_lucas_div_mul_fib_printed_counterexample`
- **Amended theorems**:
  - `Papers.arxiv_2303_15478.hasSum_doubleFloorDenom_mul_fib_div_mul_fib`,
    `Papers.arxiv_2303_15478.doubleFloorDenom_mul_tsum_fib_div_mul_fib`
  - `Papers.arxiv_2303_15478.hasSum_doubleFloorDenom_mul_fib_div_mul_lucas`,
    `Papers.arxiv_2303_15478.doubleFloorDenom_mul_tsum_fib_div_mul_lucas`
  - `Papers.arxiv_2303_15478.hasSum_doubleFloorDenom_mul_lucas_div_mul_fib`,
    `Papers.arxiv_2303_15478.doubleFloorDenom_mul_tsum_lucas_div_mul_fib`
  - `Papers.arxiv_2303_15478.hasSum_doubleFloorDenom_mul_lucas_div_mul_lucas`,
    `Papers.arxiv_2303_15478.doubleFloorDenom_mul_tsum_lucas_div_mul_lucas`
  (plus integer corollaries `doubleFloorDenom_mul_tsum_fib_div_mul_fib_of_three_le_p`,
  `doubleFloorDenom_mul_tsum_fib_div_mul_fib_of_three_le_k`, `goldenRatio_pow_succ_lt_pow_of_three_le`,
  and `goldenRatio_pow_succ_lt_pow_of_three_le_k`).

---

### 15. Real domain restriction $z \in (0, 1)$ in Lemma 7 (`main.tex:501–509`)

- **Location**: Section 2, Lemma 7 (Equation (18), `main.tex:501–509`).
- **Printed statement**: States the harmonic-polylogarithm floor-series identity for $|z| < 1$.
- **Analysis**: The right-hand side involves $\log z$ (singular at $z = 0$ and branch-dependent off
  $(0, \infty)$) as well as $\operatorname{Li}_2(1 - z^k)$ and $\operatorname{Li}_3(1 - z^k)$,
  whose power-series definition `main.tex:470` requires $|1 - z^k| < 1$ (e.g., at $z = -1/2$,
  $k = 1$, we have $|z| < 1$ while $1 - z^k = 3/2 > 1$ lies outside the disc of convergence and on
  the branch cut $[1, \infty)$). Restricting to real $z \in (0, 1)$ ensures $z > 0$ and
  $1 - z^k \in (0, 1)$, so $\log z$, $\log(1 - z^k)$, and the power-series evaluations
  $\operatorname{Li}_m(1 - z^k)$ are all well-defined and real-valued, and directly covers the
  Remark 5 evaluation at $z = 1/\sqrt{2}$ (`main.tex:517–527`).
- **Formalized statements**:
  - `Papers.arxiv_2303_15478.hasSum_harmonic_div_mul_pow_div_succ_sq`
  - `Papers.arxiv_2303_15478.tsum_harmonic_div_mul_pow_div_succ_sq`
  - `Papers.arxiv_2303_15478.tsum_harmonic_div_mul_pow_div_succ_sq_re_riemannZeta`
  - `Papers.arxiv_2303_15478.hasSum_harmonic_div_two_div_sqrt_two_pow`

---

### 16. Boundary non-degeneracy guard in Corollary 21 (`main.tex:847–855`)

- **Location**: Section 3, Corollary 21 (Equation (28), `main.tex:847–855`).
- **Printed statement**: States Equation (28) for non-negative integers $n \ge r + s$ and nonzero
  numbers $b, c$, with right-hand side containing $(b + c)^{n - r - s - 1}$.
- **Analysis**: At the boundary $n = r + s$ with $b = -c \ne 0$, the term $(b + c)^{n - r - s - 1}$
  becomes $0^{-1}$ (undefined / totalized to $0$, making the printed right-hand side $0 \ne 1$
  at $n = 2, r = 0, s = 2, b = 1, c = -1$), so the general formula requires the non-degeneracy
  guard $b + c \ne 0 \lor r + s < n$. The formalization adds this explicit guard to the general
  theorem, supplies a separate unconditional evaluation for the $n = r + s$ boundary case, and
  records a counterexample at the unguarded boundary.
- **Counterexample**:
  `Papers.arxiv_2303_15478.sum_Icc_intChoose_mul_div_two_mul_zpow_boundary_ne`.
- **Formalized statements**:
  - `Papers.arxiv_2303_15478.sum_Icc_intChoose_mul_div_two_mul_zpow`
  - `Papers.arxiv_2303_15478.sum_Icc_intChoose_mul_div_two_mul_zpow_of_eq`

---

### 17. Explicit summability hypotheses for $(a_n)_{n \ge 0}$ in Theorems 10–12 and Example 5 (`main.tex:553–609`)

- **Location**: Section 2, Theorem 10 (`main.tex:553–562`), Example 5 (`main.tex:577–587`),
  Theorem 11 (`main.tex:588–594`), and Theorem 12 (`main.tex:598–606`).
- **Printed statement**: Each result states that $(a_n)_{n \ge 0}$ is an "arbitrary sequence"
  (whereas Lemma 8 (`main.tex:528–538`) presupposes convergence of $\sum_{n=0}^\infty a_n z^{kn}$
  on $|z| < 1$ when invoking Equation (19)).
- **Analysis**: Because the proofs substitute $z = \alpha/p, \beta/p$ (Theorem 10, Example 5),
  $z = \alpha^m/L_m, \beta^m/L_m$ (Theorem 11), and $z = \alpha^m/(\sqrt{5} F_m),
  \beta^m/(\sqrt{5} F_m)$ (Theorem 12) into Equation (19), convergence requires summability of
  $\sum_{n=0}^\infty a_n (z^k)^n$ at those two Binet points (without which fast-growing sequences
  such as $a_n = 4^n$ at $k = 2, p = 2, m = 0$ diverge). The formalization makes both summability
  hypotheses (`haφ`, `haψ`) explicit in all `ParityFibonacciSeries` theorems.
- **Divergence witness**:
  `Papers.arxiv_2303_15478.not_summable_div_mul_lucas_sub_four_pow`.
- **Formalized statements**:
  - `Papers.arxiv_2303_15478.hasSum_div_mul_sub_add_lucas_div_pow`,
    `Papers.arxiv_2303_15478.tsum_div_mul_lucas_sub_eq`,
    `Papers.arxiv_2303_15478.hasSum_div_mul_sub_add_fib_div_pow`,
    `Papers.arxiv_2303_15478.tsum_div_mul_fib_sub_eq` (Theorem 10)
  - `Papers.arxiv_2303_15478.hasSum_div_two_pow_lucas_sub_five_mul_fib`,
    `Papers.arxiv_2303_15478.hasSum_div_two_pow_fib_sub_lucas`,
    `Papers.arxiv_2303_15478.hasSum_div_three_pow_lucas_sub_fib_add_lucas`,
    `Papers.arxiv_2303_15478.hasSum_div_three_pow_five_mul_fib_sub_lucas_add_five_mul_fib`
    (Example 5)
  - `Papers.arxiv_2303_15478.hasSum_div_lucas_pow_lucas_sub_zero`,
    `Papers.arxiv_2303_15478.hasSum_div_lucas_pow_fib_sub_zero`,
    `Papers.arxiv_2303_15478.hasSum_succ_div_lucas_pow_lucas_sub`,
    `Papers.arxiv_2303_15478.hasSum_succ_div_lucas_pow_fib_sub` (Theorem 11)
  - `Papers.arxiv_2303_15478.hasSum_odd_fib_parity_fib`,
    `Papers.arxiv_2303_15478.hasSum_odd_fib_parity_lucas` (Theorem 12)

## Source & Attribution

- **Title**: *Series and sums involving the floor function*
- **Author(s)**: Kunle Adegoke, Robert Frontczak, Taras Goy
- **Copyright**: Copyright © 2023 Kunle Adegoke, Robert Frontczak, Taras Goy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.15478 (`arXiv:2303.15478v1` / `arXiv:2303.15478`); arXiv math.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

This formalization covers Sections 1–6 of `arXiv:2303.15478v1` (`main.tex`),
including all theorem, lemma, corollary, example, and remark identities together with the intermediate
ordinary generating functions and differential-operator representations:

1. **Section 1 (Introduction and Preliminaries)**:
   - Generalized Fibonacci ("gibonacci") recurrence $G_n = G_{n-1} + G_{n-2}$ unifying Fibonacci
     (`Nat.fib`, `Int.fib`) and Lucas (`Nat.lucas`, `Int.lucas`) numbers, bilateral Binet formulas,
     and the motivating identities $\sum_{n=0}^\infty (\lfloor n/2 \rfloor + 1) G_n / 2^n =
     8(3a + 4b)/5$ (specializing to $32/5$ for $F_n$ and $16$ for $L_n$).
2. **Section 2 (Infinite Series Involving $\lfloor n/k \rfloor$)**:
   - Block-reindexing generating function $\sum_{n=0}^\infty a_{\lfloor n/k \rfloor} z^n =
     \frac{1 - z^k}{1 - z}\sum_{n=0}^\infty a_n z^{kn}$ over `[RCLike 𝕜]`, rational OGFs for
     $\lfloor n/k \rfloor$ and $(-1)^n\lfloor n/k \rfloor$, and negative-divisor / ceiling
     conversions.
   - Weighted and alternating Fibonacci/Lucas power series (Theorems 1–2) under
     the sharp convergence condition $\varphi^{|s|} < p$, with specializations at bases $2, 3, 4$,
     $L_{2s}$, and $F_p$.
   - Logarithmic and binomial-weighted floor power series, golden-ratio logarithmic evaluations,
     binomial-weighted $(5/9)^n$, $5^{-(n+1)}$, and $2^{1-n}$ Fibonacci/Lucas series, and telescoping
     logarithmic Fibonacci/Lucas floor series at even $L_m$ and odd $\sqrt{5} F_m$ denominators.
   - Polylogarithm telescoping floor series (Lemma 6, Equation (17)), Riemann zeta floor-series
     representations, harmonic-polylogarithm floor series (Lemma 7, Equation (18)) and Euler's
     $\zeta(3)$ evaluation at $z = 1/\sqrt{2}$, and even-divisor alternating parity series (Lemma 8,
     Example 4, and Theorems 10–12).
3. **Section 3 (Finite Binomial Sums with $\lfloor j/2 \rfloor$)**:
   - Binomial-transform generating function $S_u(z, k)$, closed-form linear floor-binomial theorem
     (Theorem 13), scalar corollaries, Fibonacci/Lucas weighted and unweighted binomial sums
     and their classical non-floor counterparts, shifted-index linear floor-binomial sums
     (Corollary 21, Equation (28)), parity-split $j$ sums (Lemma 9), and powers-of-$5$
     Fibonacci/Lucas evaluations (Theorem 24).
4. **Section 4 (Infinite Series and Finite Binomial Sums with $\lfloor j/2 \rfloor^2$)**:
   - Squared-floor OGFs and infinite Fibonacci/Lucas series, squared-floor binomial OGF $S_u^*(z, k)$,
     closed-form $\lfloor j/2 \rfloor^2$ binomial identity (Theorem 27), auxiliary polynomials
     $h_1, h_2$ and differential-operator representations, Fibonacci/Lucas quadratic floor sums,
     shifted-index generalizations (Corollary 30, Equation (34)), parity-split $j^2$ sums, and
     powers-of-$5$ $j^2$ Fibonacci/Lucas evaluations.
5. **Section 5 (Infinite Series and Finite Binomial Sums with $(-1)^{\lfloor j/k \rfloor}$)**:
   - Sign-block OGFs (Equation (35)), infinite $(-1)^{\lfloor n/k \rfloor}$ Fibonacci/Lucas series
     (Theorem 33, Equations (36)–(37), and Example 6 $p = 2, 3$ specializations), sign-block binomial
     OGF $S_v^*(z, k)$, complex and repaired $(\operatorname{sgn} b)^n$ polar forms (Theorem 34),
     $h_1(i) + h_2(i)$ remark, cosine/sine corollaries, shifted-index generalizations
     (Corollary 36, Equation (39)), parity-split shifted sums (Corollary 38, Equations (40)–(41)),
     and powers-of-$5$ shifted specializations (Example 7).
6. **Section 6 (Concluding Comments — Double Fibonacci and Lucas Floor Series)**:
   - Classical and floor-quotient Fibonacci/Lucas OGFs, degree-$(4k+2)$ denominator $D_k(p)$ and its
     strict positivity, and all four closed-form series $\sum_{n=0}^\infty X_{\lfloor n/k \rfloor}
     Y_{n+m}/p^{n+1}$ ($X, Y \in \{F, L\}$) under $\varphi^{k+1} < p^k$ (Theorem 39), with integer
     corollaries for $p \ge 3$ ($k \ge 1$) and $p \ge 2$ ($k \ge 3$).

Where the preprint contains domain-boundary, index-offset, sign-exponent, or coefficient misprints
(`14` items in total), both a concrete counterexample to the literal printed claim and the sharp
amended theorem are proved, and three additional notes (`Notes 15–17`) document real-analytic,
boundary non-degeneracy, and explicit summability adjustments; see `## Formalization Notes` for a
complete catalog.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2303_15478.FloorGenerating` | Section 1 gibonacci infrastructure, `[RCLike 𝕜]` floor OGFs, `intChoose`, and binomial moments |
| `Papers.arxiv_2303_15478.LogarithmicAndBinomialFloorSeries` | Section 2 logarithmic floor series, golden-ratio logs, repaired Prudnikov–Brychkov–Marichev sum, and $5^{-(n+2)}$ binomial series |
| `Papers.arxiv_2303_15478.FibonacciSeries` | Section 2 weighted and alternating Fibonacci/Lucas floor power series (Theorems 1–2, Examples 1–2) |
| `Papers.arxiv_2303_15478.FibonacciLogBinomialSeries` | Section 2 logarithmic, $(5/9)^n$, $2^{1-n}$ binomial, and $L_m$ / $\sqrt{5} F_m$ telescoping logarithmic series |
| `Papers.arxiv_2303_15478.PolylogAndParitySeries` | Section 2 polylogarithm, Riemann zeta, harmonic-polylogarithm ($\zeta(3)$), and Lemma 8 / Example 4 parity series |
| `Papers.arxiv_2303_15478.ParityFibonacciSeries` | Section 2 Theorems 10–12 and Example 5 $p = 2, 3$ parity Fibonacci/Lucas floor series |
| `Papers.arxiv_2303_15478.LinearBinomialSums` | Section 3 binomial OGFs, Theorem 13, scalar corollaries, and Fibonacci/Lucas linear floor sums |
| `Papers.arxiv_2303_15478.ShiftedLinearBinomialSums` | Section 3 shifted linear floor sums (Corollary 21), Lemma 9, and Theorem 24 |
| `Papers.arxiv_2303_15478.QuadraticBinomialSums` | Section 4 squared-floor Fibonacci/Lucas series, Theorem 27, polynomials $h_1, h_2$, and Fibonacci/Lucas quadratic sums |
| `Papers.arxiv_2303_15478.ShiftedQuadraticBinomialSums` | Section 4 unweighted/alternating/shifted $\lfloor j/2 \rfloor^2$ sums (Corollary 30), parity-split $j^2$ sums, and $5^j j^2$ evaluations |
| `Papers.arxiv_2303_15478.SignBlockSeriesAndSums` | Section 5 $(-1)^{\lfloor n/k \rfloor}$ series (Theorem 33), Theorem 34, Corollary 36, and parity-split shifted sums |
| `Papers.arxiv_2303_15478.FibonacciLucasFloorSeries` | Section 6 Fibonacci/Lucas floor OGFs, $D_k(p)$, and double-Fibonacci/Lucas infinite series (Theorem 39) |

The harmonic-polylogarithm generating identities ($\sum_{n=1}^\infty H_n z^n = (1-z)^{-1}\operatorname{Li}_1(z)$, $\sum_{n=1}^\infty H_n z^{n+1}/(n+1)^2$, and $\sum_{n=1}^\infty H_n/(n+1)^2 = \zeta(3)$) are imported from the upstream `PaperLib` module `PaperLib.NumberTheory.MultipleZeta.HarmonicPolylog`.
