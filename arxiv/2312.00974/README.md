# Polynomial Formulations of Multivariable Arithmetic Progressions of Alternating Powers (`arxiv-2312.00974`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled TeX source `main.tex` of Brian Nguyen, *Polynomial formulations of Multivariable Arithmetic Progressions of Alternating Powers* (`arXiv:2312.00974v1`, submitted 2023-12-01). Every discrepancy below is accompanied by a compiling Lean 4 counterexample theorem in `namespace Papers.arxiv_2312_00974` satisfying all standing assumptions of the preprint.

### 1. Theorem 1 and Worked Example (`GeneralizedEuler.lean`)

#### 1.1 Spurious `- x` in the exponential factor of Theorem 1
- **Source location**: `main.tex`, Section 1, Theorem 1 (lines 149–166), and Section 2, Proof of Theorem 1 (line 356).
- **Note**: Theorem 1 writes $e^{c(P_S + A_S \cdot 1_{|S|} - x)}$ in the general identity (line 154) and $(-1)^{|S| + A_S \cdot (N_S + 1_{|S|} - x)}$ in the alternating specialization (line 160); line 356 similarly carries an extra $-c$ from Lemma 6 (see §3.2 below). In fact, the exponential prefactor does not contain $-x$: the identity holds with $e^{c(P_S + A_S \cdot 1_{|S|})}$ and $(-1)^{|S| + A_S \cdot (N_S + 1_{|S|})}$. (Note also that lines 150–154 mix the letter $c$ in the statement and exponential with $j$ inside $E_s(\cdot, j; A_r)$, and line 164 writes $a_r$ for the index variable $a_j$.)
- **Counterexample**: `erratum_theorem1_spurious_sub_x` (`GeneralizedEuler.lean`) takes $r = 1$, $N = (0)$, $A = (1)$, $x = 1$, $s = 1$, $c = \pi i$, verifies all standing hypotheses, and proves that the LHS equals $1$ while the literal RHS with $-x$ equals $-1 \ne 1$.
- **Amended formalization**: `theorem1_sum_pow_mul_exp` and `theorem1_alternating`.

#### 1.2 Pole-avoidance hypothesis in Theorem 1
- **Source location**: `main.tex`, Section 1, Theorem 1 (lines 149–166).
- **Note**: Theorem 1 assumes only that $c$ is purely imaginary and not an integral multiple of $2\pi i$ (together with $A_r \in \mathbb{Z}_{> 0}^r$). This does not exclude $a_l c \in 2\pi i \mathbb{Z}$, at which the factor $1 - e^{a_l(z + c)}$ in the generating function vanishes at $z = 0$ and $E_m(x, c; A_r)$ is undefined.
- **Counterexample**: `erratum_theorem1_pole_condition` (`GeneralizedEuler.lean`) takes $r = 1$, $A = (2)$, $c = \pi i$, verifies $A_0 > 0$, $\mathrm{Re}(c) = 0$, and $c \notin 2\pi i \mathbb{Z}$, and proves $1 - e^{2(0 + \pi i)} = 0$.
- **Amended formalization**: `theorem1_sum_pow_mul_exp` assumes $\forall l,\, e^{A_l c} \ne 1$; `theorem1_alternating` assumes $\forall l,\, \mathrm{Odd}(A_l)$.

#### 1.3 Worked example polynomial scaling
- **Source location**: `main.tex`, Section 1, lines 246–254.
- **Note**: For $r = 2$, $c = \pi i$, and weights $(3, 1)$ (printed as $A_r = (1, 3)$ on line 246 and $3n_1 + n_2$ on line 249), line 254 displays $E_2(x, i\pi; A_r) = 6 - 16x + 4x^2$, which is $4 = 2^2$ times the true polynomial $E_2(x, \pi i; (3, 1)) = \tfrac{3}{2} - 4x + x^2$. The reported numerical sum $79275$ (line 251) is the exact value computed from $\tfrac{3}{2} - 4x + x^2$ (with $E_2(454, \pi i; (3, 1))$ for $3 \cdot 101 + 151 = 454$, printed as $484$ on line 250 alongside missing `+` and misplaced parentheses on lines 249–250).
- **Counterexample**: `erratum_example_genEulerPoly_two` (`GeneralizedEuler.lean`) proves $E_2(0, \pi i; (3, 1)) = \tfrac{3}{2} \ne 6$.
- **Amended formalization**: `example_genEulerPoly_two` and `example_alternating_sum`.

### 2. Theorem 2: Twisted Euler–Maclaurin Summation (`TwistedEulerMaclaurin.lean`, `TwistedEulerMaclaurinErrata.lean`)

#### 2.1 Upper summation index, boundary coefficients $\widetilde{C}_{l,k}(0; a)$, and regularity in Part 1
- **Source location**: `main.tex`, Section 1, Theorem 2 (lines 191–196), and Section 3 (lines 387–403).
- **Note**:
  1. The outer sum is written $\sum_{r=m}^n$ instead of $\sum_{r=m}^{n-1}$, adding an extra $r = n$ term after telescoping $[m, n] = \bigcup_{r=m}^{n-1} [r, r+1]$.
  2. The boundary sum uses $C_{l,k}(a) = C_{l,k}(0; a)$ instead of $\widetilde{C}_{l,k}(0; a)$. At $l = 1$, $\widetilde{C}_{1,k}(0; a) = C_{1,k}(a) - 1$ (since $\widetilde{B}_1(-l/k) = B_1(1 - l/k) = B_1(-l/k) + 1$ for $1 \le l < k$, while $\widetilde{B}_1(0) = B_1(0) = -\tfrac{1}{2}$); at $l \ge 2$, $\widetilde{C}_{l,k}(0; a) = C_{l,k}(1; a) \ne C_{l,k}(0; a)$.
  3. Integration by parts to order $q$ requires $f \in C^q([m, n])$ rather than $(q - 1)$-times differentiability. (Line 400 also prints upper limit $k$ for $q$, and line 403 prints $k!$ for $q!$.)
- **Counterexamples**:
  - `erratum_theorem2_upper_bound_and_boundary` (`TwistedEulerMaclaurinErrata.lean`): for $q = 1$, $k = 2$, $a = 1$, $m = 0$, $n = 1$, and $f(x) = x$, the true sum over $r \in [0, 1)$ is $\tfrac{1}{2}$ (matching `theorem2_f`), whereas summing over $r \in [0, 1]$ gives $1 \ne \tfrac{1}{2}$ and replacing $\widetilde{C}_{1,2}(0; 1) = -\tfrac{1}{2}$ by $C_{1,2}(1) = \tfrac{1}{2}$ (plus the zero integral remainder) gives $-\tfrac{1}{2} \ne \tfrac{1}{2}$.
  - `erratum_theorem2_higher_boundary` (`TwistedEulerMaclaurinErrata.lean`): for $q = 2$, $k = 2$, $a = 1$, $m = 0$, $n = 1$, and $f(x) = x^2$, $\widetilde{C}_{2,2}(0; 1) = \tfrac{1}{4}$ whereas $C_{2,2}(1) = -\tfrac{3}{4}$, the $q = 2$ integral remainder is $0$, and the full unamended RHS using $C_{l,2}(1)$ evaluates to $-\tfrac{5}{4} \ne \tfrac{3}{4}$.
- **Amended formalization**: `theorem2_f`.

#### 2.2 Boundary coefficients and remainder scaling in Part 2
- **Source location**: `main.tex`, Section 1, Theorem 2 (lines 196–201).
- **Note**: Setting $f(t) = g(kt)$ in Part 1 and substituting $x = kt$ gives $f^{(q)}(t) = k^q g^{(q)}(kt)$ and $\mathrm{d}t = k^{-1}\,\mathrm{d}x$, so the remainder is $\frac{(-1)^{q+1} k^{q-1}}{q!} \int_{mk}^{nk} \widetilde{C}_{q,k}(x/k; a) g^{(q)}(x)\,\mathrm{d}x$, with boundary coefficients $\widetilde{C}_{l,k}(0; a)$ and $g \in C^q([mk, nk])$. Lines 198–200 instead write $C_{l,k}(a)$ in the boundary sum, $k^q$ and $\widetilde{C}_{q,k}(x; a)$ in the remainder, and $f$ for $g$ in the lower boundary and integrand.
- **Counterexample**: `erratum_theorem2_part2_scale` (`TwistedEulerMaclaurinErrata.lean`) takes $q = 1$, $k = 2$, $a = 1$, $m = 0$, $n = 1$: for $g_1(x) = x$, the exact sum is $1$, the unamended remainder is $0$, and the full unamended RHS is $-1 \ne 1$; for $g_2(x) = x^4$, the exact sum is $15$ with repaired remainder $7$, whereas the unamended remainder $\frac{(-1)^{1+1} 2^1}{1!} \int_0^2 \widetilde{C}_{1,2}(x; 1) g_2'(x)\,\mathrm{d}x$ evaluates to $\tfrac{31}{4}$, yielding full unamended RHS $-8 + \tfrac{31}{4} = -\tfrac{1}{4} \ne 15$ and boundary-repaired unamended-remainder RHS $8 + \tfrac{31}{4} = \tfrac{63}{4} \ne 15$.
- **Amended formalization**: `theorem2_g`.

### 3. Lemmas 5 and 6: Hankel Contour Representation and Nonpositive-Integer Values (`GeneralizedEulerZetaHankel.lean`)

#### 3.1 Denominator sign and domain conditions in Lemma 5
- **Source location**: `main.tex`, Section 2, Lemma 5 (lines 262–269) and its proof (lines 294–316).
- **Note**: In the proof (line 294), the geometric series $\sum_{m_i \ge 0} (e^{a_i(j - x)})^{m_i}$ is written with $e^{a_i(x + j)}$ and summed to $(1 - e^{-a_i(x + j)})^{-1}$ instead of $(1 - e^{-a_i(x - j)})^{-1}$; this flipped sign propagates into the denominator $1 - e^{-a_i(z + j)}$ of Lemma 5 (line 265). In addition, line 263 allows $c \ge 0$ and arbitrary $A_r \in \mathbb{C}^r$ and states only $s < 0$, whereas convergence of the Mellin and Hankel integrals requires $x > 0$, $A_l > 0$, $\mathrm{Re}(c) \le 0$, $e^{A_l c} \ne 1$, and a pole-free circle of radius $\delta > 0$, under which the representation holds for all $s \in \mathbb{C} \setminus \mathbb{Z}_{\ge 1}$. Also, line 315 introduces a spurious $1/e^{jc}$ factor not present in the true identity (since $e^{jc}$ appears on both sides of line 287 and was dropped only from the RHS of line 293 while retained on the LHS of line 292).
- **Counterexample**: `erratum_lemma1_sign` (`GeneralizedEulerZetaHankel.lean`) takes $r = 1$, $A = (1)$, $x = 1$, $c = 2\pi i / 3$, $s = -1$, $\delta = \tfrac{1}{2}$, and proves that the true value $\zeta_E(-1, 1, c; (1)) = 2/(1 - e^c)^2$ differs from the sign-flipped Hankel integral $2/(1 - e^{-c})^2$.
- **Amended formalization**: `lemma1_hankel_representation`.

#### 3.2 Spurious $e^{-jc}$ prefactor in Lemma 6
- **Source location**: `main.tex`, Section 2, Lemma 6 (lines 320–325) and its proof (lines 326–338).
- **Note**: Carrying the extra $1/e^{jc}$ factor from line 315, Lemma 6 states $\zeta_E(-k, c, j; A_r) = e^{-jc} E_k(c, j; A_r)$ (and line 330 also prints $1 + e^{-a_i(x+j)}$ in the denominator). The true evaluation is $\zeta_E(-k, x, c; A_r) = E_k(x, c; A_r)$ for every $k \in \mathbb{N}$.
- **Counterexample**: `erratum_lemma2_spurious_exp` (`GeneralizedEulerZetaHankel.lean`) takes the negative integer $s = -1$ ($k = 1$, $r = 1$, $A = (1)$, $x = 1$, $c = \pi i$), verifies all standing hypotheses ($s < 0$, $x > 0$, $\mathrm{Re}(c) = 0$, $e^{A_0 c} \ne 1$), and proves $\zeta_E(-1, 1, \pi i; (1)) = \tfrac{1}{2}$ whereas $e^{-\pi i} E_1(1, \pi i; (1)) = -\tfrac{1}{2} \ne \tfrac{1}{2}$.
- **Amended formalization**: `lemma2_neg_nat`.

### 4. Theorem 4: Asymptotics of $\zeta_E(-s, x, 2\pi i / k; A_r)$ (`Asymptotics.lean`, `AsymptoticsErrata.lean`)

#### 4.1 Prefactor, argument shift, and truncation order in Theorem 4
- **Source location**: `main.tex`, Section 1, Theorem 4 (lines 239–244), and Section 4 (lines 428–468).
- **Note**: Theorem 4 states
  $$\zeta_E\!\left(-s, x, \frac{2\pi i}{k}; A_r\right) = \frac{2^r}{k^{r-1}(s+2)_{r-1}} C^*_{s+r, q, k}(x - A_r \cdot 1_r; A_r) + O(x^{\mathrm{Re}(s) - q + 2})$$
  with $q = \lceil \mathrm{Re}(s) \rceil$. From the exact generating-series bridge (`mvTwistedBernoulliStar_add_eq_genEulerPoly` and `twistedBernoulliStarSum_eq_taylorPoly`), three adjustments are required:
  1. The prefactor is $2^r / ((-k)^r (s + 1)_r)$ rather than $2^r / (k^{r-1} (s + 2)_{r-1})$ (missing $(-1)^r / k$ and one Pochhammer factor $s + 1$).
  2. The shifted evaluation point is $x - k (A_r \cdot 1_r)$ rather than $x - A_r \cdot 1_r$.
  3. Because $C^*_{j,k}(A_r) = 0$ for all $j < r$ (`mvTwistedBernoulliStar_eq_zero_of_lt`), truncating $C^*_{s+r, \cdot, k}$ at $q = \lceil \mathrm{Re}(s) \rceil$ drops all nonzero terms whenever $r \ge 2$ and $q < r$. For any $M \ge 1$ with $\mathrm{Re}(s) < M$, truncating at $M + r - 1$ retains $M$ nonzero terms and yields an explicit remainder $O(x^{\mathrm{Re}(s) - M})$.
- **Counterexamples**:
  - `erratum_theorem4_prefactor_and_shift` (`AsymptoticsErrata.lean`): at $r = 1$, $k = 2$, $A = (1)$, $s = \tfrac{5}{2}$ ($q = 3$), (a) the literal unamended RHS leaves a discrepancy $\ge 4 x^{5/2}$ for large $x$, disproving $O(x^{\mathrm{Re}(s) - 3 + 2})$; (b) even with the repaired prefactor and $M = 2$, replacing the shift $x - 2$ by $x - 1$ leaves a discrepancy $\ge x^{3/2}$, disproving $O(x^{\mathrm{Re}(s) - 2})$.
  - `erratum_theorem4_truncation` (`AsymptoticsErrata.lean`): at $r = 2$, $k = 2$, $A = (1, 1)$, $s = \tfrac{1}{2}$ ($q = 1$), $C^*_{s+2, 1, 2}(z; (1, 1)) = 0$ identically for all $z \in \mathbb{C}$, while $|\zeta_E(-\tfrac{1}{2}, x, \pi i; (1, 1))| \ge \tfrac{1}{2} x^{1/2}$ for all sufficiently large $x$.
- **Amended formalization**: `theorem4_bound`, `theorem4_asymptotic`, and `theorem4_eulerZeta`.

### 5. Theorem 3: Asymptotics of Multivariable Alternating Power Sums (`Asymptotics.lean`, `AsymptoticsErrata.lean`)

#### 5.1 Prefactor, argument shift, truncation order, and $N_{\min}$ remainder in Theorem 3
- **Source location**: `main.tex`, Section 1, Theorem 3 (lines 229–237), and Section 4 (lines 469–478).
- **Note**: Theorem 3 inherits the prefactor, shift, and truncation discrepancies from Theorem 4:
  1. The prefactor is $((-k)^r (s + 1)_r)^{-1}$ rather than $(k^{r-1} (s + 2)_{r-1})^{-1}$.
  2. For each nonempty $S \subseteq \{1, \dots, r\}$, applying the PIE identity (`genEulerZetaCont_pie_identity`) at $x + A_S \cdot (N_S + 1_{|S|})$ and then Theorem 4 evaluates $C^*_{s+r, M+r-1, k}$ at $x + A_S \cdot (N_S + 1_{|S|}) - k (A_r \cdot 1_r)$ rather than $P_S + x = A_S \cdot N_S + x$. (In addition, line 475 in Section 4 omits the factor $1/2^r$ in front of $\zeta_E(-s, x; A_r)$.)
  3. Truncating at $q = \lceil \mathrm{Re}(s) \rceil$ makes the polynomial sum vanish identically whenever $r \ge 2$ and $q < r$, so the discrepancy can grow as a positive power of $\max_l N_l$ while $N_{\min}$ stays bounded, failing $O(N_{\min}^{\mathrm{Re}(s) - q + 2})$. Truncating at $M + r - 1$ for any $M \ge 1$ with $\mathrm{Re}(s) < M$ yields the uniform remainder $O(N_{\min}^{\mathrm{Re}(s) - M})$ as $N_{\min} \to \infty$ (with $x > 0$).
- **Counterexamples**:
  - `erratum_theorem3_prefactor_and_remainder` (`AsymptoticsErrata.lean`): at $r = 1$, $k = 2$, $A = (1)$, $s = \tfrac{5}{2}$ ($q = 3$), $x = 1$, along $N(n) = (n)$, the difference between the alternating power sum and the literal unamended Theorem 3 RHS exceeds $2 n^{5/2}$ for all large $n$, disproving $O(n^{\mathrm{Re}(s) - 3 + 2})$.
  - `erratum_theorem3_truncation_and_Nmin` (`AsymptoticsErrata.lean`): at $r = 2$, $k = 2$, $A = (1, 1)$, $s = \tfrac{1}{2}$ ($q = 1$), $x = 1$, along $N(n) = (2n, 2)$ (where $N_{\min}(N(n)) = 2$ for all $n \ge 1$), $C^*_{s+2, 1, 2}(z; (1, 1)) = 0$ identically while the difference between the power sum and $2^{-2} \zeta_E(-\tfrac{1}{2}, 1, \pi i; (1, 1))$ exceeds $\tfrac{1}{4}(2n)^{1/2}$ for all large $n$, disproving $O(N_{\min}^{\mathrm{Re}(s) - 1 + 2}) = O(1)$.
- **Amended formalization**: `theorem3_bound` and `theorem3_asymptotic`.

## Source & Attribution

- **Title**: *Polynomial formulations of Multivariable Arithmetic Progressions of Alternating Powers*
- **Author(s)**: Brian Nguyen
- **Copyright**: Copyright © 2023 Brian Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.00974 (`arXiv:2312.00974v1`); arXiv math.NT (2023, submitted 2023-12-01)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, generating-function identities, lemmas, theorems, corollaries, and the worked numerical example in `main.tex`, exported from `Papers.arxiv_2312_00974` inside `namespace Papers.arxiv_2312_00974`.

- Every theorem is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.
- Several displayed statements in the preprint contain sign, shift, index, prefactor, boundary-term, or truncation discrepancies. For every such item, the formalization proves the mathematically amended theorem and includes a compiling counterexample to the unamended statement under all standing assumptions of the preprint; see `## Formalization Notes`.
- Theorems 3 and 4 are proved directly via the Taylor-subtracted Mellin analytic continuation (`taylorSubtractedMellin`) combined with the exact formal generating-series correspondence (`mvTwistedBernoulliStar_add_eq_genEulerPoly`, `twistedBernoulliStarSum_eq_taylorPoly`), yielding arbitrary-order asymptotic expansions with explicit uniform constants and error $O(x^{\mathrm{Re}(s) - M})$ / $O(N_{\min}^{\mathrm{Re}(s) - M})$ for any $M \ge 1$ with $\mathrm{Re}(s) < M$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2312_00974` | Top-level export re-exporting all seven submodules |
| `Papers.arxiv_2312_00974.GeneralizedEuler` | Generalized Euler generating series, numbers, polynomials, analytic kernel, multinomial/partition identities, amended Theorem 1, alternating specialization, Corollary 1, worked example (`79275`), and Theorem 1 / example counterexamples |
| `Papers.arxiv_2312_00974.TwistedEulerMaclaurin` | Twisted Bernoulli polynomials $C_{n,k}(x; a)$, periodic functions $\widetilde{C}_{n,k}(x; a)$, star coefficients $C^*_{m,k}(a)$, $C^*_{m,k}(A_r)$, $C^*_{s,m,k}(x; A_r)$, formal EGFs, low-degree vanishing, and amended Theorem 2 (`theorem2_f`, `theorem2_g`) |
| `Papers.arxiv_2312_00974.TwistedEulerMaclaurinErrata` | Counterexamples to unamended Theorem 2 (`erratum_theorem2_upper_bound_and_boundary`, `erratum_theorem2_higher_boundary`, `erratum_theorem2_part2_scale`) |
| `Papers.arxiv_2312_00974.GeneralizedEulerZeta` | Generalized Euler–Zeta Dirichlet series $\zeta_E(s, x, c; A_r)$, classical specialization $\zeta_E(s, x)$, absolute summability for $\mathrm{Re}(s) > r$, Mellin integral representation, and entire analytic continuation `genEulerZetaCont` via `taylorSubtractedMellin` |
| `Papers.arxiv_2312_00974.GeneralizedEulerZetaHankel` | Hankel keyhole contour representation (`lemma1_hankel_representation`), nonpositive-integer evaluation (`lemma2_neg_nat`), exact multivariable PIE identity on $\mathbb{C}$ (`genEulerZetaCont_pie_identity`), and Lemma 5 / Lemma 6 counterexamples |
| `Papers.arxiv_2312_00974.Asymptotics` | Pochhammer nonvanishing, algebraic bridge `mvTwistedBernoulliStar_add_eq_genEulerPoly` and `twistedBernoulliStarSum_eq_taylorPoly`, amended Theorem 4 (`theorem4_bound`, `theorem4_asymptotic`, `theorem4_eulerZeta`), and amended Theorem 3 (`theorem3_bound`, `theorem3_asymptotic`) |
| `Papers.arxiv_2312_00974.AsymptoticsErrata` | Explicit non-integer intended-domain joint witness (`intended_domain_joint_witness`) and counterexamples to unamended Theorems 3 and 4 |

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2312_00974`.

| Source item (`main.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Generalized Euler generating series, numbers, polynomials (Sec. 1, L128–136) | `genEulerNumberSeries`, `genEulerNumber`, `genEulerPoly`, `genEulerPolySeries`, `genEulerKernel`, `genEulerNumber_one_pi_I`, `genEulerPoly_one_pi_I`, `hasSum_genEulerKernel` | Formalized |
| Multinomial expansion of $E_m(j, A_r)$ (Sec. 1, L137–140) | `genEulerNumber_eq_sum_multinomial` | Formalized |
| Partition convolution identity for $E_m(x, j; A_r)$ (Sec. 1, L141–145) | `genEulerPolySeries_eq_prod`, `eval_genEulerPoly_eq_sum_partition` | Formalized |
| Theorem 1 & alternating specialization (Sec. 1, L149–166; Sec. 2, L339–360) | `theorem1_sum_pow_mul_exp`, `theorem1_alternating` | Repaired (see `## Formalization Notes` §1) |
| Corollary 1 ($N_r = 0_r$) (Sec. 1, L168–173) | `corollary1_N_zero` | Formalized (generalized to $e^{A_l c} \ne 1$) |
| Twisted Bernoulli polynomials $C_{n,k}(x; a)$, $\widetilde{C}_{n,k}(x; a)$, and EGF (Sec. 1, L177–189) | `twistedBernoulliPoly`, `twistedBernoulli`, `twistedBernoulliZero`, `periodicTwistedBernoulli`, `twistedBernoulli_egf_formal`, `twistedBernoulli_egf_formal_simplified`, `twistedBernoulli_egf_eq_mul_inv` | Formalized |
| Theorem 2 (Sec. 1, L191–201; Sec. 3, L362–404) | `theorem2_f`, `theorem2_g` | Repaired (see `## Formalization Notes` §2) |
| Star coefficients $C^*_{m,k}(a)$, $C^*_{m,k}(A_r)$, $C^*_{s,m,k}(x; A_r)$, and EGF (Sec. 1, L202–214) | `twistedBernoulliStar`, `mvTwistedBernoulliStar`, `twistedBernoulliStarSum`, `mvTwistedBernoulliStar_egf_formal`, `mvTwistedBernoulliStar_egf_formal_uncancelled`, `mvTwistedBernoulliStar_eq_zero_of_lt` | Formalized |
| Generalized Euler–Zeta function $\zeta_E(s, x, c; A_r)$ and $\zeta_E(s, x)$ (Sec. 1, L219–227) | `genEulerZeta`, `eulerZeta`, `summable_norm_genEulerZeta`, `summable_genEulerZeta`, `genEulerZetaCont`, `differentiable_genEulerZetaCont`, `genEulerZetaCont_eq_genEulerZeta` | Formalized |
| Theorem 3 (Sec. 1, L229–237; Sec. 4, L469–478) | `theorem3_bound`, `theorem3_asymptotic` | Repaired (see `## Formalization Notes` §5) |
| Theorem 4 (Sec. 1, L239–244; Sec. 4, L406–468) | `theorem4_bound`, `theorem4_asymptotic`, `theorem4_eulerZeta` | Repaired (see `## Formalization Notes` §4) |
| Worked example ($r = 2$, $A = (3, 1)$, $N = (100, 150)$, $s = 2$) (Sec. 1, L246–254) | `example_genEulerPoly_two`, `example_alternating_sum` | Repaired display polynomial; sum `79275` verified (see `## Formalization Notes` §1.3) |
| Lemma 5 (Sec. 2, L262–318) | `zetaHankelIntegral`, `lemma1_hankel_representation`, `integral_Ioi_genEulerKernel_eq_genEulerZeta` | Repaired (see `## Formalization Notes` §3.1) |
| Lemma 6 (Sec. 2, L320–338) | `lemma2_neg_nat` | Repaired (see `## Formalization Notes` §3.2) |
| PIE identity (Eq. (9), Sec. 2, L341–350) | `genEulerZetaCont_pie_identity` | Formalized on all of $\mathbb{C}$ |
